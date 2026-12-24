import Shared.Complexity.PolyTime.Circuit.GateGraph

/-! For a computation on a row of cells that follows a local rule, the tableau is a circuit that can be
written down in polynomial time. -/

noncomputable section

namespace Complexity

universe u

variable {X V : Type} {cell : X → ℕ → V} {step : X → X} {D : ℕ}

/-- The value of a cell after one step depends only on the first `D` cells, on the cells within distance `D`
of it, and on its position when that is small. -/
def LocalStep (cell : X → ℕ → V) (step : X → X) (D : ℕ) : Prop :=
  ∀ c c' i i', min i (2 * D) = min i' (2 * D) → (∀ d < D, cell c d = cell c' d) →
    (∀ w ≤ 2 * D, cell c (i + D - w) = cell c' (i' + D - w)) → cell (step c) i = cell (step c') i'

/-- The positions read by cell `i`. -/
private def neighbour (D i : ℕ) : Fin D ⊕ Fin (2 * D + 1) → ℕ := Sum.elim Fin.val fun w => i + D - w

private theorem neighbour_le (i : ℕ) (k : Fin D ⊕ Fin (2 * D + 1)) : neighbour D i k ≤ i + D := by
  rcases k with d | w <;> simp only [neighbour, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- The local rule can be expressed on the outcomes of tests that tell the values in `F` apart. -/
private theorem LocalStep.exists_rule (h : LocalStep cell step D) {F : Set V} {R : Type} {test : R → V → F2}
    (inj : F.InjOn fun v ρ => test ρ v) :
    ∃ rule : Fin (2 * D + 1) × ((Fin D ⊕ Fin (2 * D + 1)) × R → F2) → R → F2, ∀ c, (∀ j, cell c j ∈ F) → ∀ i ρ,
      test ρ (cell (step c) i) =
        rule (⟨min i (2 * D), by omega⟩, fun k => test k.2 (cell c (neighbour D i k.1))) ρ := by
  have factors : Function.FactorsThrough (fun (p : {c // ∀ j, cell c j ∈ F} × ℕ) ρ => test ρ (cell (step p.1) p.2))
      fun p => ((⟨min p.2 (2 * D), by omega⟩, fun k => test k.2 (cell p.1 (neighbour D p.2 k.1))) :
        Fin (2 * D + 1) × ((Fin D ⊕ Fin (2 * D + 1)) × R → F2)) := by
    intro p p' e
    have same (k) : cell p.1 (neighbour D p.2 k) = cell p'.1 (neighbour D p'.2 k) :=
      inj (p.1.2 _) (p'.1.2 _) (funext fun ρ => congrFun (congrArg Prod.snd e) (k, ρ))
    exact congrArg (fun v ρ => test ρ v)
      (h _ _ _ _ (congrArg (·.1.val) e) (fun d hd => same (.inl ⟨d, hd⟩)) fun w hw => same (.inr ⟨w, by omega⟩))
  obtain ⟨rule, eq⟩ := (Function.factorsThrough_iff _).1 factors
  exact ⟨rule, fun c hc i ρ => congrFun (congrFun eq (⟨c, hc⟩, i)) ρ⟩

variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]

/-- Initially the cells hold the letters of a list of wires, their values stay in a finite set, and the
outputs are read off cells after `T` steps. The circuit has one node for each triple of a time, a cell
and a test of the value of that cell. -/
theorem LocalStep.hasUGates (h : LocalStep cell step D) {F : Set V} (fin : F.Finite) {c : ∀ a, (ι a → F2) → X}
    (mem : ∀ a x t i, cell (step^[t] (c a x)) i ∈ F) {W : ∀ a, List (ι a ⊕ F2)} (hW : PTime e W)
    {letter : Option F2 → V} (start : ∀ a x i, cell (c a x) i = letter ((W a)[i]?.map (Sum.elim x id)))
    {T : α → ℕ} (hT : PTime e T) (hκ : Listed e κ) {o : ∀ a, κ a → ℕ} (ho : PTime (ext e κ) fun p => o p.1 p.2)
    {read : V → F2} {f : ∀ a, (ι a → F2) → κ a → F2}
    (out : ∀ a x j, f a x j = read (cell (step^[T a] (c a x)) (o a j))) : HasUGates e f := by
  classical
  have := fin.to_subtype
  let _ := Coded.ofFinite F
  let test (ρ : Option F) (v : V) : F2 := ρ.elim (read v) fun u => if v = u then 1 else 0
  obtain ⟨rule, next⟩ := h.exists_rule (F := F) (test := test) fun u hu v _ e => by
    simpa [test, eq_comm] using congrFun e (some ⟨u, hu⟩)
  obtain ⟨b, hb, le⟩ := ho.pbound.exists_forall_le hκ.bounded
  obtain ⟨n, hn, le'⟩ := hb.exists_ptime
  let first (ρ : Option F) (inside : Bool) (z : (Fin D ⊕ Fin (2 * D + 1)) × Option F → F2) : F2 :=
    test ρ (letter (bif inside then some (z (.inr 0, none)) else none))
  let later (i : Fin (2 * D + 1)) (ρ : Option F) (z : (Fin D ⊕ Fin (2 * D + 1)) × Option F → F2) : F2 := rule (i, z) ρ
  -- the first coordinate of a node counts the remaining steps
  let N (a) : GateGraph (ι a) (κ a) ((Σ s : Fin (T a + 1), Fin (n a + 1 + s * D)) × Option F)
      ((Fin D ⊕ Fin (2 * D + 1)) × Option F) :=
    { op g := if g.1.1.val < T a then later ⟨min g.1.2 (2 * D), by omega⟩ g.2
        else first g.2 (decide (g.1.2.val < (W a).length))
      arg g k := if h : g.1.1.val < T a then .inr (.inr (⟨⟨g.1.1 + 1, by omega⟩, neighbour D g.1.2 k.1, by
          have := neighbour_le g.1.2 k.1
          have := g.1.2.2
          simp only [Nat.succ_mul]
          omega⟩, k.2))
        else ((W a).getD g.1.2 (.inr 0)).elim .inl fun z => .inr (.inl z)
      out j := .inr (.inr (⟨0, o a j, by have := (le ⟨a, j⟩).trans (le' a); dsimp only at this; omega⟩, none)) }
  have computed : UGateGraph e N := by
    refine ⟨by ptime, ?_, ?_, ?_⟩ <;> simp only [N, neighbour] <;> ptime
  refine computed.hasUGates (rk := fun a g => T a - g.1.1) (by ptime) fun a => ⟨fun g k g' e => ?_, fun x =>
    ⟨fun g => test g.2 (cell (step^[T a - g.1.1] (c a x)) g.1.2), fun g => ?_, out a x⟩⟩
  · by_cases lt : g.1.1.val < T a <;> simp only [N, lt, dite_true, dite_false] at e
    · cases e
      dsimp only
      omega
    · rcases w : (W a).getD g.1.2 (.inr 0) with i | z <;> rw [w] at e <;> cases e
  · by_cases lt : g.1.1.val < T a <;> simp only [N, lt, dite_true, dite_false, ite_true, ite_false]
    · rw [show T a - g.1.1 = T a - (g.1.1 + 1) + 1 by omega, Function.iterate_succ_apply']
      exact next _ (mem a x _) ..
    · rw [show T a - g.1.1 = 0 by omega, Function.iterate_zero_apply, start]
      by_cases inside : g.1.2.val < (W a).length
      · simp only [first, inside, decide_true, Bool.cond_true, List.getElem?_eq_getElem inside,
          List.getD_eq_getElem _ _ inside]
        rcases (W a)[g.1.2.val] with i | z <;> rfl
      · simp only [first, inside, decide_false, Bool.cond_false, List.getElem?_eq_none (not_lt.1 inside)]
        rfl

end Complexity
