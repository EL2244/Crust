import Majority.Circuits.Subcubes

/-!
# NOT gates along a chain

Section 15.2, and case (a) of Proposition 16.2. While the NOT gates keep their values, the circuit behaves like a
monotone one. Along a chain, ν NOT gates change at fewer than 2^ν steps.
-/

namespace Majority.Circuits
open Complexity Finset

variable {ι κ : Type} [LinearOrder ι] {C : Circuit ι κ} {G : Finset (Fin C.size)} {lo hi S T : Finset ι} {μ : ℕ}

theorem binary_of_andOrNot {g : Gate} (h : andOrNot g) : GateSet.binary g :=
  h.elim GateSet.monotone.binary fun e => e ▸ one_le_two (α := ℕ)

theorem monotone_fn {g : Gate} (h : GateSet.monotone g) {x y : Fin g.arity → Bool} (le : ∀ a, x a ≤ y a) : g.fn x ≤ g.fn y := by
  have and_fn (x : Fin 2 → Bool) : (Gate.and 2).fn x = true ↔ ∀ a, x a = true := decide_eq_true_iff
  have or_fn (x : Fin 2 → Bool) : (Gate.or 2).fn x = true ↔ ∃ a, x a = true := decide_eq_true_iff
  simp only [Bool.le_iff_imp] at le ⊢
  obtain rfl | rfl := h
  · exact fun h => (and_fn y).2 fun a => le a ((and_fn x).1 h a)
  · exact fun h => (or_fn y).2 (((or_fn x).1 h).imp le)

theorem antitone_fn {g : Gate} (h : g = notGate) {x y : Fin g.arity → Bool} (le : ∀ a, x a ≤ y a) : g.fn y ≤ g.fn x := by
  subst h
  exact (by decide : ∀ a b : Bool, a ≤ b → (!b) ≤ !a) _ _ (le _)

/-- The node is a variable, a constant or a gate of `G`. -/
def Within (G : Finset (Fin C.size)) (w : Node C) : Prop := ∀ j, w = .gate j → j ∈ G

/-- **Lemma 15.3(a).** If no NOT gate of a subcircuit changes when variables are added, then none of its nodes falls. -/
theorem val_le_of_frozen (basis : C.Over andOrNot) (closed : IsSubcircuit C G) (sub : S ⊆ T)
    (frozen : ∀ j ∈ G, C.gate j = notGate → val C (.gate j) S = val C (.gate j) T) {w : Node C} (hw : Within G w) :
    val C w S ≤ val C w T := by
  induction w using node_induction with
  | input i => exact point_mono sub i
  | const b => exact le_rfl
  | gate j ih =>
    refine (basis j).elim (fun h => ?_) fun h => (frozen j (hw j rfl) h).le
    rw [val_gate, val_gate]
    exact monotone_fn h fun a => ih a (closed j (hw j rfl) a)

variable (C) in
/-- Inside the subcube, a chain passes through at most μ + 1 stages, in each of which the NOT gates of `G` are
constant. -/
def FewStages (G : Finset (Fin C.size)) (lo hi : Finset ι) (μ : ℕ) : Prop :=
  ∃ stage : Finset ι → ℕ, (∀ S, stage S ≤ μ) ∧ ∀ S T, lo ⊆ S → S ⊆ T → T ⊆ hi → stage S ≤ stage T ∧
    (stage S = stage T → ∀ j ∈ G, C.gate j = notGate → val C (.gate j) S = val C (.gate j) T)

/-- Bits that can only fall while the earlier ones stay the same form a binary counter. -/
private theorem exists_counter {J Ω : Type} [LinearOrder J] (step : Ω → Ω → Prop) (bit : J → Ω → Bool) (Z : Finset J)
    (falls : ∀ j ∈ Z, ∀ x y, step x y → (∀ i ∈ Z, i < j → bit i x = bit i y) → bit j y ≤ bit j x) :
    ∃ count : Ω → ℕ, (∀ x, count x < 2 ^ #Z) ∧
      ∀ x y, step x y → count x ≤ count y ∧ (count x = count y → ∀ j ∈ Z, bit j x = bit j y) := by
  induction Z using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert j Z last ih =>
    obtain ⟨count, bound, counts⟩ := ih fun l hl x y h same => falls l (mem_insert_of_mem hl) x y h fun i hi lt =>
      same i ((mem_insert.1 hi).resolve_left (lt.trans (last l hl)).ne) lt
    refine ⟨fun x => 2 * count x + (!bit j x).toNat, fun x => ?_, fun x y h => ?_⟩
    · rw [card_insert_of_notMem fun hj => lt_irrefl j (last j hj), pow_succ]
      have := bound x; have := (!bit j x).toNat_le
      dsimp only; omega
    · obtain ⟨le, same⟩ := counts x y h
      have fall (e : count x = count y) := falls j (mem_insert_self j Z) x y h fun i hi lt =>
        same e i ((mem_insert.1 hi).resolve_left lt.ne)
      have digit : ∀ (a b : Bool) (m n : ℕ), m ≤ n → (m = n → b ≤ a) → 2 * m + (!a).toNat ≤ 2 * n + (!b).toNat ∧
          (2 * m + (!a).toNat = 2 * n + (!b).toNat → a = b ∧ m = n) := by
        intro a b; cases a <;> cases b <;> simp [Bool.le_iff_imp] <;> omega
      exact (digit _ _ _ _ le fall).imp_right fun h e => forall_mem_insert .. |>.2 ⟨(h e).1, same (h e).2⟩

/-- **Lemma 15.4 (Markov).** If the NOT gates outside `Z` are constant on a subcube, then it has at most 2^|Z|
stages. -/
theorem fewStages_of_few (basis : C.Over andOrNot) (closed : IsSubcircuit C G) {Z : Finset (Fin C.size)}
    (hZ : ∀ j ∈ Z, j ∈ G ∧ C.gate j = notGate) (rest : ∀ j ∈ G, C.gate j = notGate → j ∉ Z → ConstantOn C (.gate j) lo hi)
    (hμ : 2 ^ #Z ≤ μ) : FewStages C G lo hi μ := by
  obtain ⟨stage, bound, counts⟩ := exists_counter (fun S T => lo ⊆ S ∧ S ⊆ T ∧ T ⊆ hi) (fun j => val C (.gate j)) Z
    fun j hj S T ⟨lower, sub, upper⟩ same => by
      rw [val_gate, val_gate]
      refine antitone_fn (hZ j hj).2 fun a => val_le_of_frozen (G := {i ∈ G | i < j}) basis (fun l hl b i e => ?_) sub
        (fun i hi neg => ?_) fun i e => mem_filter.2 ⟨closed j (hZ j hj).1 a i e, C.acyclic j a i e⟩
      · exact mem_filter.2 ⟨closed l (mem_filter.1 hl).1 b i e, (C.acyclic l b i e).trans (mem_filter.1 hl).2⟩
      · by_cases h : i ∈ Z
        exacts [same i h (mem_filter.1 hi).2, (rest i (mem_filter.1 hi).1 neg h).eq lower sub upper]
  refine ⟨stage, fun S => (bound S).le.trans hμ, fun S T lower sub upper => ?_⟩
  refine (counts S T ⟨lower, sub, upper⟩).imp_right fun same e j hj neg => ?_
  by_cases h : j ∈ Z
  exacts [same e j h, (rest j hj neg h).eq lower sub upper]

/-- **Proposition 16.2(a).** Within a stage, each gate changes at most once. -/
theorem FewStages.exists_constant_subcube (stages : FewStages C G lo hi μ) (basis : C.Over andOrNot) (closed : IsSubcircuit C G)
    {W : Finset (Node C)} (within : ∀ w ∈ W, Within G w) {c k n' : ℕ} (hc : 0 < c) (hμ : 0 < μ) (hW : #W ≤ μ)
    (size : C.size ≤ c * n') (sub : lo ⊆ hi) (top : #hi = k + n') (room : #lo + η c * μ ≤ k) (low : k ≤ #lo + 2 * n') :
    ∃ lo' hi', lo ⊆ lo' ∧ hi' ⊆ hi ∧ Straddles k μ lo' hi' ∧ ∀ w ∈ W, ConstantOn C w lo' hi' := by
  classical
  obtain ⟨stage, bound, step⟩ := stages
  have inside {S T : Finset ι} (h : S ⊆ T) : lo ∪ S ∩ hi ⊆ lo ∪ T ∩ hi := union_subset_union_right (inter_subset_inter_right h)
  replace step {S T : Finset ι} (h : S ⊆ T) := step _ _ subset_union_left (inside h) (union_subset sub inter_subset_right)
  refine Circuits.exists_constant_subcube (α := fun _ => 1) (stage := fun S => stage (lo ∪ S ∩ hi))
    (fun j => binary_of_andOrNot (basis j)) (fun j hj a i _ _ e _ => closed j hj a i e) (fun w hw i _ _ e _ => within w hw i e)
    ⟨fun S T h => (step h).1, fun _ => bound _, fun s j hj => ?_⟩ hc hμ hW (fun _ _ => le_rfl)
    (le_trans (by simpa using card_le_univ G) size) sub top room low
  have rises {S T : Finset ι} (h : S ⊆ T) (hS : stage (lo ∪ S ∩ hi) = s) (hT : stage (lo ∪ T ∩ hi) = s) :=
    Bool.le_iff_imp.1 (val_le_of_frozen (w := .gate j) basis closed (inside h)
      ((step h).2 (hS.trans hT.symm)) (by rintro _ ⟨⟩; exact hj))
  -- The counter says whether the gate has risen in this stage.
  let risen (T : Finset ι) := ∃ S ⊆ T, stage (lo ∪ S ∩ hi) = s ∧ val C (.gate j) (lo ∪ S ∩ hi) = true
  refine ⟨fun T => if risen T then 1 else 0, fun S T h => ?_, fun T => by dsimp only; split_ifs <;> simp,
    fun S T h hS hT ne => ?_⟩
  · have : risen S → risen T := fun ⟨R, hR, up⟩ => ⟨R, hR.trans h, up⟩
    by_cases e : risen S <;> simp [e, this]
  · obtain ⟨before, after⟩ := (by decide : ∀ a b : Bool, (a → b) → a ≠ b → ¬a ∧ b) _ _ (rises h hS hT) ne
    have no : ¬risen S := fun ⟨R, hR, stageR, up⟩ => before (rises hR stageR hS up)
    have yes : risen T := ⟨T, subset_rfl, hT, after⟩
    simp [no, yes]

theorem FewStages.mono (stages : FewStages C G lo hi μ) {μ' : ℕ} (h : μ ≤ μ') : FewStages C G lo hi μ' :=
  stages.imp fun _ => And.imp_left fun bound S => (bound S).trans h

open Classical in
variable (C) in
/-- The NOT gates of the circuit. -/
noncomputable def notGates : Finset (Fin C.size) := {j | C.gate j = notGate}

omit [LinearOrder ι] in
theorem mem_notGates {j : Fin C.size} : j ∈ notGates C ↔ C.gate j = notGate := by simp [notGates]

omit [LinearOrder ι] in
theorem card_notGates : #(notGates C) = negations C := by
  classical rw [negations, Nat.card_eq_fintype_card, Fintype.card_subtype, notGates]

end Majority.Circuits
