import Shared.Complexity.Circuit.Verifier
import Shared.Complexity.Definitions.Satisfiability

/-!
# The Cook–Levin theorem

A verifier is a circuit, a circuit is a system of constraints on three variables each, and each forbidden triple of values is a
clause.
-/

noncomputable section

namespace Complexity

open ProofSystems

variable {α : Type} {e : α → Tree} {p : α → Prop}

/-! ## From a circuit to constraints -/

namespace Gates
variable {ι : Type} {s : ℕ}

/-- The wire whose value the gate `g` sees when it names `v`. -/
def source (g : Fin s) (v : ι ⊕ F2 ⊕ Fin s) : ι ⊕ F2 ⊕ Fin s :=
  v.elim .inl (Sum.elim (fun c => .inr (.inl c)) fun g' => if g' < g then .inr (.inr g') else .inr (.inl 0))

/-- There is a constraint on the three wires of each gate, and one on the two constants and the output. -/
def scope (C : Gates ι Unit s) (j : Option (Fin s)) : Fin 3 → ι ⊕ F2 ⊕ Fin s :=
  j.elim ![.inr (.inl 0), .inr (.inl 1), C.out ()] fun g => ![source g (C.left g), source g (C.right g), .inr (.inr g)]

/-- The values that these constraints allow. -/
def allows (C : Gates ι Unit s) (j : Option (Fin s)) (b : Fin 3 → F2) : Bool :=
  j.elim (decide (b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 1)) fun g => decide (b 2 = C.op g (b 0) (b 1))

theorem accepts_iff_constraints (C : Gates ι Unit s) :
    (∃ x, C.run x () = 1) ↔ ∃ y : ι ⊕ F2 ⊕ Fin s → F2, ∀ j, C.allows j (fun i => y (C.scope j i)) = true := by
  have sees (x : ι → F2) (w : Fin s → F2) (g v) : (source g v).elim x (Sum.elim id w) = read x w g v := by
    rcases v with i | c | g'
    · rfl
    · rfl
    · by_cases h : g' < g <;> simp [source, read, h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Sum.elim x (Sum.elim id (C.value x)), ?_⟩
    rintro (_ | g)
    · exact decide_eq_true ⟨rfl, rfl, hx⟩
    · exact decide_eq_true ((C.value_eq x g).trans (congrArg₂ (C.op g) (sees ..).symm (sees ..).symm))
  · rintro ⟨y, hy⟩
    obtain ⟨zero, one, out⟩ := of_decide_eq_true (hy none)
    obtain ⟨x, w, rfl⟩ : ∃ x w, y = Sum.elim x (Sum.elim id w) := by
      refine ⟨fun i => y (.inl i), fun g => y (.inr (.inr g)), funext ?_⟩
      rintro (i | c | g)
      · rfl
      · rcases F2.eq_zero_or_one c with rfl | rfl
        exacts [zero, one]
      · rfl
    obtain rfl : C.value x = w := C.value_unique x fun g =>
      (of_decide_eq_true (hy (some g))).trans (congrArg₂ (C.op g) (sees ..) (sees ..))
    exact ⟨x, out⟩

end Gates

/-! ## From constraints to clauses -/

/-- The predicate `p` says that a formula is satisfiable, which is written down in polynomial time and has three distinct
variables in each clause. Clause `j` asks that `x (var j i) = sign j i` for some `i`. -/
def ReducesToThreeCNF (e : α → Tree) (p : α → Prop) : Prop :=
  ∃ (n m : α → ℕ) (var : ∀ a, Fin (m a) → Fin 3 → Fin (n a)) (sign : ∀ a, Fin (m a) → Fin 3 → Bool),
    PTime e n ∧ PTime e m ∧ PTime e var ∧ PTime e sign ∧ (∀ a j, Function.Injective (var a j)) ∧
      ∀ a, p a ↔ ∃ x : Fin (n a) → Bool, ∀ j, ∃ i, x (var a j i) = sign a j i

section
variable {V J : α → Type} [∀ a, Coded (V a)] [∀ a, Coded (J a)] [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
  {scope : ∀ a, J a → Fin 3 → V a} {allows : ∀ a, J a → (Fin 3 → F2) → Bool}

/-- Each triple of values that a constraint forbids becomes a clause. -/
private theorem of_distinct_constraints (hV : Listed e V) (hJ : Listed e J) (hs : PTime e scope) (ha : PTime e allows)
    (distinct : ∀ a j, Function.Injective (scope a j))
    (spec : ∀ a, p a ↔ ∃ y : V a → F2, ∀ j, allows a j (fun i => y (scope a j i)) = true) : ReducesToThreeCNF e p := by
  have hK : Listed e fun a => {q : J a × (Fin 3 → F2) // allows a q.1 q.2 = false} := by ptime
  obtain ⟨φ, hφ, -⟩ := hV.exists_equivFin
  obtain ⟨ψ, -, hψ⟩ := hK.exists_equivFin
  obtain ⟨bad, hbad, onto⟩ : ∃ bad : ∀ a, Fin (Fintype.card {q : J a × (Fin 3 → F2) // allows a q.1 q.2 = false}) →
      {q : J a × (Fin 3 → F2) // allows a q.1 q.2 = false}, PTime e bad ∧ ∀ a, Function.Surjective (bad a) :=
    ⟨_, hψ, fun a => (ψ a).symm.surjective⟩
  obtain ⟨num, hnum, eq⟩ : ∃ num : ∀ a, V a → Fin (Fintype.card (V a)), PTime e num ∧ ∀ a, num a = φ a := ⟨_, hφ, fun _ => rfl⟩
  clear hφ hψ
  have differ : ∀ (x : Bool) (c : F2), x = decide (c = 0) ↔ F2.ofBool x ≠ c := by decide
  refine ⟨_, _, fun a k i => num a (scope a (bad a k).1.1 i), fun a k i => decide ((bad a k).1.2 i = 0), .fintypeCard hV,
    .fintypeCard hK, by ptime, by ptime, fun a k => (eq a ▸ (φ a).injective).comp (distinct a _), fun a => (spec a).trans ?_⟩
  simp only [differ, eq]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun v => F2.toBool (y ((φ a).symm v)), fun k => ?_⟩
    by_contra! same
    simp only [Equiv.symm_apply_apply, F2.ofBool_toBool] at same
    exact Bool.noConfusion (((bad a k).2.symm.trans (congrArg _ (funext same).symm)).trans (hy _))
  · rintro ⟨x, hx⟩
    refine ⟨fun v => F2.ofBool (x (φ a v)), fun j => ?_⟩
    by_contra no
    obtain ⟨k, hk⟩ := onto a ⟨(j, fun i => F2.ofBool (x (φ a (scope a j i)))), Bool.eq_false_iff.2 no⟩
    obtain ⟨i, hi⟩ := hx k
    exact hi (by rw [hk])

/-- Any system of constraints on three bits each reduces to a 3-CNF. To make the variables of a constraint distinct, we take
three copies of every variable and require them to be equal. -/
theorem ReducesToThreeCNF.of_constraints (hV : Listed e V) (hJ : Listed e J) (hs : PTime e scope) (ha : PTime e allows)
    (spec : ∀ a, p a ↔ ∃ y : V a → F2, ∀ j, allows a j (fun i => y (scope a j i)) = true) : ReducesToThreeCNF e p := by
  refine of_distinct_constraints (V := fun a => V a × Fin 3) (J := fun a => J a ⊕ V a)
    (scope := fun a j i => (Sum.elim (fun j => scope a j i) (fun v => v) j, i))
    (allows := fun a j b => Sum.elim (fun j => allows a j b) (fun _ => decide (∀ i, b i = b 0)) j)
    (by ptime) (by ptime) (by ptime) (by ptime) (fun _ _ _ _ h => congrArg Prod.snd h) fun a => (spec a).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨fun v => y v.1, Sum.rec hy fun _ => decide_eq_true fun _ => rfl⟩
  · rintro ⟨y, hy⟩
    have same (v i) : y (v, i) = y (v, 0) := of_decide_eq_true (hy (.inr v)) i
    exact ⟨fun v => y (v, 0), fun j => (congrArg _ (funext fun i => (same _ i).symm)).trans (hy (.inl j))⟩

end

/-- **The Cook–Levin theorem**, in the form from which to start a reduction. -/
theorem PIn.reducesToThreeCNF (h : PIn e p NP) : ReducesToThreeCNF e p := by
  obtain ⟨n, N, hn, hN, spec⟩ := h.exists_netlist
  obtain ⟨s, C, hs, hC, spec⟩ : ∃ (s : α → ℕ) (C : ∀ a, Gates (Fin (n a)) Unit (s a)), PTime e s ∧ PTime e C ∧
      ∀ a, p a ↔ ∃ x, (C a).run x () = 1 := ⟨_, _, hN.sigmaFst, hN.sigmaSnd, spec⟩
  have := hC.gatesOp
  have := hC.gatesLeft
  have := hC.gatesRight
  have := hC.gatesOut
  refine .of_constraints (V := fun a => Fin (n a) ⊕ F2 ⊕ Fin (s a)) (J := fun a => Option (Fin (s a)))
    (scope := fun a => (C a).scope) (allows := fun a => (C a).allows) (by ptime) (by ptime) ?_ ?_
    fun a => (spec a).trans (C a).accepts_iff_constraints
  · unfold Gates.scope Gates.source
    ptime
  · unfold Gates.allows
    ptime

/-- The same, with the formula as a list of clauses. -/
theorem PIn.exists_cnf (h : PIn e p NP) : ∃ Φ : α → CNF ℕ, PTime e Φ ∧
    (∀ a, ∀ C ∈ Φ a, C.length = 3 ∧ (C.map Prod.fst).Nodup) ∧ ∀ a, p a ↔ (Φ a).Satisfiable := by
  obtain ⟨n, m, var, sign, hn, hm, hvar, hsign, distinct, spec⟩ := h.reducesToThreeCNF
  refine ⟨fun a => List.ofFn fun j => List.ofFn fun i => ((var a j i).val, sign a j i), by ptime, fun a C hC => ?_,
    fun a => (spec a).trans ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
    rw [List.map_ofFn]
    exact ⟨List.length_ofFn, List.nodup_ofFn.2 (Fin.val_injective.comp (distinct a j))⟩
  · simp only [CNF.Satisfiable, CNF.Holds, Clause.Holds, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      exists_exists_eq_and]
    exact ⟨fun ⟨x, hx⟩ => ⟨fun v => if h : v < n a then x ⟨v, h⟩ else false, by simpa using hx⟩,
      fun ⟨x, hx⟩ => ⟨fun v => x v, hx⟩⟩

/-! ## The complete problems -/

theorem hardFor_NP_circuitSAT : HardFor NP CircuitSAT := fun _ hL =>
  let ⟨n, N, hn, hN, spec⟩ := (mem_iff_pIn.1 hL).exists_netlist
  ⟨fun x => ⟨n x, N x⟩, (PTime.sigmaMk (δ := fun _ n => Netlist (Fin n) Unit) hn hN).polyTime, spec⟩

theorem hardFor_NP_SAT : HardFor NP SAT := fun _ hL =>
  let ⟨Φ, hΦ, _, spec⟩ := (mem_iff_pIn.1 hL).exists_cnf
  ⟨Φ, hΦ.polyTime, spec⟩

theorem hardFor_NP_kSAT {k : ℕ} (hk : 3 ≤ k) : HardFor NP (kSAT k) := fun _ hL =>
  let ⟨Φ, hΦ, three, spec⟩ := (mem_iff_pIn.1 hL).exists_cnf
  ⟨Φ, hΦ.polyTime, fun x => (spec x).trans (and_iff_right fun C hC => (three x C hC).1.trans_le hk).symm⟩

/-- Satisfiability of a computed formula is in NP. The witness has a bit for each occurrence of a variable. -/
theorem PTime.satisfiable {V : α → Type} [∀ a, Coded (V a)] {Φ : ∀ a, CNF (V a)} (h : PTime e Φ) :
    PIn e (fun a => (Φ a).Satisfiable) NP := by
  classical
  obtain ⟨vars, hvars, mem⟩ : ∃ vars : ∀ a, List (V a), PTime e vars ∧ ∀ a, ∀ C ∈ Φ a, ∀ l ∈ C, l.1 ∈ vars a :=
    ⟨fun a => (Φ a).flatten.map fun l => l.1, by ptime, fun a C hC l hl => List.mem_map_of_mem (List.mem_flatten.2 ⟨C, hC, hl⟩)⟩
  refine (PIn.exists_bounded (C := P) (β := fun a => Fin (vars a).length → Bool)
    (q := fun a w => ∀ C ∈ Φ a, ∃ l ∈ C, (List.ofFn w).getD ((vars a).idxOf l.1) false = l.2)
    (PDec.pIn (by ptime))).congr fun a => ⟨fun ⟨x, hx⟩ => ⟨fun i => x ((vars a).get i), fun C hC => ?_⟩,
      fun ⟨w, hw⟩ => ⟨fun v => (List.ofFn w).getD ((vars a).idxOf v) false, hw⟩⟩
  obtain ⟨l, hl, holds⟩ := hx C hC
  exact ⟨l, hl, by simpa [List.idxOf_lt_length_of_mem (mem a C hC l hl)] using holds⟩

theorem circuitSAT_mem_NP : language CircuitSAT ∈ NP :=
  language_mem_NP (W := fun C : Σ n, Netlist (Fin n) Unit => Fin C.1 → F2) (fun C x => C.2.run x () = 1) (fun _ => .rfl) (by ptime)

theorem SAT_mem_NP : language SAT ∈ NP := PIn.language_mem (A := SAT) (PTime.satisfiable (V := fun _ => ℕ) .self)

theorem kSAT_mem_NP (k : ℕ) : language (kSAT k) ∈ NP :=
  PIn.language_mem (A := kSAT k) (PIn.guard (p := fun Φ : CNF ℕ => ∀ C ∈ Φ, C.length ≤ k) (by ptime)
    (PTime.satisfiable (V := fun _ => ℕ) .self))

theorem completeFor_NP_circuitSAT : CompleteFor NP CircuitSAT := ⟨circuitSAT_mem_NP, hardFor_NP_circuitSAT⟩

/-- **SAT is NP-complete.** -/
theorem completeFor_NP_SAT : CompleteFor NP SAT := ⟨SAT_mem_NP, hardFor_NP_SAT⟩

theorem completeFor_NP_kSAT {k : ℕ} (hk : 3 ≤ k) : CompleteFor NP (kSAT k) := ⟨kSAT_mem_NP k, hardFor_NP_kSAT hk⟩

end Complexity
