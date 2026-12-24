import ShannonKEM.BasicScheme.Hits
import ShannonKEM.BasicScheme.Hybrid
/-!
# Looking for a hit is a test

The test knows the message, so it can recognize a hit, although the attacker cannot. It answers her hash
queries from a table in a memory of its own, which it fills with new coins as she asks.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Function Dimensions Bridge
variable {D : Dimensions} {X U ι : Type} {V : Wires X} {m ℓK h : ℕ}

/-- An entry of the table: a bit that says whether it is filled, and the answer. -/
def tableEntry (memory : Memory) (q : Bits (Fin m)) : Bits (Fin (ℓK + 1)) :=
  fun i => (memory ([], List.ofFn q)).getD i 0

/-- The hash function that agrees with the table, and is `H` elsewhere. -/
def withTable (memory : Memory) (H : Bits (Fin m) → Bits (Fin ℓK)) (q : Bits (Fin m)) : Bits (Fin ℓK) :=
  fun i => if tableEntry (ℓK := ℓK) memory q 0 = 1 then tableEntry memory q i.succ else H q i

/-- Entering the answer that uses the coins `r` is the same as fixing `H q = r`. -/
theorem withTable_stored (memory : Memory) (H : Bits (Fin m) → Bits (Fin ℓK)) (q r) :
    withTable (stored memory ([], List.ofFn q) (1 :: List.ofFn (withTable memory (fun _ => r) q))) H =
      withTable memory (update H q r) := by
  funext p i
  by_cases same : p = q
  · rw [withTable, same]
    simp [tableEntry, stored]
    simp [withTable]
  · simp [withTable, tableEntry, stored, List.ofFn_inj, same]

private theorem has_written (w : ι → U) {a : X → Bits ι} {b : X → Bits U} (ha : HasV V a) (hb : HasV V b) :
    HasV V fun x => extend w (a x) (b x) := fun i => by
  by_cases h : ∃ k, w k = i
  · simpa only [extend, dite_eq_left h] using ha _
  · simpa only [extend, dite_eq_right h] using hb i

private theorem still {T : Wires X} {g} (h : Has V g) : Has (both V T) g := h.up fun _ h => .inl (.inl h)

/-- The test follows the attacker step by step, at her own cost. Her memories get the tag 0. -/
theorem isTest_hit (price : 4 * m + 3 * ℓK + 5 ≤ h) (μ : Bits (Fin m))
    (steps : List (Step (hashing m ℓK h) U)) {w : X → Bits U} (memory : X → Memory) {hit : X → Prop}
    (wires : HasV V w) (known : Has V fun x => bit (hit x)) :
    IsTest (steps.map Step.cost).sum V memory fun x => (unif _).pr fun H =>
      hit x ∨ μ ∈ asked (withTable (memory x) H) steps ⟨w x, part 0 (memory x)⟩ := by
  induction steps generalizing V w memory hit with
  | nil =>
    refine ⟨.pure ⟨fun x _ => bit (hit x), .out fun _ => known⟩, fun x => ?_⟩
    by_cases h : hit x <;> simp [asked, h, Law.pr_pure, bit]
  | cons step rest ih =>
    rw [List.map_cons, List.sum_cons]
    cases step with
    | gate op a b result =>
      exact (ih (V := both V _) memory (has_written (fun _ : Unit => result) (fun _ => .inl (.inr rfl))
        fun i => still (wires i)) (still known)).imp fun _ => .gates (Has.op op (wires a) (wires b))
    | @load name address n word =>
      exact (ih (V := both V (vec fun x (i : Fin n) => (memory x (0 :: name, address.map (w x))).getD i 0))
        memory (has_written word (fun i => .inl (.inr ⟨i, rfl⟩)) fun i => still (wires i))
        (still known)).imp fun _ => .load wires (0 :: name) address n
    | store name address word =>
      refine ((ih (fun x => stored (memory x) (0 :: name, address.map (w x)) (word.map (w x))) wires
        known).imp fun _ => .store wires wires (0 :: name) address word).congr fun x => ?_
      simp only [asked, List.nil_append, Step.run, part_stored, update_memory]
      rfl
    | ask _ query answer =>
      let q x := w x ∘ query
      let reply r x := withTable (ℓK := ℓK) (memory x) (fun _ => r) (q x)
      let V₁ := both V (vec fun x => tableEntry (ℓK := ℓK) (memory x) (q x))
      let V₂ r := both V₁ (both (vec (reply r)) (· = fun x => bit (hit x ∨ μ = q x)))
      have choose (r) : Cost (Nat.card (Fin ℓK) * 1) V₁ (vec (reply r)) := Cost.vec fun i =>
        Has.op (fun filled old => if filled = 1 then old else r i)
          (.inl (.inr ⟨0, rfl⟩)) (.inl (.inr ⟨i.succ, rfl⟩))
      have compare : B1 (0 + Nat.card (Fin m) * (0 + 1 + 1) + 1) V₁ fun x => hit x ∨ μ = q x :=
        B1.op Or (still known).c1 ((B1.all (fun i x => μ i = q x i) fun i =>
          C1.un (fun b => bit (μ i = b)) (still (wires (query i))).c1).congr fun _ => funext_iff.symm)
      have replies (r) : HasV (V₂ r) (reply r) := fun i => .inl (.inr (.inl ⟨i, rfl⟩))
      have next (r) := ih (V := V₂ r)
        (fun x => stored (memory x) ([], List.ofFn (q x)) (1 :: List.ofFn (reply r x)))
        (has_written answer (replies r) fun i => still (still (wires i))) (.inl (.inr (.inr rfl)))
      refine (IsTest.ex (unif _) fun r => (next r).imp fun f runs => ?_).congr fun x => ?_
      · -- Read the entry, choose the answer, compare the query with the message, and write the entry.
        have write := Computable.store (W := V₂ r) (m := memory) (b := f) (c := (rest.map Step.cost).sum)
          (fun i => still (still (wires i))) (v := fun x (o : Option (Fin ℓK)) => o.elim 1 (reply r x))
          (Option.rec (Has.const 1) (replies r)) [] (List.ofFn query) (none :: List.ofFn some)
          (by simp only [List.map_cons, List.map_ofFn]; exact runs)
        refine (Computable.load wires [] (List.ofFn query) (ℓK + 1)
          (c := 3 * m + 2 * ℓK + 3 + (rest.map Step.cost).sum) ?_).le (by simp [Step.cost]; omega)
        simp only [List.map_ofFn]
        exact (Computable.gates ((choose r).both compare) write).le (by simp [Nat.card_fin]; omega)
      · rw [Law.pr, ← Solver.ex_update (q x), Law.ex_comm]
        refine (unif _).ex_congr fun r => (unif _).pr_congr fun H => ?_
        have answered : withTable (memory x) (update H (q x) r) (w x ∘ query) = reply r x := by
          funext i; simp [withTable, reply, q]
        simp only [asked, Step.run, State.write, answered, List.singleton_append, List.mem_cons, or_assoc]
        simp only [reply, withTable_stored]
        rfl

/-- Adding the encoded message takes one gate for each bit of the transcript. -/
theorem isTest_hitRate (hD : D.Admissible) (price : 4 * m + 3 * ℓK + 5 ≤ h) (enc)
    (E : ClassicalProgram (hashing m ℓK h) (D.Transcript ⊕ Fin ℓK) Unit) :
    IsTest (2 * D.n ^ 3 + E.cost) (vec id) unused (hitRate enc E) := by
  have sizes := hD.sizes
  refine .ex _ fun μ => .ex _ fun key => ?_
  have test := isTest_hit (V := vec id) price μ E.steps unused (hit := fun _ => False)
    (w := fun x : Bits (D.Transcript ⊕ Fin ℓK) => x ⧺ (0 : Bits E.Wire))
    (Sum.rec (fun i => .inl ⟨i, rfl⟩) fun _ => Has.const 0) (Has.const _)
  simp only [false_or] at test
  refine test.comp (fun τ => (D.transcript 0 (enc μ) + τ) ⧺ key) (((Cost.vec (n := 1)
    (v := fun τ => D.transcript 0 (enc μ) + τ) fun p => Has.op (· + ·) (Has.const _) (.inl ⟨p, rfl⟩)).out
    (HasV.vec (Sum.rec (fun p => .inl ⟨p, rfl⟩) fun i => Has.const (key i)))).le ?_)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc _ ≤ D.n * (2 * D.n) * D.n := by refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_ <;> omega
    _ = _ := by ring

end ShannonKEM.KEM.Basic
