import ShannonKEM.Quantum.Simulation.Layers
/-!
# Hadamard gates exchange signs and additions

Between two Hadamard gates, the sign `(-1)^(y c)` adds `c` to the qubit `y`, and conversely.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Shared.Quantum
variable {W Q κ In Out : Type} [DecidableEq Q]

/-- The number 1/√2. -/
def invRoot : ℂ := (((√2)⁻¹ : ℝ) : ℂ)

theorem invRoot_sq : 2 * (invRoot * invRoot) = 1 := by
  have : 2 * ((√2)⁻¹ * (√2)⁻¹) = (1 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold invRoot
  exact_mod_cast this

theorem star_invRoot : star invRoot = invRoot := Complex.conj_ofReal _

def hadamard (q : Q) (ψ : Ket (Bits Q)) : Ket (Bits Q) :=
  fun z => invRoot * (ψ (update z q 0) + sgn (z q) * ψ (update z q 1))

theorem sum_one_qubit (f : Bits (Fin 1) → ℂ) : ∑ x, f x = f (fun _ => 0) + f fun _ => 1 :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bit) f (fun b => f fun _ => b) fun x =>
    congrArg f (funext fun _ => congrArg x (Subsingleton.elim _ _))).trans (Fin.sum_univ_two _)

def hadamardGate (q : Q) : Gate Q where
  arity := 1
  arity_le := by decide
  qubits := ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩
  matrix := Matrix.of fun y x => if y 0 = 0 ∨ x 0 = 0 then invRoot else -invRoot
  unitary := Matrix.ext fun x x' => by
    have same : x = x' ↔ x 0 = x' 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩
    have ne : (1 : Bit) ≠ 0 := by decide
    rw [Matrix.mul_apply, sum_one_qubit]
    rcases zero_or_one (x 0) with h | h <;> rcases zero_or_one (x' 0) with h' | h' <;>
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, same, h, h', ne,
        ne.symm, true_or, or_true, or_self, ite_true, ite_false, star_neg, star_invRoot] <;>
      first | linear_combination invRoot_sq | ring

theorem hadamardGate_apply (q : Q) : (hadamardGate q).apply = hadamard q := by
  funext ψ z
  have put (b : Bit) : extend (fun _ : Fin 1 => q) (fun _ => b) z = update z q b :=
    (eq_extend (fun _ _ _ => Subsingleton.elim _ _) (fun _ => update_self ..)
      fun _ ha => update_of_ne (ha 0).symm ..).symm
  show ∑ x : Bits (Fin 1), (if z q = 0 ∨ x 0 = 0 then invRoot else -invRoot) *
    ψ (extend (fun _ : Fin 1 => q) x z) = _
  rw [sum_one_qubit, put, put, hadamard]
  rcases zero_or_one (z q) with h | h <;> simp [h, mul_add]

/-- Between Hadamard gates on the qubits `q k`, signs become additions. The factor `m` and the bits
`c k` must not depend on these qubits. -/
theorem hadamard_sandwich {q : κ → Q} (distinct : Injective q) {c : κ → Bits Q → Bit}
    (hc : ∀ k k' z b, c k' (update z (q k) b) = c k' z) {l : List κ} (nodup : l.Nodup)
    (m : Bits Q → ℂ) (hm : ∀ k ∈ l, ∀ z b, m (update z (q k) b) = m z) (ψ : Ket (Bits Q))
    (z y : Bits Q) (inside : ∀ k ∈ l, y (q k) = z (q k) + c k z)
    (outside : ∀ a, (∀ k ∈ l, q k ≠ a) → y a = z a) :
    l.foldr (fun k => hadamard (q k)) (fun z => m z * sgn (l.map fun k => z (q k) * c k z).sum *
      l.foldl (fun ψ k => hadamard (q k) ψ) ψ z) z = m z * ψ y := by
  induction l generalizing m ψ z y with
  | nil =>
    obtain rfl : y = z := funext fun a => outside a (by simp)
    simp
  | cons k l ih =>
    rw [List.nodup_cons] at nodup
    have other {j} (hj : j ∈ l) : q j ≠ q k := fun h => nodup.1 (distinct h ▸ hj)
    have inner (b : Bit) := ih nodup.2 (fun z => m z * sgn (z (q k) * c k z))
      (fun j hj z b => by
        simp only [hm j (List.mem_cons_of_mem _ hj), hc, update_of_ne (other hj).symm])
      (hadamard (q k) ψ) (update z (q k) b) (update y (q k) b)
      (fun j hj => by
        simp only [hc, update_of_ne (other hj), inside j (List.mem_cons_of_mem _ hj)])
      fun a ha => by
        by_cases h : a = q k
        · simp [h]
        · simp only [update_of_ne h, outside a (List.forall_mem_cons.2 ⟨Ne.symm h, ha⟩)]
    simp only [List.foldr_cons, List.foldl_cons, List.map_cons, List.sum_cons, sgn_add, ← mul_assoc]
    have last : ψ y = ψ (update y (q k) (z (q k) + c k z)) := by
      rw [← inside k List.mem_cons_self, update_eq_self]
    rw [hadamard, inner, inner, last]
    simp only [hadamard, hm k List.mem_cons_self, hc, update_self, update_idem]
    have table : (∀ b : Bit, 0 * b = 0 ∧ 1 * b = b) ∧ (1 + 1 : Bit) = 0 := by decide
    rcases zero_or_one (z (q k)) with h | h <;> rcases zero_or_one (c k z) with h' | h' <;>
      simp only [h, h', table.1, table.2, add_zero, zero_add, sgn_zero, sgn_one] <;>
      first
      | linear_combination m z * ψ (update y (q k) 0) * invRoot_sq
      | linear_combination m z * ψ (update y (q k) 1) * invRoot_sq

theorem performable_hadamards [Fintype Q] {q : κ → Q} (distinct : Injective q) {l : List κ}
    (nodup : l.Nodup) :
    Performable l.length 1 0 fun _ (_ : Bits W) ψ => l.foldl (fun ψ k => hadamard (q k) ψ) ψ :=
  (Performable.layer nodup (fun _ => (none : Option W)) (fun k => hadamardGate (q k))
    fun _ _ _ _ h => distinct h).congr le_rfl le_rfl fun _ _ _ => by simp [hadamardGate_apply]

theorem hadamard_hadamard (q : Q) (ψ : Ket (Bits Q)) : hadamard q (hadamard q ψ) = ψ := by
  funext z
  have same : ψ z = ψ (update z q (z q)) := by rw [update_eq_self]
  rw [same]
  simp only [hadamard, update_self, update_idem, sgn_zero, sgn_one]
  rcases zero_or_one (z q) with h | h <;> simp only [h, sgn_zero, sgn_one]
  · linear_combination ψ (update z q 0) * invRoot_sq
  · linear_combination ψ (update z q 1) * invRoot_sq

theorem hadamards_cancel (q : κ → Q) (l : List κ) (ψ : Ket (Bits Q)) :
    l.foldl (fun ψ k => hadamard (q k) ψ) (l.foldr (fun k => hadamard (q k)) ψ) = ψ := by
  induction l with
  | nil => rfl
  | cons k l ih => rwa [List.foldr_cons, List.foldl_cons, hadamard_hadamard]

/-- A layer of queries is the sign `(-1)^⟨y, H x⟩` between Hadamard gates on the answer registers. -/
theorem applyQueries_eq {ι : Type} [Fintype ι] [Fintype Out] (H : Bits In → Bits Out)
    (registers : ι × (In ⊕ Out) ↪ Q) (ψ : Ket (Bits Q)) :
    applyQueries H registers ψ =
      Finset.univ.toList.foldr (fun k : ι × Out => hadamard (registers (k.1, inr k.2))) fun z =>
        sgn (∑ i, ∑ o, z (registers (i, inr o)) * H (fun p => z (registers (i, inl p))) o) *
          Finset.univ.toList.foldl (fun ψ (k : ι × Out) => hadamard (registers (k.1, inr k.2)) ψ) ψ z := by
  funext z
  have sandwich := hadamard_sandwich (q := fun k : ι × Out => registers (k.1, inr k.2))
    (by rintro ⟨_, _⟩ ⟨_, _⟩; simp) (c := fun k z => H (fun p => z (registers (k.1, inl p))) k.2)
    (fun _ _ _ _ => by simp) (Finset.nodup_toList Finset.univ) (fun _ => 1) (fun _ _ _ _ => rfl) ψ z
    (z + extend registers (fun p => ((0 : Bits In) ⧺ H fun i => z (registers (p.1, inl i))) p.2) 0)
    (fun k _ => by rw [Pi.add_apply, registers.injective.extend_apply]; rfl) fun b hb => by
      refine (congrArg (z b + ·) ?_).trans (add_zero _)
      by_cases used : ∃ p, registers p = b
      · obtain ⟨⟨i, p | p⟩, rfl⟩ := used
        · rw [registers.injective.extend_apply]; rfl
        · exact absurd rfl (hb (i, p) (by simp))
      · rw [extend_apply' _ _ _ used]; rfl
  simp only [one_mul, Finset.sum_map_toList, Fintype.sum_prod_type] at sandwich
  exact sandwich.symm

end ShannonKEM.KEM.Simulation
