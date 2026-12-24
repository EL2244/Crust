import BlockCiphers.ShortWitnesses.Summation.PartialSumsOfPolynomials
import CircuitMinimization.Sums.Descent

/-! # Groups of variables, and their size -/

noncomputable section
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str embed sumOut)

/-- The sum over v Boolean variables is a sum along v/ρ + 1 groups of at most 2^ρ offsets. -/
theorem exists_groups {h : ℕ} (K : BinField h) (σ : Type) (v : ℕ) {ρ : ℕ} (pos : 0 < ρ) :
    ∃ (D : Fin (v / ρ + 1) → Type) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, Nonempty (D i)) (offset : ∀ i, D i → σ ⊕ Fin v → K),
      (∀ i, Fintype.card (D i) ≤ 2 ^ ρ) ∧ ∀ P ξ, sumAlong offset P (Sum.elim ξ 0) = sumOut K v P ξ := by
  let group (a : Fin v) : Fin (v / ρ + 1) := ⟨a / ρ, Nat.lt_succ_of_le (Nat.div_le_div_right a.2.le)⟩
  refine ⟨fun i => {a // group a = i} → F2, inferInstance, inferInstance,
    fun i d => Sum.elim 0 fun a => if h : group a = i then embed K d ⟨a, h⟩ else 0, fun i => ?_, fun P ξ => ?_⟩
  · rw [Fintype.card_fun, ZMod.card]
    refine Nat.pow_le_pow_right two_pos ((Fintype.card_le_of_injective
      (fun a : {a // group a = i} => (⟨a.1 % ρ, Nat.mod_lt _ pos⟩ : Fin ρ)) fun a b same => ?_).trans_eq (Fintype.card_fin ρ))
    exact Subtype.ext (Fin.ext (Nat.ext_div_mod (congrArg Fin.val (a.2.trans b.2.symm)) (congrArg Fin.val same)))
  · refine Fintype.sum_equiv (⟨fun j a => j (group a) ⟨a, rfl⟩, fun d _ a => d a,
      fun j => funext fun i => funext fun ⟨a, e⟩ => by subst e; rfl, fun _ => rfl⟩ : (∀ i, {a // group a = i} → F2) ≃ V v) _ _
      fun j => congrArg P (funext fun a => ?_)
    rw [Pi.add_apply, Finset.sum_apply]
    rcases a with a | a
    · simp
    · exact (zero_add _).trans ((sum_eq_single_of_mem (group a) (mem_univ _) fun i _ ne => dite_eq_right ne.symm).trans (dite_eq_left rfl))

/-- The size ρ of a group is a constant fraction of u. A step multiplies the number of queries by 2^δ, and there is room for all
v/ρ + 1 steps because (u + v) δ is well below u². -/
theorem exists_group_size {a u v δ Δ : ℕ} (a_pos : 0 < a) (u_pos : 0 < u) (δ_pos : 0 < δ) (square : 4 * a ^ 2 * ((u + v) * δ) ≤ u ^ 2)
    (small : a * Δ ≤ u) : ∃ ρ, 0 < ρ ∧ ρ * a ≤ u ∧ Δ ≤ ρ ∧ v ≤ ρ ^ 2 ∧ δ * (v / ρ + 1) ≤ ρ := by
  have sum_le : u + v ≤ (u + v) * δ := Nat.le_mul_of_pos_right _ δ_pos
  have a_le : a ≤ u := Nat.le_of_mul_le_mul_right (c := u)
    ((Nat.mul_le_mul (by nlinarith) (by omega)).trans (square.trans (sq u).le)) u_pos
  have pos : 0 < u / a := Nat.div_pos a_le a_pos
  have budget : (u + v) * δ ≤ (u / a) ^ 2 := Nat.le_of_mul_le_mul_left (c := 4 * a ^ 2)
    (square.trans ((Nat.pow_le_pow_left (lt_two_mul_mul_div pos).le 2).trans (le_of_eq (by ring)))) (by positivity)
  refine ⟨u / a, pos, Nat.div_mul_le_self .., (Nat.le_div_iff_mul_le a_pos).2 (by rwa [mul_comm]), by omega,
    Nat.le_of_mul_le_mul_right (c := u / a) (le_trans ?_ (budget.trans (sq _).le)) pos⟩
  rw [mul_assoc, mul_comm, add_mul _ 1, one_mul, add_comm]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_le_self ..) (Nat.div_mul_le_self ..))

theorem mul_two_pow_le {lam L : ℕ} (long : 2 * L ≤ lam) : lam * 2 ^ L ≤ 2 ^ lam :=
  (mul_le_pow_add (le_trans (by omega) (Nat.mul_le_pow (a := 2) (by decide) (lam - L))) le_rfl).trans
    (Nat.pow_le_pow_right two_pos (by omega))

/-- Over the field, the circuit of the polynomial and the number of its variables are still polynomial in 2^ρ. -/
theorem circuit_fits {ρ Δ k T v : ℕ} (pos : 0 < ρ) (Δ_le : Δ ≤ ρ) (small : k + T ≤ 2 ^ ρ) (v_le : v ≤ ρ ^ 2) :
    T * (4 ^ (Δ + 2) * (4 * (Δ + 2))) ≤ (2 ^ ρ) ^ 12 ∧ k + v ≤ (2 ^ ρ) ^ 12 := by
  have two : 2 ≤ 2 ^ ρ := Nat.pow_le_pow_right two_pos (i := 1) pos
  have field : 4 ^ Δ ≤ (2 ^ ρ) ^ 2 := by rw [← pow_mul, pow_mul']; exact Nat.pow_le_pow_right (by decide) Δ_le
  have ρ_le := (Nat.lt_two_pow_self (n := ρ)).le
  replace v_le := v_le.trans (Nat.pow_le_pow_left ρ_le 2)
  replace Δ_le := Δ_le.trans ρ_le
  rw [pow_add]
  generalize 2 ^ ρ = y at *
  have : k ≤ y := by omega
  have : T ≤ y := by omega
  constructor <;> monomial_bound two

theorem isProj_embed {h k : ℕ} (K : BinField h) : IsProj (embed K : V k → _) := .pi fun i j => by
  have each (x : V k) : bit j (embed K x i) = bit j (1 : K) * x i := by
    rcases F2.eq_zero_or_one (x i) with h | h <;> simp [embed, h, bit_zero]
  rw [funext each]
  exact IsProj.const_mul _ (IsProj.apply (δ := fun _ => F2) i) ()

end CircuitMinimization.Sums
