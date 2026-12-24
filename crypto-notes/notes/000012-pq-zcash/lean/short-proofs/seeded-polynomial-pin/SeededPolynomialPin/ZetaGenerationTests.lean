import SeededPolynomialPin.EvaluationGadget
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
/-! Tests that force zeta to generate F over B; uniqueness of the hint. -/
namespace EvaluationGadget
open Polynomial Module IntermediateField
variable {B F : Type*} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma frob_of_mem (K : IntermediateField B F) {z : F} (hz : z ∈ K) {n : ℕ} (hn : finrank B K ∣ n) :
    z ^ Fintype.card B ^ n = z := by
  classical
  obtain ⟨e, rfl⟩ := hn
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_pow e (⟨z, hz⟩ : K)
  rw [Module.card_eq_pow_finrank (K := B), ← pow_mul] at h
  simpa using congrArg Subtype.val h

/-- gate form: zeta^(q^(c/p)) ≠ zeta for every prime p | c forces a generator -/
theorem gen_of_gates {z : F}
    (h : ∀ p, p.Prime → p ∣ finrank B F → z ^ Fintype.card B ^ (finrank B F / p) ≠ z) :
    ∃ pb : PowerBasis B F, pb.gen = z := by
  apply pb_of_gen
  have hm := Module.finrank_mul_finrank B B⟮z⟯ F
  by_cases h1 : finrank B⟮z⟯ F = 1
  · have : B⟮z⟯ = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.1 h1
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic z), this]; rfl
  · obtain ⟨p, hp, e, he⟩ := Nat.exists_prime_and_dvd h1
    have hc : finrank B F = p * (finrank B B⟮z⟯ * e) := by rw [← hm, he]; ring
    refine absurd (frob_of_mem B⟮z⟯ (mem_adjoin_simple_self B z) ?_) (h p hp ⟨_, hc⟩)
    rw [hc, Nat.mul_div_cancel_left _ hp.pos]; exact dvd_mul_right _ _

lemma mem_of_frob (K : IntermediateField B F) {z : F} (hz : z ^ Fintype.card B ^ finrank B K = z) :
    z ∈ K := by
  classical
  set q := Fintype.card B ^ finrank B K with hq
  have hcard : Fintype.card K = q := Module.card_eq_pow_finrank
  have h1 : 1 < q := hcard ▸ Fintype.one_lt_card
  have hne : (X ^ q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F h1
  by_contra hzK
  let T : Finset F := Finset.univ.filter (· ∈ K)
  have hT : T.card = q := by rw [← hcard, Fintype.card_subtype]
  have hsub : insert z T ⊆ (X ^ q - X : F[X]).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hne]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simp [hz]
    · simp [hq, frob_of_mem K (Finset.mem_filter.1 hy).2 dvd_rfl]
  have h2 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [Finset.card_insert_of_notMem (by simpa [T] using hzK), hT,
    FiniteField.X_pow_card_sub_X_natDegree_eq F h1] at h2
  omega

/-- prime-power degree c = p^(m+1), M the subfield of degree p^m: zeta = z0 + θ z1 with z1 ≠ 0,
θ ∉ M generates F over B -/
theorem gen_of_split {p m : ℕ} (hp : p.Prime) (hc : finrank B F = p ^ (m + 1))
    (M : IntermediateField B F) (hM : finrank B M = p ^ m) {θ z0 z1 : F} (hθ : θ ∉ M)
    (h0 : z0 ∈ M) (h1 : z1 ∈ M) (hz : z1 ≠ 0) : ∃ pb : PowerBasis B F, pb.gen = z0 + θ * z1 := by
  refine gen_of_gates fun q hq hd he => hθ ?_
  rw [hc] at hd he
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)
  rw [pow_succ, Nat.mul_div_cancel _ hq.pos, ← hM] at he
  have := M.div_mem (M.sub_mem (mem_of_frob M he) h0) h1
  rwa [add_sub_cancel_left, mul_div_cancel_right₀ _ hz] at this

omit [Fintype B] [Fintype F] in
/-- for a generator the hinted decomposition computes pi_x -/
theorem hint_eq (pb : PowerBasis B F) (mu : ℕ) (x : B) (v : F) (c : Fin pb.dim → B)
    (h : ∑ a, algebraMap B F (c a) * pb.gen ^ (a : ℕ) = v) :
    ∑ a, c a * x ^ ((a : ℕ) * mu) = piX pb mu x v := by
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Algebra.smul_def, map_smul, ← pb.basis_eq_pow, piX, Module.Basis.constr_basis, smul_eq_mul]

omit [Fintype B] [Fintype F] in
/-- without these tests: if deg minpoly(zeta) < c and x^mu is not a root of it, the hinted check reaches
every value from v = 0 -/
theorem hint_free {z : F} {c : ℕ} (hz : (minpoly B z).natDegree < c) (mu : ℕ) (x : B)
    (hx : (minpoly B z).eval (x ^ mu) ≠ 0) (y : B) :
    ∃ h : Fin c → B, ∑ a, algebraMap B F (h a) * z ^ (a : ℕ) = 0 ∧
      ∑ a, h a * x ^ ((a : ℕ) * mu) = y := by
  refine ⟨fun a => y / (minpoly B z).eval (x ^ mu) * (minpoly B z).coeff a, ?_, ?_⟩
  · have := minpoly.aeval B z
    rw [aeval_eq_sum_range' hz, Finset.sum_range] at this
    simp only [map_mul, mul_assoc, ← Finset.mul_sum]
    simp only [← Algebra.smul_def, this, smul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, mul_comm _ mu, pow_mul]
    rw [← Finset.sum_range (fun a => (minpoly B z).coeff a * (x ^ mu) ^ a), ← eval_eq_sum_range' hz,
      div_mul_cancel₀ _ hx]
end EvaluationGadget
#print axioms EvaluationGadget.gen_of_gates
#print axioms EvaluationGadget.gen_of_split
#print axioms EvaluationGadget.hint_eq
#print axioms EvaluationGadget.hint_free
