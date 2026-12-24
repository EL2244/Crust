import PlainMinRank.SingleMatrices.Independence
import PlainMinRank.Generator.Program.Ingredients
import PlainMinRank.OnePoint.Recursion

/-!
# A restricted range of pads suffices (Section 19)

The blow-up of a product pad with `2 ^ d` members and `2 ^ (d / 2)` public families expresses `2 ^ d` matrices by
`2 ^ (d / 2)` smaller ones. This is repeated until few are left.

The paper takes the entries of the last matrices as the secret, and later blows the result up again, for which it needs a public
part. Here the last matrices are kept, so that one induction gives Lemma 19.3 and both parts of Lemma 21.8.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity Matrix
open scoped Kronecker

variable {𝒟 : Tests} {ε ε' : ℝ}

namespace ShortForm
variable {I J J' F K H l l' a a' C : ℕ}

theorem mono (h : 𝒟.ShortForm ε I J K H l a) (hε : ε ≤ ε') (hJ : J' ≤ J) (ha : a ≤ a') : 𝒟.ShortForm ε' I J' K H l a' := by
  obtain ⟨Ω, μ, Γ, U, E, small, h⟩ := h
  refine ⟨Ω, μ, fun ω f j => Γ ω f (j.castLE hJ), U, fun ω i j => E ω i (j.castLE hJ),
    fun ω i => compression_mono ha ha (submatrix_mem_compression (small ω i) _ id id), ?_⟩
  exact ((h.mono hε).image (.mk' (fun T i (j : Fin J') => T i (j.castLE hJ)) fun _ _ => rfl)
    (Fin.castLE_injective hJ).surjective_comp_right.comp_left).given

/-- Uniform matrices are made from themselves. -/
theorem refl : 𝒟.ShortForm 0 I K K H 1 0 := by
  refine ⟨_, unif (Fin I → Fin K → Matrix (Fin H × Fin 1) (Fin H × Fin 1) F2), fun _ f j => .of fun _ _ => if f = j then 1 else 0,
    fun T i f => .of fun x y => T i f (x, 0) (y, 0), 0, fun _ _ => zero_mem_compression,
    (Pseudorandom.given (pseudorandom_unit_iff (Y := fun T => T) |>.2 (.of_eq le_rfl rfl)) (.const _)).congr (fun _ _ => rfl)
      fun T _ => ?_⟩
  ext i j ⟨x, x'⟩ ⟨y, y'⟩
  simp [Matrix.sum_apply, Subsingleton.elim x' 0, Subsingleton.elim y' 0]

/-- The matrices that are made serve as the secret in the blow-up of a product pad. -/
theorem step (inner : 𝒟.ShortForm ε' I F K H l' a') (product : 𝒟.ProductPad (V := Fin J → Mat l l) ε F (compression a a))
    (tiling : HasTiling (H * l') C) :
    𝒟.ShortForm (ε' + I * ((H * l' * (H * l') : ℕ) * ε)) I J K H (l' * l) (a' * l + C * a) := by
  classical
  obtain ⟨Ω, μ, Γ', U, E', small', inner⟩ := inner
  obtain ⟨ρ, ν, noise, hides⟩ := product
  obtain ⟨t⟩ := tiling.tiling (Fin H × Fin l') (Fin H × Fin l') (Fin C) (by simp) (by simp) (by simp)
  obtain ⟨ν', small, big⟩ := hides.blowUp_family noise t
  have many := Pseudorandom.iid (μ := ρ) (μ' := ν'.prod (unif _)) (σ := fun Γ => Γ)
    (Y := fun Γ x => kroneckerFamily Γ x.2 + x.1) big (Fin I)
    fun x => ((AffineIn.refl _).kroneckerFamily x.2).add (.const _)
  rw [Law.iid, Law.pi_prod, ← unif_pi] at many
  simp only [Fintype.card_prod, Fintype.card_fin] at many small
  let e : Fin H × Fin (l' * l) ≃ (Fin H × Fin l') × Fin l :=
    ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm
  have onto : Function.Surjective fun (T : Fin I → Fin J → Matrix _ _ F2) i j => (T i j).submatrix e e := fun T =>
    ⟨fun i j => (T i j).submatrix e.symm e.symm,
      funext₂ fun i j => Matrix.ext fun x y => congrArg₂ (T i j) (e.symm_apply_apply x) (e.symm_apply_apply y)⟩
  have both := (Pseudorandom.subst (μ := ρ.prod (ν'.iid (Fin I))) (σ := Prod.fst) (fun x T i => kroneckerFamily x.1 (T i) + x.2 i)
    (fun x ω k j => (kroneckerFamily x.1 (Γ' ω k) j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) many inner
    (left := fun ω => .pi fun k => ((AffineIn.refl _).kroneckerFamily (Γ' ω k)).trans (by affine))).image
    (.mk' (fun T i j => (T i j).submatrix e e) fun _ _ => rfl) onto
  refine ⟨((Fin F → Fin J → Mat l l) × (Fin I → Fin J → Matrix ((Fin H × Fin l') × Fin l) ((Fin H × Fin l') × Fin l) F2)) × Ω,
    _, _, fun x => U x.2, fun x i j =>
    ((kroneckerFamily x.1.1 (E' x.2 i) + if x.1.2 i ∈ ν'.support then x.1.2 i else 0 :) j).submatrix e e,
    fun x i => submatrix_mem_compression (add_mem_compression ?_ ?_) id e e, both.congr (fun _ _ => rfl) fun x hx => ?_⟩
  · simpa using kroneckerFamily_mem_compression (small' x.2 i) x.1.1
  · split_ifs with h
    exacts [small _ h, zero_mem_compression]
  · ext i j p q
    change _ = (kroneckerFamily x.1.1 (fun f => ∑ k, U x.2 i k ⊗ₖ Γ' x.2 k f + E' x.2 i f) + x.1.2 i) j (e p) (e q)
    simp only [ite_eq_left (Law.mem_support_pi.1 (Law.mem_support_prod.1 (Law.mem_support_prod.1 hx).1).2 i),
      Matrix.add_apply, submatrix_apply, Pi.add_apply, kroneckerFamily_apply, Matrix.sum_apply, kroneckerMap_apply, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
    rw [Finset.sum_comm]
    rfl

/-- When the last matrices are single bits, they are the secret of a pad. -/
theorem familyPad (h : 𝒟.ShortForm ε 1 J K 1 l a) : 𝒟.FamilyPad ε l J l K a a := by
  obtain ⟨Ω, μ, Γ, U, E, small, h⟩ := h
  refine .of (h.image (.mk' (fun T j => (T 0 j).submatrix (0, ·) (0, ·)) fun _ _ => rfl)
    fun T => ⟨fun _ j => (T j).submatrix Prod.snd Prod.snd, rfl⟩) Γ (by simp) fun ω _ =>
    ⟨_, submatrix_mem_compression (small ω 0) id (0, ·) (0, ·), fun f => U ω 0 f 0 0, ?_⟩
  ext j x y
  change _ = (∑ f, U ω 0 f ⊗ₖ Γ ω f j + E ω 0 j) (0, x) (0, y) + E ω 0 j (0, x) (0, y)
  simp [codeword, Finset.sum_apply, Matrix.sum_apply, add_add_cancel_right]

end ShortForm

/-- The conclusion of Lemma 19.2, where `d = 4ρq`: product pads with `2 ^ d` members and `2 ^ (d / 2)` public families. -/
def Halving (𝒟 : Tests) (ε : ℝ) (ρ lam N q₀ : ℕ) : Prop :=
  ∀ q l, q₀ ≤ q → lam * (4 * ρ * q) ≤ l → l ≤ 2 * (lam * (4 * ρ * q)) → 2 * l ≤ N →
    𝒟.ProductPad (V := Fin (2 ^ (4 * ρ * q)) → Mat (2 ^ l) (2 ^ l)) ε (2 ^ (2 * ρ * q))
      (compression (2 ^ (l - 4 * q)) (2 ^ (l - 4 * q)))

variable {ρ lam N q₀ q I H L : ℕ}

/-- The induction in Lemma 19.3. There are at most `l` steps, and the number of members is `i` halvings away from the last. -/
theorem Halving.induction (halving : 𝒟.Halving ε ρ lam N q₀) (hε : 0 ≤ ε) (hρ : 0 < ρ) (hlam : 0 < lam) (pos : 0 < q)
    (hq : q₀ ≤ q) (fits : 4 * (lam * (4 * ρ * q)) ≤ N) (l : ℕ) : ∀ i, H + l ≤ L → 2 * (lam * (4 * ρ * (2 ^ i * q))) ≤ N →
    (l = 0 ∧ i = 0 ∨ 2 * (lam * (4 * ρ * (2 ^ i * q))) ≤ l + lam * (4 * ρ * q)) →
    𝒟.ShortForm (l * (I * ((2 ^ L * 2 ^ L : ℕ) * ε))) I (2 ^ (4 * ρ * (2 ^ i * q))) (2 ^ (4 * ρ * q)) (2 ^ H) (2 ^ l)
      (l * (2 ^ (4 * (Nat.sqrt L + 2)) * 2 ^ (H + l - 4 * q))) := by
  have unit : 4 * q ≤ lam * (4 * ρ * q) := by linarith [Nat.mul_le_mul_right (4 * q) (Nat.mul_le_mul hlam hρ)]
  induction l using Nat.strong_induction_on with | _ l ih => ?_
  rintro i hL hN (⟨rfl, rfl⟩ | room)
  · exact ShortForm.refl.mono (by simp) (by simp) (Nat.zero_le _)
  have le_pow (i : ℕ) : q ≤ 2 ^ i * q := Nat.le_mul_of_pos_left q (Nat.two_pow_pos i)
  have le_pow' (i : ℕ) := Nat.mul_le_mul_left lam (Nat.mul_le_mul_left (4 * ρ) (le_pow i))
  -- This step takes `n` of the index bits, and leaves `l'`.
  obtain ⟨l', n, rfl, low, high, short, next⟩ : ∃ l' n, l = l' + n ∧ lam * (4 * ρ * (2 ^ i * q)) ≤ n ∧
      n ≤ 2 * (lam * (4 * ρ * (2 ^ i * q))) ∧ 2 * n ≤ N ∧
      (l' = 0 ∧ i - 1 = 0 ∨ 2 * (lam * (4 * ρ * (2 ^ (i - 1) * q))) ≤ l' + lam * (4 * ρ * q)) := by
    rcases i with _ | i
    · simp only [Nat.zero_sub, pow_zero, one_mul] at room ⊢
      by_cases last : l ≤ 2 * (lam * (4 * ρ * q))
      exacts [⟨0, l, by simp; omega⟩, ⟨l - lam * (4 * ρ * q), lam * (4 * ρ * q), by simp; omega⟩]
    · have : lam * (4 * ρ * (2 ^ (i + 1) * q)) = 2 * (lam * (4 * ρ * (2 ^ i * q))) := by ring
      have := le_pow' i
      exact ⟨l - 2 * (lam * (4 * ρ * (2 ^ i * q))), 2 * (lam * (4 * ρ * (2 ^ i * q))), by rw [Nat.add_sub_cancel]; omega⟩
  have smaller := Nat.mul_le_mul_left lam (Nat.mul_le_mul_left (4 * ρ)
    (Nat.mul_le_mul_right q (Nat.pow_le_pow_right two_pos (i.sub_le 1))))
  have := le_pow' i
  have := le_pow' (i - 1)
  have thin : 2 ^ (n - 4 * (2 ^ i * q)) ≤ 2 ^ (n - 4 * q) := Nat.pow_le_pow_right two_pos (by have := le_pow i; omega)
  have step := (ih l' (by omega) (i - 1) (by omega) (by omega) next).step
    ((halving _ n (hq.trans (le_pow i)) low high short).enlarge le_rfl (Nat.pow_le_pow_right two_pos (by
      linarith [Nat.mul_le_mul_left (2 * ρ * q)
        ((Nat.pow_le_pow_right two_pos (show i ≤ i - 1 + 1 by omega)).trans_eq (pow_succ 2 _))]))
      (compression_mono thin thin)) (pow_add 2 H l' ▸ hasTiling_two_pow_of_le (show H + l' ≤ L by omega))
  rw [← pow_add 2 l' n, ← pow_add 2 H l'] at step
  refine step.mono ?_ le_rfl ?_
  · have : 2 ^ (H + l') ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl (le_trans (by gcongr) (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (by omega))))
  · rw [add_mul]
    refine add_le_add ?_ (le_trans (le_of_eq ?_) (Nat.le_mul_of_pos_left _ (by omega)))
    · rcases next with ⟨rfl, -⟩ | next
      · simp
      · rw [show H + (l' + n) - 4 * q = H + l' - 4 * q + n by omega]
        exact le_of_eq (by ring)
    · rw [show H + (l' + n) - 4 * q = H + l' + (n - 4 * q) by omega]
      ring

/-- Repeated doubling comes within a factor two of any larger number. -/
theorem exists_doublings {a d : ℕ} (pos : 0 < a) (le : a ≤ d) : ∃ i, d ≤ 2 ^ i * a ∧ 2 ^ i * a ≤ 2 * d := by
  refine ⟨Nat.log 2 (d / a) + 1, ((Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_pow_succ_log_self one_lt_two _)).le, ?_⟩
  rw [pow_succ]
  linarith [(Nat.le_div_iff_mul_le pos).1 (Nat.pow_log_le_self 2 (Nat.div_pos le pos).ne')]

/-- **Lemma 19.3,** with `I` samples and last matrices of side `2 ^ H`. -/
theorem Halving.shortForm (halving : 𝒟.Halving ε ρ lam N q₀) (hε : 0 ≤ ε) (hρ : 0 < ρ) (hlam : 0 < lam) {d l : ℕ} (hq : q₀ ≤ q)
    (hd : 4 * ρ * q ≤ d) (hN : 4 * lam * d ≤ N) (hl : 6 * lam * d ≤ l) (root : 5 * (Nat.sqrt (H + l) + 2) ≤ 2 * q) :
    𝒟.ShortForm ((I * 2 ^ (3 * (H + l)) : ℕ) * ε) I (2 ^ d) (2 ^ (4 * ρ * q)) (2 ^ H) (2 ^ l) (2 ^ (H + l - 2 * q)) := by
  have pos : 0 < q := by omega
  have qd : 4 * q ≤ d := le_trans (Nat.mul_le_mul_right q (by omega)) hd
  obtain ⟨i, above, below⟩ := exists_doublings (by positivity) hd
  rw [mul_left_comm] at above below
  have lam_below := Nat.mul_le_mul_left lam below
  have dl : d ≤ l := le_trans (Nat.le_mul_of_pos_left d (by omega)) hl
  refine (halving.induction (I := I) hε hρ hlam pos hq (by linarith [Nat.mul_le_mul_left lam hd]) l i le_rfl (by linarith)
    (.inr (by linarith [Nat.zero_le (lam * d), Nat.zero_le (lam * (4 * ρ * q))]))).mono ?_ (Nat.pow_le_pow_right two_pos above) ?_
  · calc _ ≤ (2 ^ (H + l) : ℕ) * (I * ((2 ^ (H + l) * 2 ^ (H + l) : ℕ) * ε)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((l.le_add_left H).trans Nat.lt_two_pow_self.le)) (by positivity)
      _ = _ := by push_cast; ring
  · refine (Nat.mul_le_mul_right _ ((l.le_add_left H).trans (le_two_pow_sqrt _))).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)

end PlainMinRank.Tests
