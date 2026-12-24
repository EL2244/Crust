import OneHardCode.Stretch.Combine
import OneHardCode.Stretch.Shorten
import OneHardCode.Degree.Halving
import Shared.LinearAlgebra.RankBlocks

/-!
# The bits of a long secret are sparse, up to low rank

This is the main part of Lemma 16.8. A secret of `2 ^ σ` bits has constant degree in a shorter one, and so on, for `O(log σ)`
levels. On the way back up, each product is merged at once, so the degree never grows. Each merge adds `O(σ)` index bits to the
identity matrix that multiplies the bit.

The paper first writes the bits as a branching program and then merges its factors. Here the merging follows the levels directly.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Matrix
open scoped Kronecker

variable {I ι κ M U V : Type} [Fintype ι] [Fintype κ] [Fintype M] [Fintype U] [Fintype V] {θ θ' ε : ℝ} {b : Budget} {n r ω a : ℕ}

/-! ## Relative rank -/

/-- The rank of a square matrix, as a fraction of its side. -/
def relRank (A : Matrix V V F2) : ℝ := A.rank / card V

theorem relRank_le_relRank {A B : Matrix V V F2} (h : A.rank ≤ B.rank) : relRank A ≤ relRank B :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg _)

theorem relRank_add_le (A B : Matrix V V F2) : relRank (A + B) ≤ relRank A + relRank B := by
  rw [relRank, relRank, relRank, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast rank_add_le A B) (Nat.cast_nonneg _)

theorem relRank_sum_le {A : ι → Matrix V V F2} (h : ∀ i, relRank (A i) ≤ θ) : relRank (∑ i, A i) ≤ card ι * θ := calc
  _ ≤ ∑ i, relRank (A i) := by
    simp only [relRank, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rank_sum_le _ A) (Nat.cast_nonneg _)
  _ ≤ _ := (Finset.sum_le_sum fun i _ => h i).trans (by simp)

variable [DecidableEq U]

theorem relRank_kronecker_one_le (A : Matrix V V F2) : relRank (A ⊗ₖ (1 : Matrix U U F2)) ≤ relRank A := by
  simp only [relRank, rank_kronecker, Matrix.rank_one, card_prod, Nat.cast_mul, mul_div_mul_comm]
  exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)

variable [DecidableEq V]

/-! ## Bits as matrices -/

/-- The input `i` can be hidden so that each bit `φ i u`, times the identity matrix, is a public linear function of one secret
vector in `𝒮`, up to relative rank `θ`. -/
def BitsIn (𝒮 : Set (M → F2)) (φ : I → ι → F2) (V : Type) [Fintype V] [DecidableEq V] (θ ε : ℝ) : Prop :=
  Hides ε fun i (F : ι → M → Matrix V V F2) => ∃ ψ : 𝒮, ∀ u, relRank (φ i u • 1 + codeword (F u) ψ.1) ≤ θ

namespace BitsIn
variable {𝒮 : Set (M → F2)} {φ : I → ι → F2} {φ' : I → κ → F2}

omit [Fintype ι] [Fintype κ] in
/-- Some of the bits, with a larger identity matrix. -/
theorem weaken (h : BitsIn 𝒮 φ V θ ε) (f : κ → ι) (same : ∀ i u, φ' i u = φ i (f u)) (larger : card V ∣ card U) (le : θ ≤ θ') :
    BitsIn 𝒮 φ' U θ' ε := by
  obtain ⟨t, size⟩ := larger
  have e : U ≃ V × Fin t := equivOfCardEq (by simpa using size)
  refine Hides.map h id (fun F u μ => (F (f u) μ ⊗ₖ (1 : Matrix (Fin t) (Fin t) F2)).submatrix e e) fun i F ⟨ψ, low⟩ =>
    ⟨ψ, fun u => le_of_eq_of_le ?_ ((relRank_kronecker_one_le (U := Fin t) _).trans ((low (f u)).trans le))⟩
  rw [relRank, relRank, ← rank_submatrix _ e e, card_congr e, add_kronecker, smul_kronecker, one_kronecker_one]
  congr 3
  ext x y
  simp [codeword_def, Matrix.sum_apply, Finset.sum_mul, mul_assoc, same, Matrix.one_apply]

/-- A short string needs no masking. -/
theorem short (h : Mergeable 𝒮 r ω a ε) (fits : n ≤ r) (θ0 : 0 ≤ θ) : BitsIn 𝒮 (fun x : Str n => x) V θ 0 := by
  obtain ⟨L, linear⟩ := h.linear
  refine Hides.const (fun u μ => L μ (u.castLE fits) • 1) fun x => ?_
  obtain ⟨ψ, mem, value⟩ := linear fun j => if h : j.1 < n then x ⟨j, h⟩ else 0
  refine ⟨⟨ψ, mem⟩, fun u => ?_⟩
  have bit : x u = ∑ μ, ψ μ * L μ (u.castLE fits) := by simpa [codeword_def, Finset.sum_apply] using congrFun value (u.castLE fits)
  simpa only [codeword_def, smul_smul, ← Finset.sum_smul, ← bit, F2.module_add_self, relRank, rank_zero, Nat.cast_zero,
    zero_div] using θ0

/-- Multiply the matrices for two bits, and merge the product. -/
theorem mul (h : BitsIn 𝒮 φ V θ (b.after n)) (h' : BitsIn 𝒮 φ' V θ' (b.after n)) (mergeable : Mergeable 𝒮 r ω a b.ε)
    (hι : card ι ≤ b.Y) (hκ : card κ ≤ b.Y) (hM : card M ≤ b.Y) (hV : card V ≤ b.Y) (hω : card (Fin (2 ^ ω)) ≤ b.Y) :
    BitsIn 𝒮 (fun i (u : ι × κ) => φ i u.1 * φ' i u.2) (V × Fin (2 ^ ω)) (θ + θ' + 1 / 2 ^ a) (b.after (n + 2)) := by
  have product : Hides (b.after (n + 1)) fun i (Z : ι × κ → M × M → Matrix V V F2) => ∃ ψ : 𝒮 × 𝒮,
      ∀ u, relRank ((φ i u.1 * φ' i u.2) • 1 + codeword (Z u) fun c => ψ.1.1 c.1 * ψ.2.1 c.2) ≤ θ + θ' := by
    refine combine (R := fun i F j => j = i ∧ _) (Hides.imp h fun i _ low => ⟨i, rfl, low⟩) h'
      (((Fits.matrix hV hV).list hM).list hι) (((Fits.matrix hV hV).list hM).list hκ)
      (fun F F' u c => F u.1 c.1 * F' u.2 c.2) ?_
    rintro _ F i F' ⟨rfl, ψ, low⟩ ⟨ψ', low'⟩
    refine ⟨(ψ, ψ'), fun u => le_of_eq_of_le (congrArg relRank ?_) ((relRank_add_le _ _).trans (add_le_add
      ((relRank_le_relRank (rank_mul_le_left _ (φ' i u.2 • 1))).trans (low u.1))
      ((relRank_le_relRank (rank_mul_le_right (codeword (F u.1) ψ.1) _)).trans (low' u.2))))⟩
    rw [Matrix.add_mul, Matrix.mul_add, add_assoc, add_add_cancel_left]
    simp only [codeword_def, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm, mul_one]
  refine combine product (mergeable.merge.mono (b.le_after _)) (((Fits.matrix hV hV).table hM hM).table hι hκ)
    (((Fits.matrix hω hω).list hM).table hM hM) (fun Z G u μ => ∑ c, Z u c ⊗ₖ G c μ) ?_
  rintro i Z ψ G low ⟨χ, mem, close⟩
  refine ⟨⟨χ, mem⟩, fun u => le_of_eq_of_le (congrArg relRank ?_) ((relRank_add_le _ _).trans (add_le_add
    ((relRank_kronecker_one_le _).trans (low u))
    (div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity)
      ((close V (Z u)).trans_eq (by rw [card_prod, Nat.cast_mul, mul_assoc])))))⟩
  rw [add_kronecker, add_assoc, add_add_cancel_left, smul_kronecker, one_kronecker_one]
  simp only [codeword_def, Halving.kronecker_sum, kronecker_smul, Finset.smul_sum]
  exact congrArg _ Finset.sum_comm

/-- All products of `j + 1` bits. -/
theorem power {N l : ℕ} (h : BitsIn 𝒮 (fun x : Str N => x) (Fin (2 ^ l)) θ (b.after n)) (mergeable : Mergeable 𝒮 r ω a b.ε)
    (large : 1 / 2 ^ a ≤ θ) (N0 : 0 < N) (hM : card M ≤ b.Y) (j : ℕ) (hN : N ^ (j + 1) ≤ b.Y) (hV : 2 ^ (l + j * ω) ≤ b.Y) :
    BitsIn 𝒮 (tensorPow (N := Fin N) (Fin (j + 1))) (Fin (2 ^ (l + j * ω))) ((2 * j + 1) * θ) (b.after (n + 2 * j)) := by
  induction j with
  | zero => exact h.weaken (· 0) (by simp [tensorPow]) (by simp) (by simp)
  | succ j ih =>
    rw [Nat.succ_mul] at hV
    have bits {e} (le : e ≤ j + 1 + 1) := (Nat.pow_le_pow_right N0 le).trans hN
    have side {e} (le : e ≤ l + (j * ω + ω)) := (Nat.pow_le_pow_right two_pos le).trans hV
    have factor := h.weaken (U := Fin (2 ^ (l + j * ω))) (φ' := fun x => x) id (fun _ _ => rfl) (by simp [pow_add]) le_rfl
    have product := mul (Hides.mono factor (b.after_mono (by omega))) (ih (bits (by omega)) (side (by omega))) mergeable
      (by simpa using bits (e := 1) (by omega)) (by simpa using bits (e := j + 1) (by omega)) hM
      ((card_fin _).trans_le (side (by omega))) ((card_fin _).trans_le (side (by omega)))
    exact product.weaken (fun κ => (κ 0, Fin.tail κ)) (fun _ _ => Fin.prod_univ_succ _)
      (by simp [Nat.succ_mul, pow_add, mul_assoc]) (by push_cast; linarith)

/-- Public linear functions of the bits. -/
theorem linear (h : BitsIn 𝒮 φ V θ (b.after n)) (mask : Hides b.ε fun (x : κ → F2) (c : ι → κ → F2) => ∃ i, x = codeword c (φ i))
    (hι : card ι ≤ b.Y) (hκ : card κ ≤ b.Y) (hM : card M ≤ b.Y) (hV : card V ≤ b.Y) :
    BitsIn 𝒮 (fun x : κ → F2 => x) V (card ι * θ) (b.after (n + 1)) := by
  refine combine (mask.mono (b.le_after _)) h ((Fits.bit.list hκ).list hι) (((Fits.matrix hV hV).list hM).list hι)
    (fun c F u μ => ∑ v, c v u • F v μ) ?_
  rintro _ c i F rfl ⟨ψ, low⟩
  refine ⟨ψ, fun u => le_of_eq_of_le (congrArg relRank ?_)
    (relRank_sum_le fun v => (relRank_le_relRank (rank_smul_le (c v u) _)).trans (low v))⟩
  simp only [codeword_def, smul_add, Finset.sum_add_distrib, Finset.sum_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm (c _ u)]
  exact congrArg _ Finset.sum_comm

/-- The induction over the levels. A string of `2 ^ σ` bits needs `h` levels if `σ < (1 + 1 / q) ^ h`. -/
theorem long {σ₀ q j : ℕ} (mergeable : Mergeable 𝒮 r ω a b.ε) (fits : 2 ^ σ₀ ≤ r) (hM : card M ≤ b.Y)
    (shorten : ∀ σ > σ₀, ∃ σ', (q + 1) * σ' ≤ q * σ ∧ Shortens (j + 1) (2 ^ σ) (2 ^ σ') b.ε) (h : ℕ) :
    ∀ σ, σ * q ^ h < (q + 1) ^ h → 2 ^ (σ * (j + 1)) ≤ b.Y → 2 ^ (h * (j * ω)) ≤ b.Y →
      BitsIn 𝒮 (fun x : Str (2 ^ σ) => x) (Fin (2 ^ (h * (j * ω)))) (2 ^ ((q + 1) * (j + 1) * σ) / 2 ^ a)
        (b.after (h * (2 * j + 1))) := by
  have base {σ} (le : σ ≤ σ₀) (l n) :
      BitsIn 𝒮 (fun x : Str (2 ^ σ) => x) (Fin l) (2 ^ ((q + 1) * (j + 1) * σ) / 2 ^ a) (b.after n) :=
    Hides.mono (short mergeable ((Nat.pow_le_pow_right two_pos le).trans fits) (by positivity)) (b.nonneg.trans (b.le_after n))
  induction h with
  | zero => exact fun σ low _ _ => base (by simp only [pow_zero] at low; omega) _ _
  | succ h ih =>
    intro σ levels hσ hV
    rcases le_or_gt σ σ₀ with le | gt
    · exact base le _ _
    obtain ⟨σ', shrinks, mask⟩ := shorten σ gt
    have lt : σ' < σ := Nat.lt_of_mul_lt_mul_left (shrinks.trans_lt (Nat.mul_lt_mul_of_pos_right q.lt_succ_self (by omega)))
    have bits {e} (le : e ≤ σ * (j + 1)) := (Nat.pow_le_pow_right two_pos le).trans hσ
    have hσ' := bits (Nat.mul_le_mul_right _ lt.le)
    rw [Nat.succ_mul] at hV
    -- The bits of the shorter string, then their products, then the public forms in them.
    have inner := ih σ' (Nat.lt_of_mul_lt_mul_left (a := q + 1) (by
      rw [pow_succ, pow_succ] at levels; linarith [Nat.mul_le_mul_right (q ^ h) shrinks])) hσ'
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hV)
    rw [pow_mul] at hσ'
    have products := inner.power mergeable (by gcongr; exact one_le_pow₀ one_le_two) (by positivity) hM j hσ' hV
    have outer := products.linear mask (by simpa using hσ') (by simpa using bits (Nat.le_mul_of_pos_right σ j.succ_pos)) hM
      (by simpa using hV)
    refine Hides.mono (outer.weaken id (fun _ _ => rfl) (by simp [Nat.succ_mul]) ?_)
      (b.after_mono (by rw [Nat.add_one_mul h]; omega))
    -- The rank grows by the number of monomials, and the logarithms of these numbers form a geometric series.
    have count : (2 ^ σ') ^ (j + 1) * ((2 * j + 1) * 2 ^ ((q + 1) * (j + 1) * σ')) ≤ 2 ^ ((q + 1) * (j + 1) * σ) := calc
      _ ≤ (2 ^ σ') ^ (j + 1) * (2 ^ (j + 1) * 2 ^ ((q + 1) * (j + 1) * σ')) := by
        gcongr _ * (?_ * _); have := Nat.lt_two_pow_self (n := j); omega
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right two_pos
          (by linarith [Nat.mul_le_mul_left (j + 1) shrinks, Nat.mul_le_mul_left (j + 1) (Nat.add_one_le_of_lt lt)])
    rw [← mul_div_assoc, ← mul_div_assoc, card_fun, card_fin, card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)

/-- The secret vector can then be made sparse. -/
theorem sparse {N : Type} [Fintype N] {u : ℕ} (h : BitsIn 𝒮 φ V θ (b.after n))
    (mask : Hides b.ε fun (ψ : 𝒮) (G : N → M → F2) => ∃ e, hammingNorm e ≤ u ∧ ψ.1 = codeword G e)
    (hι : card ι ≤ b.Y) (hN : card N ≤ b.Y) (hM : card M ≤ b.Y) (hV : card V ≤ b.Y) :
    BitsIn {e : N → F2 | hammingNorm e ≤ u} φ V θ (b.after (n + 1)) := by
  refine combine h (mask.mono (b.le_after _)) (((Fits.matrix hV hV).list hM).list hι) ((Fits.bit.list hM).list hN)
    (fun F G v ν => codeword (F v) (G ν)) ?_
  rintro i F ψ G low ⟨e, weight, eq⟩
  refine ⟨⟨e, weight⟩, fun v => le_of_eq_of_le (congrArg relRank ?_) (low v)⟩
  rw [eq, add_right_inj]
  exact (map_codeword (.mk' (codeword (F v)) (codeword_add _)) G e).symm

end BitsIn

/-! ## The result -/

/-- Any `K` bits can be hidden so that each, times the identity matrix with `l` index bits, is a sum of at most `u` out of `n`
public matrices, up to relative rank `θ`. The positions of the summands are the same for all the bits. -/
def SparseBits (K l n u : ℕ) (θ ε : ℝ) : Prop :=
  ∃ (N : Type) (_ : Fintype N), card N ≤ n ∧ BitsIn {e : N → F2 | hammingNorm e ≤ u} (fun x : Str K => x) (Fin (2 ^ l)) θ ε

theorem SparseBits.mono {K l u : ℕ} {ε' : ℝ} (h : SparseBits K l n u θ ε) (rank : θ ≤ θ') (error : ε ≤ ε') :
    SparseBits K l n u θ' ε' :=
  let ⟨N, _, length, bits⟩ := h
  ⟨N, _, length, Hides.mono (bits.weaken id (fun _ _ => rfl) dvd_rfl rank) error⟩

/-- Any `q` levels halve the logarithm of the length, by Bernoulli's inequality. -/
theorem enough_levels {q σ h : ℕ} (pos : 0 < q) (lt : σ < 2 ^ h) : σ * q ^ (q * h) < (q + 1) ^ (q * h) := by
  have doubles : 2 * q ^ q ≤ (q + 1) ^ q := by
    simpa [two_mul, mul_pow_sub_one pos.ne'] using pow_add_mul_le_add_pow (b := 1) q.zero_le (Nat.zero_le _) q
  rw [pow_mul, pow_mul]
  exact (Nat.mul_lt_mul_of_pos_right lt (by positivity)).trans_le ((mul_pow _ _ _).ge.trans (Nat.pow_le_pow_left doubles _))

/-- Shorten the secret level by level, merge the products on the way back, and make the last secret sparse. -/
theorem SparseBits.of_mergeable {𝒮 : Set (M → F2)} {σ σ₀ q j h l u : ℕ} (mergeable : Mergeable 𝒮 (2 ^ σ₀) ω a b.ε)
    (sparsifiable : Sparsifiable 𝒮 (2 ^ ω) u b.ε) (size : card M ≤ 2 ^ ω) (q0 : 0 < q)
    (shorten : ∀ σ > σ₀, ∃ σ', (q + 1) * σ' ≤ q * σ ∧ Shortens (j + 1) (2 ^ σ) (2 ^ σ') b.ε) (levels : σ < 2 ^ h)
    (room : q * h * (j * ω) ≤ l) (hω : 2 ^ ω ≤ b.Y) (hσ : 2 ^ (σ * (j + 1)) ≤ b.Y) (hV : 2 ^ (q * h * (j * ω)) ≤ b.Y) :
    SparseBits (2 ^ σ) l (2 ^ ω) u (2 ^ ((q + 1) * (j + 1) * σ) / 2 ^ a) (b.after (q * h * (2 * j + 1) + 1)) := by
  obtain ⟨N, _, length, mask⟩ := sparsifiable
  have secret : 2 ^ σ ≤ b.Y := (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right σ j.succ_pos)).trans hσ
  have dense := BitsIn.long mergeable le_rfl (size.trans hω) shorten _ σ (enough_levels q0 levels) hσ hV
  have sparse := dense.sparse mask ((card_fin _).trans_le secret) (length.trans hω) (size.trans hω) ((card_fin _).trans_le hV)
  exact ⟨N, _, length, sparse.weaken id (fun _ _ => rfl) (by rw [card_fin, card_fin]; exact pow_dvd_pow 2 room) le_rfl⟩

end OneHardCode.Stretch
