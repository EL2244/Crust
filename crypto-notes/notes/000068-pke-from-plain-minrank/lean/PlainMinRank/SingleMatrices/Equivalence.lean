import PlainMinRank.SingleMatrices
import PlainMinRank.Primitives.Pads
import PlainMinRank.Statements.Primitives
import Shared.LinearAlgebra.GrowthTactic

/-!
# Single matrices suffice (Theorem 21.2)

For the easy direction the paper passes through uniform MinRank. Here one member of a common-support pad is kept instead.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Filter

variable {𝒞 : Circuits} {f : Filter Budget} [Lossy f] {ρ lam ξ c B : ℕ}

/-- One member of a common-support pad is a pad on single matrices. Outside their range, the entries serve as the secret. -/
theorem Circuits.HasCommonSupportPads.matrixPad {N dmin lmax t S l a : ℕ} {ε : ℝ}
    (pads : 𝒞.HasCommonSupportPads ρ lam N dmin lmax (t ^ 5 * S) ε) (hε : 0 ≤ ε) (hlam : 0 < lam) (hN : 2 ^ N ≤ t) (ht : 28 ≤ t)
    (low : dmin ≤ 2 * ρ * (2 * a)) (short : l ≤ N) (high : l ≤ lmax) (hρ : 0 < ρ) (pos : 0 < a) :
    (𝒞.tests S).Pad ε (min (2 ^ (48 * ρ * lam * a)) (4 ^ l)) {E : Mat (2 ^ l) (2 ^ l) | E.rank ≤ 2 ^ (l - a)} := by
  suffices ∃ r, r + r ≤ 2 ^ (l - a) ∧ (𝒞.tests S).FamilyPad ε (2 ^ l) 1 (2 ^ l) (min (2 ^ (48 * ρ * lam * a)) (4 ^ l)) r r by
    obtain ⟨r, rank, pad⟩ := this
    exact pad.image (.mk' (· 0) fun _ _ => rfl) (fun T => ⟨fun _ => T, rfl⟩) fun E hE =>
      (rank_le_of_mem_compression hE 0).trans rank
  have count {k} (h₁ : k ≤ 48 * ρ * lam * a) (h₂ : k ≤ 2 * l) : 2 ^ k ≤ min (2 ^ (48 * ρ * lam * a)) (4 ^ l) :=
    le_min (Nat.pow_le_pow_right two_pos h₁) ((Nat.pow_le_pow_right two_pos h₂).trans_eq (pow_mul 2 2 l))
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * ρ * (2 * a) := ⟨_, rfl⟩
  rw [show 48 * ρ * lam * a = 12 * (lam * d) by rw [hd]; ring] at count ⊢
  rcases le_or_gt l (6 * (lam * d)) with few | many
  · exact ⟨0, Nat.zero_le _, .of_entries hε (by rw [mul_one, ← pow_add]; exact count (by omega) (by omega))⟩
  have dl := Nat.le_mul_of_pos_left d hlam
  have ad : 4 * a ≤ d := by linarith [Nat.le_mul_of_pos_left a hρ]
  have size {n} (h : n ≤ l) : 2 ^ n ≤ t := (Nat.pow_le_pow_right two_pos (h.trans short)).trans hN
  refine ⟨2 ^ (l - 2 * a), by rw [← mul_two, ← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega),
    Tests.FamilyPad.mono ((pads l d (2 * a) (even_two_mul a) low hd.ge (by linarith) (by linarith) high).pad hε
      (Nat.mul_le_mul_right S ?_)) le_rfl le_rfl (Nat.two_pow_pos d) le_rfl (count (by omega) (by omega)) le_rfl le_rfl⟩
  simp only [len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one]
  have := Nat.mul_le_mul (Nat.add_le_add_right (size (n := 2 * ρ * (2 * a)) (by omega)) 1)
    (Nat.mul_le_mul (size (n := d) (by omega)) (Nat.mul_le_mul (size le_rfl) (size le_rfl)))
  linarith [Nat.mul_le_mul_right (t ^ 4) ht, Nat.mul_le_mul_right (t ^ 3) ht, Nat.one_le_pow 3 t (by omega)]

/-- **The easy direction.** Common-support pads give pads on single matrices, with `ξ = 48 ρ lam`. -/
theorem hasMatrixPads_of_commonSupport {B' L : ℕ} (hρ : 0 < ρ) (hlam : 0 < lam) (hc : 0 < c) (hB : 0 < B)
    (hB' : B' = B * (2 ^ 38 * c ^ 4 * (48 * ρ * lam) ^ 8))
    (pads : ∀ᶠ x in f, 𝒞.HasCommonSupportPads ρ lam (Nat.log 2 x.t) (Nat.log 2 x.t / B') (L * Nat.log 2 x.t) x.S x.ε)
    (hL : 0 < L) : ∀ᶠ x in f, 𝒞.HasMatrixPads (48 * ρ * lam) c (Nat.log 2 x.t) (Nat.log 2 x.t / B) x.S x.ε := by
  filter_upwards [Lossy.enlarge 5 (Lossy.enlarge 5 pads), Lossy.large (f := f) 28, Lossy.pos (f := f), Lossy.large_log f B]
    with ⟨t, S, ε⟩ pads large pos one l a low high gain _
  dsimp only at *
  have hN := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  have ha : 0 < a := Nat.pos_of_mul_pos_left ((Nat.div_pos one hB).trans_le (low.trans gain))
  refine (pads.matrixPad pos.2.le hlam hN large ?_ high (high.trans (Nat.le_mul_of_pos_left _ hL)) hρ
    ha).hasPad (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))) (le_trans ?_ (Nat.le_mul_of_pos_right _ pos.1))
  · rw [hB', ← Nat.div_div_eq_div_mul]
    exact (Nat.div_le_of_le_mul (low.trans gain)).trans (by linarith [Nat.le_mul_of_pos_left a hρ])
  · have side := (Nat.pow_le_pow_right two_pos high).trans hN
    have entries := Nat.mul_le_mul side side
    simp only [len_matrix, len_F2, Fintype.card_fin, mul_one]
    refine (Nat.mul_le_mul (Nat.add_le_add_right ((min_le_right _ _).trans ((mul_pow 2 2 l).trans_le entries)) 1)
      entries).trans ?_
    linarith [Nat.mul_le_mul_right (t ^ 4) large, Nat.pow_le_pow_right (show 0 < t by omega) (show 2 ≤ 4 by omega),
      Nat.zero_le (t ^ 4)]

/-- **The hard direction.** Pads on single matrices and hinting circuits give common-support pads, with the parameters (21.4). -/
theorem hasCommonSupportPads_of_matrixPads {B' : ℕ} (hξ : 2 ≤ ξ) (hc : 2 ≤ c) (hB : 0 < B)
    (hB' : B' = B * (4 * (48 * c * ξ ^ 2)))
    (given : ∀ᶠ x in f, 𝒞.HasMatrixPads ξ c (Nat.log 2 x.t) (Nat.log 2 x.t / B') x.S x.ε ∧
      ∃ M ≤ 2 ^ (Nat.log 2 x.t / B'), 𝒞.HasHintingCircuits c M (Nat.log 2 x.t) x.S x.ε) :
    ∀ᶠ x in f, 𝒞.HasCommonSupportPads (48 * c * ξ ^ 2) (2 ^ 30 * c ^ 3 * ξ ^ 6) (Nat.log 2 x.t) (Nat.log 2 x.t / B)
      (B * Nat.log 2 x.t) x.S x.ε := by
  have : 0 < ξ := by omega
  have : 0 < c := by omega
  have hρ : 0 < 48 * c * ξ ^ 2 := by positivity
  have pos : 0 < B' := by rw [hB']; positivity
  obtain ⟨N₀, sizes⟩ : ∃ N₀, ∀ N ≥ N₀, 25 * N ≤ (N / B') ^ 2 ∧ 5 * (Nat.sqrt (B * N) + 2) ≤ N / B' := by clear hB'; growth
  refine hasCommonSupportPads_of_padsInRange (by positivity) (Lossy.absorb (3 * B + 4) ?_)
  filter_upwards [Lossy.enlarge (4 * c + 1) given, Lossy.large (f := f) 400, Lossy.pos (f := f), Lossy.large_log f N₀]
    with ⟨t, S, ε⟩ ⟨pads, M, inputs, hints⟩ large positive large_log
  dsimp only at *
  have hN := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  generalize Nat.log 2 t = N at *
  obtain ⟨square, root⟩ := sizes N large_log
  have fits : 4 * (48 * c * ξ ^ 2) * (N / B') ≤ N / B := by rw [hB', ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _
  generalize N / B' = q at *
  have base : 𝒞.HasPadsAndHints ξ c N (4 * (48 * c * ξ ^ 2) * q) M (t ^ (4 * c + 1) * S) ε :=
    { divisible := ⟨q, rfl⟩
      large := by linarith [Nat.mul_le_mul_left ((48 * c * ξ ^ 2) ^ 2) square]
      fewInputs := by
        rw [mul_right_comm 4, Nat.mul_div_cancel _ hρ]
        exact le_trans (by omega) (Nat.pow_le_pow_right two_pos (show q + 1 ≤ _ by omega))
      pads := fun l a low => pads l a ((Nat.le_mul_of_pos_left q (by omega)).trans low)
      hints }
  intro l d g even hg hd short hl high
  have low : 2 * q ≤ g := Nat.le_of_mul_le_mul_left (by linarith) hρ
  refine ((base.padsAndHints positive.2.le positive.1 hξ hc (fits.trans (Nat.div_le_self _ _)) hN large).familyPad even low
    hd short hl
    (by have := Nat.sqrt_le_sqrt high; omega)).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) positive.2.le)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  exact ((Nat.pow_le_pow_right two_pos (by linarith)).trans_eq (pow_mul 2 N _)).trans (Nat.pow_le_pow_left hN (3 * B + 4))

/-- The constants `κ`, with the parameters (21.4) for the pads. -/
def Constants.ofMatrixPads (κ : Constants) (hξ : 2 ≤ ξ) : Constants :=
  have : 0 < κ.c := two_pos.trans_le κ.valid.2.2.1
  { κ with
    ρ := 48 * κ.c * ξ ^ 2
    lam := 2 ^ 30 * κ.c ^ 3 * ξ ^ 6
    valid := ⟨Nat.succ_le_of_lt (by positivity), Nat.succ_le_of_lt (by positivity), κ.valid.2.2⟩ }

variable {level : Growth}

theorem PrimitivesExist.singleMatrices (given : PrimitivesExist 𝒞 level) : SingleMatrixPrimitivesExist 𝒞 level := by
  obtain ⟨κ, given⟩ := given
  obtain ⟨hρ, hlam, hc, -⟩ := κ.valid
  have primitives (B) (hB : 0 < B) := Growth.eventually_of_holds (given B hB) fun _ _ _ _ _ h => h.mono
  have : 0 < κ.c := by omega
  refine ⟨48 * κ.ρ * κ.lam, κ, by linarith [Nat.mul_le_mul hρ hlam], fun B hB => Growth.holds_of_eventually ?_⟩
  filter_upwards [primitives B hB, hasMatrixPads_of_commonSupport hρ hlam this hB rfl
    ((primitives _ (by positivity)).mono fun _ h => h.pads) (by positivity)] with x h pads
  exact ⟨pads, h.planted, h.hints⟩

theorem SingleMatrixPrimitivesExist.families (given : SingleMatrixPrimitivesExist 𝒞 level) : PrimitivesExist 𝒞 level := by
  obtain ⟨ξ, κ, hξ, given⟩ := given
  obtain ⟨-, -, hc, -⟩ := κ.valid
  have primitives (B) (hB : 0 < B) := Growth.eventually_of_holds (given B hB) fun _ _ _ _ _ ⟨pads, planted, hints⟩ hS hε =>
    ⟨fun l a low high gain le => (pads l a low high gain le).mono hS hε,
      fun l low high => (planted l low high).imp fun _ h => ⟨Circuits.Indist.mono h.1 hS hε, h.2⟩,
      hints.imp fun _ h => ⟨h.1, h.2.mono hS hε⟩⟩
  have : 0 < κ.c := by omega
  have : 0 < ξ := by omega
  refine ⟨κ.ofMatrixPads hξ, fun B hB => Growth.holds_of_eventually ?_⟩
  filter_upwards [primitives B hB, hasCommonSupportPads_of_matrixPads hξ hc hB rfl
    ((primitives _ (by positivity)).mono fun _ h => ⟨h.1, h.2.2⟩)] with x h pads
  exact ⟨pads, h.2.1, h.2.2⟩

/-- **Theorem 21.2.** -/
theorem single_matrices_suffice : SingleMatricesSuffice := fun _ _ =>
  ⟨PrimitivesExist.singleMatrices, SingleMatrixPrimitivesExist.families⟩

end PlainMinRank
