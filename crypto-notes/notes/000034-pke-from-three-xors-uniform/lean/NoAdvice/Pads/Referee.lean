import NoAdvice.Pads.Masks
import ThreeXors.Pads.TwoPartDecomposition.RefereeForLongStrings
import ThreeXors.Pads.TwoPartDecomposition.RectangularBilinearMaps
import ThreeXors.Pads.TwoPartDecomposition.BilinearMapFromDerivatives
import ThreeXors.Pads.TwoPartDecomposition.IsolatingOneProduct

/-! # A computed referee

Two bilinear maps let a referee and k players share the evaluation of any function. Both maps are computed from tilings.
All other choices have constant size and are a part of the program. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Pke.Halving Pke.NormalForm Pke.LookupMatrices Unif Finset Filter

/-- A referee for a pointer of lam bits and k blocks of f bits, with at most R monomials, whose two maps are
computed. -/
def Referee {α : Type} (e : α → Unif.Tree) (k U : ℕ) (lam f R : α → ℕ) : Prop :=
  ∃ (l : α → ℕ) (B : ∀ a, V (lam a) →ₗ[F2] (Fin k × Fin (f a) → F2) →ₗ[F2] V (l a))
    (B' : ∀ a, V (f a) →ₗ[F2] (Fin (lam a) ⊕ Fin (l a) → F2) →ₗ[F2] V (lam a * U)), PTime e l ∧
    PTime (ext (ext e fun a => V (lam a)) fun p => Fin k × Fin (f p.1) → F2) (fun q => B q.1.1 q.1.2 q.2) ∧
    PTime (ext (ext e fun a => V (f a)) fun p => Fin (lam p.1) ⊕ Fin (l p.1) → F2) (fun q => B' q.1.1 q.1.2 q.2) ∧
    ∀ a, l a ≤ lam a * U ∧ ∃ ρ, IsFRef ρ (B a) (B' a) ∧ #(univ.filter fun E : Finset (Fin (lam a)) => #E ≤ ρ) ≤ R a ∧
      #(univ.filter fun E : Finset (Fin (f a)) => #E ≤ ρ) ≤ R a

/-- Tilings give referees for all pointers that are long enough, and r times as long as the blocks together. -/
def GivesReferees (k U r h : ℕ) : Prop :=
  ∃ lo p l, ∀ {α : Type} {e : α → Unif.Tree} {f lam top : α → ℕ}, HasTilings e p l top →
    PTime e f → PTime e lam → (∀ a, lo ≤ lam a ∧ r * (k * f a) ≤ lam a ∧ lam a * U ≤ top a) →
    Referee e k U lam f fun a => 2 ^ (lam a / 2 ^ h)

/-- The monomials of small degree are few. -/
theorem few_monomials {s M q h A lam : ℕ} (le : s ≤ M) (pos : 0 < q) (short : M ≤ lam * (2 * (A + 1)))
    (small : 2 * (q * (2 * h + 2)) * (2 * (A + 1)) ≤ 2 ^ h) (long : 2 * (q * (2 * h + 2)) * 2 ^ h ≤ lam) :
    #(univ.filter fun E : Finset (Fin s) => #E ≤ q * (M / 2 ^ (2 * h) + 1)) ≤ 2 ^ (lam / 2 ^ h) := by
  have cover := (Nat.lt_mul_div_succ M (Nat.two_pow_pos (2 * h))).le
  have low := Nat.mul_div_le M (2 ^ (2 * h))
  generalize M / 2 ^ (2 * h) = x at *
  refine (ballSt (Fin s) (2 * h) _ ?_).trans
    (Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).2 ?_))
  · rw [Fintype.card_fin]
    exact (le.trans cover).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pos))
  have : 2 * (q * (2 * h + 2)) * 2 ^ h * x ≤ lam := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (2 * h))
    calc _ = 2 * (q * (2 * h + 2)) * 2 ^ h * (2 ^ (2 * h) * x) := by ring
      _ ≤ 2 * (q * (2 * h + 2)) * 2 ^ h * (lam * (2 * (A + 1))) := Nat.mul_le_mul_left _ (low.trans short)
      _ = 2 * (q * (2 * h + 2)) * (2 * (A + 1)) * (2 ^ h * lam) := by ring
      _ ≤ 2 ^ h * (2 ^ h * lam) := Nat.mul_le_mul_right _ small
      _ = _ := by rw [two_mul, pow_add, mul_assoc]
  have : 2 * (q * (x + 1) * (2 * h + 2) * 2 ^ h) =
    2 * (q * (2 * h + 2)) * 2 ^ h * x + 2 * (q * (2 * h + 2)) * 2 ^ h := by ring
  omega

/-- Two masking maps of constant size give referees at all lengths. -/
theorem exists_referees : ∃ c, ∀ (P P' L L' : Type) [Fintype P] [Fintype P'] [Fintype L] [Fintype L'] (h r G : ℕ)
    (B₀ : (P' → F2) →ₗ[F2] (P → F2) →ₗ[F2] (L → F2)) (B₁ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L' → F2)),
    4 ^ (2 * h) ≤ Fintype.card P → Fintype.card P' = r * Fintype.card P → IsMask G B₀ → IsMask G B₁ →
    Fintype.card L ≤ G * Fintype.card P' → Fintype.card L' ≤ G * Fintype.card P' →
    0 < r → 2 ≤ G → c ≤ h → (c * (2 * h + 2) * G) ^ 9 ≤ 2 ^ h →
    ∃ k U, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ (c * (2 * h + 2) * G) ^ 9 ∧ GivesReferees k U r h := by
  obtain ⟨c, referee⟩ := refereeSt
  refine ⟨320 + c + 2, fun P P' L L' _ _ _ _ h r G B₀ B₁ hP hP' mask₀ mask₁ cardL cardL' r_pos two large top => ?_⟩
  obtain ⟨b₁, b₂, b₃⟩ := ref_nums (c₀ := 320) (cR := c) (L := 2 * h) (G := G) (by omega) rfl
  have sizes : 1 ≤ G ∧ 320 ≤ 2 * h ∧ 320 * (2 * h) * G ≤ 2 ^ (2 * h) :=
    ⟨by omega, by omega, (b₁.trans top).trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  have sides : Fintype.card P ≤ Fintype.card P' := hP' ▸ Nat.le_mul_of_pos_left _ r_pos
  have p_pos : 0 < Fintype.card P' := lt_of_lt_of_le (Nat.pow_pos (by omega)) (hP.trans sides)
  obtain ⟨A, hA⟩ : ∃ A, A = 320 * (2 * h) * G := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = c * (320 * G) ^ 3 + c * (320 * G * (2 * h)) ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 320 * (2 * h) + c * (320 * G) ^ 3 := ⟨_, rfl⟩
  have out {W x : ℕ} (le : x ≤ G * Fintype.card P') : 128 * (2 * h) * W * x ≤ A * (Fintype.card P' * W) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ (show 128 ≤ 320 by decide))) le).trans_eq
      (by rw [hA]; ring)
  rw [← hk, ← hA] at b₂
  rw [← hq, ← hA] at b₃
  have A_pos : 0 < A := hA ▸ Nat.mul_pos (by omega) (by omega)
  have k_pos : 0 < k := hk ▸ Nat.succ_pos _
  refine ⟨k, A * (2 * (A + 1)), k_pos, Nat.mul_pos A_pos (by omega), b₂,
    320 * Fintype.card P' + 2 * (q * (2 * h + 2)) * 2 ^ h, Fintype.card P', 2 * h,
    fun {α e f lam limit} tilings hf hlam range => ?_⟩
  -- The width of the tiles.
  obtain ⟨W, hW, fits⟩ :
      ∃ W : α → ℕ, PTime e W ∧ ∀ a, 320 ≤ W a ∧ lam a ≤ Fintype.card P' * W a ∧ Fintype.card P' * W a ≤ 2 * lam a :=
    ⟨fun a => lam a / Fintype.card P' + 1, by ptime, fun a => by
    have long := (Nat.le_add_right ..).trans (range a).1
    have := Nat.mul_div_le (lam a) (Fintype.card P')
    exact ⟨((Nat.le_div_iff_mul_le p_pos).2 long).trans (Nat.le_succ _), (Nat.lt_mul_div_succ _ p_pos).le,
      by rw [mul_add]; omega⟩⟩
  have blocks (a) : k * f a ≤ Fintype.card P * W a :=
    Nat.le_of_mul_le_mul_left (((range a).2.1.trans (fits a).2.1).trans_eq (by rw [hP', mul_assoc])) r_pos
  have wider (a) : W a ≤ (A + 1) * W a := Nat.le_mul_of_pos_left _ A.succ_pos
  have both (a) : lam a + A * (Fintype.card P' * W a) ≤ Fintype.card P' * ((A + 1) * W a) :=
    (Nat.add_le_add_right (fits a).2.1 _).trans_eq (by ring)
  have short (a) : Fintype.card P' * ((A + 1) * W a) ≤ lam a * (2 * (A + 1)) :=
    (le_of_eq (by ring)).trans ((Nat.mul_le_mul_left (A + 1) (fits a).2.2).trans_eq (by ring))
  have total (a) : A * (Fintype.card P' * ((A + 1) * W a)) ≤ lam a * (A * (2 * (A + 1))) :=
    (Nat.mul_le_mul_left A (short a)).trans_eq (by ring)
  have tiled (a) : (A + 1) * W a ≤ limit a :=
    (((Nat.le_mul_of_pos_left _ p_pos).trans (Nat.le_mul_of_pos_left _ A_pos)).trans (total a)).trans (range a).2.2
  -- The two maps. The second reads the pointer and the output of the first.
  obtain ⟨B, hB, first⟩ := tilings.exists_mask mask₀ sizes ⟨hP.trans sides, le_rfl⟩ ⟨hP, sides⟩ (.fin hlam)
    (J := fun a => Fin k × Fin (f a)) (L := fun a => Fin (A * (Fintype.card P' * W a))) (by ptime) (by ptime) hW
    (fun a => ⟨(fits a).1, (wider a).trans (tiled a), le_rfl⟩) fun a => by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact ⟨(fits a).2.1, blocks a, out cardL⟩
  obtain ⟨B', hB', second⟩ := tilings.exists_mask mask₁ sizes ⟨hP, sides⟩ ⟨hP.trans sides, le_rfl⟩ (.fin hf)
    (J := fun a => Fin (lam a) ⊕ Fin (A * (Fintype.card P' * W a))) (L := fun a => Fin (lam a * (A * (2 * (A + 1)))))
    (W := fun a => (A + 1) * W a) (by ptime) (by ptime) (by ptime)
    (fun a => ⟨(fits a).1.trans (wider a), tiled a, le_rfl⟩) fun a => by
      simp only [Fintype.card_sum, Fintype.card_fin]
      exact ⟨((Nat.le_mul_of_pos_left _ k_pos).trans (blocks a)).trans (Nat.mul_le_mul_left _ (wider a)), both a,
        (out cardL').trans (total a)⟩
  refine ⟨_, B, B', by ptime, hB, hB', fun a => ?_⟩
  have more := Nat.mul_le_mul_left (Fintype.card P') (wider a)
  have degree : 320 * (2 * h) ≤ q := hq ▸ Nat.le_add_right ..
  have few {s} (le : s ≤ Fintype.card P' * W a) := few_monomials (le.trans more) (lt_of_lt_of_le (by omega) degree)
    (short a) (b₃.trans top) ((Nat.le_add_left ..).trans (range a).1)
  refine ⟨(Nat.mul_le_mul_left A more).trans (total a), _, ?_, few (fits a).2.1,
    few (((Nat.le_mul_of_pos_left _ k_pos).trans (blocks a)).trans (Nat.mul_le_mul_right _ sides))⟩
  exact referee _ _ _ _ _ (320 * G) (2 * h) _ _ _ (B a) (B' a) (by omega) (by omega)
    (fMask_more (first a) (Nat.mul_le_mul degree (Nat.succ_le_succ (Nat.div_le_div_right more))))
    (fMask_more (second a) (Nat.mul_le_mul_right _ degree))
    (by simpa using (blocks a).trans (Nat.mul_le_mul_right _ sides)) more (by simpa using both a)
    (by rw [Fintype.card_fin, hk]; exact Nat.le_succ _) (Nat.mul_le_mul_right _ (hq ▸ Nat.le_add_left ..))

/-- **The sample sets of Lemma 10.5.** Given tilings, referees are computed, with the constants of Three XORs. -/
theorem eventually_referees : ∀ᶠ w : ℕ in atTop, ∃ k U, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ 2 ^ 2 ^ (4 * w) ∧
    GivesReferees k U (2 ^ (22 * w * 2 ^ (22 * w))) (2 * 2 ^ (23 * w)) := by
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨c, fin⟩ := exists_referees
  have ev : ∀ᶠ w : ℕ in atTop, (c + 24) * (w + 1) ≤ 2 ^ w := by growth
  filter_upwards [rectSt (maskSt stepSt), ev] with w ⟨P, P', L, L', _, _, _, _, B, B', cP, cP', hB, hB', cL, cL'⟩ big
  have a1 : c + 24 ≤ 2 ^ w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos w)).trans big
  have a2 : 24 * (w + 1) ≤ 2 ^ w := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans big
  have a3 : 2 * (2 * 2 ^ (23 * w)) + 2 ≤ 2 ^ (23 * w + 3) := by
    have := Nat.two_pow_pos (23 * w)
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 from rfl]
    generalize 2 ^ (23 * w) = y at *
    omega
  have a4 : c * (2 * (2 * 2 ^ (23 * w)) + 2) ≤ 2 ^ 2 ^ (3 * w) := by
    refine (Nat.mul_le_mul ((Nat.le_add_right c 24).trans a1) a3).trans ?_
    rw [← pow_add]
    exact pw (le_trans (le_trans (by omega) a2) (pw (by omega)))
  have top : (c * (2 * (2 * 2 ^ (23 * w)) + 2) * 2 ^ 2 ^ (3 * w)) ^ 9 ≤ 2 ^ 2 ^ (4 * w) := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a4) 9).trans ?_
    rw [← pow_add, ← pow_mul, show 4 * w = 3 * w + w by omega, pow_add 2 (3 * w) w]
    refine pw (le_trans (le_of_eq (show _ = 2 ^ (3 * w) * 18 by ring)) (Nat.mul_le_mul_left _ (le_trans (by omega) a1)))
  have up {i : ℕ} (hi : i ≤ 23 * w) : 2 ^ i ≤ 2 * 2 ^ (23 * w) := (pw hi).trans (Nat.le_mul_of_pos_left _ two_pos)
  obtain ⟨k, U, k1, U1, kU, ref⟩ := fin P P' L L' (2 * 2 ^ (23 * w)) _ _ B B'
    (by rw [cP, ← mul_assoc, show 2 * 2 = 4 from rfl]) cP' hB hB' cL cL'
    (Nat.two_pow_pos _) (pw (i := 1) (Nat.two_pow_pos _)) (((Nat.le_add_right c 24).trans a1).trans (up (by omega)))
    (top.trans (pw (up (by omega))))
  exact ⟨k, U, k1, U1, kU.trans top, ref⟩

end NoAdvice
