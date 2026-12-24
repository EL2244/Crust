import RefutingSat.Sparse.Systems
import RefutingSat.Sparse.Packing
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.CountingEvents
import PlainMinRank.Definitions.Primitives

/-!
# From rare errors to noise of low rank (Lemma 11.17)

We encrypt a matrix so that the decryption differs from it by a matrix of low rank. Each position within a block has its
own system, so the errors in a block are independent and therefore few. Packing gives the errors of the highest grade
low rank, at the price of changes in the lower grades. These changes become part of the message that is sent next.
-/

noncomputable section
namespace RefutingSat.Sparse
open Complexity Cryptography Finset Filter PlainMinRank

variable {B K ι Text : Type} [Fintype B] [Fintype K] [Fintype ι] [Bits Text] {D W r S L : ℕ} {ρ ε : ℝ}

/-- If one expects at most one of some independent events, then more than `r` of them occur with probability at most
`1 / 2 ^ r`. -/
theorem pr_many_le {α : Type} (μ : ι → Law α) (E : ι → α → Prop) [∀ i a, Decidable (E i a)]
    (rare : ∑ i, (μ i).pr (E i) ≤ 1) (r : ℕ) : ((Law.pi μ).pr fun x => r < #{i | E i (x i)}) ≤ 1 / 2 ^ r := by
  have large : 2 ^ r ≤ (r + 1).factorial := by simpa [add_comm] using Nat.factorial_mul_pow_le_factorial (m := 1) (n := r)
  exact (Law.pr_le_card_le_pow_div_factorial μ univ E (r + 1)).trans <| div_le_div₀ zero_le_one
    (pow_le_one₀ (sum_nonneg fun _ _ => Law.pr_nonneg ..) rare) (by positivity) (mod_cast large)

/-- With one system for each position, the error in every block has rank at most `r`. -/
theorem encrypt_blocks (cipher : IsNoisyCipher (fun (P : ι → K → F2) (s : K → F2) i => P i ⬝ᵥ s) ρ L)
    (rare : Fintype.card (B × B) * ρ ≤ 1) {δ : ℝ} (failure : Fintype.card ι * (1 / 2 ^ r) ≤ δ) (lt : δ < 1) :
    ∃ ideal, ∀ U : ι → Matrix B B F2,
      Imitates (fun P : B × B → ι → K → F2 => ∃ s : B × B → K → F2,
        ∀ q, (Matrix.of fun a b => U q a b + P (a, b) q ⬝ᵥ s (a, b)).rank ≤ r)
        ideal (2 ^ L) (δ + Fintype.card (B × B) * (1 / 2 ^ L)) := by
  obtain ⟨ideal, cipher⟩ := cipher
  refine ⟨ideal.iid (B × B), fun U => ?_⟩
  choose μ right looks using fun p : B × B => cipher fun q => U q p.1 p.2
  refine .of_rare ((Indist.pi looks).mono le_rfl (by rw [sum_const, nsmul_eq_mul]; rfl)) (le_trans ?_ failure) lt
  rw [Law.pi_map, Law.pr_map]
  refine le_trans (Law.pr_mono _ fun c high => ?_) (Law.pr_exists_le_card_mul_const _ fun q =>
    pr_many_le μ (fun p c => c.1 q ⬝ᵥ c.2 ≠ U q p.1 p.2)
      ((sum_le_card_nsmul _ _ _ fun p _ => right p q).trans (by rwa [nsmul_eq_mul])) r)
  by_contra few
  refine high ⟨fun p => (c p).2, fun q => (rank_le_card_nonzero _).trans (le_trans ?_ (not_lt.1 (not_exists.1 few q)))⟩
  exact card_le_card fun p h => mem_filter.2 ⟨mem_univ _, fun e => (mem_filter.1 h).2 (LinearBits.add_eq_zero.2 e.symm)⟩

/-- One ciphertext for each grade, from the highest down. Only the blocks of that grade are decrypted from it. -/
theorem encrypt_grades {Key : Type} (dec : Text → Key → Point D W × B → Point D W × B → F2) {ideal : Law Text}
    (blocks : ∀ U : Point D W × B → Point D W × B → F2, Imitates (fun P => ∃ s, ∀ u u',
      (Matrix.of fun a b => U (u, a) (u', b) + dec P s (u, a) (u', b)).rank ≤ r) ideal S ε)
    (g : ℕ) (U : Point D W × B → Point D W × B → F2) (below : ∀ x y, g ≤ grade x.1 y.1 → U x y = 0) :
    Imitates (fun P : Fin g → Text => ∃ s : Fin g → Key,
      (Matrix.of fun x y => U x y + ∑ γ : Fin g, if grade x.1 y.1 = γ then dec (P γ) (s γ) x y else 0).rank ≤
        g * ((2 * W) ^ D * r)) (ideal.iid (Fin g)) S (g * ε) := by
  induction g generalizing U with
  | zero =>
    refine (Imitates.of_forall fun _ => ⟨Fin.elim0, ?_⟩).mono le_rfl (by simp)
    exact (congrArg Matrix.rank (Matrix.ext fun x y => by simp [below x y (Nat.zero_le _)])).le.trans
      (Matrix.rank_zero.le.trans (Nat.zero_le _))
  | succ g ih =>
    refine (blocks U).snoc fun P ⟨s, low⟩ => ?_
    obtain ⟨Z, packed, agrees⟩ := exists_packing _ low g
    refine (ih (fun x y => U x y + (if grade x.1 y.1 = g then dec P s x y else 0) - Z x y) fun x y high => ?_).imp
      fun Ps ⟨ss, rest⟩ => ⟨Fin.snoc ss s, ?_⟩
    · rw [agrees x y high]
      split_ifs
      · exact sub_self _
      · simp [below x y (by omega)]
    · rw [Nat.succ_mul]
      refine le_trans (congrArg Matrix.rank ?_).le ((Matrix.rank_add_le _ _).trans (Nat.add_le_add rest packed))
      ext x y
      simp only [Matrix.of_apply, Matrix.add_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last]
      ring

/-- A linear cipher whose errors are allowed as noise gives a pad distribution: encrypt a uniform matrix. -/
theorem hasPad_of_cipher {n count : ℕ} {noise : Set (Mat n n)} {ideal : Law Text} (A : Text → K → Mat n n)
    (proj : IsProj A) (few : Fintype.card K ≤ count)
    (cipher : ∀ U, Imitates (fun P => ∃ s, U + codeword (A P) s ∈ noise) ideal S ε) :
    Circuits.classical.HasPad count noise S (ε + ε) := by
  obtain ⟨place⟩ : Nonempty (K ↪ Fin count) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  let padded (P : Text) : Fin count → Mat n n := Function.extend place (A P) 0
  have same (P s) : codeword (padded P) (Function.extend place s 0) = codeword (A P) s := by
    refine (Fintype.sum_of_injective place place.injective _ _ (fun k unused => ?_) fun k => ?_).symm
    · rw [Function.extend_apply' _ _ _ unused]; exact zero_smul _ _
    · simp only [padded, place.injective.extend_apply]
  obtain ⟨μ, allowed, looks⟩ := (Imitates.uniform_message (Good' := fun A U => ∃ s, U + codeword A s ∈ noise) fun U =>
    (cipher U).map (f := padded) (proj.extend place (.const _)) fun P ⟨s, h⟩ => ⟨_, (same P s).symm ▸ h⟩).exists_law
    (fun x : _ × Str count × Mat n n => (x.1, codeword x.1 x.2.1 + x.2.2)) (·.2.2 ∈ noise)
    fun p ⟨s, h⟩ => ⟨(p.1, s, _), h, by rw [add_comm p.2]; exact Prod.ext rfl (LinearBits.add_add_cancel_left _ _)⟩
  exact ⟨μ, allowed, looks.prod_map_fst⟩

/-- If there may be one public matrix for each entry, no noise is needed. -/
theorem hasPad_of_basis (n k S : ℕ) (nonneg : 0 ≤ ε) :
    Circuits.classical.HasPad (n * n) {E : Mat n n | E.rank ≤ k} S ε := by
  rw [← add_halves ε]
  let basis := Matrix.stdBasis F2 (Fin n) (Fin n)
  refine hasPad_of_cipher (ideal := Law.pure ()) (fun _ => basis) (.const _) (by simp) fun U =>
    (Imitates.of_forall fun _ => ⟨basis.repr (-U), ?_⟩).mono le_rfl (by positivity)
  rw [codeword, basis.sum_repr]
  simp

/-- A block has side `2 ^ 7d` and errors of rank `2 ^ d`, the grid has side `2 ^ d`, and there are `2 ^ 3d` grades. -/
theorem HasSystem.hasPad {l d k count : ℕ}
    (system : HasSystem (2 ^ (2 * l)) (2 ^ k) (1 / 2 ^ (14 * d)) (L + 17 * d + 2))
    (short : 7 * d ≤ l) (long : l ≤ d * d) (level : L + 3 * l + 4 ≤ 2 ^ d) (few : 2 ^ (17 * d + k) ≤ count) :
    Circuits.classical.HasPad count {E : Mat (2 ^ l) (2 ^ l) | E.rank ≤ 2 ^ (l - d)} (2 ^ L) (1 / 2 ^ L) := by
  have power {a b : ℕ} (h : a ≤ b := by omega) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨D, covers, tight⟩ : ∃ D, l ≤ d * D + 7 * d ∧ d * D + 6 * d ≤ l :=
    ⟨(l - 6 * d) / d, by have := Nat.div_add_mod (l - 6 * d) d; have := Nat.mod_lt (l - 6 * d) pos; omega⟩
  have dimension : D ≤ d := Nat.le_of_mul_le_mul_left (by omega) pos
  let Grid := Point D (2 ^ d)
  let B := Fin (2 ^ (7 * d))
  have points : Fintype.card Grid = 2 ^ (d * D) := by simp [Grid, pow_mul]
  have positions : Fintype.card (B × B) = 2 ^ (14 * d) := by simp [B]; ring
  have cells : Fintype.card (Grid × Grid) ≤ 2 ^ (2 * l) := by rw [Fintype.card_prod, points, ← pow_add]; exact power
  obtain ⟨row⟩ : Nonempty (Fin (2 ^ l) ↪ Grid × B) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, points, Fintype.card_fin, Fintype.card_fin, ← pow_add]; exact power)
  obtain ⟨K, _, small, cipher⟩ := system
  obtain ⟨ideal, blocks⟩ := encrypt_blocks (B := B) (r := 2 ^ d) (δ := 1 / 2 ^ (L + 3 * d + 2))
    (cipher (Grid × Grid) cells) (by rw [positions]; simp) (mul_inv_two_pow_le (2 * l) (mod_cast cells) (by omega))
    ((inv_two_pow_le (L := 1) (by omega)).trans_lt (by norm_num))
  have grades (U) := encrypt_grades (r := 2 ^ d) (D := D) (W := 2 ^ d)
    (fun (P : B × B → Grid × Grid → K → F2) (s : B × B → K → F2) x y => P (x.2, y.2) (x.1, y.1) ⬝ᵥ s (x.2, y.2))
    (fun U => (blocks fun q => .of fun a b => U (q.1, a) (q.2, b)).imp fun _ ⟨s, h⟩ => ⟨s, fun u u' => h (u, u')⟩)
    (2 ^ (3 * d)) U fun x y high => absurd (high.trans (grade_le _ _)) <| not_le.2 <|
      (Nat.mul_lt_mul_of_pos_right (dimension.trans_lt Nat.lt_two_pow_self) (by positivity)).trans_eq (by ring)
  rw [show (1 : ℝ) / 2 ^ L = 1 / 2 ^ (L + 1) + 1 / 2 ^ (L + 1) by field_simp; ring]
  refine hasPad_of_cipher (K := Fin (2 ^ (3 * d)) × (B × B) × K) (ideal := ideal.iid (Fin (2 ^ (3 * d))))
    (fun P c => .of fun i j => if ((row i).2, (row j).2) = c.2.1 ∧ grade (row i).1 (row j).1 = c.1
      then P c.1 c.2.1 ((row i).1, (row j).1) c.2.2 else 0)
    (.pi fun c => IsProj.pi fun i => .pi fun j => .ite _
      ((IsProj.apply _).comp ((IsProj.apply _).comp ((IsProj.apply _).comp (IsProj.apply c.1)))) (.const _))
    (le_trans ?_ few) fun U => ?_
  · rw [Fintype.card_prod, Fintype.card_prod, positions, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)).trans_eq (by ring)
  refine ((grades fun x y => U (Function.invFun row x) (Function.invFun row y)).mono power
    (le_of_eq (by rw [positions]; push_cast; field_simp; ring))).imp fun P ⟨s, low⟩ => ⟨fun c => s c.1 c.2.1 c.2.2, ?_⟩
  refine le_trans (congrArg Matrix.rank ?_).le (((Matrix.rank_submatrix_le _ row row).trans low).trans
    ((le_of_eq (by ring)).trans (power (a := 4 * d + D + d * D))))
  ext i j
  simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.leftInverse_invFun row.injective _,
    codeword, Matrix.sum_apply, Matrix.smul_apply]
  rw [Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun γ _ => ?_)
  rw [Fintype.sum_prod_type, sum_comm]
  by_cases h : grade (row i).1 (row j).1 = γ <;> simp [h, dotProduct, mul_comm]

/-- **Lemma 11.17.** There are pads with `ξ = 31w`, where `w` is any fixed root of the level and of `l`. -/
theorem exists_pads
    (systems : ∀ c, ∀ᶠ w in atTop, ∀ E, w ≤ E → E ≤ w ^ c → HasSystem (2 ^ E ^ 2) (2 ^ (w * E)) (1 / 2 ^ E) (w ^ c))
    (c : ℕ) : ∀ᶠ w in atTop, ∀ l d, w ≤ d → l ≤ d * d → l ≤ w ^ c →
      Circuits.classical.HasPad (min (2 ^ (31 * w * d)) (4 ^ l)) {E : Mat (2 ^ l) (2 ^ l) | E.rank ≤ 2 ^ (l - d)}
        (2 ^ w ^ c) (1 / 2 ^ w ^ c) := by
  have numbers : ∀ᶠ w : ℕ in atTop, 0 < w ∧ 4 * w ^ c + 4 ≤ w ^ (c + 1) ∧ w ^ (c + 1) ≤ 2 ^ w := by growth
  filter_upwards [systems (c + 1), numbers] with w systems ⟨pos, next, level⟩ l d large long short
  have power {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  have four : 4 ^ l = 2 ^ (2 * l) := (pow_mul 2 2 l).symm
  have more : d ≤ w * d := Nat.le_mul_of_pos_left d pos
  rcases le_total (2 * l) (31 * w * d) with many | few
  · rw [min_eq_right (four ▸ power many), Nat.mul_pow 2 2]
    exact hasPad_of_basis _ _ _ (by positivity)
  · have seven : 7 * d ≤ l := by linarith
    rw [min_eq_left (four ▸ power few)]
    exact ((systems (14 * d) (by omega) (by omega)).mono (power (by linarith [d.zero_le])) le_rfl le_rfl
      (by omega)).hasPad seven long (le_trans (by omega) (level.trans (power large))) (power (by linarith))

end RefutingSat.Sparse
