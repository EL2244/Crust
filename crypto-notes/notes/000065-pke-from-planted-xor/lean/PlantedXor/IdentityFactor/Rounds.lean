import PlantedXor.IdentityFactor.Taller
import PlantedXor.Shortening.WithIdentity

/-!
# The steps of Proposition 14.4, with their sizes

All blocks are taller than wide by the same number of digits. One round replaces a block-diagonal matrix by one with `q`
times as many blocks, and after enough rounds Lemma 14.3 applies.
-/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Cryptography Filter

set_option synthInstance.maxSize 2048

variable {D : ℕ} {α : Type} [Setting D α] {d z m n κ e r F w g h b : ℕ}

/-- Any `q ^ d` block-diagonal matrices, each with `q ^ z` blocks of size `q ^ m × q ^ n`, can be decomposed. -/
def Blocks (α : Type) [Setting D α] (d z m n κ e : ℕ) : Prop :=
  DiagonalDecomposable (fun a : α => Fin (q a ^ d)) (fun a => Fin (q a ^ z)) (fun a => Fin (q a ^ m))
    (fun a => Fin (q a ^ n)) κ e

theorem listed_digits (m : ℕ) : Listed code fun a : α => Fin (q a ^ m) := (Sized.digits m).listed

theorem nonempty_digits (m : ℕ) (a : α) : Nonempty (Fin (q a ^ m)) := ⟨⟨0, Nat.pow_pos (q_pos a)⟩⟩

theorem PartOf.digits (le : m ≤ n) : PartOf (fun a : α => Fin (q a ^ m)) fun a => Fin (q a ^ n) :=
  ⟨listed_digits m, listed_digits n, nonempty_digits m, fun a => by simpa only [Nat.card_fin] using q_pow_le a le⟩

theorem PartOf.split {k : ℕ} (m n : ℕ) (le : k ≤ m + n) :
    PartOf (fun a : α => Fin (q a ^ k)) fun a => Fin (q a ^ m) × Fin (q a ^ n) :=
  ⟨listed_digits k, (listed_digits m).prod (listed_digits n), nonempty_digits k,
    fun a => by simpa only [Nat.card_prod, Nat.card_fin, ← pow_add] using q_pow_le a le⟩

theorem PartOf.join {k : ℕ} (m n : ℕ) (le : m + n ≤ k) :
    PartOf (fun a : α => Fin (q a ^ m) × Fin (q a ^ n)) fun a => Fin (q a ^ k) :=
  ⟨(listed_digits m).prod (listed_digits n), listed_digits k,
    fun a => ⟨((nonempty_digits m a).some, (nonempty_digits n a).some)⟩,
    fun a => by simpa only [Nat.card_prod, Nat.card_fin, ← pow_add] using q_pow_le a le⟩

/-- **One block.** A square matrix is a part of a single tall block. -/
theorem Blocks.single (blocks : Blocks α d 0 m n κ e) (tall : n ≤ m) : AllDecomposable α d n κ e := by
  have square := DiagonalDecomposable.restrict blocks (listed_digits d) (.digits le_rfl) (.digits tall) (.digits le_rfl)
  have block := Decomposable.comap square (fun (_ : α) (p : Unit) => p) fun a _ (U : Family d n a) j _ => U j
  refine (block.submatrix (fun _ j => j) (fun _ x => (x, ⟨0, Nat.one_pos⟩)) fun _ y => (y, ⟨0, Nat.one_pos⟩)).congr
    (.of_forall fun _ _ U j => Matrix.ext fun x y => ?_)
  rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply_eq]

/-- **Very many blocks.** Lemmas 13.3 and 14.3 together waste only four digits. -/
theorem Blocks.of_many (tall : n ≤ m) (log : m + (b + 3) ≤ 2 ^ r) (loss : (r + 2) ^ lossExponent D ≤ F)
    (long : F * (g + 1) ≤ w) (many : F * w ≤ b) (few : 8 * D * d ≤ m) (error : m + 2 * b + 4 ≤ e + g)
    (handles : Handles α (m + (b + 3))) : Blocks α d (2 * b) m n w e := by
  have grid := Sized.grid (α := α) b
  have positions := grid.prod (Sized.sqDists b)
  refine (DiagonalDecomposable.of_copies (listed_digits d) (listed_digits m) (listed_digits n)
    (decomposable_with_identity (Sized.digits d) ((Sized.digits m).prod positions)
      (((Sized.digits n).mono tall).prod positions) (Sized.waypoints b 2) log loss long (by omega) (by omega)
      (by omega) handles)).restrict (listed_digits d)
    ⟨listed_digits _, grid.listed.prod grid.listed, nonempty_digits _, fun a => ?_⟩ (.digits le_rfl) (.digits le_rfl)
  rw [Nat.card_prod, card_grid, Nat.card_fin, two_mul, pow_add]

/-- **One round.** The pad makes the blocks shorter by a factor `q`, and each is then cut into `q` narrow ones. -/
theorem Blocks.fewer (blocks : Blocks α d (z + 1) (n + (2 * h + 3)) n κ e) (log : n + h + 3 ≤ 2 ^ r)
    (loss : (r + 2) ^ lossExponent D ≤ F) (padKey : F * 4 ≤ w) (copies : F * w ≤ h) (long : shorteningCost D * (g + 1) ≤ κ)
    (room : 8 * D * (d + z + (2 * h + 3) + κ) ≤ n) (error : 2 * h + 4 + z + n ≤ e + g)
    (handles : Handles α (n + h + 3)) : Blocks α d z (n + 1 + (2 * h + 3)) (n + 1) (w + κ) e := by
  have few : 8 * D * (d + z) + (2 * h + 4) ≤ n := by
    have two : 2 ≤ D := Setting.two_le α
    nlinarith [Nat.mul_le_mul_right h two, Nat.zero_le (D * κ)]
  have members := (Sized.digits (α := α) d).prod (Sized.digits z)
  -- The pad comes from Lemma 13.3.
  obtain ⟨L, pad⟩ := tall_pad (ω := h) (ν := n + h) members.listed (listed_digits (n + h + 2 + 1)) (listed_digits (n + 1))
    (listed_digits (h + 1)) (listed_digits (n + h + 1)) (listed_digits (h + 2)) (fun _ => Fintype.card_fin _)
    (fun _ => Fintype.card_fin _) (fun _ => Fintype.card_fin _) (by omega)
    (decomposable_with_identity (g := 3) members (Sized.digits (n + h + 2 + 1))
      (((Sized.digits (n + h + 1)).mono (n := n + h + 2) (by omega)).sum
        (((Sized.digits (n + 1)).prod (Sized.digits (h + 1))).mono (by omega)))
      (Sized.digits (h + 2)) log loss padKey (by omega) (by omega) (by omega) handles)
  -- Its first secret, the shorter blocks, can be cut into blocks of the given kind.
  have height := (listed_digits (α := α) (n + h + 1)).prod (listed_digits (h + 2))
  have short := PartOf.join (α := α) (k := n + (2 * h + 3)) (n + h + 1) (h + 2) (by omega)
  have narrow := DiagonalDecomposable.restrict blocks (listed_digits d) (.join z 1 le_rfl) (.digits le_rfl) (.digits le_rfl)
  have shorter := (narrow.wider (listed_digits _) (listed_digits _) (listed_digits _) (listed_digits _)
    (listed_digits _)).restrict (listed_digits d) (.digits le_rfl) short (.split n 1 le_rfl)
  -- Its second secret has spare digits.
  have entries := (Sized.digits (α := α) (h + 1)).prod (Sized.digits (h + 2))
  have admissible := handles.le_longest _ (room.trans (by omega))
  have vectors := decomposable_spread (e := e) (Sized.digits d) (Sized.digits z)
    (entries.mono (n := 2 * h + 3) (by omega)) (Sized.digits (n + 1)) long (room.trans n.le_succ) (by omega) (by omega)
  refine (shorter.taller vectors pad (L + 1) (fun a => ?_) (by fast) (listed_digits _) (listed_digits _)
    ((listed_digits _).prod (listed_digits _)) (listed_digits _) height entries.listed).restrict (listed_digits d)
    (.digits le_rfl) (.split _ _ (by omega)) (.digits le_rfl)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin, add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.pow_pos (q_pos a)) _

end PlantedXor.IdentityFactor
