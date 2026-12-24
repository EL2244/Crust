import BraidConjugacy.Braids.Permutation

/-!
# Bands, cables and the full twist

The cable of a braid replaces each strand by a flat band of parallel strands, as in Section 18.1 of the paper. It acts
on the round loops of the bands as the braid acts on the generators. The full twist is also made from crossings of
bands.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul map_inv
open Finset

attribute [local simp] smul_mul' smul_inv'

variable {lo a b i j k n p q : ℕ} {β : Braid} {c x : F} {w : Word} {width : ℕ → ℕ}

theorem smul_around_of_forall (h : ∀ j < k, β • (of (p + j) : F) = c * of (q + j) * c⁻¹) :
    β • around p (p + k) = c * around q (q + k) * c⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, around_succ (by omega), around_succ (by omega), smul_mul',
      ih fun j _ => h j (by omega), h k (by omega)]
    simp [mul_assoc]

/-! ## The crossing of two bands -/

/-- The strand at `lo` crosses the band of the next `a` strands. -/
def passWord (lo : ℕ) (a : ℕ) : Word := (List.range a).reverse.map fun j => (lo + j, true)

theorem onStrands_passWord : OnStrands lo (lo + a + 1) (passWord lo a) :=
  List.forall_mem_map.2 fun j h => by simpa using h

theorem passWord_smul (lo a : ℕ) :
    braid (passWord lo a) • (of lo : F) = around lo (lo + a) * of (lo + a) * (around lo (lo + a))⁻¹ ∧
      ∀ j < a, braid (passWord lo a) • (of (lo + j + 1) : F) = of (lo + j) := by
  induction a with
  | zero => simp [passWord]
  | succ a ih =>
    have e : braid (passWord lo (a + 1)) = σ (lo + a) * braid (passWord lo a) := by
      simp [passWord, List.range_succ, braid_cons]
    refine ⟨?_, fun j h => ?_⟩
    · rw [e, mul_smul, ih.1, ← Nat.add_assoc, around_succ (by omega)]
      simp [σ_smul_around (i := lo + a) (lo := lo) (hi := lo + a) (by omega) (by omega), σ_smul_of, mul_assoc]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · rw [e, mul_smul, ih.2 j h, σ_smul_of, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [e, mul_smul, smul_of_of_outside onStrands_passWord.mem (.inr le_rfl)]
        simp [σ_smul_of]

/-- The band of `b` strands at `lo` crosses the band of the next `a` strands. -/
def crossWord (lo a b : ℕ) : Word := (List.range b).flatMap fun j => passWord (lo + j) a

theorem onStrands_crossWord : OnStrands lo (lo + a + b) (crossWord lo a b) :=
  onStrands_flatMap.2 fun j h => onStrands_passWord.mono (by omega) (by have := List.mem_range.1 h; omega)

theorem crossWord_smul (lo a b : ℕ) :
    (∀ j < b, braid (crossWord lo a b) • (of (lo + j) : F) =
      around lo (lo + a) * of (lo + a + j) * (around lo (lo + a))⁻¹) ∧
    ∀ j < a, braid (crossWord lo a b) • (of (lo + b + j) : F) = of (lo + j) := by
  induction b with
  | zero => simp [crossWord]
  | succ b ih =>
    have e : braid (crossWord lo a (b + 1)) = braid (crossWord lo a b) * braid (passWord (lo + b) a) := by
      simp [crossWord, List.range_succ]
    refine ⟨fun j h => ?_, fun j h => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · rw [e, mul_smul, smul_of_of_outside onStrands_passWord.mem (by omega), ih.1 j h]
      · rw [e, mul_smul, (passWord_smul ..).1, smul_mul', smul_mul', smul_inv',
          smul_around_of_forall (c := 1) (q := lo) (by simpa using ih.2),
          smul_of_of_outside onStrands_crossWord.mem (by omega), Nat.add_right_comm]
        simp
    · rw [e, mul_smul, show lo + (b + 1) + j = lo + b + j + 1 by omega, (passWord_smul ..).2 j h, ih.2 j h]

/-! ## The full twist -/

/-- The full twist `Δ²` on the first `n` strands, as a positive word. -/
def fullTwistWord (n : ℕ) : Word := (List.range n).reverse.flatMap fun k => crossWord 0 k 1 ++ crossWord 0 1 k

/-- The full twist `Δ²` on the first `n` strands. -/
def fullTwist (n : ℕ) : Braid := braid (fullTwistWord n)

theorem onStrands_fullTwistWord (n : ℕ) : OnStrands 0 n (fullTwistWord n) := onStrands_flatMap.2 fun k h => by
  have : k < n := by simpa using h
  exact onStrands_append.2 ⟨onStrands_crossWord.mono le_rfl (by omega), onStrands_crossWord.mono le_rfl (by omega)⟩

theorem fullTwist_mem (n : ℕ) : fullTwist n ∈ Br 0 n := (onStrands_fullTwistWord n).mem

/-- The full twist conjugates every loop by the boundary. -/
theorem fullTwist_smul (hx : x ∈ Fr 0 n) : fullTwist n • x = around 0 n * x * (around 0 n)⁻¹ := by
  induction n generalizing x with
  | zero => simp [fullTwist, fullTwistWord]
  | succ n ih =>
    have e : fullTwist (n + 1) = braid (crossWord 0 n 1) * braid (crossWord 0 1 n) * fullTwist n := by
      simp [fullTwist, fullTwistWord, List.range_succ, mul_assoc]
    have left := crossWord_smul 0 n 1
    have right := crossWord_smul 0 1 n
    simp only [around_succ_self, Nat.zero_add, Nat.lt_one_iff, forall_eq, Nat.add_zero] at left right
    have one : around 0 1 = of 0 := around_succ_self
    refine eq_on_Fr (fullTwist (n + 1) • ·) (around 0 (n + 1) * · * (around 0 (n + 1))⁻¹) hx fun i _ h => ?_
    rw [e, mul_smul, mul_smul, around_succ n.zero_le]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have mem : around 0 n ∈ Fr 0 n := around_mem_Fr le_rfl le_rfl
      rw [ih (of_mem_Fr i.zero_le h)]
      refine (eq_on_Fr (braid (crossWord 0 n 1) • braid (crossWord 0 1 n) • ·)
        (around 0 n * of n * (around 0 n)⁻¹ * · * (around 0 n * of n * (around 0 n)⁻¹)⁻¹)
        (mul_mem (mul_mem mem (of_mem_Fr i.zero_le h)) (inv_mem mem))
        (fun j _ hj => by simp [right.1 j hj, one, left.1, left.2 j hj])).trans (by simp [mul_assoc])
    · rw [smul_of_of_outside (fullTwist_mem i) (.inr le_rfl), right.2, left.1]
      simp [mul_assoc]

/-- The full twist is central. -/
theorem commute_fullTwist (hβ : β ∈ Br 0 n) : Commute β (fullTwist n) :=
  Br.ext (mul_mem hβ (fullTwist_mem n)) (mul_mem (fullTwist_mem n) hβ) fun i a b => by
    simp [mul_smul, fullTwist_smul (of_mem_Fr a b), fullTwist_smul (smul_mem_Fr hβ (of_mem_Fr a b)),
      smul_around hβ le_rfl le_rfl]

@[simp] theorem perm_fullTwist (n : ℕ) : perm (fullTwist n) = 1 := Equiv.ext fun i => by
  rcases lt_or_ge i n with h | h
  · exact ((encircles_of i).smul _).unique (encircles_iff.2 ⟨_, fullTwist_smul (of_mem_Fr i.zero_le h)⟩)
  · exact perm_of_outside (fullTwist_mem n) (.inr h)

/-! ## Cables -/

/-- The position at which band `i` begins. -/
def offset (width : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, width j

theorem offset_succ : offset width (i + 1) = offset width i + width i := sum_range_succ ..

theorem offset_mono (h : i ≤ j) : offset width i ≤ offset width j := sum_le_sum_of_subset (range_mono h)

/-- The widths of the bands after they have been braided by `β`. -/
def moved (β : Braid) (width : ℕ → ℕ) (i : ℕ) : ℕ := width (perm β⁻¹ i)

@[simp] theorem moved_one : moved 1 width = width := by ext; simp [moved]

theorem moved_mul (β γ : Braid) : moved (β * γ) width = moved β (moved γ width) := by ext; simp [moved]

theorem offset_moved (h : β • range k = range k) : offset (moved β width) k = offset width k := by
  rw [offset, ← h, smul_strands, sum_image fun _ _ _ _ e => (perm β).injective e]
  simp [moved, offset]

/-- Replaces each peg by a band of pegs. -/
def thicken (width : ℕ → ℕ) : F →* F := lift fun i => around (offset width i) (offset width (i + 1))

theorem thicken_of : thicken width (of i) = around (offset width i) (offset width (i + 1)) := lift_apply_of

theorem thicken_around (h : i ≤ j) : thicken width (around i j) = around (offset width i) (offset width j) := by
  induction h with
  | refl => simp
  | step h ih => rw [around_succ h, map_mul, ih, thicken_of, around_mul_around (offset_mono h) (offset_mono (by omega))]

theorem crossWord_smul_thicken (width : ℕ → ℕ) (i : ℕ) (x : F) :
    braid (crossWord (offset width i) (width (i + 1)) (width i)) • thicken width x =
      thicken (moved (σ i) width) (σ i • x) := by
  have same {k} (h : k ≠ i + 1) : offset (moved (σ i) width) k = offset width k :=
    offset_moved (by ext; simp only [mem_σ_smul, mem_range]; split_ifs <;> omega)
  have mid : offset (moved (σ i) width) (i + 1) = offset width i + width (i + 1) := by simp [offset_succ, same, moved]
  have top : offset (moved (σ i) width) (i + 1 + 1) = offset width i + width (i + 1) + width i := by
    rw [offset_succ, mid]; simp [moved]
  obtain ⟨front, back⟩ := crossWord_smul (offset width i) (width (i + 1)) (width i)
  refine eq_on_F (braid (crossWord (offset width i) (width (i + 1)) (width i)) • thicken width ·)
    (fun x => thicken (moved (σ i) width) (σ i • x)) x fun j => ?_
  rw [σ_smul_of]
  split_ifs with h₁ h₂
  · simp only [h₁, map_mul, map_inv, thicken_of, mid, top, same i.succ_ne_self.symm]
    rw [offset_succ, smul_around_of_forall front]
  · simp only [h₂, thicken_of, mid, same i.succ_ne_self.symm]
    rw [offset_succ (i := i + 1), offset_succ,
      smul_around_of_forall (c := 1) (q := offset width i) (by simpa using back)]
    simp
  · rw [thicken_of, thicken_of, same h₂, same (by omega)]
    refine smul_eq_self_of_disjoint onStrands_crossWord.mem (around_mem_Fr le_rfl le_rfl) ?_
    rcases (by omega : j + 1 ≤ i ∨ i + 1 + 1 ≤ j) with h | h
    · exact .inl (offset_mono h)
    · exact .inr (le_trans (by simp only [offset_succ]; omega) (offset_mono h))

/-- The cable of one letter, given the widths of the bands before it. -/
def cableLetter (width : ℕ → ℕ) (l : ℕ × Bool) : Word :=
  cond l.2 (crossWord (offset width l.1) (width (l.1 + 1)) (width l.1))
    (invRev (crossWord (offset width l.1) (width l.1) (width (l.1 + 1))))

/-- The cable of a word: the strand that starts at `i` becomes a band of `width i` strands. -/
def cableWord (width : ℕ → ℕ) : Word → Word
  | [] => []
  | l :: w => cableLetter (moved (braid w) width) l ++ cableWord width w

/-- **The cable acts on the bands as the braid acts on the pegs.** -/
theorem cableWord_smul_thicken (width : ℕ → ℕ) (w : Word) (x : F) :
    braid (cableWord width w) • thicken width x = thicken (moved (braid w) width) (braid w • x) := by
  induction w with
  | nil => simp [cableWord]
  | cons l w ih =>
    rw [cableWord, braid_append, mul_smul, ih, braid_cons, moved_mul, mul_smul]
    generalize moved (braid w) width = v
    obtain ⟨i, _ | _⟩ := l
    · have := crossWord_smul_thicken (moved (σ i)⁻¹ v) i ((σ i)⁻¹ • braid w • x)
      rw [← moved_mul, mul_inv_cancel, moved_one, smul_inv_smul,
        offset_moved (by ext; simp only [σ_inv_smul_strands, mem_σ_smul, mem_range]; split_ifs <;> omega)] at this
      rw [← this]
      simp [cableLetter, moved]
    · exact crossWord_smul_thicken ..

theorem OnStrands.cableWord (h : OnStrands 0 n w) (width : ℕ → ℕ) :
    OnStrands 0 (offset width n) (cableWord width w) := by
  induction w with
  | nil => exact onStrands_nil
  | cons l w ih =>
    obtain ⟨⟨-, lt⟩, h⟩ := onStrands_cons.1 h
    have := offset_mono (width := moved (braid w) width) (i := l.1 + 1 + 1) lt
    rw [offset_moved (smul_range h.mem), offset_succ, offset_succ] at this
    refine onStrands_append.2 ⟨?_, ih h⟩
    rw [cableLetter]
    cases l.2 <;> simp only [Bool.cond_true, Bool.cond_false, onStrands_invRev] <;>
      exact onStrands_crossWord.mono (Nat.zero_le _) (by omega)

end BraidConjugacy
