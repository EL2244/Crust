import BraidConjugacy.Braids.CompareFrames
import BraidConjugacy.Braids.Cable
import BraidConjugacy.Loops.Invariance

/-!
# The braid formed by the tubes

A braid that takes tubes to tubes acts on the loops outside them. If each tube is shrunk to a peg, this is the action of
the *tubular braid*, which is found by keeping one strand from each tube. Conversely, a braid of the tubes is turned
into a braid of all the strands by cabling. This is the paper's Fact 18.1(b).
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup hiding map_one map_mul map_inv
open Finset Frame

variable {n c i j k lo hi : ℕ} {C S : Finset ℕ} {T T' T'' : Frame} {φ ψ β γ : Braid} {x : F}

/-! ## Numbering the blocks -/

/-- The cut with number `j`, counted from the left. -/
def cutAt (C : Finset ℕ) (j : ℕ) : ℕ := (C.filter (rankIn C · ≤ j)).sup id

/-- The number of pegs in block `j`. -/
def width (C : Finset ℕ) (j : ℕ) : ℕ := cutAt C (j + 1) - cutAt C j

theorem cutAt_mono (h : i ≤ j) : cutAt C i ≤ cutAt C j :=
  sup_mono fun _ k => mem_filter.2 ((mem_filter.1 k).imp_right (·.trans h))

theorem cutAt_rankIn (h : c ∈ C) : cutAt C (rankIn C c) = c :=
  le_antisymm (Finset.sup_le fun _ k => le_of_not_gt fun lt => not_lt_of_ge (mem_filter.1 k).2 (rankIn_lt_rankIn h lt))
    (le_sup (f := id) (mem_filter.2 ⟨h, le_rfl⟩))

theorem offset_width (h : 0 ∈ C) (j : ℕ) : offset (width C) j = cutAt C j := by
  induction j with
  | zero => simpa [offset, rankIn_zero] using (cutAt_rankIn h).symm
  | succ j ih => rw [offset_succ, ih, width, Nat.add_sub_cancel' (cutAt_mono j.le_succ)]

theorem cutAt_last (hT : T.Valid n) (h : #T.2 - 1 ≤ j) : cutAt T.2 j = n :=
  le_antisymm (Finset.sup_le fun c k => hT.le_last c (mem_filter.1 k).1)
    (le_sup (f := id) (mem_filter.2 ⟨hT.last_mem, by have := rankIn_lt_card hT.last_mem; omega⟩))

theorem isBlock_cutAt (h : j < #C - 1) : IsBlock C (cutAt C j) (cutAt C (j + 1)) := by
  obtain ⟨hi, b, e⟩ := exists_rankIn_eq (S := C) (k := j + 1) (by omega)
  obtain ⟨lo, a, rfl⟩ := exists_rankIn_eq (S := C) (k := j) (by omega)
  rw [← e, cutAt_rankIn a, cutAt_rankIn b]
  refine ⟨lt_of_not_ge fun k => by have := rankIn_mono (S := C) k; omega, a, b, fun c hc => ?_⟩
  have := rankIn_lt_rankIn (j := c) a
  have := rankIn_lt_rankIn (j := hi) hc
  omega

theorem exists_cutAt (h : IsBlock C lo hi) : ∃ j < #C - 1, lo = cutAt C j ∧ hi = cutAt C (j + 1) := by
  have lt : rankIn C lo < #C - 1 := by have := rankIn_lt_rankIn h.lo_mem h.lt; have := rankIn_lt_card h.hi_mem; omega
  have := h.eq_or_disjoint (isBlock_cutAt lt)
  have := (isBlock_cutAt lt).lt
  have := h.lt
  have := cutAt_rankIn h.lo_mem
  exact ⟨_, lt, by omega⟩

/-- The strands of tube number `j`. -/
def tube (T : Frame) (j : ℕ) : Finset ℕ := braid T.1 • Ico (cutAt T.2 j) (cutAt T.2 (j + 1))

theorem mem_tubes_iff {A : Finset ℕ} : A ∈ T.tubes ↔ ∃ j < #T.2 - 1, tube T j = A := mem_tubes.trans
  ⟨fun ⟨_, _, b, e⟩ => let ⟨j, lt, e₁, e₂⟩ := exists_cutAt b; ⟨j, lt, by rw [← e, e₁, e₂, tube]⟩,
    fun ⟨_, lt, e⟩ => ⟨_, _, isBlock_cutAt lt, e⟩⟩

theorem tube_inj (hi : i < #T.2 - 1) (hj : j < #T.2 - 1) (e : tube T i = tube T j) : i = j := by
  have := block_eq (isBlock_cutAt hi) (isBlock_cutAt hj) e
  have := (isBlock_cutAt hi).lt
  have := @cutAt_mono (i + 1) j T.2
  have := @cutAt_mono (j + 1) i T.2
  omega

theorem card_tube (T : Frame) (j : ℕ) : #(tube T j) = width T.2 j := by
  rw [tube, card_smul_strands, Nat.card_Ico, width]

/-! ## The loops outside the tubes -/

/-- Keeping one peg from each block undoes thickening the pegs to blocks. -/
theorem keep_thicken (zero : 0 ∈ C) (one : ∀ lo hi, IsBlock C lo hi → #(Ico lo hi ∩ S) = 1) (hx : x ∈ Fr 0 (#C - 1)) :
    keep S (thicken (width C) x) = x := by
  have keep_around (c : ℕ) : keep S (around 0 c) = around 0 (rankIn S c) := by
    induction c with
    | zero => simp [around_self, rankIn_zero]
    | succ c ih => by_cases h : c ∈ S <;> simp [around_succ, ih, rankIn_succ, keep_of, h]
  have rank (j : ℕ) (h : j ≤ #C - 1) : rankIn S (cutAt C j) = j := by
    induction j with
    | zero => rw [← offset_width zero]; exact rankIn_zero
    | succ j ih =>
      have := sum_range_add_sum_Ico (fun i => if i ∈ S then 1 else 0) (cutAt_mono (C := C) j.le_succ)
      simp only [← card_filter] at this
      rw [rankIn_eq_card, ← this, ← rankIn_eq_card, ih (by omega), filter_mem_eq_inter, one _ _ (isBlock_cutAt h)]
  refine eq_on_Fr (fun x => keep S (thicken (width C) x)) id hx fun j _ hj => ?_
  rw [← inv_mul_eq_of_eq_mul (around_succ (Nat.zero_le j))]
  simp only [map_mul, map_inv, thicken_around (Nat.zero_le _), show offset (width C) 0 = 0 from rfl, keep_around, id]
  rw [offset_width zero, offset_width zero, rank j hj.le, rank (j + 1) hj]

/-- Read a loop up to a moment at which it passes between the pegs `k - 1` and `k`. If all swaps within blocks fix the
loop, then it can leave the row of pegs only at a cut. -/
theorem exists_thicken_eq (hT : T.Valid n) (hx : x ∈ Fr 0 n) (hk : k ≤ n)
    (fixed : ∀ i < n, i + 1 ∉ T.2 → σ i • (around 0 k * x) = around 0 k * x) :
    around 0 k * x ∈ (Fr 0 (#T.2 - 1)).map (thicken (width T.2)) := by
  have cut {c : ℕ} (h : c ∈ T.2) : around 0 c ∈ (Fr 0 (#T.2 - 1)).map (thicken (width T.2)) :=
    ⟨around 0 (rankIn T.2 c), around_mem_Fr le_rfl (by have := rankIn_lt_card h; omega), by
      rw [thicken_around (Nat.zero_le _), offset_width hT.zero_mem (rankIn _ c), cutAt_rankIn h]; rfl⟩
  have cut_fixed {c i : ℕ} (h : c ∈ T.2) (hi : i + 1 ∉ T.2) : σ i • around 0 c = around 0 c :=
    σ_smul_around (by omega) fun e => hi (e ▸ h)
  have within {k : ℕ} {x : F} (hk : k ≤ n) (no : k ∉ T.2)
      (fixed : ∀ i < n, i + 1 ∉ T.2 → σ i • (around 0 k * x) = around 0 k * x) : 0 < dir x ∧ dir x / 2 = k := by
    obtain _ | i := k
    · exact absurd hT.zero_mem no
    have e := fixed i hk no
    rw [around_succ (Nat.zero_le i), mul_assoc, smul_mul', σ_smul_around (by omega) (by omega), mul_right_inj] at e
    have table := dir_σ_smul i (of i * x)
    rw [e, inv_mul_cancel_left] at table
    have := dir_of_mul i x
    omega
  induction x using letter_induction generalizing k with
  | one => simpa using cut (Classical.byContradiction fun no => by simpa using (within hk no fixed).1)
  | cons l x reduced ih =>
    rw [mem_Fr_iff, toWord_letter_mul reduced, List.forall_mem_cons, ← mem_Fr_iff] at hx
    have first := dir_letter_mul.2 reduced
    obtain ⟨k', hk', le, e⟩ : ∃ k' ≤ n, side l / 2 ≤ n ∧ around 0 (side l / 2) * mk [l] = around 0 k' := by
      obtain ⟨i, _ | _⟩ := l
      · rw [side_false, show (2 * i + 2) / 2 = i + 1 by omega]
        exact ⟨i, hx.1.2.le, hx.1.2, mul_inv_eq_of_eq_mul (around_succ (Nat.zero_le i))⟩
      · rw [side_true, show (2 * i + 1) / 2 = i by omega]
        exact ⟨i + 1, hx.1.2, hx.1.2.le, (around_succ (Nat.zero_le i)).symm⟩
    replace ih := ih hx.2 hk'
    rw [← e, mul_assoc, ← first] at ih
    rw [← first] at le
    generalize mk [l] * x = y at ih fixed le
    by_cases mem : k ∈ T.2
    swap
    · obtain ⟨-, rfl⟩ := within hk mem fixed
      exact ih fixed
    have fixed (i : ℕ) (lt : i < n) (no : i + 1 ∉ T.2) : σ i • y = y := by
      simpa only [smul_mul', cut_fixed mem no, mul_right_inj] using fixed i lt no
    have next : dir y / 2 ∈ T.2 := Classical.byContradiction fun no => by
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero fun k : dir y / 2 = 0 => no (k ▸ hT.zero_mem)
      have table := dir_σ_smul i y
      rw [fixed i (by omega) (by rwa [hi] at no)] at table
      omega
    simpa [mul_assoc] using mul_mem (mul_mem (cut mem) (inv_mem (cut next)))
      (ih fun i lt no => by rw [smul_mul', cut_fixed next no, fixed i lt no])

/-- The loop outside the tubes that goes among them as `x` goes among the pegs. -/
def outside (T : Frame) (x : F) : F := braid T.1 • thicken (width T.2) x

theorem outside_around (hT : T.Valid n) (j : ℕ) : outside T (around 0 j) = braid T.1 • around 0 (cutAt T.2 j) := by
  rw [outside, thicken_around (Nat.zero_le _), offset_width hT.zero_mem j]; rfl

theorem mem_inside_iff (hT : T.Valid n) (hφ : φ ∈ Br 0 n) :
    φ ∈ T.inside n ↔ ∀ x ∈ Fr 0 (#T.2 - 1), φ • outside T x = outside T x := by
  refine mem_inside.trans ⟨fun h x hx => ?_, fun h => ⟨hφ, fun c hc => ?_⟩⟩
  · refine eq_on_Fr (φ • outside T ·) (outside T) hx (fun j _ hj => ?_) (by simp [outside, smul_mul'])
      (by simp [outside, smul_mul'])
    have b := isBlock_cutAt hj
    simp only [outside, thicken_of, offset_width hT.zero_mem]
    rw [← inv_mul_eq_of_eq_mul (around_mul_around (Nat.zero_le _) b.lt.le).symm]
    simp only [smul_mul', smul_inv', h.2 _ b.lo_mem, h.2 _ b.hi_mem]
  · simpa only [outside_around hT, cutAt_rankIn hc] using
      h (around 0 (rankIn T.2 c)) (around_mem_Fr le_rfl (by have := rankIn_lt_card hc; omega))

theorem first_pegs (hT : T.Valid n) (b : IsBlock T.2 lo hi) : Ico lo hi ∩ T.2.erase n = {lo} := by
  have := hT.le_last hi b.hi_mem
  have := b.lt
  ext c
  simp only [mem_inter, mem_Ico, mem_erase, mem_singleton]
  exact ⟨fun h => by have := b.no_cut c h.2.2; omega, fun e => ⟨by omega, by omega, e ▸ b.lo_mem⟩⟩

theorem keep_first_pegs (hT : T.Valid n) (hx : x ∈ Fr 0 (#T.2 - 1)) : keep (T.2.erase n) (thicken (width T.2) x) = x :=
  keep_thicken hT.zero_mem (fun lo _ b => card_eq_one.2 ⟨lo, first_pegs hT b⟩) hx

/-! ## Tubular braids -/

/-- The braid `φ` takes the tubes of `T` to those of `T'`, and the tubes form the braid `β`. -/
structure Induces (T T' : Frame) (φ β : Braid) : Prop where
  card : #T'.2 = #T.2
  mem : β ∈ Br 0 (#T.2 - 1)
  smul : ∀ x ∈ Fr 0 (#T.2 - 1), φ • outside T x = outside T' (β • x)

theorem Induces.mul (h : Induces T' T'' φ β) (h' : Induces T T' ψ γ) : Induces T T'' (φ * ψ) (β * γ) :=
  ⟨h.card.trans h'.card, mul_mem (h'.card ▸ h.mem) h'.mem, fun x hx => by
    rw [mul_smul, h'.smul x hx, h.smul _ (h'.card ▸ smul_mem_Fr h'.mem hx), mul_smul]⟩

theorem Induces.inv (h : Induces T T' φ β) : Induces T' T φ⁻¹ β⁻¹ :=
  ⟨h.card.symm, h.card ▸ inv_mem h.mem, fun x hx => by
    rw [inv_smul_eq_iff, h.smul _ (smul_mem_Fr (inv_mem h.mem) (h.card ▸ hx)), smul_inv_smul]⟩

theorem Induces.zpow (h : Induces T T φ β) (k : ℤ) : Induces T T (φ ^ k) (β ^ k) := by
  have nat (k : ℕ) : Induces T T (φ ^ k) (β ^ k) := by
    induction k with
    | zero => exact ⟨rfl, pow_mem h.mem 0, by simp⟩
    | succ k ih => simpa only [pow_succ] using ih.mul h
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [by simpa using nat k, by simpa using (nat k).inv]

theorem Induces.unique (hT' : T'.Valid n) (h : Induces T T' φ β) (h' : Induces T T' φ γ) : β = γ :=
  Br.ext h.mem h'.mem fun i h₁ h₂ => by
    have x := of_mem_Fr h₁ h₂
    have := congrArg (keep (T'.2.erase n)) (MulAction.injective (braid T'.1) ((h.smul _ x).symm.trans (h'.smul _ x)))
    rwa [keep_first_pegs hT' (h.card ▸ smul_mem_Fr h.mem x),
      keep_first_pegs hT' (h.card ▸ smul_mem_Fr h'.mem x)] at this

theorem induces_one_iff (hT : T.Valid n) (hφ : φ ∈ Br 0 n) : Induces T T φ 1 ↔ φ ∈ T.inside n := by
  rw [mem_inside_iff hT hφ]
  exact ⟨fun h => by simpa using h.smul, fun h => ⟨rfl, one_mem _, by simpa using h⟩⟩

theorem thicken_mem (hT : T.Valid n) (hx : x ∈ Fr 0 (#T.2 - 1)) : thicken (width T.2) x ∈ Fr 0 n :=
  Fr_le (H := (Fr 0 n).comap (thicken (width T.2))) (fun j _ hj => by
    rw [Subgroup.mem_comap, thicken_of, offset_width hT.zero_mem (j + 1)]
    exact around_mem_Fr (Nat.zero_le _) (hT.le_last _ (isBlock_cutAt hj).hi_mem)) hx

theorem induces_fullTwist (hT : T.Valid n) : Induces T T (fullTwist n) (fullTwist (#T.2 - 1)) := by
  refine ⟨rfl, fullTwist_mem _, fun x hx => ?_⟩
  have all : outside T (around 0 (#T.2 - 1)) = around 0 n := by
    rw [outside_around hT, cutAt_last hT le_rfl, smul_around hT.onStrands.mem le_rfl le_rfl]
  rw [fullTwist_smul hx, outside, fullTwist_smul (smul_mem_Fr hT.onStrands.mem (thicken_mem hT hx)), ← all]
  simp only [outside, map_mul, map_inv, smul_mul', smul_inv']

/-- The tubular braid is formed by the first strand of each tube. -/
theorem induces_delete (hT : T.Valid n) (hT' : T'.Valid n) (card : #T'.2 = #T.2) (h : MapsTubes n φ T T') :
    Induces T T' φ (delete (T.2.erase n) ((braid T'.1)⁻¹ * φ * braid T.1)) := by
  refine ⟨card, card_erase_of_mem hT.last_mem ▸ delete_mem _ _, fun x hx => ?_⟩
  have mem := mul_mem (mul_mem (inv_mem hT'.onStrands.mem) h.mem) hT.onStrands.mem
  obtain ⟨y, hy, e⟩ := exists_thicken_eq hT' (smul_mem_Fr mem (thicken_mem hT hx)) (Nat.zero_le n) fun i lt no => by
    have p := (mapsTubes_iff.1 h).2.2 _ (hT'.inside_le_iff.1 le_rfl i lt no)
    simpa [outside, mul_smul, around_self] using congrArg (((braid T'.1)⁻¹ * φ) • ·) ((mem_inside_iff hT p.1).1 p x hx)
  rw [around_self, one_mul] at e
  have := keep_smul (T.2.erase n) ((braid T'.1)⁻¹ * φ * braid T.1) (thicken (width T.2) x)
  rw [← e, keep_first_pegs hT hx, keep_thicken hT'.zero_mem (fun lo hi b => ?_) hy] at this
  · rw [← this, outside, outside, e]
    simp only [mul_smul, smul_inv_smul]
  obtain ⟨lo', hi', b', e⟩ := mem_tubes.1 (h.inv.smul_mem_tubes hT' hT (mem_tubes.2 ⟨lo, hi, b, rfl⟩))
  have e : Ico lo hi = ((braid T'.1)⁻¹ * φ * braid T.1) • Ico lo' hi' := by
    simp only [mul_smul, e, smul_inv_smul, inv_smul_smul]
  rw [e, smul_strands, smul_strands, ← image_inter _ _ (Equiv.injective _), first_pegs hT b']
  simp

/-- The tubular braid says which tube goes where. A peg lies in a tube if the loop around the tube goes around it. -/
theorem Induces.smul_tube (hT : T.Valid n) (hT' : T'.Valid n) (h : Induces T T' φ β) (hj : j < #T.2 - 1) :
    φ • tube T j = tube T' (perm β j) := by
  have moves (γ : Braid) (i : ℕ) (x : F) : keep {i} (γ • x) = 1 ↔ keep {perm γ⁻¹ i} x = 1 := by
    have := keep_smul {perm γ⁻¹ i} γ x
    rw [show γ • ({perm γ⁻¹ i} : Finset ℕ) = {i} by simp [smul_strands]] at this
    rw [this, smul_eq_iff_eq_inv_smul, smul_one]
  have keep_around (i c : ℕ) : keep {i} (around 0 c) = if i < c then of (rankIn {i} i) else 1 := by
    induction c with
    | zero => simp [around_self]
    | succ c ih =>
      simp only [around_succ (Nat.zero_le c), map_mul, ih, keep_of, mem_singleton]
      split_ifs <;> first | omega | simp [*]
  have mem {T : Frame} (hT : T.Valid n) (i j : ℕ) : i ∈ tube T j ↔ ¬ keep {i} (outside T (of j)) = 1 := by
    have le := cutAt_mono (C := T.2) j.le_succ
    rw [tube, mem_smul_strands, outside, moves, thicken_of, offset_width hT.zero_mem, offset_width hT.zero_mem,
      ← inv_mul_eq_of_eq_mul (around_mul_around (Nat.zero_le _) le).symm, map_mul, map_inv (keep _),
      keep_around, keep_around, mem_Ico]
    generalize perm (braid T.1)⁻¹ i = i
    split_ifs <;> simp at * <;> omega
  obtain ⟨c, e⟩ := encircles_iff.1 ((encircles_of j).smul β)
  ext i
  rw [mem_smul_strands, mem hT, ← moves, h.smul _ (of_mem_Fr (Nat.zero_le j) hj), e, mem hT']
  simp only [outside, map_mul, map_inv, smul_mul', smul_inv', mul_inv_eq_one, mul_eq_left]

/-- Cabling gives a braid with any prescribed tubular braid that respects the numbers of strands in the tubes. -/
theorem induces_cable {w : Word} (hT : T.Valid n) (hT' : T'.Valid n) (card : #T'.2 = #T.2)
    (hw : braid w ∈ Br 0 (#T.2 - 1))
    (widths : ∀ j < #T.2 - 1, width T'.2 (perm (braid w) j) = width T.2 j) :
    Induces T T' (braid (T'.1 ++ cableWord (width T.2) w ++ invRev T.1)) (braid w) := by
  have : moved (braid w) (width T.2) = width T'.2 := funext fun j => by
    obtain ⟨j, rfl⟩ := (perm (braid w)).surjective j
    rw [moved, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    obtain lt | le := lt_or_ge j (#T.2 - 1)
    · exact (widths j lt).symm
    · rw [perm_of_outside hw (.inr le), width, width, cutAt_last hT le, cutAt_last hT (by omega),
        cutAt_last hT' (by omega), cutAt_last hT' (by omega)]
  exact ⟨card, hw, fun x _ => by simp only [outside, braid_append, braid_invRev, mul_smul, inv_smul_smul,
    cableWord_smul_thicken, this]⟩

end BraidConjugacy.Rotation
