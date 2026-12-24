import MappingClasses.Circle.Defs

/-!
# Translation numbers

A *line* is a linearly ordered set with a *shift* `τ`. The examples are the circle with a cusp removed, which is shifted
by the loop around that cusp, and one side of an axis. A map that commutes with the shift moves all points by the same
amount, up to a bounded error. So its translation number does not depend on the point, and the translation numbers of
commuting maps add up.

Section 6.3 parametrizes the line by `ℝ` and takes a limit, as does Mathlib's `CircleDeg1Lift.translationNumber`. Our
lines are countable, and we use only the integer part of such a parameter, which we call a *height*. It turns the usual
rules into linear inequalities.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {α β : Type*} {lt : α → α → Prop} {s : Set α} {τ g h : Perm α} {x y z : α} {θ θ' : ℚ}

/-- `g` maps the set `s` onto itself and keeps its order. -/
structure KeepsLine (lt : α → α → Prop) (s : Set α) (g : Perm α) : Prop where
  mem_iff : ∀ x, g x ∈ s ↔ x ∈ s
  lt_iff : ∀ x ∈ s, ∀ y ∈ s, lt (g x) (g y) ↔ lt x y

/-- The set `s` is linearly ordered by `lt`, and `τ` shifts it upwards without bound. -/
structure IsLine (lt : α → α → Prop) (s : Set α) (τ : Perm α) : Prop where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x ∈ s, ∀ y ∈ s, lt x y ∨ x = y ∨ lt y x
  keeps : KeepsLine lt s τ
  lt_apply : ∀ x ∈ s, lt x (τ x)
  cofinal : ∀ x ∈ s, ∀ y ∈ s, ∃ k : ℤ, lt y ((τ ^ k) x)

/-- `g` is a map of the line that commutes with the shift. -/
structure IsLineMap (lt : α → α → Prop) (s : Set α) (τ g : Perm α) : Prop where
  line : IsLine lt s τ
  keeps : KeepsLine lt s g
  commute : Commute g τ

namespace KeepsLine

theorem mem (hg : KeepsLine lt s g) (hx : x ∈ s) : g x ∈ s := (hg.mem_iff x).2 hx

theorem mul (hg : KeepsLine lt s g) (hh : KeepsLine lt s h) : KeepsLine lt s (g * h) :=
  ⟨fun x => (hg.mem_iff _).trans (hh.mem_iff x),
    fun x hx y hy => (hg.lt_iff _ (hh.mem hx) _ (hh.mem hy)).trans (hh.lt_iff x hx y hy)⟩

theorem inv (hg : KeepsLine lt s g) : KeepsLine lt s g⁻¹ :=
  have mem (x : α) : g⁻¹ x ∈ s ↔ x ∈ s := by simpa using (hg.mem_iff (g⁻¹ x)).symm
  ⟨mem, fun x hx y hy => by simpa using (hg.lt_iff _ ((mem x).2 hx) _ ((mem y).2 hy)).symm⟩

theorem pow (hg : KeepsLine lt s g) : ∀ n : ℕ, KeepsLine lt s (g ^ n)
  | 0 => pow_zero g ▸ ⟨fun _ => .rfl, fun _ _ _ _ => .rfl⟩
  | n + 1 => pow_succ g n ▸ (hg.pow n).mul hg

theorem zpow (hg : KeepsLine lt s g) : ∀ n : ℤ, KeepsLine lt s (g ^ n)
  | (n : ℕ) => zpow_natCast g n ▸ hg.pow n
  | .negSucc n => zpow_negSucc g n ▸ (hg.pow _).inv

end KeepsLine

/-- A height is a weakly increasing function to the integers that the shift raises by one. -/
structure IsLineHeight (lt : α → α → Prop) (s : Set α) (τ : Perm α) (F : α → ℤ) : Prop where
  le : ∀ x ∈ s, ∀ y ∈ s, ¬ lt y x → F x ≤ F y
  shift : ∀ x ∈ s, ∀ k : ℤ, F ((τ ^ k) x) = F x + k

namespace IsLine

theorem asymm (L : IsLine lt s τ) (h : lt x y) : ¬ lt y x := fun h' => L.irrefl x (L.trans h h')

theorem lt_or_lt (L : IsLine lt s τ) (h : lt x z) (hx : x ∈ s) (hy : y ∈ s) : lt x y ∨ lt y z :=
  (L.total x hx y hy).imp_right fun k => k.elim (· ▸ h) (L.trans · h)

theorem zpow_lt_iff (L : IsLine lt s τ) (hx : x ∈ s) {i j : ℤ} : lt ((τ ^ i) x) ((τ ^ j) x) ↔ i < j := by
  have step (i : ℤ) : lt ((τ ^ i) x) ((τ ^ (i + 1)) x) := by
    rw [add_comm, zpow_add, zpow_one]
    exact L.lt_apply _ ((L.keeps.zpow i).mem hx)
  have : IsTrans α lt := ⟨fun _ _ _ => L.trans⟩
  have up := Int.rel_of_forall_rel_succ_of_lt lt (f := fun i => (τ ^ i) x) step
  refine ⟨fun h => ?_, (up ·)⟩
  obtain k | rfl | k := lt_trichotomy i j
  exacts [k, absurd h (L.irrefl _), absurd h (L.asymm (up k))]

/-- Every point lies between two consecutive points of a given orbit of the shift. -/
theorem exists_floor (L : IsLine lt s τ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ k : ℤ, ¬ lt y ((τ ^ k) x) ∧ lt y ((τ ^ (k + 1)) x) := by
  obtain ⟨j, above⟩ := L.cofinal x hx y hy
  obtain ⟨i, below⟩ := L.cofinal y hy x hx
  replace below : lt ((τ ^ (-i)) x) y := by
    simpa using ((L.keeps.zpow (-i)).lt_iff _ hx _ ((L.keeps.zpow i).mem hy)).2 below
  obtain ⟨k, first, least⟩ := Int.exists_least_of_bdd (P := fun k => lt y ((τ ^ k) x))
    ⟨-i, fun _ h => ((L.zpow_lt_iff hx).1 (L.trans below h)).le⟩ ⟨j, above⟩
  exact ⟨k - 1, fun h => (least _ h).not_gt (sub_one_lt k), by rwa [sub_add_cancel]⟩

theorem exists_height (L : IsLine lt s τ) (hx : x ∈ s) : ∃ F, IsLineHeight lt s τ F := by
  have floor (y : α) (hy : y ∈ s) : ∃ k : ℤ, ∀ j : ℤ, lt y ((τ ^ j) x) ↔ k < j := by
    obtain ⟨k, h₁, h₂⟩ := L.exists_floor hx hy
    refine ⟨k, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (L.zpow_lt_iff hx).1 ((L.lt_or_lt h hy ((L.keeps.zpow k).mem hx)).resolve_left h₁)
    · exact (L.lt_or_lt h₂ hy ((L.keeps.zpow j).mem hx)).resolve_right (by rw [L.zpow_lt_iff hx]; omega)
  choose! F hF using floor
  refine ⟨F, fun y hy z hz le => ?_, fun y hy k => ?_⟩
  · have := (hF y hy _).1 ((L.lt_or_lt ((hF z hz (F z + 1)).2 (by omega)) hz hy).resolve_left le)
    omega
  · have same (j : ℤ) : F ((τ ^ k) y) < k + j ↔ F y < j := by
      rw [← hF y hy, ← hF _ ((L.keeps.zpow k).mem hy), zpow_add]
      exact (L.keeps.zpow k).lt_iff _ hy _ ((L.keeps.zpow j).mem hx)
    have := same (F y)
    have := same (F y + 1)
    omega

theorem isLineMap (L : IsLine lt s τ) : IsLineMap lt s τ τ := ⟨L, L.keeps, .refl τ⟩

/-- A positive power of the shift is a shift. -/
theorem pow (L : IsLine lt s τ) {n : ℕ} (pos : 0 < n) : IsLine lt s (τ ^ n) where
  __ := L
  keeps := L.keeps.pow n
  lt_apply x hx := by simpa using (L.zpow_lt_iff hx (i := 0) (j := n)).2 (by omega)
  cofinal x hx y hy := by
    obtain ⟨k, h⟩ := L.cofinal x hx y hy
    refine ⟨(k.toNat + 1 : ℕ), L.trans h ?_⟩
    rw [zpow_natCast, ← pow_mul, ← zpow_natCast, L.zpow_lt_iff hx]
    have := Nat.le_mul_of_pos_left (k.toNat + 1) pos
    omega

end IsLine

theorem Translates.pow (t : Translates lt τ g x θ) (n : ℕ) : Translates lt τ (g ^ n) x (n * θ) := fun m k => by
  rw [← pow_mul, show m * (n * θ) = (n * m : ℕ) * θ by push_cast; ring]
  exact t _ k

/-- An orbit has at most one translation number. -/
theorem Translates.unique (asymm : ∀ {x y}, lt x y → ¬ lt y x) (t : Translates lt τ g x θ)
    (t' : Translates lt τ g x θ') : θ = θ' := by
  have le {θ θ' : ℚ} (t : Translates lt τ g x θ) (t' : Translates lt τ g x θ') : θ' ≤ θ := le_of_not_gt fun h => by
    obtain ⟨n, gap⟩ := exists_lt_nsmul (sub_pos.2 h) 1
    rw [nsmul_eq_mul] at gap
    have := Int.floor_le (n * θ)
    exact asymm ((t n (⌊n * θ⌋ + 1)).2 (by push_cast; exact Int.lt_floor_add_one _))
      ((t' n _).1 (by push_cast; linarith))
  exact (le t' t).antisymm (le t t')

namespace IsLineMap

variable {F : α → ℤ}

theorem mul (hg : IsLineMap lt s τ g) (hh : IsLineMap lt s τ h) : IsLineMap lt s τ (g * h) :=
  ⟨hg.line, hg.keeps.mul hh.keeps, hg.commute.mul_left hh.commute⟩

theorem inv (hg : IsLineMap lt s τ g) : IsLineMap lt s τ g⁻¹ := ⟨hg.line, hg.keeps.inv, hg.commute.inv_left⟩

theorem zpow (hg : IsLineMap lt s τ g) (n : ℤ) : IsLineMap lt s τ (g ^ n) :=
  ⟨hg.line, hg.keeps.zpow n, hg.commute.zpow_left n⟩

theorem pow (hg : IsLineMap lt s τ g) (n : ℕ) : IsLineMap lt s τ (g ^ n) := zpow_natCast g n ▸ hg.zpow n

/-- All points move by the same amount, to within one. -/
theorem height_sub_le (hg : IsLineMap lt s τ g) (hF : IsLineHeight lt s τ F) (hx : x ∈ s) (hy : y ∈ s) :
    (F (g x) - F x : ℚ) ≤ F (g y) - F y + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = F x - F y + 1 := ⟨_, rfl⟩
  have mem := (hg.line.keeps.zpow k).mem hy
  have le : ¬ lt ((τ ^ k) y) x := fun h => by
    have := hF.le _ mem x hx (hg.line.asymm h)
    rw [hF.shift y hy] at this
    omega
  have := hF.le _ (hg.keeps.mem hx) _ (hg.keeps.mem mem) (by rwa [hg.keeps.lt_iff _ mem _ hx])
  rw [← Perm.mul_apply, (hg.commute.zpow_right k).eq, Perm.mul_apply, hF.shift _ (hg.keeps.mem hy)] at this
  exact_mod_cast (by omega : F (g x) - F x ≤ F (g y) - F y + 1)

/-- Of two commuting maps, the one that starts behind stays behind. -/
theorem not_lt_pow (hg : IsLineMap lt s τ g) (hh : IsLineMap lt s τ h) (comm : Commute g h) (hx : x ∈ s)
    (le : ¬ lt (g x) (h x)) (n : ℕ) : ¬ lt ((g ^ n) x) ((h ^ n) x) := by
  induction n with
  | zero => simpa using hg.line.irrefl x
  | succ n ih =>
    intro k
    obtain k | k := hg.line.lt_or_lt k ((hg.pow _).keeps.mem hx) ((hg.mul (hh.pow n)).keeps.mem hx)
    · rw [pow_succ'] at k
      exact ih ((hg.keeps.lt_iff _ ((hg.pow n).keeps.mem hx) _ ((hh.pow n).keeps.mem hx)).1 k)
    · rw [pow_succ, (comm.pow_right n).eq] at k
      exact le (((hh.pow n).keeps.lt_iff _ (hg.keeps.mem hx) _ (hh.keeps.mem hx)).1 k)

/-- The height of the orbit stays within a bounded distance of `n * θ`. -/
private def Tracks (F : α → ℤ) (g : Perm α) (x : α) (θ : ℚ) : Prop :=
  ∃ C : ℚ, ∀ n : ℕ, n * θ - C ≤ F ((g ^ n) x) ∧ F ((g ^ n) x) ≤ n * θ + C

private theorem tracks_of_bounded (hg : IsLineMap lt s τ g) (hF : IsLineHeight lt s τ F) (hx : x ∈ s) (C : ℚ)
    (bounded : ∀ (n : ℕ) (k : ℤ), (k + C < n * θ → lt ((τ ^ k) x) ((g ^ n) x)) ∧
      (n * θ + C < k → lt ((g ^ n) x) ((τ ^ k) x))) : Tracks F g x θ := by
  refine ⟨C + 2 + |(F x : ℚ)|, fun n => ?_⟩
  have near (q : ℚ) : ∃ k : ℤ, k ≤ q ∧ q < k + 1 := ⟨⌊q⌋, Int.floor_le q, Int.lt_floor_add_one q⟩
  obtain ⟨i, i₁, i₂⟩ := near (n * θ - C - 1)
  obtain ⟨j, j₁, j₂⟩ := near (n * θ + C + 1)
  have mem := (hg.pow n).keeps.mem hx
  have lo := hF.le _ ((hg.line.keeps.zpow i).mem hx) _ mem (hg.line.asymm ((bounded n i).1 (by linarith)))
  have hi := hF.le _ mem _ ((hg.line.keeps.zpow j).mem hx) (hg.line.asymm ((bounded n j).2 (by linarith)))
  rw [hF.shift x hx, ← Int.cast_le (R := ℚ), Int.cast_add] at lo hi
  constructor <;> linarith [le_abs_self (F x : ℚ), neg_abs_le (F x : ℚ)]

private theorem tracks (hg : IsLineMap lt s τ g) (hF : IsLineHeight lt s τ F) (hx : x ∈ s) (t : Translates lt τ g x θ) :
    Tracks F g x θ :=
  tracks_of_bounded hg hF hx 0 fun n k => by simpa only [add_zero] using t n k

private theorem translates_of_tracks (hg : IsLineMap lt s τ g) (hF : IsLineHeight lt s τ F) (hx : x ∈ s) (hy : y ∈ s)
    (t : Tracks F g x θ) : Translates lt τ g y θ := by
  obtain ⟨C, t⟩ := t
  intro n k
  have shift := hg.line.isLineMap.zpow k
  have comm := (hg.pow n).commute.zpow_right k
  have mem (m : ℕ) := ((hg.pow n).pow m).keeps.mem hy
  have mem' (m : ℕ) := (shift.pow m).keeps.mem hy
  constructor <;> intro gap <;> by_contra le
  · obtain ⟨m, big⟩ := exists_lt_nsmul (sub_pos.2 gap) (C + F x + 1)
    have := hF.le _ (mem m) _ (mem' m) (shift.not_lt_pow (hg.pow n) comm.symm hy le m)
    rw [← pow_mul, ← zpow_natCast (τ ^ k), ← zpow_mul, hF.shift y hy, ← Int.cast_le (R := ℚ)] at this
    have bound := (t (n * m)).1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, nsmul_eq_mul] at this bound big
    linarith [(hg.pow (n * m)).height_sub_le hF hx hy]
  · obtain ⟨m, big⟩ := exists_lt_nsmul (sub_pos.2 gap) (C - F x + 1)
    have := hF.le _ (mem' m) _ (mem m) ((hg.pow n).not_lt_pow shift comm hy le m)
    rw [← pow_mul, ← zpow_natCast (τ ^ k), ← zpow_mul, hF.shift y hy, ← Int.cast_le (R := ℚ)] at this
    have bound := (t (n * m)).2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, nsmul_eq_mul] at this bound big
    linarith [(hg.pow (n * m)).height_sub_le hF hy hx]

/-- The translation number can be read off any orbit, with any bounded error. -/
theorem translates_of_bounded (hg : IsLineMap lt s τ g) (hx : x ∈ s) (C : ℚ)
    (bounded : ∀ (n : ℕ) (k : ℤ), (k + C < n * θ → lt ((τ ^ k) x) ((g ^ n) x)) ∧
      (n * θ + C < k → lt ((g ^ n) x) ((τ ^ k) x))) (hy : y ∈ s) : Translates lt τ g y θ :=
  let ⟨_, hF⟩ := hg.line.exists_height hx
  translates_of_tracks hg hF hx hy (tracks_of_bounded hg hF hx C bounded)

/-- The translation number does not depend on the point. -/
theorem translates_of_mem (hg : IsLineMap lt s τ g) (hx : x ∈ s) (t : Translates lt τ g x θ) (hy : y ∈ s) :
    Translates lt τ g y θ :=
  let ⟨_, hF⟩ := hg.line.exists_height hx
  translates_of_tracks hg hF hx hy (tracks hg hF hx t)

/-- A map that moves one point weakly up and another weakly down has translation number zero. -/
theorem translates_zero (hg : IsLineMap lt s τ g) (hx : x ∈ s) (hy : y ∈ s) (up : ¬ lt (g x) x) (down : ¬ lt y (g y)) :
    Translates lt τ g x 0 := by
  obtain ⟨F, hF⟩ := hg.line.exists_height hx
  have one : IsLineMap lt s τ 1 := pow_zero g ▸ hg.pow 0
  refine translates_of_tracks hg hF hx hx ⟨|(F x : ℚ)| + 1, fun n => ?_⟩
  have lo := hF.le x hx _ ((hg.pow n).keeps.mem hx) (by simpa using hg.not_lt_pow one (.one_right g) hx up n)
  have hi := hF.le _ ((hg.pow n).keeps.mem hy) y hy (by simpa using one.not_lt_pow hg (.one_left g) hy down n)
  rw [← Int.cast_le (R := ℚ)] at lo hi
  constructor <;> linarith [le_abs_self (F x : ℚ), neg_abs_le (F x : ℚ), (hg.pow n).height_sub_le hF hx hy]

/-- The translation numbers of commuting maps add up. -/
theorem translates_mul (hg : IsLineMap lt s τ g) (hh : IsLineMap lt s τ h) (comm : Commute g h) (hx : x ∈ s)
    (t : Translates lt τ g x θ) (t' : Translates lt τ h x θ') : Translates lt τ (g * h) x (θ + θ') := by
  obtain ⟨F, hF⟩ := hg.line.exists_height hx
  obtain ⟨C, t⟩ := tracks hg hF hx t
  obtain ⟨C', t'⟩ := tracks hh hF hx t'
  refine translates_of_tracks (hg.mul hh) hF hx hx ⟨C + C' + |(F x : ℚ)| + 1, fun n => ?_⟩
  have mem := (hh.pow n).keeps.mem hx
  rw [comm.mul_pow, Perm.mul_apply]
  constructor
  · linarith [(t n).1, (t' n).1, le_abs_self (F x : ℚ), (hg.pow n).height_sub_le hF hx mem]
  · linarith [(t n).2, (t' n).2, neg_abs_le (F x : ℚ), (hg.pow n).height_sub_le hF mem hx]

theorem translates_inv (hg : IsLineMap lt s τ g) (hx : x ∈ s) (t : Translates lt τ g x θ) :
    Translates lt τ g⁻¹ x (-θ) := by
  intro n k
  have back := ((hg.inv.pow n).mul (hg.line.isLineMap.zpow k)).keeps
  have e₁ : (g⁻¹ ^ n * τ ^ k) ((τ ^ (-k)) x) = (g⁻¹ ^ n) x := by simp
  have e₂ : (g⁻¹ ^ n * τ ^ k) ((g ^ n) x) = (τ ^ k) x := by rw [((hg.inv.pow n).commute.zpow_right k).eq]; simp
  have m₁ := (hg.line.keeps.zpow (-k)).mem hx
  have m₂ := (hg.pow n).keeps.mem hx
  rw [← e₁, ← e₂, back.lt_iff _ m₁ _ m₂, back.lt_iff _ m₂ _ m₁]
  exact ⟨fun h => (t n (-k)).2 (by push_cast; linarith), fun h => (t n (-k)).1 (by push_cast; linarith)⟩

theorem translates_zpow (hg : IsLineMap lt s τ g) (hx : x ∈ s) (t : Translates lt τ g x θ) (n : ℤ) :
    Translates lt τ (g ^ n) x (n * θ) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using t.pow n
  · simpa using (hg.pow n).translates_inv hx (t.pow n)

/-- Composing with `k` shifts adds `k` to the translation number. -/
theorem translates_shift_mul_iff (hg : IsLineMap lt s τ g) (hx : x ∈ s) (k : ℤ) :
    Translates lt τ (τ ^ k * g) x (θ + k) ↔ Translates lt τ g x θ := by
  have L := hg.line
  have one : Translates lt τ τ x 1 := fun n k => by
    rw [← zpow_natCast, L.zpow_lt_iff hx, L.zpow_lt_iff hx, mul_one]
    constructor <;> intro h <;> exact_mod_cast h
  have key {g : Perm α} {θ : ℚ} (hg : IsLineMap lt s τ g) (k : ℤ) (t : Translates lt τ g x θ) :
      Translates lt τ (τ ^ k * g) x (θ + k) := by
    simpa [add_comm] using (L.isLineMap.zpow k).translates_mul hg (hg.commute.zpow_right k).symm hx
      (L.isLineMap.translates_zpow hx one k) t
  exact ⟨fun t => by simpa using key ((L.isLineMap.zpow k).mul hg) (-k) t, key hg k⟩

theorem translates_pow_iff (hg : IsLineMap lt s τ g) (hx : x ∈ s) {n : ℕ} (pos : 0 < n) :
    Translates lt τ (g ^ n) x (n * θ) ↔ Translates lt τ g x θ := by
  refine ⟨fun t m k => ?_, (·.pow n)⟩
  have shift := hg.line.isLineMap.zpow k
  have comm := (hg.pow m).commute.zpow_right k
  have pos' : (0 : ℚ) < n := by exact_mod_cast pos
  have t := t m (k * n)
  rw [← pow_mul, mul_comm n m, pow_mul, zpow_mul, zpow_natCast] at t
  push_cast at t
  constructor <;> intro gap <;> by_contra le <;> have := mul_lt_mul_of_pos_right gap pos'
  exacts [shift.not_lt_pow (hg.pow m) comm.symm hx le n (t.1 (by linarith)),
    (hg.pow m).not_lt_pow shift comm hx le n (t.2 (by linarith))]

/-- If `n` steps of `g` move some point by exactly `k` shifts, then the translation number is `k / n`. -/
theorem translates_of_pow_apply (hg : IsLineMap lt s τ g) (hx : x ∈ s) {n : ℕ} (pos : 0 < n) {k : ℤ}
    (eq : (g ^ n) x = (τ ^ k) x) : Translates lt τ g x (k / n) := by
  have ne : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have fixed : (τ ^ (-k) * g ^ n) x = x := by simp [eq]
  rw [← hg.translates_pow_iff hx pos, ← (hg.pow n).translates_shift_mul_iff hx (-k), mul_div_cancel₀ _ ne, Int.cast_neg,
    add_neg_cancel]
  exact ((hg.line.isLineMap.zpow _).mul (hg.pow n)).translates_zero hx hx (by rw [fixed]; exact hg.line.irrefl x)
    (by rw [fixed]; exact hg.line.irrefl x)

end IsLineMap

/-! ## Changing the line -/

private theorem map_pow_apply {g' : Perm β} {c : α → β} (gs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, c (g x) = g' (c x))
    (hx : x ∈ s) (n : ℕ) : (g ^ n) x ∈ s ∧ c ((g ^ n) x) = (g' ^ n) (c x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih => simp only [pow_succ', Perm.mul_apply, gs _ ih.1, hg _ ih.1, ih.2, and_self]

private theorem map_zpow_apply {τ' : Perm β} {c : α → β} (τs : ∀ x, τ x ∈ s ↔ x ∈ s) (hτ : ∀ x ∈ s, c (τ x) = τ' (c x))
    (hx : x ∈ s) (k : ℤ) : (τ ^ k) x ∈ s ∧ c ((τ ^ k) x) = (τ' ^ k) (c x) := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using map_pow_apply (fun x => (τs x).2) hτ hx n
  · have mem (x : α) (hx : x ∈ s) : τ⁻¹ x ∈ s := (τs _).1 (by simpa using hx)
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    exact map_pow_apply mem (fun x hx => τ'.injective (by simpa using (hτ _ (mem x hx)).symm)) hx n

/-- A translation number can be pulled back along any equivariant map that reflects the order on an invariant set. -/
theorem Translates.comap {lt' : β → β → Prop} {τ' g' : Perm β} {c : α → β} (t : Translates lt' τ' g' (c x) θ)
    (hx : x ∈ s) (τs : ∀ x, τ x ∈ s ↔ x ∈ s) (gs : ∀ x ∈ s, g x ∈ s) (hτ : ∀ x ∈ s, c (τ x) = τ' (c x))
    (hg : ∀ x ∈ s, c (g x) = g' (c x)) (reflects : ∀ x ∈ s, ∀ y ∈ s, lt' (c x) (c y) → lt x y) :
    Translates lt τ g x θ := fun n k => by
  obtain ⟨m₁, e₁⟩ := map_zpow_apply τs hτ hx k
  obtain ⟨m₂, e₂⟩ := map_pow_apply gs hg hx n
  have t := t n k
  rw [← e₁, ← e₂] at t
  exact ⟨fun h => reflects _ m₁ _ m₂ (t.1 h), fun h => reflects _ m₂ _ m₁ (t.2 h)⟩

/-- It can be pushed forward along such a map, too. -/
theorem Translates.map {lt' : β → β → Prop} {s' : Set β} {τ' g' : Perm β} {c : α → β} (t : Translates lt τ g x θ)
    (L : IsLineMap lt s τ g) (L' : IsLineMap lt' s' τ' g') (hx : x ∈ s) (hx' : c x ∈ s')
    (hτ : ∀ x ∈ s, c (τ x) = τ' (c x)) (hg : ∀ x ∈ s, c (g x) = g' (c x))
    (reflects : ∀ x ∈ s, ∀ y ∈ s, lt' (c x) (c y) → lt x y) : Translates lt' τ' g' (c x) θ := by
  have shift := map_zpow_apply L.line.keeps.mem_iff hτ hx
  refine L'.translates_of_bounded hx' 1 (fun n k => ?_) hx'
  obtain ⟨mem, eq⟩ := map_pow_apply (fun _ => L.keeps.mem) hg hx n
  have between {i j : ℤ} (h : i < j) :=
    L'.line.lt_or_lt ((L'.line.zpow_lt_iff hx').2 h) ((L'.line.keeps.zpow i).mem hx') ((L'.pow n).keeps.mem hx')
  refine ⟨fun h => (between (lt_add_one k)).resolve_right fun h' => ?_,
    fun h => (between (show k - 1 < k by omega)).resolve_left fun h' => ?_⟩ <;> rw [← eq, ← (shift _).2] at h'
  exacts [L.line.asymm (reflects _ mem _ (shift _).1 h') ((t n _).1 (by push_cast; linarith)),
    L.line.asymm (reflects _ (shift _).1 _ mem h') ((t n _).2 (by push_cast; linarith))]

end MappingClasses
