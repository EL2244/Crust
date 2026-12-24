import LossyFunctions.Permutable.Keys

/-!
# A permuted key computes the permutation, followed by the swap
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography Function

/-! ## Merges give a permutation of strings -/

section
variable {m z : ℕ} {R : ℕ → ℕ → ℕ}

theorem AreMerges.shuffle_unshuffle (h : AreMerges m R) :
    LeftInverse (shuffle R) (unshuffle R : Str m → Str m) := fun y => by
  rw [shuffle, unshuffle, number_ofNumber (h.place_lt (number_lt y) le_rfl), h.source_place (number_lt y), ofNumber_number]

def AreMerges.perm (h : AreMerges m R) : Equiv.Perm (Str m) :=
  Equiv.ofRightInverseOfCardLE le_rfl (shuffle R) (unshuffle R) h.shuffle_unshuffle

end

/-! ## The punctured round -/

variable (S : MidpointSampler) {k m h y i u : ℕ} (G : Str k → Str k × Str k)

theorem isMerge_rule (roots : Fin (2 * k) → Str k) (h : ℕ) : IsMerge (2 ^ h) ((rule S G roots).merge h) :=
  Rule.Sound.isMerge (fun _ _ _ _ => S.climbs _ _ _ _ _) h

theorem areMerges (m : ℕ) (rounds : Forest k) : AreMerges m (merges S G m rounds) := fun _ => isMerge_rule S G _ _

theorem beside_iff_hole : Beside y i u ↔ hole y (2 * i + u % 2) = u := by
  rw [Beside, hole, show (2 * i + u % 2) / 2 = i by omega]
  omega

theorem beside_hole (y t : ℕ) : Beside y (t / 2) (hole y t) := by
  rw [Beside, hole]
  omega

theorem Beside.le (h : Beside y i u) : u ≤ y + 1 := by
  have := Nat.div_le_self y (2 ^ (i + 1))
  unfold Beside at h
  omega

theorem Beside.center_le (h : Beside y i u) : center i u ≤ y + 3 * 2 ^ i := by
  have := Nat.div_mul_le_self y (2 ^ (i + 1))
  rw [mul_two_pow_succ] at this
  refine (Nat.mul_le_mul_right _ (show 2 * u + 1 ≤ 2 * (y / 2 ^ (i + 1)) + 3 by unfold Beside at h; omega)).trans ?_
  rw [add_mul]
  omega

theorem IsMerge.reflectIf {n : ℕ} {R : ℕ → ℕ} (h : IsMerge n R) (inside : ¬ 2 * n ∣ y + 1) :
    ∀ c, IsMerge n (reflectIf c y R)
  | false => h
  | true => h.reflect inside

/-- The punctured round describes the same path, with or without the exchange. -/
theorem merge_puncturedRule (low : h < k) (short : y + 1 < 2 ^ k) (inside : ¬ 2 * 2 ^ h ∣ y + 1) (c : Bool)
    (roots : Fin (2 * k) → Str k) :
    (puncturedRule S G y (punctureRound S G c h y roots)).merge h = reflectIf c y ((rule S G roots).merge h) := by
  refine fill_patched (q := rule S G roots) (y := y) (by rwa [pow_succ'])
    (fun z ne => by simp [reflectIf, reflect, ne, Rule.merge]) fun i lt u a b => ?_
  have tree : 2 * i + u % 2 < 2 * k := by omega
  unfold puncturedRule
  split_ifs with beside
  · have fits := ((isMerge_rule S G roots h).reflectIf inside c).le_self (center i u)
    have := beside.center_le
    have := Nat.pow_le_pow_right Nat.two_pos (show i ≤ k by omega)
    simp only [orZero, dite_eq_left tree, punctureRound, heights, beside_iff_hole.1 beside,
      show (2 * i + u % 2) / 2 = i by omega]
    exact num_bin (by rw [pow_add]; omega)
  · simp only [rule, ruleOf, orZero, dite_eq_left tree, punctureRound]
    split_ifs with used
    · rw [ggmPunctured_eq one_pos _ fun _ e =>
        beside (beside_iff_hole.2 (bin_injOn ((beside_hole _ _).le.trans_lt short) used e))]
    · rfl

/-! ## The whole key -/

/-- A permuted key has the same merges, apart from the exchange in the round that parts the neighbors. -/
theorem permutedMerges_permutedKey (le : m ≤ k) (lt : y + 1 < 2 ^ m) (c : Bool) (rounds : Forest k) :
    let R := merges S G m rounds
    let j := parting m R y
    permutedMerges S G m (permutedKey S G m c y rounds) = update R j (reflectIf c (place m R y j) (R j)) := by
  intro R j
  have valid : AreMerges m R := areMerges S G m rounds
  obtain ⟨next, early, inside⟩ := valid.together (j := j) lt le_rfl
  have short := next ▸ (valid.place_lt lt early.le).trans_le (Nat.pow_le_pow_right Nat.two_pos le)
  funext j' z
  show permutedMerges S G m (punctureAt S G m c y j rounds) j' z = _
  have round : num (punctureAt S G m c y j rounds).2.1 = j := num_bin ((early.trans_le le).trans Nat.lt_two_pow_self)
  rw [permutedMerges, round]
  split_ifs with same
  · simp only [punctureAt]
    rw [same, update_self, num_bin (Nat.lt_of_succ_lt short), merge_puncturedRule S G (by omega) short inside]
    rfl
  · simp only [punctureAt, update_of_ne same, R, merges, orZero, ite_eq_right same]

theorem permutedKey_correct (le : m ≤ k) (c : Bool) (rounds : Forest k) (y y' x : Str m)
    (next : number y' = number y + 1) :
    let π := (areMerges S G m rounds).perm
    let image := if c then Equiv.swap y y' (π x) else π x
    let R := permutedMerges S G m (permutedKey S G m c (number y) rounds)
    shuffle R x = image ∧ unshuffle R image = x := by
  intro π image R
  have lt := next ▸ number_lt y'
  have valid := areMerges S G m rounds
  have same : R = _ := permutedMerges_permutedKey S G le lt c rounds
  have valid' : AreMerges m R := fun j => by
    rw [same, update_apply]
    split_ifs with e
    exacts [e ▸ (valid _).reflectIf (valid.together lt le_rfl).2.2 c, valid j]
  suffices back : unshuffle R image = x from ⟨back ▸ valid'.shuffle_unshuffle image, back⟩
  refine .trans ?_ (π.left_inv x)
  rw [same]
  cases c
  · exact congrArg (unshuffle · (π x)) (update_eq_self _ _)
  · refine congrArg (ofNumber m) ((valid.place_reflect lt rfl _).trans (congrArg (place m _ · m) ?_))
    rw [← next, number_injective.swap_apply]
    exact congrArg number (Equiv.swap_apply_self _ _ _)

end LossyFunctions.Permutable
