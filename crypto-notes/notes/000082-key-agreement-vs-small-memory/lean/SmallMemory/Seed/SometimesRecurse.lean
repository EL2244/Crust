import SmallMemory.Seed.SwapOrNot
import Shared.Probability.Independence

/-!
# The sometimes-recurse shuffle is close to uniform

This is the argument of Morris and Rogaway. A stage has to get right only the cards that land in the second half, because by
induction the later stages put the first half in a uniform order. The errors of the stages add up.
-/

noncomputable section
namespace SmallMemory.SwapOrNot
open Finset Equiv
variable {M : ℕ}

/-- A permutation of `M` points, as a function on numbers. -/
def positions (σ : Perm (ZMod M)) (x : ℕ) : ℕ := (σ x).val

/-- One stage, and then `later` on the first half. -/
def recurse (first : ZMod M → ZMod M) (later : ℕ → ℕ) (x : ℕ) : ℕ :=
  if (first x).val < M / 2 then later (first x).val else (first x).val

theorem shuffle_eq (c : ShuffleCoins) (R M : ℕ) : shuffle c R M = recurse (stage c M R) (shuffle c R (M / 2)) :=
  funext fun x => by rw [shuffle]; rfl

theorem stage_congr {c c' : ShuffleCoins} {R : ℕ} (same : ∀ r < R, c M r = c' M r) : stage c M R = stage c' M R := by
  induction R with
  | zero => rfl
  | succ R ih => exact funext fun x => by rw [stage, stage, ih fun r _ => same r (by omega), same R (by omega)]

theorem shuffle_congr {c c' : ShuffleCoins} (R : ℕ) (same : ∀ K ≤ M, ∀ r, c K r = c' K r) : shuffle c R M = shuffle c' R M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    funext x
    rw [shuffle_eq c, shuffle_eq c', stage_congr fun r _ => same M le_rfl r, recurse, recurse]
    split_ifs
    · rw [ih (M / 2) (by omega) fun K _ => same K (by omega)]
    · rfl

/-! ## One stage and a uniform order of the first half -/

section
variable [NeZero M] [NeZero (M / 2)]

/-- The first half of the positions. -/
def firstHalf (M : ℕ) [NeZero M] [NeZero (M / 2)] : ZMod (M / 2) ≃ {y : ZMod M // y.val < M / 2} :=
  have val (x : ZMod (M / 2)) : (x.val : ZMod M).val = x.val := ZMod.val_cast_of_lt (x.val_lt.trans_le (Nat.div_le_self _ _))
  { toFun x := ⟨x.val, (val x).trans_lt x.val_lt⟩
    invFun y := y.1.val
    left_inv x := by simp only [val, ZMod.natCast_zmod_val]
    right_inv y := Subtype.ext (by simp only [ZMod.val_cast_of_lt y.2, ZMod.natCast_zmod_val]) }

theorem recurse_positions (σ : Perm (ZMod M)) (τ : Perm (ZMod (M / 2))) :
    recurse σ (positions τ) = positions (Perm.ofSubtype ((firstHalf M).permCongr τ) * σ) := by
  funext x
  simp only [recurse, positions, Perm.mul_apply]
  split_ifs with h
  · rw [Perm.ofSubtype_apply_of_mem (p := fun y : ZMod M => y.val < M / 2) _ h]
    exact (ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le (Nat.div_le_self _ _))).symm
  · rw [Perm.ofSubtype_apply_of_not_mem (p := fun y : ZMod M => y.val < M / 2) _ h]

/-- If the later stages are uniform, then the whole shuffle is nearly so. -/
theorem close_recurse (R : ℕ) :
    Close (2 * M * error M R) ((rounds M R).bind fun σ => law fun τ : Perm (ZMod (M / 2)) => recurse σ (positions τ))
      (law (positions (M := M))) := by
  let f (σ : Perm (ZMod M)) := law fun τ : Perm {y : ZMod M // y.val < M / 2} => positions (Perm.ofSubtype τ * σ)
  let second : Finset (ZMod M) := (univ.filter fun y => y.val < M / 2)ᶜ
  have card : #second = M - M / 2 := by
    rw [card_compl, ← Fintype.card_subtype, ← Fintype.card_congr (firstHalf M), ZMod.card, ZMod.card]
  have reads (σ σ' : Perm (ZMod M)) (same : ∀ a ∈ second, σ.symm a = σ'.symm a) : f σ = f σ' := by
    obtain ⟨g, hg⟩ := (Perm.mem_range_ofSubtype_iff (p := fun y : ZMod M => y.val < M / 2) (g := σ * σ'⁻¹)).2 fun a moved => by
      by_contra h
      exact Perm.mem_support.1 moved ((congrArg σ (same a (by simpa [second] using h)).symm).trans (σ.apply_symm_apply a))
    refine Eq.trans ?_ (law_comp (law_mul_right g) _)
    simp only [f, map_mul, hg, mul_assoc, inv_mul_cancel, mul_one]
  have real (σ : Perm (ZMod M)) : (law fun τ : Perm (ZMod (M / 2)) => recurse σ (positions τ)) = f σ := by
    simp only [recurse_positions]
    exact law_equiv (firstHalf M).permCongr fun τ => positions (Perm.ofSubtype τ * σ)
  have ideal : (unif _).bind f = law (positions (M := M)) :=
    (Law.bind_comm _ _ _).trans <| (Law.bind_congr _ fun τ => law_comp (law_mul_left (Perm.ofSubtype τ)) positions).trans
      (Law.bind_const _ _)
  simp only [real, ← ideal]
  exact (close_rounds R (by omega) reads).mono (mul_le_mul_of_nonneg_right (by gcongr; omega) (Real.sqrt_nonneg _))

end

/-! ## The whole shuffle -/

/-- The coins of each round, in the stages on at most `B` points, are within `η` of uniform and are not used twice. -/
structure FreshCoins (μ : Law ShuffleCoins) (R B : ℕ) (η : ℝ) : Prop where
  uniform : ∀ (M : ℕ) [NeZero M], M ≤ B → ∀ r, Close η (μ.map fun c => c M r) (unif (Coins M))
  rounds : ∀ M, ∀ r < R, μ.Indep (fun c => stage c M r) fun c => c M r
  stages : ∀ M ≤ B, 0 < M → μ.Indep (fun c => stage c M R) fun c => shuffle c R (M / 2)

variable {μ : Law ShuffleCoins} {R B : ℕ} {η : ℝ}

theorem FreshCoins.close_stage (fresh : FreshCoins μ R B η) [NeZero M] (hM : M ≤ B) {r : ℕ} (hr : r ≤ R) :
    Close (r * η) (μ.map fun c => stage c M r) ((SwapOrNot.rounds M r).map fun σ => ⇑σ) := by
  induction r with
  | zero => exact .of_eq (μ.map_const id) (by simp)
  | succ r ih =>
    have := (ih (by omega)).prod (fresh.uniform M hM r)
    rw [← fresh.rounds M r hr] at this
    rw [Nat.cast_succ, add_one_mul]
    exact this.map fun p => swapOrNot p.2.1 p.2.2 ∘ p.1

/-- **The shuffle is close to a uniform permutation.** It has at most `k` stages, and each contributes the error of its coins and
the error of swap-or-not. -/
theorem FreshCoins.close_shuffle (fresh : FreshCoins μ R B η) (hη : 0 ≤ η) [NeZero M] (hM : M ≤ B) {k : ℕ} (hk : M ≤ 2 ^ k) :
    Close (k * (R * η + 2 * B * error B R)) (μ.map fun c => shuffle c R M) (law (positions (M := M))) := by
  have one : (μ.map fun c => shuffle c R 1) = law (positions (M := 1)) := by
    have zero (y : ZMod 1) : y.val = 0 := Nat.lt_one_iff.1 y.val_lt
    have real (c) : shuffle c R 1 = fun _ => 0 := funext fun x => by rw [shuffle]; simp [zero]
    have ideal : positions (M := 1) = fun _ _ => 0 := funext₂ fun _ _ => zero _
    simp only [real, ideal, Law.map_const, law_const]
  induction k generalizing M with
  | zero =>
    obtain rfl : M = 1 := le_antisymm hk (NeZero.pos M)
    exact .of_eq one (by simp)
  | succ k ih =>
    obtain rfl | two : M = 1 ∨ 2 ≤ M := by have := NeZero.pos M; omega
    · exact .of_eq one (by unfold error; positivity)
    have : NeZero (M / 2) := ⟨by omega⟩
    have both := (fresh.close_stage hM le_rfl).prod (ih (M := M / 2) (by omega) (by omega))
    rw [← fresh.stages M hM (by omega)] at both
    have larger : 2 * M * error M R ≤ 2 * B * error B R := by unfold error; gcongr
    simp only [shuffle_eq _ R M]
    exact ((both.map fun p => recurse p.1 p.2).trans (close_recurse R)).mono (by push_cast; linarith)

end SmallMemory.SwapOrNot
