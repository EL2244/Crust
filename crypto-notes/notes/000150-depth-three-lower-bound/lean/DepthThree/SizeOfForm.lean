import DepthThree.Cover
import DepthThree.Parities

/-!
# The depth-three size of the form in parities (Section 10.2)
-/

noncomputable section

namespace DepthThree

open Filter Finset Real

variable {m r : ℕ}

/-! ## The lower bound -/

theorem two_rpow_le_one_div_pow {k : ℕ} (h : 500 * k ≤ r) : (2 : ℝ) ^ (-(r : ℝ) / 500) ≤ 1 / 2 ^ k := by
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]
  rify at h
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- Fix good coefficients. A small circuit would then contain a CNF with a larger correlation than Theorem 6.2
allows. -/
theorem size_formOfParities_ge : ∀ᶠ r : ℕ in atTop, ∀ m k : ℕ, 25 * r ≤ m → 1 ≤ k → 500 * k ≤ r →
    k * r ≤ m * logb 2 r / 50 → 2 ^ k ≤ 8 * (size 3 (formOfParities m r) + m + 2) + 1 := by
  filter_upwards [exists_form_defeatsWide] with r ⟨a, good⟩ m k hm pos hr hk
  have bound := size_three_of_uncorrelated pos
    ((good.formOfParities (by omega) hm hk).trans (two_rpow_le_one_div_pow hr))
  have := size_fix_le (D := 3) (by omega) (formOfParities m r) a
  rw [Fintype.card_fin] at bound
  omega

/-! ## The upper bound -/

/-- A numbering of the pairs: by the first member, and by the place of the second in its block. -/
def slot (e : Pair r) : ℕ := e.1.1 * blockSize r + e.1.2 % blockSize r

theorem blockSize_pos (pos : 0 < r) : 0 < blockSize r := Nat.ceil_pos.2 (rpow_pos_of_pos (Nat.cast_pos.2 pos) _)

theorem slot_lt (e : Pair r) : slot e < r * blockSize r :=
  (Nat.add_lt_add_left (Nat.mod_lt _ (blockSize_pos e.1.1.pos)) _).trans_le
    ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ e.1.1.2))

theorem slot_injective : Function.Injective (slot (r := r)) := by
  intro e e' eq
  have pos := blockSize_pos e.1.1.pos
  have place : e.1.2 % blockSize r = e'.1.2 % blockSize r := by simpa [slot] using congrArg (· % blockSize r) eq
  have first : e.1.1.val = e'.1.1.val := Nat.eq_of_mul_eq_mul_right pos (by unfold slot at eq; omega)
  refine Subtype.ext (Prod.ext (Fin.ext first) (Fin.ext ?_))
  rw [← Nat.div_add_mod e.1.2 (blockSize r), ← e.2.2, first, e'.2.2, place, Nat.div_add_mod]

theorem card_pair_le (r : ℕ) : Fintype.card (Pair r) ≤ r * blockSize r :=
  (card_le_card_of_injOn slot (fun e _ => mem_range.2 (slot_lt e)) slot_injective.injOn).trans_eq (card_range _)

/-- The circuit guesses the `r` parities, and `w` partial sums of the form with at most `w` terms each. It checks the
parity of each group, which has at most `L^(d+1)` variables, at depth `d + 2`. -/
theorem size_formOfParities_le {d w L : ℕ} (pairs : r * blockSize r ≤ w * w) (sums : w ≤ L)
    (groups : (m / r + 1 : ℝ) ≤ L ^ (d + 1)) (checks : r + w + 2 ≤ 2 ^ L) :
    size (d + 3) (formOfParities m r) ≤ 2 ^ (r + w + (2 * d + 2) * L) := by
  obtain ⟨cell⟩ : Nonempty (Pair r ↪ Fin w × Fin w) :=
    Function.Embedding.nonempty_of_card_le ((card_pair_le r).trans (by simpa using pairs))
  let part (t : Fin w) : Finset (Pair r) := {e | (cell e).1 = t}
  let Guess := (Fin r → 𝔽₂) × {ζ : Fin w → 𝔽₂ // ∑ t, ζ t = 1}
  let check (g : Guess) : Fin r ⊕ Fin w → (Pair r ⊕ Fin m → Bool) → Prop := Sum.elim
    (fun i z => ∑ v ∈ group m r i, cubePoint z (.inr v) = g.1 i)
    fun t z => ∑ e ∈ part t, cubePoint z (.inl e) * g.1 e.1.1 * g.1 e.1.2 = g.2.1 t
  have reads (g t) : IsAndOf (2 ^ (L * (2 * d + 1))) (d + 1) (check g t) := by
    rcases t with i | t
    · have := isAndOf_parity L d (fun v : group m r i => (.inr v : Pair r ⊕ Fin m)) (g.1 i)
        ((Fintype.card_coe _).trans_le (by exact_mod_cast (card_group m i).2.trans groups))
      simpa only [check, Sum.elim_inl, ← sum_coe_sort (group m r i)] using this
    · have : #(part t) ≤ #(univ : Finset (Fin w)) := card_le_card_of_injOn (fun e => (cell e).2) (fun _ _ => mem_univ _)
        fun e he e' he' eq => cell.injective (Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) eq)
      refine (ReadsAtMost.isAndOf ⟨(part t).image .inl, card_image_le.trans (this.trans (by simpa using sums)), ?_⟩).mono
        (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right L (by omega))) (by omega)
      refine fun x y same => congrArg (· = g.2.1 t) (sum_congr rfl fun e he => ?_)
      simp only [cubePoint, same _ (mem_image_of_mem _ he)]
  have circuit := hasCircuit_of_guesses (f := formOfParities m r) reads fun z => by
    rw [formOfParities, form, ← sum_fiberwise univ fun e => (cell e).1]
    constructor
    · exact fun h => ⟨(fun i => ∑ v ∈ group m r i, cubePoint z (.inr v), ⟨_, h⟩),
        Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · rintro ⟨⟨η, ζ, odd⟩, pass⟩
      obtain rfl : (fun i => ∑ v ∈ group m r i, cubePoint z (.inr v)) = η := funext fun i => pass (.inl i)
      exact (sum_congr rfl fun t _ => pass (.inr t)).trans odd
  have guesses : Fintype.card Guess ≤ 2 ^ r * 2 ^ w :=
    (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul (by simp) ((Fintype.card_subtype_le _).trans (by simp)))
  have one : 1 ≤ 2 ^ (L * (2 * d + 1)) := Nat.one_le_two_pow
  calc _ ≤ Fintype.card Guess * ((r + w) * 2 ^ (L * (2 * d + 1)) + 1) + 1 := by
        simpa only [Fintype.card_sum, Fintype.card_fin] using (size_le_iff (by omega)).2 circuit
    _ ≤ 2 ^ r * 2 ^ w * ((r + w) * 2 ^ (L * (2 * d + 1)) + 2 ^ (L * (2 * d + 1))) +
          2 ^ r * 2 ^ w * 2 ^ (L * (2 * d + 1)) :=
        add_le_add (Nat.mul_le_mul guesses (add_le_add le_rfl one)) (Nat.succ_le_of_lt (by positivity))
    _ = 2 ^ r * 2 ^ w * 2 ^ (L * (2 * d + 1)) * (r + w + 2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ checks).trans_eq (by ring)

/-! ## The choice of `r` -/

/-- The number of groups at depth three, about `√(m log m)`. -/
def groupCount (m : ℕ) : ℕ := 500 * (⌈√(m * logb 2 m) / 500⌉₊ + 4)

theorem groupCount_le (m : ℕ) : groupCount m ≤ √(m * logb 2 m) + 2500 := by
  push_cast [groupCount]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ √(m * logb 2 m) / 500)]

theorem eventually_size_gt :
    ∀ᶠ m : ℕ in atTop, 2 ^ ⌈√(m * logb 2 m) / 500⌉₊ < size 3 (formOfParities m (groupCount m)) := by
  have large : ∀ᶠ m : ℕ in atTop, 25 * groupCount m ≤ m ∧ 2500 ≤ √(m * logb 2 m) ∧
      2 * logb 2 m ≤ 5 * logb 2 (groupCount m) ∧ m + 3 ≤ 2 ^ ⌈√(m * logb 2 m) / 500⌉₊ := by growth
  filter_upwards [(by growth : Tendsto (fun m => groupCount m) atTop atTop).eventually size_formOfParities_ge, large]
    with m bound ⟨hm, root, logs, inputs⟩
  have := bound m (⌈√(m * logb 2 m) / 500⌉₊ + 4) hm (by omega) le_rfl <| by
    have square := pow_le_pow_left₀ (Nat.cast_nonneg (groupCount m))
      (by linarith [groupCount_le m] : groupCount m ≤ 2 * √(m * logb 2 m)) 2
    rw [mul_pow, sq_sqrt (by positivity)] at square
    rw [show ((⌈√(m * logb 2 m) / 500⌉₊ + 4 : ℕ) : ℝ) = groupCount m / 500 by push_cast [groupCount]; ring]
    linarith [mul_le_mul_of_nonneg_left logs m.cast_nonneg]
  rw [pow_add] at this
  omega

theorem eventually_size_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, size 3 (formOfParities m (groupCount m)) ≤ (2 : ℝ) ^ ((1 + ε) * √(m * logb 2 m)) := by
  -- Both `w` and `L` can be `√m`.
  have large : ∀ᶠ m : ℕ in atTop, groupCount m * blockSize (groupCount m) ≤ m.sqrt * m.sqrt ∧
      (m / groupCount m + 1 : ℝ) ≤ m.sqrt ∧ groupCount m + m.sqrt + 2 ≤ 2 ^ m.sqrt ∧
      3 * m.sqrt + 2500 ≤ ε * √(m * logb 2 m) := by growth
  filter_upwards [large] with m ⟨pairs, groups, checks, small⟩
  refine (Nat.cast_le.2 (size_formOfParities_le (d := 0) pairs le_rfl (by simpa using groups) checks)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [groupCount_le m])

/-- **Proposition 10.3.** -/
theorem size_of_form : SizeOfForm := fun _ hε => eventually_size_gt.and (eventually_size_le hε)

end DepthThree
