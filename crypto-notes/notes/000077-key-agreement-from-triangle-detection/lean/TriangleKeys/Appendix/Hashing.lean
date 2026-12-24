import TriangleKeys.Appendix.Behrend
import TriangleKeys.Appendix.Directions
import Shared.LinearAlgebra.Logb
import Shared.Probability.RandomLinear

/-!
# Hashing (Lemma A.2, Steps 2 and 3)

A product of `N` graded tensors is a sum of terms, one for each *triple* of sequences of levels. We look for many triples
whose terms form a direct sum. The hash of a triple is the image of its first two sequences under one random linear map.

The choice is made in two rounds of averaging. The linear map is chosen so that half of the good triples are *isolated*: no
triple that overlaps them has their hash. Then a shift is chosen so that many of these hashes become `(β, β)` with `β` in
Behrend's set.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Filter Finset Real

variable {N : ℕ}

/-- A triple of sequences of levels, one in each direction. -/
abbrev Triple (N : ℕ) : Type := Fin N → Levels

/-- The two triples have the same sequence in the direction `j`. -/
abbrev Overlap (j : Fin 3) (x y : Triple N) : Prop := ∀ t, y t j = x t j

/-- In each factor, the three levels have a fixed sum, which is at most 4. -/
def Graded (all : Finset (Triple N)) : Prop := ∀ t, ∃ d ≤ 4, ∀ x ∈ all, x t 0 + x t 1 + x t 2 = d

/-- If only the sequences of the triples in `S` are kept, then no other triple remains, and those of `S` do not overlap. -/
def IsDirect (all S : Finset (Triple N)) : Prop :=
  ∀ y ∈ all, ∀ x : Fin 3 → Triple N, (∀ j, x j ∈ S ∧ Overlap j (x j) y) → ∀ j, x j = y

variable {all good S : Finset (Triple N)} {x y : Triple N}

theorem Graded.level_le (graded : Graded all) (mem : x ∈ all) (t : Fin N) : ∀ j, x t j ≤ 4 := by
  obtain ⟨d, le, total⟩ := graded t
  have := total x mem
  exact (forall_directions 0).2 (show x t 0 ≤ 4 ∧ x t 1 ≤ 4 ∧ x t 2 ≤ 4 by omega)

theorem Graded.total_eq (graded : Graded all) (hx : x ∈ all) (hy : y ∈ all) (t : Fin N) :
    y t 0 + y t 1 + y t 2 = x t 0 + x t 1 + x t 2 := by
  obtain ⟨d, -, total⟩ := graded t
  rw [total x hx, total y hy]

theorem Graded.card_le (graded : Graded all) : #all ≤ 2 ^ (7 * N) :=
  calc #all ≤ #(Fintype.piFinset fun _ : Fin N => Fintype.piFinset fun _ : Fin 3 => range 5) :=
        card_le_card fun x mem => by simpa [Nat.lt_succ_iff] using graded.level_le mem
    _ ≤ 2 ^ (7 * N) := by simpa [pow_mul] using Nat.pow_le_pow_left (show 125 ≤ 128 by norm_num) N

/-- If each of some events has probability at least `θ`, then a fraction `θ` of them can occur together. -/
theorem exists_card_filter_ge {α Ω : Type} (μ : Law Ω) {s : Finset α} (E : α → Ω → Prop) [∀ x ω, Decidable (E x ω)] {θ : ℝ}
    (likely : ∀ x ∈ s, θ ≤ μ.pr (E x)) : ∃ ω, #s * θ ≤ #{x ∈ s | E x ω} := by
  obtain ⟨ω, mean⟩ := μ.exists_ex_le fun ω => #{x ∈ s | E x ω}
  rw [Law.ex_card_filter] at mean
  exact ⟨ω, le_trans (by simpa using card_nsmul_le_sum _ _ _ likely) mean⟩

section
variable {G : Type} [AddCommGroup G] (w : Fin N → G)

def hash (x : Triple N) : G × G := (∑ t, x t 0 • w t, ∑ t, x t 1 • w t)

def Isolated (all : Finset (Triple N)) (x : Triple N) : Prop := ∀ j, ∀ y ∈ all, Overlap j x y → hash w y = hash w x → y = x

/-- **Step 3.** A triple that overlaps three survivors puts their values `β` in arithmetic progression. So it has the same
hash as they have, and is equal to each of them. -/
theorem isDirect_of_isolated {B : Finset G} {shift : G × G} (graded : Graded all) (free : ThreeAPFree (B : Set G))
    (survivors : ∀ x ∈ S, x ∈ all ∧ Isolated w all x ∧ ∃ β ∈ B, hash w x = shift + (β, β)) : IsDirect all S := by
  intro y mem x overlaps
  choose inAll isolated β inB value using fun j => survivors _ (overlaps j).1
  have halves : hash w y = shift + (β 0, β 1) :=
    calc hash w y = ((hash w (x 0)).1, (hash w (x 1)).2) := by simp only [hash, (overlaps 0).2 _, (overlaps 1).2 _]
      _ = shift + (β 0, β 1) := by rw [value, value]; rfl
  have total : (hash w y).1 + (hash w y).2 = (hash w (x 2)).1 + (hash w (x 2)).2 := by
    simp only [hash, ← sum_add_distrib, ← add_smul]
    refine sum_congr rfl fun t _ => congrArg (· • w t) (Nat.add_right_cancel (m := y t 2) ?_)
    rw [graded.total_eq (inAll 2) mem, (overlaps 2).2]
  have progression : β 0 + β 1 = β 2 + β 2 := by
    simpa [halves, value, add_add_add_comm shift.1 (β _) shift.2] using total
  have same : ∀ j, β j = β 2 := (forall_directions 0).2
    ⟨free (inB 0) (inB 2) (inB 1) progression, (free.eq_right (inB 0) (inB 2) (inB 1) progression).symm, rfl⟩
  exact fun j => (isolated j j y mem (overlaps j).2 (by rw [halves, value, same 0, same 1, same j])).symm

/-- Some shift takes the average fraction of the hashes to the diagonal of `B`. -/
theorem exists_shift [Fintype G] [DecidableEq G] (B : Finset G) (s : Finset (Triple N)) : ∃ shift : G × G,
    #s * (#B / (Fintype.card G : ℝ) ^ 2) ≤ #{x ∈ s | ∃ β ∈ B, hash w x = shift + (β, β)} := by
  refine exists_card_filter_ge (unif (G × G)) (fun x shift => ∃ β ∈ B, hash w x = shift + (β, β)) fun x _ => ?_
  refine le_of_eq_of_le ?_ (Law.pr_mono _ (E := (· ∈ B.image fun β => hash w x - (β, β))) fun shift mem => ?_)
  · rw [pr_unif_mem, card_image_of_injective _ fun _ _ eq => by simpa using eq, Fintype.card_prod, Nat.cast_mul, sq]
  · obtain ⟨β, inB, rfl⟩ := mem_image.1 mem
    exact ⟨β, inB, (sub_add_cancel ..).symm⟩

end

section
variable {p Δ : ℕ} [Fact p.Prime] (large : 4 < p) (graded : Graded all)
include large graded

/-- **Step 2.** Two triples differ in one of their first two sequences, and modulo `p` too, because levels are at most 4. -/
theorem pr_hash_eq_le (hx : x ∈ all) (hy : y ∈ all) :
    ((unif (Fin N → ZMod p)).pr fun w => hash w y = hash w x ∧ y ≠ x) ≤ 1 / p := by
  by_cases equal : y = x
  · simp [equal]
  have rare (j : Fin 3) (differ : ¬Overlap j x y) :
      ((unif (Fin N → ZMod p)).pr fun w => ∑ t, y t j • w t = ∑ t, x t j • w t) = 1 / p := by
    have nonzero : (fun t => (y t j : ZMod p) - x t j) ≠ 0 := fun zero => differ fun t =>
      CharP.natCast_injOn_Iio (ZMod p) p ((graded.level_le hy t j).trans_lt large) ((graded.level_le hx t j).trans_lt large)
        (sub_eq_zero.1 (congrFun zero t))
    have uniform := pr_eq_of_unif (law_sum_smul (V := ZMod p) nonzero) 0
    simp only [sub_smul, Nat.cast_smul_eq_nsmul, sum_sub_distrib, sub_eq_zero] at uniform
    exact uniform.trans (by simp)
  by_cases first : Overlap 0 x y
  · refine (Law.pr_mono _ fun w both => congrArg Prod.snd both.1).trans_eq (rare 1 fun second => equal (funext fun t => ?_))
    have third := graded.total_eq hx hy t
    rw [first, second] at third
    exact funext ((forall_directions 0).2 ⟨first t, second t, Nat.add_left_cancel third⟩)
  · exact (Law.pr_mono _ fun w both => congrArg Prod.fst both.1).trans_eq (rare 0 first)

theorem half_le_pr_isolated (mem : x ∈ all) (few : ∀ j, #{y ∈ all | Overlap j x y} ≤ Δ) (room : 6 * Δ ≤ p) :
    1 / 2 ≤ (unif (Fin N → ZMod p)).pr fun w => Isolated w all x := by
  have size : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have direction (j : Fin 3) : ((unif (Fin N → ZMod p)).pr fun w =>
      ∃ y ∈ all.filter (Overlap j x), hash w y = hash w x ∧ y ≠ x) ≤ 1 / 6 := by
    refine (Law.pr_exists_mem_le_card_mul _ _ fun y hy => pr_hash_eq_le large graded mem (mem_filter.1 hy).1).trans ?_
    rw [mul_one_div, div_le_div_iff₀ size (by norm_num), one_mul, mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left 6 (few j)).trans room
  have fails := (Law.pr_mono _ (E := fun w : Fin N → ZMod p => ¬Isolated w all x)
    fun w => by simp [Isolated, and_assoc, -forall_exists_index]).trans (Law.pr_exists_le_card_mul_const _ direction)
  rw [Law.pr_not, Fintype.card_fin, Nat.cast_ofNat] at fails
  linarith

/-- Hashing modulo a prime that has a progression-free set of density `1 / K`. -/
theorem exists_direct_of_prime {B : Finset (ZMod p)} {K : ℝ} (free : ThreeAPFree (B : Set (ZMod p))) (nonneg : 0 ≤ K)
    (dense : p ≤ K * #B) (subset : good ⊆ all) (few : ∀ x ∈ good, ∀ j, #{y ∈ all | Overlap j x y} ≤ Δ)
    (room : 6 * Δ ≤ p) : ∃ S ⊆ good, IsDirect all S ∧ #good ≤ 2 * K * p * #S := by
  classical
  obtain ⟨w, half⟩ := exists_card_filter_ge (unif (Fin N → ZMod p)) (fun x w => Isolated w all x)
    fun x mem => half_le_pr_isolated large graded (subset mem) (few x mem) room
  obtain ⟨shift, many⟩ := exists_shift w B {x ∈ good | Isolated w all x}
  refine ⟨{x ∈ {x ∈ good | Isolated w all x} | ∃ β ∈ B, hash w x = shift + (β, β)},
    (filter_subset ..).trans (filter_subset ..), isDirect_of_isolated w (shift := shift) graded free fun x mem => ?_, ?_⟩
  · simp only [mem_filter] at mem
    exact ⟨subset mem.1.1, mem.1.2, mem.2⟩
  have size : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  rw [ZMod.card] at many
  have both := (mul_le_mul_of_nonneg_right half (div_nonneg (#B).cast_nonneg (sq_nonneg (p : ℝ)))).trans many
  calc (#good : ℝ) ≤ #good * (K * #B / p) := le_mul_of_one_le_right (Nat.cast_nonneg _) ((one_le_div size).2 dense)
    _ = 2 * K * p * (#good * (1 / 2) * (#B / p ^ 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left both (by positivity)

end

/-- **Hashing.** If each good triple overlaps at most `Δ` triples in each direction, then a fraction `2 ^ (-o(N)) / Δ` of
the good triples form a direct sum. -/
theorem exists_direct {ε : ℝ} (pos : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ (all good : Finset (Triple N)) (Δ : ℝ), Graded all →
    good ⊆ all → (∀ x ∈ good, ∀ j, #{y ∈ all | Overlap j x y} ≤ Δ) →
      ∃ S ⊆ good, IsDirect all S ∧ #good ≤ (2 : ℝ) ^ (ε * N) * Δ * #S := by
  have absorb (C : ℝ) : ∀ᶠ N : ℕ in atTop, C * ((2 : ℝ) ^ (7 * N)) ^ (ε / 8) ≤ 2 ^ (ε * N) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop (8 * logb 2 C)] with N long
    refine (mul_le_mul_of_nonneg_right (le_rpow_logb one_lt_two C) (by positivity)).trans ?_
    rw [← rpow_natCast_mul zero_le_two, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  let C := exp (4 / (ε / 8))
  filter_upwards [absorb (96 * C * 3 ^ (ε / 8))] with N loss all good Δ graded subset few
  rcases good.eq_empty_or_nonempty with rfl | ⟨x, mem⟩
  · exact ⟨∅, subset_rfl, by simp [IsDirect], by simp⟩
  let D := min ⌊Δ⌋₊ (2 ^ (7 * N))
  have few' (x) (mem : x ∈ good) (j) : #{y ∈ all | Overlap j x y} ≤ D :=
    le_min (Nat.le_floor (few x mem j)) ((card_filter_le ..).trans graded.card_le)
  have positive : 0 < D := (card_pos.2 ⟨x, mem_filter.2 ⟨subset mem, fun _ => rfl⟩⟩).trans_le (few' x mem 0)
  -- By Bertrand's postulate, some prime lies between six and twelve times the number of overlaps.
  obtain ⟨p, prime, room, small⟩ := Nat.bertrand (6 * D) (by omega)
  have := Fact.mk prime
  have size : (p : ℝ) ≤ 12 * D := by norm_cast; omega
  obtain ⟨B, free, dense⟩ := behrend (n := 3 * D) (p := p) (δ := ε / 8) (by positivity) (by omega) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at dense
  obtain ⟨S, inGood, direct, many⟩ := exists_direct_of_prime (K := 4 * C * (3 * D : ℝ) ^ (ε / 8)) (by omega) graded free
    (by positivity) (by unfold C; linarith) subset few' room.le
  refine ⟨S, inGood, direct, many.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have nonneg : 0 ≤ Δ := (Nat.cast_nonneg _).trans (few x mem 0)
  have exponential : (D : ℝ) ≤ 2 ^ (7 * N) := by exact_mod_cast min_le_right ..
  have linear : D ≤ Δ := (Nat.le_floor_iff nonneg).1 (min_le_left ..)
  calc 2 * (4 * C * (3 * D : ℝ) ^ (ε / 8)) * p ≤ 2 * (4 * C * (3 * 2 ^ (7 * N) : ℝ) ^ (ε / 8)) * (12 * Δ) := by
        gcongr
        linarith
    _ = 96 * C * 3 ^ (ε / 8) * ((2 : ℝ) ^ (7 * N)) ^ (ε / 8) * Δ := by
        rw [mul_rpow (by positivity) (by positivity)]
        ring
    _ ≤ 2 ^ (ε * N) * Δ := mul_le_mul_of_nonneg_right loss nonneg

end TriangleKeys.Appendix
