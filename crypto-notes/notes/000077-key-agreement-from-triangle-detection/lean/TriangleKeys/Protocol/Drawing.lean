import TriangleKeys.Cost.Solving
import TriangleKeys.Protocol.Ideal
import Shared.Probability.Sampling

/-!
# Uniform choices from fair coins (Section 7)

A number below `N` and a sequence of distinct indices are both drawn by rejection: toss more strings than are needed, and
skip those that are too large or that have occurred before. The strings run out only with negligible probability.
-/

noncomputable section
namespace TriangleKeys
open Filter Finset Function

variable {m : Model} {X : ℕ → Type} [∀ n, Written (X n)] {a c s : ℝ}

/-! ## A uniform number -/

section
variable {N R : ℕ} [NeZero N] [NeZero R]

/-- The first of the strings that is the binary form of a number below `N`. -/
def firstBelow (N : ℕ) [NeZero N] (x : Fin R → Str (Nat.clog 2 N)) : Fin N :=
  Fin.ofNat N (rank (if ∃ k, rank (x k) < N then x (least fun k => rank (x k) < N) else 0))

theorem close_firstBelow : Close (Real.exp (-(1 / 2 * R))) (law (firstBelow (R := R) N)) (unif (Fin N)) := by
  let Below (i : Str (Nat.clog 2 N)) := rank i < N
  have card : Nat.card (Str (Nat.clog 2 N)) = 2 ^ Nat.clog 2 N := by simp [Nat.card_eq_fintype_card]
  have numbers : Bijective fun i : Subtype Below => Fin.ofNat N (rank i.val) :=
    ⟨fun i j eq => Subtype.ext (rank_injective (by
        simpa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] using congrArg Fin.val eq)),
      fun k => ⟨⟨enumerate _ ⟨k, k.2.trans_le (card ▸ Nat.le_pow_clog one_lt_two N)⟩, by simp [Below]⟩, by simp⟩⟩
  have : Nonempty (Subtype Below) := numbers.2.nonempty
  have half : 1 / 2 ≤ (unif _).pr Below := by
    rw [pr_unif', Nat.card_congr (.ofBijective _ numbers), card, div_le_div_iff₀ two_pos (by positivity), one_mul, mul_comm,
      Nat.card_fin]
    exact_mod_cast (Nat.pow_clog_lt_mul one_lt_two (NeZero.pos N)).le
  have close := ((unif _).close_iid_find? Below R 0).map fun i => Fin.ofNat N (rank i)
  rw [unif_cond_eq_law, law_map, law_bijective numbers, ← unif_fun, Law.map_map, unif_map,
    law_congr (Y := firstBelow N)] at close
  · refine close.mono ((Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one ..) R).trans ?_)
    rw [mul_comm]
    gcongr
  · intro x
    rw [List.ofFn_eq_map, List.find?_map, comp_def, ← Fin.find?_eq_find?_finRange, find?_eq_least, firstBelow]
    split_ifs <;> rfl

end

theorem Samples.unif_fin {N : ℕ → ℕ} [∀ n, NeZero (N n)] [Param N c] [Sized X s] (le : s ≤ a := by exponents) :
    Samples m a fun n (_ : X n) => unif (Fin (N n)) := by
  have coins : Samples m a fun n (_ : X n) => unif (Fin (repetitions n + 1) → Str (Nat.clog 2 (N n))) := .unif
  refine (coins.step fun n _ x => firstBelow (N n) x).of_close (negligible_repetitions one_half_pos)
    (.of_forall fun n _ => close_firstBelow.mono ?_)
  gcongr
  exact Nat.le_succ _

/-! ## Distinct indices -/

section
open Classical
variable {I : Type} {M N : ℕ} {p : Fin M → Prop} {j k : Fin M}

/-- A formula for `Nat.count`, the number of earlier entries with a property. It numbers such entries consecutively. -/
def countBefore (p : Fin M → Prop) (k : Fin M) : Fin (M + 1) := Fin.ofNat (M + 1) #{j | j < k ∧ p j}

theorem val_countBefore : (countBefore p k).val = #{j | j < k ∧ p j} :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin M)))

theorem countBefore_lt {s : Finset (Fin M)} (mem : k ∈ s) (earlier : ∀ j < k, p j → j ∈ s) : (countBefore p k).val < #s :=
  val_countBefore.trans_lt (card_lt_card ⟨fun j => by simpa using earlier j, fun sub => by simpa using sub mem⟩)

theorem countBefore_inj (hj : p j) (hk : p k) (eq : (countBefore p j).val = countBefore p k) : j = k := by
  have grows {j k} (h : p j) (lt : j < k) : (countBefore p j).val < countBefore p k :=
    (countBefore_lt (by simp [h, lt]) fun i lt' h => by simp [h, lt'.trans lt]).trans_eq val_countBefore.symm
  exact le_antisymm (not_lt.1 fun lt => (grows hk lt).ne' eq) (not_lt.1 fun lt => (grows hj lt).ne eq)

theorem exists_countBefore_eq (lt : N < #{k | p k}) : ∃ k, p k ∧ N = countBefore p k := by
  simpa using surj_on_of_inj_on_of_card_le (s := {k | p k}) (t := range #{k | p k}) (fun k _ => (countBefore p k).val)
    (fun k mem => mem_range.2 (countBefore_lt mem (by simp)))
    (fun _ _ hj hk => countBefore_inj (mem_filter.1 hj).2 (mem_filter.1 hk).2) (by simp) N (mem_range.2 lt)

/-- The entry `x k` has not occurred before. -/
def IsNew (x : Fin M → I) (k : Fin M) : Prop := ∀ j < k, x j ≠ x k

/-- The first `N` different entries of `x`, if it has so many. -/
def firstDistinct [NeZero M] (x : Fin M → I) (π : Fin N) : I :=
  x (theOnly fun k => IsNew x k ∧ (countBefore (IsNew x) k).val = π.val)

/-- Either there are enough different entries, or all of them have been taken. -/
theorem firstDistinct_injective_or [NeZero M] (x : Fin M → I) :
    Injective (firstDistinct (N := N) x) ∨ ∀ k, ∃ π : Fin N, firstDistinct x π = x k := by
  have taken {k} {π : Fin N} (new : IsNew x k) (eq : π.val = countBefore (IsNew x) k) : firstDistinct x π = x k :=
    congrArg x (theOnly_eq ⟨new, eq.symm⟩ fun j other => countBefore_inj other.1 new (other.2.trans eq))
  refine (le_total N #{k | IsNew x k}).imp (fun enough π π' eq => ?_) fun few k => ?_
  · obtain ⟨j, hj, at_j⟩ := exists_countBefore_eq (π.2.trans_le enough)
    obtain ⟨k, hk, at_k⟩ := exists_countBefore_eq (π'.2.trans_le enough)
    rw [taken hj at_j, taken hk at_k] at eq
    obtain rfl : j = k := le_antisymm (not_lt.1 fun lt => hj k lt eq.symm) (not_lt.1 fun lt => hk j lt eq)
    exact Fin.ext (at_j.trans at_k.symm)
  · obtain ⟨same, earliest⟩ := least_spec (p := (x · = x k)) ⟨k, rfl⟩
    have new : IsNew x (least (x · = x k)) := fun j lt eq => earliest j lt (eq.trans same)
    exact ⟨⟨_, lt_of_lt_of_le (countBefore_lt (by simpa using new) (by simp)) few⟩, (taken new rfl).trans same⟩

end

/-- The number of strings that are tossed for one sequence of distinct indices. -/
abbrev tosses (ℓ : ℕ) : ℕ := ℓ * listLength ℓ + ℓ ^ 2 + 1

/-- It is unlikely that `m` indices include all the tossed strings. A fixed list of `m` indices includes each string with
probability at most 1/2, and there are `L ^ m` such lists. -/
theorem pr_covered_le {ℓ : ℕ} (short : 2 * listLength ℓ ≤ 2 ^ ℓ) :
    ((unif (Fin (tosses ℓ) → Str ℓ)).pr fun x => ∃ y : Place ℓ → Str ℓ, ∀ k, ∃ π, y π = x k) ≤ slack ℓ := by
  have half (y : Place ℓ → Str ℓ) : ((unif (Str ℓ)).pr fun i => ∃ π, y π = i) ≤ 1 / 2 := by
    refine (Law.pr_exists_le_card_mul_const _ fun π => ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq _)).le).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) two_pos, one_mul, mul_comm]
    exact_mod_cast (by simpa using short)
  have all (y : Place ℓ → Str ℓ) :=
    (pr_unif_forall (ι := Fin (tosses ℓ)) _).trans_le (pow_le_pow_left₀ (Law.pr_nonneg ..) (half y) _)
  refine (Law.pr_exists_le_card_mul_const _ all).trans (le_add_of_nonneg_of_le (Real.exp_pos _).le ?_)
  calc
    _ = (1 / 2 : ℝ) / 2 ^ ℓ ^ 2 := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, tosses, one_div_pow, ← pow_mul]
      rw [pow_succ _ (_ + _), pow_add]
      field_simp
    _ ≤ 4 ^ ℓ / 2 ^ ℓ ^ 2 := by gcongr; exact one_half_lt_one.le.trans (one_le_pow₀ (by norm_num))

theorem close_firstDistinct {ℓ : ℕ} (short : 2 * listLength ℓ ≤ 2 ^ ℓ) :
    Close (slack ℓ) (law (firstDistinct (M := tosses ℓ))) (distinctIndices ℓ) := by
  -- Renaming the indices at random changes nothing, and it makes any sequence of distinct indices uniform.
  have rename : law (firstDistinct (M := tosses ℓ)) = (unif (Fin (tosses ℓ) → Str ℓ)).bind fun x =>
      law fun (σ : Equiv.Perm (Str ℓ)) (π : Place ℓ) => σ (firstDistinct x π) := by
    refine .trans ?_ (Law.bind_comm ..)
    refine (Law.bind_const (unif _) _).symm.trans (Law.bind_congr _ fun σ => ?_)
    rw [← law_comp (law_bijective σ.bijective.comp_left)]
    exact law_congr fun x => funext fun π => by unfold firstDistinct IsNew; simp only [comp_apply, σ.injective.ne_iff]
  rw [rename, ← Law.bind_const (unif (Fin (tosses ℓ) → Str ℓ)) (distinctIndices ℓ)]
  refine (Close.of_bad _ fun x spread => ?_).mono (pr_covered_le short)
  exact law_perm_comp ((firstDistinct_injective_or x).resolve_right fun covered => spread ⟨_, covered⟩)

protected theorem Samples.distinctIndices {ℓ : ℕ → ℕ} [Width ℓ c] [Sized X s] (large : Large fun n => 2 ^ ℓ n)
    (le : max s c ≤ a := by exponents) : Samples m a fun n (_ : X n) => distinctIndices (ℓ n) := by
  rw [max_le_iff] at le
  have short : ∀ᶠ ℓ in atTop, 2 * listLength ℓ ≤ 2 ^ ℓ := by unfold listLength; clear * -; growth
  have coins : Samples m a fun n (_ : X n) => unif (Fin (tosses (ℓ n)) → Str (ℓ n)) := .unif
  have new : Computes m a fun n (x : Fin (tosses (ℓ n)) → Str (ℓ n)) k => ∀ j < k, x j ≠ x k := .of_local
  have counted := new.step fun _ _ new => (new, fun k => countBefore new k)
  have chosen := counted.step fun n x t (π : Place (ℓ n)) => x (theOnly fun k => t.1 k ∧ (t.2 k).val = π.val)
  exact (coins.andThen chosen.samples).of_close (negligible_slack large)
    ((large.tendsto_bits.eventually short).mono fun _ short _ => close_firstDistinct short)

end TriangleKeys
