import PRFDepth.Distinguisher.Explicit
import PRFDepth.LowerBounds.Functions
import PRFDepth.LowerBounds.OneWayFunctions
import PRFDepth.LowerBounds.Truncation
import PRFDepth.LowerBounds.Counting
import PRFDepth.Constructions.Results
/-!
# The depth of GGM is necessary for black-box pseudorandom functions

We look for an adversary that breaks the construction and is useless to a reduction. It gives each string a score: the total
weight of the ways to obtain the string from some seed by lying about the generator's answers, with a penalty for each lie
(`Score/Definition`). It accepts if the score exceeds a random threshold. True outputs have score 1, and three lemmas do the
rest.

1. `stability`: planting a challenge at a random seed hardly moves a score.
2. `soundness`: each round divides the cost of a random string by at most `ρ`, so a long one has a tiny score.
3. `coupling`: an adversary that rarely notices a planted challenge gives a reduction little advantage.

Together they show that a generator whose output is too long for its rounds has a useless distinguisher
(`Construction.Bounds.exists_useless`). This file draws the conclusions. Proposition 6.1 is in `Distinguisher/Explicit`, and
the constructions that meet the bounds are in the folder `Constructions`.
-/
namespace PRFDepth
open Complexity Cryptography Shared Filter

variable {m r : ℕ → ℕ}

/-! ## Generators -/

theorem rounds_bound_stretch : RoundsBoundStretch := by
  intro σ m r G hσ hm seeds rounds few secure γ hγ
  by_contra longer
  have long := tooLong_of_stretch hσ hm seeds rounds few hγ ((not_eventually.1 longer).mono fun _ => lt_of_not_ge)
  exact long.defeats_prg.not_reducesTo (secure 1)

/-- Where `2 ^ r` exceeds the length of the output there is nothing to prove, and we drop the output. Elsewhere `r = O(log n)`,
because the output has no more bits than the seed and the answers. -/
theorem each_round_at_most_doubles : EachRoundAtMostDoubles := by
  intro r G seeds rounds secure γ hγ
  let shallow (n : ℕ) := 2 ^ r n ≤ G.outputLength n
  have few : ExponentAtMost (fun n => if shallow n then r n else 0) 0 := by
    obtain ⟨w, l, hw, hl, within⟩ := rounds
    refine subpolynomial_of_two_pow
      ((by fun_prop : PolyBounded fun n => 4 * (n + 2 * l n * w n + 1) ^ 2).of_eventually_le ?_)
    filter_upwards [secure.output_le within (B := fun n => 2 * l n) fun _ _ => Nat.mul_le_mul_left 2] with n short
    split_ifs with h
    · have square (r : ℕ) : (r + 1) * (r + 1) ≤ 4 * 2 ^ r := by
        induction r with
        | zero => simp
        | succ r ih => have := @Nat.lt_two_pow_self r; rw [pow_succ]; nlinarith
      have linear : 2 ^ r n ≤ (n + 2 * l n * w n + 1) * (r n + 1) := (h.trans short).trans (by rw [seeds]; nlinarith)
      have small : r n + 1 ≤ 4 * (n + 2 * l n * w n + 1) :=
        Nat.le_of_mul_le_mul_right ((square _).trans (by linarith)) (r n).succ_pos
      exact linear.trans ((Nat.mul_le_mul_left _ small).trans_eq (by ring))
    · exact Nat.one_le_iff_ne_zero.2 (by positivity)
  filter_upwards [rounds_bound_stretch 2 _ _ (G.onlyAt shallow) one_le_two (.of_forall (by simp)) seeds (rounds.onlyAt _) few
    (secure.truncate _) γ hγ, eventually_ge_atTop 1] with n bound pos
  by_cases h : shallow n
  · simpa [h] using bound
  · calc (G.outputLength n : ℝ) ≤ 1 * 2 ^ r n * 1 := by rw [one_mul, mul_one]; exact_mod_cast le_of_not_ge h
      _ ≤ _ := by gcongr; exacts [by linarith, Nat.one_le_cast.2 pos]

theorem no_stretch_from_one_way_functions : NoStretchFromOneWayFunctions := by
  intro r G seeds rounds few secure γ hγ
  by_contra longer
  have long := tooLong_of_stretch (g := G.onGenerator) le_rfl (.of_forall (by simp)) seeds rounds.onGenerator few hγ
    ((not_eventually.1 longer).mono (by simp))
  exact (Game.Defeats.oneWay (G := G.prgGame) long.defeats_prg).not_reducesTo (secure 1)

theorem distinguisher_defeats_lists : DistinguisherDefeatsLists := by
  intro m r w l σ G seeds within calls hσ hm R polynomial
  obtain ⟨H, long⟩ := exists_rough_bounds within calls hσ hm
  obtain ⟨f, T, accepts, rejects, useless⟩ := H.exists_useless R polynomial
  refine ⟨f, T, accepts, ?_, useless⟩
  filter_upwards [rejects, eventually_ge_atTop 1] with n rejects pos enough
  exact rejects (long n pos le_rfl ((Nat.mul_le_mul_left _ (by rw [seeds]; omega)).trans enough))

/-! ## Pseudorandom functions -/

theorem no_reduction_chosen_afterwards : NoReductionChosenAfterwards := by
  intro m F sizes few
  obtain ⟨c, hc, long⟩ := few.atPoints_tooLong sizes.key
  exact ⟨c, weakPRF_defeats sizes (by fun_prop) hc (long _ _), prf_defeats sizes (by fun_prop) hc (long _)⟩

theorem no_prf_with_few_rounds : NoPRFWithFewRounds := by
  intro m F sizes few
  obtain ⟨c, weak, ordinary⟩ := no_reduction_chosen_afterwards m F sizes few
  exact ⟨fun secure => weak.not_reducesTo (secure c), fun secure => ordinary.not_reducesTo (secure c)⟩

theorem rounds_from_linear_stretch : RoundsFromLinearStretch := by
  rintro m r hm (⟨F, sizes, rounds, secure⟩ | ⟨F, sizes, rounds, secure⟩) <;> by_contra shallow
  · exact (no_prf_with_few_rounds m F sizes (rounds.few_of_linear hm shallow)).1 secure
  · exact (no_prf_with_few_rounds m F sizes (rounds.few_of_linear hm shallow)).2 secure

theorem rounds_from_polynomial_stretch : RoundsFromPolynomialStretch := by
  rintro m r hm (⟨F, sizes, rounds, secure⟩ | ⟨F, sizes, rounds, secure⟩) <;> by_contra shallow
  · exact (no_prf_with_few_rounds m F sizes (rounds.few_of_polynomial hm shallow)).1 secure
  · exact (no_prf_with_few_rounds m F sizes (rounds.few_of_polynomial hm shallow)).2 secure

/-- From a one-way function, `O(log n)` rounds are too few even for a list of reductions. -/
theorem defeats_oneWayness {F : Construction fun k => k} (sizes : F.HasPRFSizes) (rounds : F.HasRounds r)
    (shallow : ¬Superlogarithmic r) :
    ∃ c, (F.weakPRFGame (· ^ c)).Defeats c oneWayness ∧ (F.prfGame (· ^ c)).Defeats c oneWayness := by
  obtain ⟨c, weak, ordinary⟩ := no_reduction_chosen_afterwards _ F.onGenerator ⟨sizes.key, sizes.domain, sizes.output⟩
    (rounds.onGenerator.few_of_linear (by growth) shallow)
  exact ⟨c, .oneWay weak, .oneWay ordinary⟩

theorem rounds_from_one_way_functions : RoundsFromOneWayFunctions := by
  rintro r (⟨F, sizes, rounds, secure⟩ | ⟨F, sizes, rounds, secure⟩) <;> by_contra shallow <;>
    obtain ⟨c, weak, ordinary⟩ := defeats_oneWayness sizes rounds shallow
  · exact weak.not_reducesTo (secure c)
  · exact ordinary.not_reducesTo (secure c)

/-! ## The exact depth -/

/-- The tree gives both kinds of function, in any number of rounds that is at least its depth. -/
theorem prfInRounds_of_tree {b : ℕ → ℕ} (room : ∀ k, 2 ^ b k * k ≤ m k) (hm : PolyBounded m)
    (deep : Superlogarithmic fun n => min (r n) n * b n) :
    PRFInRounds (pseudorandomness m) r ∧ WeakPRFInRounds (pseudorandomness m) r := by
  obtain ⟨F, -, sizes, within, ordinary, weak⟩ := tree_attains_depth m b _ room hm PolyBounded.id.min_right deep
  have rounds : F.HasRounds r :=
    ⟨_, _, .const 1, .id, fun n key x => (within n key x).mono (min_le_left ..) le_rfl fun _ => id⟩
  exact ⟨⟨F, sizes, rounds, ordinary⟩, F, sizes, rounds, weak⟩

theorem depth_of_ggm : DepthOfGGM := fun r =>
  have necessary := rounds_from_linear_stretch (2 * ·) r (by growth)
  have sufficient (deep : Superlogarithmic r) := prfInRounds_of_tree (m := (2 * ·)) (r := r) (b := fun _ => 1)
    (fun _ => le_rfl) (by fun_prop) (by simpa using deep.min superlogarithmic_id)
  ⟨⟨fun h => necessary (.inr h), fun h => (sufficient h).1⟩, fun h => necessary (.inl h), fun h => (sufficient h).2⟩

/-- An output of `k ^ 2` bits holds about `k` seeds. -/
theorem room_in_square (k : ℕ) : 2 ^ Nat.log 2 k * k ≤ k ^ 2 := by
  rcases eq_or_ne k 0 with rfl | pos
  exacts [by simp, (Nat.mul_le_mul_right k (Nat.pow_log_le_self 2 pos)).trans (sq k).ge]

theorem depth_of_wide_ggm : DepthOfWideGGM := fun r =>
  have necessary := rounds_from_polynomial_stretch (· ^ 2) r (by fun_prop)
  have sufficient (deep : Tendsto r atTop atTop) := prfInRounds_of_tree (r := r) room_in_square (by fun_prop)
    (superlogarithmic_mul_log (tendsto_inf_atTop _ deep tendsto_id))
  ⟨⟨fun h => necessary (.inr h), fun h => (sufficient h).1⟩, fun h => necessary (.inl h), fun h => (sufficient h).2⟩

/-! ## Polynomial time -/

theorem constructions_are_covered : ConstructionsAreCovered := fun _ _ _ _ key ⟨_, hP, short⟩ time =>
  time.hasRounds key ⟨_, pbound_of_polyBounded hP, by simpa only [codeLength_eq] using short⟩

theorem reductions_are_covered : ReductionsAreCovered := fun _ G _ _ => exists_list_of_machines G

theorem inverters_are_covered : InvertersAreCovered := by
  intro G _ _ coins M hcoins hM
  obtain ⟨rounds, -, -, c, short⟩ := hM
  let input (x : Σ k, Str (coins k) × Str k) : ℕ × Point × Point := (x.1, ⟨_, x.2.1⟩, ⟨_, x.2.2⟩)
  have k : PTime (fun x : Σ k, Str (coins k) × Str k => enc x.1) fun x => x.1 := PTree.self
  have size : PSize (fun x => enc x.1) input := k.size.pair
    (.pair (psize_point (pbound_comp (polyBounded_of_polyTime hcoins) k.pbound)) (psize_point k.pbound))
  obtain ⟨S, hS, le⟩ := exists_polyBounded ((rounds.ptime.pbound.pull_of_size input size).add ((size.add (.const 1)).pow c))
  simp only [codeLength_eq] at short
  obtain ⟨R, polynomial, same⟩ := exists_reduction (G := G) (H := oneWayness) (fun k => unif (Str (coins k)))
    (fun k c y O (i : Fin k) => orZero (M.run (G.asBoth O) (input ⟨k, c, y⟩)).2 i) hS
    fun k c y => ((inRounds_run _ _ G.asBoth fun l hl => inRounds_asBoth _ ((short _ l hl).trans
      (le_of_add_le_right (le ⟨k, c, y⟩)))).of_le (le_of_add_le_left (le ⟨k, c, y⟩))).map fun p (i : Fin k) => orZero p.2 i
  refine ⟨R, polynomial, fun f A k => le_of_le_of_eq (Law.ex_mono _ fun c => Law.pr_mono _ fun z => ?_) (same f A k).symm⟩
  have preimage (p : Point) (h : f.answer p = f.answer ⟨k, z⟩) : f ⟨k, fun i => orZero p.2 i⟩ = f ⟨k, z⟩ := by
    obtain ⟨j, x⟩ := p
    obtain ⟨rfl, same⟩ := Sigma.mk.inj h
    rw [show (fun i : Fin j => orZero x i) = x from funext fun i => dite_eq_left i.2]
    exact eq_of_heq same
  exact preimage _

theorem no_machine_chosen_afterwards : NoMachineChosenAfterwards := by
  intro m F _ hm sizes few
  obtain ⟨c, weak, ordinary⟩ := no_reduction_chosen_afterwards m F sizes few
  exact ⟨c, weak.machines hm, ordinary.machines hm⟩

theorem PolyTimePRFInRounds.prfInRounds : PolyTimePRFInRounds m r → PolyBounded m → PRFInRounds (pseudorandomness m) r
  | ⟨F, time, secure⟩, hm =>
    ⟨_, Construction.function_sizes F, time.hasRounds .id (by dsimp only; ptime), fun c => (secure c).reducesTo hm⟩

theorem PolyTimeWeakPRFInRounds.weakPRFInRounds :
    PolyTimeWeakPRFInRounds m r → PolyBounded m → WeakPRFInRounds (pseudorandomness m) r
  | ⟨F, time, secure⟩, hm =>
    ⟨_, Construction.function_sizes F, time.hasRounds .id (by dsimp only; ptime), fun c => (secure c).reducesTo hm⟩

theorem depth_of_ggm_in_poly_time : DepthOfGGMInPolyTime := fun r hr =>
  have sufficient (deep : Superlogarithmic r) := hashedTree_inPolyTime (m := (2 * ·)) (b := fun _ => 1) (fun _ => le_rfl)
    (by polytime) (by polytime) hr (by simpa using deep)
  ⟨⟨fun h => (depth_of_ggm r).1.1 (h.prfInRounds (by fun_prop)), fun h => (sufficient h).1⟩,
    fun h => (depth_of_ggm r).2.1 (h.weakPRFInRounds (by fun_prop)), fun h => (sufficient h).2⟩

/-- For example, `log² n` rounds are enough. -/
example : PolyTimePRFInRounds (2 * ·) fun n => Nat.log 2 n * Nat.log 2 n :=
  (depth_of_ggm_in_poly_time _ (by polytime)).1.2 (superlogarithmic_mul_log (by growth))

theorem depth_of_wide_ggm_in_poly_time : DepthOfWideGGMInPolyTime := fun r hr =>
  have sufficient (deep : Tendsto r atTop atTop) := hashedTree_inPolyTime room_in_square (by polytime) (by polytime) hr
    (superlogarithmic_mul_log deep)
  ⟨⟨fun h => (depth_of_wide_ggm r).1.1 (h.prfInRounds (by fun_prop)), fun h => (sufficient h).1⟩,
    fun h => (depth_of_wide_ggm r).2.1 (h.weakPRFInRounds (by fun_prop)), fun h => (sufficient h).2⟩

theorem stretch_of_ggm_in_poly_time : StretchOfGGMInPolyTime := by
  intro σ r hσ hr leaves
  have : NeZero σ := ⟨by omega⟩
  refine ⟨allLeaves_inPolyTime σ hr leaves, fun M ⟨G, time, secure⟩ => ?_⟩
  exact rounds_bound_stretch σ _ r (.generator M G) (by exact_mod_cast NeZero.pos σ) (.of_forall (by simp)) (fun _ => rfl)
    (time.hasRounds .id (.const Unit)) (subpolynomial_of_two_pow (leaves.mono fun _ => Nat.pow_le_pow_left hσ _))
    fun c => (secure c).reducesTo (by fun_prop)

end PRFDepth
