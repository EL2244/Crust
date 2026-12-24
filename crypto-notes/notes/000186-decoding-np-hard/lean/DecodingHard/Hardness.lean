import DecodingHard.Reduction
import DecodingHard.Isolation
import DecodingHard.Background.Collapse

/-!
# The hardness theorems (Section 6)

The chain of reductions is: circuit satisfiability, quadratic systems, quadratic systems with at most one solution,
bounded-distance decoding. Only the middle step is randomized.
-/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem

/-! ## The light word is the pattern of errors -/

section
variable {N K : ℕ} {Q : QuadraticSystem} {C : LinearCode F2 (Fin N)} {y : Word N} {light δ δ' : ℝ}

theorem Reflects.distanceAtLeast (h : Reflects Q C y light (Set.Icc δ δ')) (unique : Q.solutions.Subsingleton) :
    C.DistanceAtLeast (δ * N) := fun c hc nonzero =>
  (mul_le_mul_of_nonneg_right (h.distance unique c hc nonzero).1 N.cast_nonneg).trans (hammingNorm_eq_rwt_mul c).ge

theorem within_iff_light (pos : 0 < N) (hK : 0 < K) (c : Word N) : hammingDist y c ≤ N / K ↔ rwt (y + c) ≤ 1 / K := by
  rw [Nat.le_div_iff_mul_le hK, ← Nat.cast_le (α := ℝ), Nat.cast_mul, hammingDist_eq_rwt_mul, mul_right_comm,
    mul_le_iff_le_one_left (Nat.cast_pos.2 pos), le_div_iff₀ (Nat.cast_pos.2 hK)]

theorem Reflects.within_iff (h : Reflects Q C y (1 / K) (Set.Icc δ δ')) (pos : 0 < N) (hK : 0 < K) (gap : 1 / K < δ) :
    (∃ c ∈ C, hammingDist y c ≤ N / K) ↔ Q.solutions.Nonempty := by
  simp only [within_iff_light pos hK]
  exact ⟨fun ⟨c, hc, near⟩ => Set.nonempty_iff_ne_empty.2 fun none => gap.not_ge ((h.far none c hc).1.trans near), h.close⟩

end

theorem exists_one_div_lt {x : ℝ} (h : 0 < x) : ∃ K : ℕ, 0 < K ∧ 1 / K < x :=
  let ⟨K, lt⟩ := exists_nat_one_div_lt h
  ⟨K + 1, K.succ_pos, by exact_mod_cast lt⟩

/-- **Proposition 6.1.** With at most one solution, the reduction to decoding is deterministic. -/
theorem uniqueSolvability_reducesTo_BDD {α : ℝ} (hα : 0 < α) : UniqueSolvability.ReducesTo (BDD α) := by
  obtain ⟨K, hK, small⟩ := exists_one_div_lt (x := min (1 / 4) (1 / 4 * α)) (lt_min (by norm_num) (by positivity))
  obtain ⟨gap, fraction⟩ := lt_min_iff.1 small
  obtain ⟨f, hf, spec⟩ := exists_gap (θ := 1 / K) (by positivity)
  have promise (Q) (unique : Q.solutions.Subsingleton) : (f Q).code.DistanceAtLeast (((f Q).N / K : ℕ) / α) := by
    refine ((spec Q).2.distanceAtLeast unique).mono le_rfl ((div_le_iff₀ hα).2 (Nat.cast_div_le.trans ?_))
    rw [div_eq_mul_one_div]
    linarith [mul_le_mul_of_nonneg_left fraction.le (f Q).N.cast_nonneg]
  have answer (Q) := (spec Q).2.within_iff (spec Q).1 hK gap
  refine ⟨fun Q => (f Q, (f Q).N / K), by polytime, fun Q ⟨z, one⟩ => ?_, fun Q (none : Q.solutions = ∅) => ?_⟩
  · exact ⟨promise Q (one ▸ Set.subsingleton_singleton), (answer Q).2 (one ▸ Set.singleton_nonempty z)⟩
  · exact ⟨promise Q (none ▸ Set.subsingleton_empty), fun near => ((answer Q).1 near).ne_empty none⟩

/-! ## Theorem 1.2 -/

theorem BDD_hard {α : ℝ} (hα : 0 < α) : NPHardUnderRandomizedReductions (BDD α) :=
  (isolate circuitSAT_reducesTo_solvability).trans (uniqueSolvability_reducesTo_BDD hα)

/-- Any language in NP will do in place of circuit satisfiability. -/
theorem reduces_BDD_of_mem_NP {α : ℝ} (hα : 0 < α) {L : Lang} (hL : L ∈ NP) : OneSidedReduces (ofSet L) (BDD α) :=
  (isolate ((npHard_circuitSAT L hL).trans circuitSAT_reducesTo_solvability)).trans (uniqueSolvability_reducesTo_BDD hα)

/-- **Theorem 1.2.** -/
theorem bounded_distance_decoding_is_hard : BoundedDistanceDecodingIsHard := fun _ hα =>
  ⟨BDD_hard hα, (BDD_hard hα).NP_eq_RP, (BDD_hard hα).NP_subset_PPoly⟩

/-- For `α < 1/2`, the promise implies `d(C) ≥ 2w + 1`. -/
theorem below_half_distance {N w : ℕ} {C : LinearCode F2 (Fin N)} {α : ℝ} (hα : 0 < α) (half : α < 1 / 2)
    (promise : C.DistanceAtLeast (w / α)) : C.DistanceAtLeast (2 * w + 1) := fun c hc nonzero => by
  have pos : (0 : ℝ) < hammingNorm c := Nat.cast_pos.2 (hammingNorm_pos_iff.2 nonzero)
  have : (2 * w : ℝ) < hammingNorm c := by
    linarith [(div_le_iff₀ hα).1 (promise c hc nonzero), mul_lt_mul_of_pos_left half pos]
  exact_mod_cast (show 2 * w < hammingNorm c by exact_mod_cast this)

open Matrix LinearCode in
/-- The syndrome of the received word is that of the pattern of errors. -/
theorem reducesTo_syndromeDecoding : (DecodingWithDistance fun w => 2 * w + 1).ReducesTo SyndromeDecoding := by
  have promise (x : Instance × ℕ) (far : x.1.code.DistanceAtLeast (2 * x.2 + 1)) :=
    independent_columns (H := (kernelProjection x.1.G)ᵀ) (d := 2 * x.2 + 1)
      (by rw [ofParityCheck_kernelProjection]; exact_mod_cast far)
  have answer (x : Instance × ℕ) : (∃ e, hammingNorm e ≤ x.2 ∧ (kernelProjection x.1.G)ᵀ *ᵥ e = (kernelProjection x.1.G)ᵀ *ᵥ x.1.y) ↔
      ∃ c ∈ x.1.code, hammingDist x.1.y c ≤ x.2 := by
    rw [Instance.code, ← ofParityCheck_kernelProjection]
    refine ⟨fun ⟨e, light, same⟩ => ⟨x.1.y - e, ?_, ?_⟩, fun ⟨c, hc, near⟩ => ⟨x.1.y - c, ?_, ?_⟩⟩
    · rw [mem_ofParityCheck, mulVec_sub, same, sub_self]
    · rwa [hammingDist_eq_hammingNorm_sub, sub_sub_cancel]
    · rwa [← hammingDist_eq_hammingNorm_sub]
    · rw [mulVec_sub, mem_ofParityCheck.1 hc, sub_zero]
  exact ⟨fun x => ⟨x.1.N, x.1.N, 2 * x.2 + 1, (kernelProjection x.1.G)ᵀ, (kernelProjection x.1.G)ᵀ *ᵥ x.1.y, x.2⟩, by polytime,
    fun x h => ⟨⟨promise x h.1, le_rfl⟩, (answer x).2 h.2⟩, fun x h => ⟨⟨promise x h.1, le_rfl⟩, mt (answer x).1 h.2⟩⟩

theorem barg_vardy : BargVardy :=
  have pos : (0 : ℝ) < 1 / 4 := by norm_num
  have half : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hard : NPHardUnderRandomizedReductions (DecodingWithDistance fun w => 2 * w + 1) :=
    OneSidedReduces.trans (BDD_hard pos) ⟨fun x => x, by polytime, fun _ => And.imp_left (below_half_distance pos half),
      fun _ => And.imp_left (below_half_distance pos half)⟩
  ⟨hard, hard.trans reducesTo_syndromeDecoding⟩

/-! ## Finding the codeword -/

/-- A nearby codeword can be checked. -/
theorem pdec_near : PDec (ext enc fun x : Instance × ℕ => Word x.1.N)
    fun p => p.2 ∈ p.1.1.code ∧ hammingDist p.1.1.y p.2 ≤ p.1.2 :=
  .and (PDec.memSpan (K := fun _ => F2) (.const F2) (ptime_generator (by polytime)).rows PTime.var) (by polytime)

/-- Run the decoder, and check what it returns. -/
theorem Correctable.inBPP {allowed : Instance → ℕ → Prop} (h : Correctable allowed) {X : Type} [Coded X] {A : PromiseProblem X}
    (I : X → Instance) (ok : ∀ a, Word (I a).N → Prop) (hI : PolyTime I)
    (hok : PDec (ext enc fun a => Word (I a).N) fun x => ok x.1 x.2)
    (yes : ∀ a ∈ A.yes, ∃ c ∈ (I a).code, allowed (I a) (hammingDist (I a).y c) ∧ ok a c) (no : ∀ a ∈ A.no, ∀ c, ¬ok a c) :
    A.InBPP := by
  obtain ⟨decode, t, hdecode, corrects⟩ := h
  have run := hdecode.ptime.pull _ (show PTime (ext enc fun _ : X => List Bool) fun x => (I x.1, x.2) by polytime)
  refine inBPP_iff.2 <| .of_gap (fun a r => ok a (decode (I a, r))) (PDec.substAlong (p := ok) hok Sigma.fst ptree_ext run).pIn
    (hI.ptime.codeLength.poly t) (.const 3) (.const 1) (fun _ => Nat.succ_pos _) (fun a h => ?_)
    fun a h => (coinProb_eq_zero fun _ => no a h _).trans_le (by norm_num)
  obtain ⟨c, hc, few, accepted⟩ := yes a h
  exact le_trans (by norm_num) ((corrects (I a) c hc few).trans (coinProb_mono fun r _ eq => (congrArg (ok a) eq).mpr accepted))

theorem correcting_is_hard : CorrectingIsHard := fun _ hα _ h => (BDD_hard hα).NP_eq_RP <|
  h.inBPP Prod.fst (fun x c => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.2) PTime.self.fst.polyTime pdec_near
    (fun _ ⟨promise, c, hc, near⟩ =>
      ⟨c, hc, promise.mono le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.2 near) hα.le), hc, near⟩)
    fun _ no c near => no.2 ⟨c, near⟩

theorem finding_is_hard : FindingIsHard := fun _ hα ⟨find, t, hfind, finds⟩ => (BDD_hard hα).NP_eq_RP
  ⟨{p | find p ∈ p.1.1.code ∧ hammingDist p.1.1.y (find p) ≤ p.1.2}, t,
    (PDec.substAlong (p := fun (x : Instance × ℕ) (c : Word x.1.N) => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.2) pdec_near
      Prod.fst PTree.self.fst hfind.ptime).polyDecidable,
    finds, fun _ no => (coinProb_eq_zero fun _ near => no.2 ⟨_, near⟩).trans_le (by norm_num)⟩

/-! ## Theorem 1.3 -/

/-- Within half the minimum distance there is at most one codeword. -/
theorem eq_of_near {N w : ℕ} {C : LinearCode F2 (Fin N)} (far : C.DistanceAtLeast (2 * w + 1)) {y c c' : Word N}
    (h : c ∈ C ∧ hammingDist y c ≤ w) (h' : c' ∈ C ∧ hammingDist y c' ≤ w) : c = c' :=
  (LinearCode.distanceAtLeast_iff.1 far).eq_of_close (y := y) h.1 h'.1
    (by exact_mod_cast (show hammingDist y c + hammingDist y c' < 2 * w + 1 by omega))

/-- **Theorem 1.3.** -/
theorem complete_for_promise_UP : CompleteForPromiseUP := fun _ hα half =>
  ⟨inUP_iff.2 ⟨fun x => x.1.N, fun x c => c ∈ x.1.code ∧ hammingDist x.1.y c ≤ x.2, by polytime, pdec_near,
      fun _ ⟨promise, c, near⟩ => ⟨c, near, fun _ near' => eq_of_near (below_half_distance hα half promise) near' near⟩,
      fun _ no c near => no.2 ⟨c, near⟩⟩,
    fun _ _ _ hA => hA.reducesTo_uniqueSolvability.trans (uniqueSolvability_reducesTo_BDD hα)⟩

theorem deterministic_hardness_iff : DeterministicHardnessIff := fun α hα half =>
  let ⟨member, hard⟩ := complete_for_promise_UP α hα half
  ⟨fun h => Set.Subset.antisymm (fun L hL => InUP.of_reducesTo (h L hL) member) UP_subset_NP,
    fun h L hL => hard _ (ofSet L) (h.subset hL)⟩

end DecodingHard
