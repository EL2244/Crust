import RealLDC.Statements
import Shared.Cryptography.Ideal.Simulation
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Basic
import Shared.Probability.Measure.Distance

/-!
# A decoder gives disjoint sets (Section 4.1), and disjoint sets give a decoder

Positions whose vectors do not span `e_j` leave infinitely many values of `x_j` possible, and not even a nonlinear decoder
can guess which is right. So whichever `ρ n` positions are erased, some `q` or fewer of the others must span `e_j`.
-/

noncomputable section

namespace RealLDC

open Finset MeasureTheory Function
open Cryptography (QueryAlg HasQueries)

variable {𝔽 V : Type} [RCLike 𝔽] {k n q : ℕ} {ρ ε : ℝ} {C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽} {j : Fin k}

/-! ## Sets that decode, and sets that do not -/

/-- Position `v` stores the product of its row with the message. -/
theorem row_dotProduct (C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) (x v) : C.toMatrix'.row v ⬝ᵥ x = C x v :=
  congrFun (C.toMatrix'_mulVec x) v

theorem Decodes.nonempty {a : V → Fin k → 𝔽} {σ : Finset V} (h : Decodes a σ j) : σ.Nonempty :=
  nonempty_iff_ne_empty.2 fun empty => by simp [Decodes, empty] at h

/-- If a set decodes `j`, then a decision tree can read it and output `x j`. -/
theorem Decodes.exists_tree {σ : Finset (Fin n)} (h : Decodes C.toMatrix'.row σ j) :
    ∃ T : QueryAlg (Fin n) 𝔽 𝔽, T.AtMost #σ ∧ ∀ x w, (∀ v ∈ σ, w v = C x v) → T.run w = x j := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun 𝔽).1 h
  obtain ⟨T, queries, run⟩ := (HasQueries.pi fun v : σ => HasQueries.query (R := 𝔽) v.1).map fun w => ∑ v, c v * w v
  refine ⟨T, by simpa using queries, fun x w same => ?_⟩
  rw [run, ← single_one_dotProduct j x, ← hc, sum_dotProduct]
  exact sum_congr rfl fun v _ => by rw [smul_dotProduct, row_dotProduct, ← same v v.2, smul_eq_mul]

/-- A set that does not decode `j` cannot see some message with `x j = 1`. -/
theorem exists_invisible {σ : Finset (Fin n)} (h : ¬Decodes C.toMatrix'.row σ j) : ∃ x, x j = 1 ∧ ∀ v ∈ σ, C x v = 0 := by
  obtain ⟨f, one, zero⟩ := Submodule.exists_dual_eq_one_of_notMem h
  obtain ⟨x, rfl⟩ := (dotProductEquiv 𝔽 (Fin k)).surjective f
  refine ⟨x, by simpa using one, fun v hv => ?_⟩
  rw [← row_dotProduct, dotProduct_comm]
  exact zero _ (Submodule.subset_span ⟨v, hv, rfl⟩)

/-! ## Decoders -/

omit [RCLike 𝔽] in
/-- If success is an event, then `Outputs` says just that its probability is at least `ε`. -/
theorem Decoder.outputs_iff (A : Decoder 𝔽 n q) {w y} (h : MeasurableSet {ω | (A.tree ω).run w = y}) :
    A.Outputs w y ε ↔ ε ≤ A.coins.real {ω | (A.tree ω).run w = y} :=
  ⟨fun ⟨_, _, le, sub⟩ => le.trans (measureReal_mono sub), fun le => ⟨_, h, le, fun _ => id⟩⟩

/-- A code remains decodable with more queries and fewer errors. -/
theorem IsLocallyDecodable.mono (h : IsLocallyDecodable q ρ C) {q' : ℕ} {ρ' : ℝ} (hq : q ≤ q') (hρ : ρ' ≤ ρ) :
    IsLocallyDecodable q' ρ' C := by
  obtain ⟨ε, pos, A, hA⟩ := h
  exact ⟨ε, pos, fun j => { A j with atMost := fun ω => ((A j).atMost ω).mono hq },
    fun x j w close => hA x j w (close.trans (mul_le_mul_of_nonneg_right hρ n.cast_nonneg))⟩

omit [RCLike 𝔽] in
/-- On a random input, a decoder does no better than its best fixed choices. -/
theorem Decoder.le_of_forall_tree {Ξ : Type} (A : Decoder 𝔽 n q) (μ : Law Ξ) {w : Ξ → Fin n → 𝔽} {y : Ξ → 𝔽} {c : ℝ}
    (succeeds : ∀ ξ, A.Outputs (w ξ) (y ξ) ε) (bound : ∀ ω, (μ.pr fun ξ => (A.tree ω).run (w ξ) = y ξ) ≤ c) : ε ≤ c := by
  classical
  choose s event large correct using succeeds
  calc ε ≤ μ.ex fun ξ => A.coins.real (s ξ) := μ.const_le_ex large
    _ = ∫ ω, μ.ex (fun ξ => (s ξ).indicator (fun _ => 1) ω) ∂A.coins := by
        simp only [Law.ex_eq_sum_support]
        rw [integral_finsetSum _ fun ξ _ => ((integrable_const 1).indicator (event ξ)).const_mul _]
        simp only [integral_const_mul, integral_indicator_const _ (event _), smul_eq_mul, mul_one]
    _ ≤ c := (le_abs_self _).trans (abs_integral_le_const fun ω => by
        simp only [Set.indicator_apply, ← Law.pr_eq, abs_of_nonneg (μ.pr_nonneg _)]
        exact (μ.pr_mono fun ξ => correct ξ ω).trans (bound ω))

omit [RCLike 𝔽] in
/-- Suppose that the random number `ξ i` changes the answer but not the positions in `σ`. Then a decision tree is unlikely
to read only those positions and be right. -/
theorem pr_reads_and_right_le {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} [NeZero t] (A : QueryAlg (Fin n) 𝔽 𝔽)
    {w : (ι → Fin t) → Fin n → 𝔽} {y : (ι → Fin t) → 𝔽} (i : ι) {σ : Finset (Fin n)}
    (hidden : ∀ ξ a b, ∀ v ∈ σ, w (update ξ i a) v = w (update ξ i b) v)
    (matters : ∀ ξ, Injective fun a => y (update ξ i a)) :
    (((unif (Fin t)).iid ι).pr fun ξ => (∀ v ∈ A.asked (w ξ), v ∈ σ) ∧ A.run (w ξ) = y ξ) ≤ 1 / t := by
  rw [Law.iid, ← Law.pi_resample_one _ i, Law.pr_bind]
  refine Law.ex_le_const _ fun ξ => ?_
  classical
  rw [Law.pr_map, pr_unif, Fintype.card_fin]
  refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => matters ξ ?_)) t.cast_nonneg
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact ha.2.symm.trans ((QueryAlg.run_congr fun v hv => hidden ξ a b v (hb.1 v hv)).trans hb.2)

/-- Whichever `ρ n` positions are erased, some `q` or fewer of the others decode `j`. -/
theorem IsLocallyDecodable.exists_decodes (h : IsLocallyDecodable q ρ C) (j : Fin k) {Z : Finset (Fin n)} (hZ : #Z ≤ ρ * n) :
    ∃ σ, (Disjoint σ Z ∧ #σ ≤ q) ∧ Decodes C.toMatrix'.row σ j := by
  classical
  by_contra none
  obtain ⟨ε, pos, A, hA⟩ := h
  -- Each set that the decoder might read has a message that it cannot see.
  let 𝒬 := {σ : Finset (Fin n) // Disjoint σ Z ∧ #σ ≤ q}
  choose m one zero using fun σ : 𝒬 => exists_invisible fun decodes => none ⟨σ.1, σ.2, decodes⟩
  -- Encode a random combination of these messages, and erase `Z`.
  obtain ⟨t, ht⟩ := exists_nat_gt (Fintype.card 𝒬 / ε)
  let x (ξ : 𝒬 → Fin (t + 1)) : Fin k → 𝔽 := ∑ σ, ((ξ σ : ℕ) : 𝔽) • m σ
  let w (ξ : 𝒬 → Fin (t + 1)) (v : Fin n) : 𝔽 := if v ∈ Z then 0 else C (x ξ) v
  have vary (ξ σ a) : x (update ξ σ a) = ((a : ℕ) : 𝔽) • m σ + ∑ τ ∈ univ.erase σ, ((ξ τ : ℕ) : 𝔽) • m τ := by
    simp only [x]
    rw [← add_sum_erase _ _ (mem_univ σ), update_self, sum_congr rfl fun τ hτ => by rw [update_of_ne (ne_of_mem_erase hτ)]]
  have succeeds (ξ) : (A j).Outputs (w ξ) (x ξ j) ε := by
    refine hA _ j _ (le_trans (Nat.cast_le.2 (card_le_card fun v hv => ?_)) hZ)
    exact by_contra fun out => (mem_filter.1 hv).2 (ite_eq_right out)
  have guess (T : QueryAlg (Fin n) 𝔽 𝔽) (σ : 𝒬) := pr_reads_and_right_le T (w := w) (y := (x · j)) σ (σ := σ.1 ∪ Z)
    (fun ξ a b v hv => by rcases mem_union.1 hv with hv | hv; exacts [by simp [w, vary, zero σ v hv], by simp [w, hv]])
    (fun ξ a b e => by simpa [vary, one, Fin.val_inj] using e)
  have : ε ≤ Fintype.card 𝒬 * (1 / (t + 1 : ℕ)) := (A j).le_of_forall_tree _ succeeds fun ω => by
    refine (Law.pr_mono _ fun ξ right => ?_).trans (Law.pr_exists_le_card_mul_const _ (guess ((A j).tree ω)))
    refine ⟨⟨(((A j).tree ω).asked (w ξ)).toFinset \ Z, sdiff_disjoint, ?_⟩, fun v hv => by simp [hv], right⟩
    exact (card_le_card sdiff_subset).trans ((List.toFinset_card_le _).trans (((A j).atMost ω).length_le _))
  rw [mul_one_div, le_div_iff₀ (by positivity), Nat.cast_succ] at this
  rw [div_lt_iff₀ pos] at ht
  linarith

theorem IsLocallyDecodable.length_pos (h : IsLocallyDecodable q ρ C) (hρ : 0 ≤ ρ) (hk : 0 < k) : 0 < n := by
  obtain ⟨σ, -, decodes⟩ := h.exists_decodes ⟨0, hk⟩ (Z := ∅) (by simpa using mul_nonneg hρ n.cast_nonneg)
  exact decodes.nonempty.choose.pos

/-- **Lemma 4.3.** Take as many disjoint sets as possible. If they were too few, we could erase them and find another. -/
theorem decoder_gives_matchings : DecoderGivesMatchings := by
  intro 𝔽 _ k n q ρ C h j
  obtain ⟨M, ⟨disjoint, good⟩, max⟩ := Set.exists_max_image
    {M : Finset (Finset (Fin n)) |
      (M : Set (Finset (Fin n))).Pairwise Disjoint ∧ ∀ σ ∈ M, #σ ≤ q ∧ Decodes C.toMatrix'.row σ j}
    card (Set.toFinite _) ⟨∅, by simp⟩
  refine ⟨M, ?_, disjoint, good⟩
  rw [Fintype.card_fin, div_mul_eq_mul_div]
  refine div_le_of_le_mul₀ q.cast_nonneg (Nat.cast_nonneg _) (le_of_not_gt fun few => ?_)
  obtain ⟨σ, ⟨fresh, small⟩, decodes⟩ := h.exists_decodes j (Z := M.biUnion id)
    (le_trans (by exact_mod_cast card_biUnion_le_card_mul M id q fun σ hσ => (good σ hσ).1) few.le)
  rw [disjoint_biUnion_right] at fresh
  have new : σ ∉ M := fun hσ => decodes.nonempty.ne_empty (disjoint_self.1 (fresh σ hσ))
  refine (card_lt_card (ssubset_insert new)).not_ge (max _ ⟨?_, forall_mem_insert _ _ _ |>.2 ⟨⟨small, decodes⟩, good⟩⟩)
  rw [coe_insert]
  exact disjoint.insert fun τ hτ _ => ⟨fresh τ hτ, (fresh τ hτ).symm⟩

/-! ## Decoders that query a random set -/

/-- To decode, it is enough to draw a set that has a fair chance of being small, of decoding, and of avoiding the errors. -/
theorem isLocallyDecodable_of_laws (μ : Fin k → Law (Finset (Fin n))) (pos : 0 < ε)
    (h : ∀ j (Z : Finset (Fin n)), #Z ≤ ρ * n →
      ε ≤ (μ j).pr fun σ => (Disjoint σ Z ∧ #σ ≤ q) ∧ Decodes C.toMatrix'.row σ j) : IsLocallyDecodable q ρ C := by
  have tree (j σ) : ∃ T : QueryAlg (Fin n) 𝔽 𝔽, T.AtMost q ∧
      (#σ ≤ q ∧ Decodes C.toMatrix'.row σ j → ∀ x w, (∀ v ∈ σ, w v = C x v) → T.run w = x j) := by
    by_cases good : #σ ≤ q ∧ Decodes C.toMatrix'.row σ j
    · exact good.2.exists_tree.imp fun T hT => ⟨hT.1.mono good.1, fun _ => hT.2⟩
    · exact ⟨.ret 0, by simp, fun h => absurd h good⟩
  choose T queries run using tree
  refine ⟨ε, pos, fun j => ⟨Finset (Fin n), (μ j).toMeasure, T j, queries j⟩, fun x j w close => ?_⟩
  rw [Decoder.outputs_iff _ .of_discrete, Law.toMeasure_real _ .of_discrete]
  refine (h j _ close).trans (Law.pr_mono _ fun σ ⟨⟨clean, small⟩, decodes⟩ => run j σ ⟨small, decodes⟩ x w ?_)
  simpa [disjoint_left] using clean

/-- Definition 1.1 without probabilities or algorithms: whichever `ρ n` positions are erased, each symbol is decoded by
`q` or fewer of the others. -/
theorem isLocallyDecodable_iff : IsLocallyDecodable q ρ C ↔
    ∀ j (Z : Finset (Fin n)), #Z ≤ ρ * n → ∃ σ, (Disjoint σ Z ∧ #σ ≤ q) ∧ Decodes C.toMatrix'.row σ j := by
  classical
  refine ⟨fun h j _ => h.exists_decodes j, fun h => isLocallyDecodable_of_laws (ε := 1 / Fintype.card (Finset (Fin n)))
    (fun _ => unif _) (by positivity) fun j Z hZ => ?_⟩
  obtain ⟨σ, hσ⟩ := h j Z hZ
  rw [pr_unif]
  gcongr
  exact Nat.one_le_cast.2 (card_pos.2 ⟨σ, mem_filter.2 ⟨mem_univ σ, hσ⟩⟩)

/-- The converse of Lemma 4.3. A decoder queries a random set of the matching. Each error spoils at most one set. -/
theorem matchings_give_decoder : MatchingsGiveDecoder := by
  intro 𝔽 _ k n q ρ γ C hn hρ lt h
  choose M large disjoint good using h
  simp only [Fintype.card_fin] at large
  have hγ : 0 < γ := hρ.trans_lt lt
  have pos (j) : (0 : ℝ) < #(M j) := (mul_pos hγ (Nat.cast_pos.2 hn)).trans_le (large j)
  refine isLocallyDecodable_of_laws (fun j => unifOn (M j) (card_pos.1 (Nat.cast_pos.1 (pos j))))
    (sub_pos.2 ((div_lt_one hγ).2 lt)) fun j Z hZ => ?_
  have spoiled : #{σ ∈ M j | ¬Disjoint σ Z} ≤ #Z :=
    card_le_card_of_forall_subsingleton (fun σ v => v ∈ σ)
      (fun σ hσ => (not_disjoint_iff.1 (mem_filter.1 hσ).2).imp fun _ => And.symm)
      fun v _ σ hσ τ hτ => (disjoint j).eq (mem_filter.1 hσ.1).1 (mem_filter.1 hτ.1).1 (not_disjoint_iff.2 ⟨v, hσ.2, hτ.2⟩)
  refine le_trans ?_ (Law.pr_mono_support _ (E := fun σ => ¬¬Disjoint σ Z) (by simp +contextual [good j]))
  rw [Law.pr_not, pr_unifOn, sub_le_sub_iff_left, div_le_div_iff₀ (pos j) hγ]
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.2 spoiled).trans hZ) hγ.le, mul_le_mul_of_nonneg_left (large j) hρ]

/-! ## A decoder that queries one random position -/

/-- Read a random position, and apply `g` to it. -/
def Decoder.sample [NeZero n] (g : 𝔽 → 𝔽) : Decoder 𝔽 n 1 where
  Ω := Fin n
  coins := (unif (Fin n)).toMeasure
  tree v := .ask v fun y => .ret (g y)
  atMost _ _ := by simp

theorem Decoder.sample_outputs [NeZero n] (g : 𝔽 → 𝔽) {w : Fin n → 𝔽} {y : 𝔽} (close : hammingDist w (fun _ => y) ≤ ρ * n) :
    (Decoder.sample g).Outputs w (g y) (1 - ρ) := by
  refine ⟨{v | ¬w v ≠ y}, trivial, ?_, fun v hv => congrArg g (not_not.1 hv)⟩
  refine le_trans ?_ ((unif (Fin n)).toMeasure_real .of_discrete).ge
  refine le_trans (sub_le_sub_left ?_ 1) (Law.pr_not _ fun v => w v ≠ y).ge
  rwa [pr_unif, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))]

end RealLDC
