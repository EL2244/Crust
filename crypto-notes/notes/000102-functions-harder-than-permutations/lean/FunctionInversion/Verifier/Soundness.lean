import FunctionInversion.Verifier.Rounds

/-!
# On a uniform function, the verifier counts few meetings

Lemma 8.4. It is proved for a witness whose entries are drawn one after another, without a look at the function. A
fixed witness is one case, and the guess of the ideal experiment is another.
-/

noncomputable section
namespace FunctionInversion
open Finset Real

variable [Parameters] [Setting] {m : ℕ}

/-- A round whose entries are drawn without a look at the function. -/
def blindRound (prior : List Trial → Law ℕ) : Law Round :=
  (unif Location).bind fun e => (blindTrials prior k).map (Round.mk e)

theorem roundPasses_eq_of_agree {Z : List Round} {e : Fin (m + 1) → Location} {f g : U → Y}
    (agree : ∀ x ∈ knownWithSegment Z e f, g x = f x) (τs : List Trial) :
    roundPasses Z e g τs = 𝟙[Good Z e f] * passCount (roundTrees Z e f) τs g :=
  congrArg (fun D => 𝟙[meetChance D ≤ 1 / (P : ℝ) ^ 74] * passCount D τs g) (roundTrees_determined Z e f g agree)

theorem roundPasses_congr {Z : List Round} {e : Fin (m + 1) → Location} {f g : U → Y} {τs : List Trial}
    (agree : ∀ x ∈ knownWithSegment Z e f, g x = f x) (covered : ∀ τ ∈ τs, ∀ x ∈ τ.covered (e 0) f, g x = f x) :
    roundPasses Z e g τs = roundPasses Z e f τs := by
  rw [roundPasses_eq_of_agree agree, roundPasses, passCount_congr (roundTrees Z e f) (f := f)]
  intro τ hτ i le
  exact Tree.adaptive _ i f g fun x hx => covered τ hτ x (roundTrees_subset_covered Z e f τ (Tree.first_mono _ le f hx))

/-- The verifier's count is determined by the values that it has read. -/
theorem K_determined (extra : Fin m → Location) : ∀ Z, DeterminedBy (known Z extra) fun f => K extra f Z
  | [], _, _, _ => rfl
  | R :: Z, f, g, agree => by
    have earlier : ∀ x ∈ known Z extra f, g x = f x := fun x hx => agree x <| mem_known.2 <|
      (mem_known.1 hx).imp (.imp fun _ => .imp_left (.tail R)) (.imp_left (.imp fun _ => .imp_left (.tail R)))
    have segment : ∀ x ∈ knownWithSegment Z (Fin.cons R.location extra) f, g x = f x := by
      rw [knownWithSegment_cons]
      exact forall_mem_union.2 ⟨earlier, fun x hx => agree x (mem_known.2 (.inl ⟨R, .head Z, hx⟩))⟩
    have covered : ∀ τ ∈ R.trials, ∀ x ∈ τ.covered R.location f, g x = f x :=
      fun τ hτ x hx => agree x (mem_known.2 (.inr (.inl ⟨R, .head Z, τ, hτ, hx⟩)))
    exact congrArg₂ (· + ·) (K_determined extra Z f g earlier) (roundPasses_congr segment covered)

/-- Given all that is known after phase 2, a round multiplies `P ^ (26 K) / 2 ^ |ω|` by at most 1 in expectation. -/
theorem round_sound {prior : List Trial → Law ℕ} (short : ∀ τs, ∀ l ∈ (prior τs).support, l ≤ L) (Z : List Round)
    (e : Fin (m + 1) → Location) (f : U → Y) :
    𝐄 g : U → Y, 𝐄 τs ∼ blindTrials prior k,
      exp (score (roundPasses Z e ((knownWithSegment Z e f).piecewise f g) τs) (entryCount τs)) ≤ 1 := by
  have passes (g : U → Y) (τs : List Trial) : roundPasses Z e ((knownWithSegment Z e f).piecewise f g) τs =
      𝟙[Good Z e f] * passCount (roundTrees Z e f) τs g := by
    rw [roundPasses_eq_of_agree fun _ => piecewise_eq_of_mem _ _ _,
      passCount_congr _ fun τ _ i _ => roundTrees_piecewise Z e f _ i g]
  rw [Law.ex_comm]
  by_cases good : Good Z e f
  · simp only [passes, ind_pos good, one_mul]
    exact tests_sound good short k le_rfl
  · refine Law.ex_le_const _ fun τs => Law.ex_le_const _ fun g => ?_
    simpa [passes, good, score] using mul_nonneg (log_nonneg one_le_two) (entryCount_nonneg τs)

/-- For a uniform function, `P ^ (26 K) / 2 ^ |ω|` has expectation at most 1, if the law of each entry depends only on
the earlier rounds and on the earlier trials of its round. -/
theorem blind_soundness {prior : List Round → List Trial → Law ℕ} (short : ∀ Z τs, ∀ l ∈ (prior Z τs).support, l ≤ L)
    (extra : Fin m → Location) : ∀ r, 𝐄 Z ∼ process (fun Z => blindRound (prior Z)) r,
      𝐄 f : U → Y, exp (score (K extra f Z) (witnessSize Z)) ≤ 1
  | 0 => by simp [score, K, witnessSize]
  | r + 1 => by
    rw [ex_process_succ]
    refine le_trans (Law.ex_mono _ fun Z => ?_) (blind_soundness short extra r)
    simp only [blindRound, Law.ex_bind, Law.ex_map]
    refine Law.ex_le_const _ fun e₀ => ?_
    rw [Law.ex_comm]
    simp only [K, witnessSize, List.map_cons, List.sum_cons, exp_score_add, Law.ex_const_mul]
    refine (knownWithSegment_adaptive Z (Fin.cons e₀ extra)).ex_mul_le ?_ (fun _ => (exp_pos _).le)
      (round_sound (short Z) Z _)
    exact ((K_determined extra Z).comp fun K => exp (score K _)).mono fun f => by
      rw [knownWithSegment_cons]; exact subset_union_left

/-! ## A fixed witness -/

/-- The first `r` rounds, with uniform locations and steps, when trial `j` of round `i` has the entry `ω i j`. -/
def roundsWith (ω : ℕ → ℕ → ℕ) (r : ℕ) : Law (List Round) :=
  process (fun Z => blindRound fun τs => .pure (ω Z.length τs.length)) r

theorem entryCount_of_mem {w : ℕ → ℕ} : ∀ {j : ℕ} {τs : List Trial},
    τs ∈ (blindTrials (fun τs => .pure (w τs.length)) j).support → entryCount τs = #{i ∈ range j | w i ≠ 0}
  | 0, τs, h => by
    obtain rfl : τs = [] := List.length_eq_zero_iff.1 (length_of_mem_process h)
    simp [entryCount]
  | j + 1, _, h => by
    simp only [blindTrials, process, blindTrial, Law.mem_support_bind, Law.mem_support_map, Law.support_pure,
      mem_singleton] at h
    obtain ⟨τs, earlier, _, ⟨s, -, _, rfl, rfl⟩, rfl⟩ := h
    have ih := entryCount_of_mem earlier
    rw [← sum_ind] at ih ⊢
    rw [sum_range_succ, ← ih, length_of_mem_process earlier, add_comm]
    rfl

theorem witnessSize_of_mem {ω : ℕ → ℕ → ℕ} : ∀ {r : ℕ} {Z : List Round}, Z ∈ (roundsWith ω r).support →
    witnessSize Z = (∑ i ∈ range r, #{j ∈ range k | ω i j ≠ 0} : ℕ)
  | 0, Z, h => by
    obtain rfl : Z = [] := List.length_eq_zero_iff.1 (length_of_mem_process h)
    simp [witnessSize]
  | r + 1, _, h => by
    simp only [roundsWith, process, blindRound, Law.mem_support_bind, Law.mem_support_map] at h
    obtain ⟨Z, earlier, _, ⟨e, -, τs, trials, rfl⟩, rfl⟩ := h
    rw [sum_range_succ, Nat.cast_add, ← witnessSize_of_mem earlier, ← length_of_mem_process earlier,
      ← entryCount_of_mem trials, add_comm]
    rfl

/-- **Lemma 8.4 (Soundness).** For a fixed witness `ω` and a uniform function, `P ^ (26 K)` has expectation at most
`2 ^ |ω|`. -/
theorem soundness {ω : ℕ → ℕ → ℕ} (short : ∀ i j, ω i j ≤ L) (extra : Fin m → Location) (r : ℕ) :
    𝐄 Z ∼ roundsWith ω r, 𝐄 f : U → Y, (P : ℝ) ^ (26 * K extra f Z) ≤
      2 ^ ∑ i ∈ range r, #{j ∈ range k | ω i j ≠ 0} := by
  have sound := blind_soundness (prior := fun Z τs => .pure (ω Z.length τs.length))
    (fun _ _ l hl => by rw [Law.support_pure, mem_singleton] at hl; exact hl ▸ short _ _) extra r
  rw [← div_le_one (by positivity), ← Law.ex_div_const]
  refine le_of_eq_of_le (Law.ex_congr_support _ fun Z hZ => ?_) sound
  rw [← Law.ex_div_const, witnessSize_of_mem hZ]
  refine Law.ex_congr _ fun f => ?_
  rw [score, exp_sub, rpow_def_of_pos P_pos, mul_comm (log 2), exp_nat_mul, exp_log two_pos]
  congr 2
  ring

end FunctionInversion
