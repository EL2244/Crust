import Theorems.Sp80090b
import Theorems.Sp80090bSecond.Health

/-! The two texts of SP 800-90B agree. -/
namespace Standards.Sp80090bSecond.Agree
open Finset Real
variable {A : Type} {n r c j : ℕ} {p : ℝ}

/-! ## 2 -/

/-- The first text lists the probabilities of the symbols that can occur. -/
theorem minEntropy [Fintype A] [Nonempty A] {q : A → ℝ} (hq : IsDistribution q) {l : List ℝ} (h)
    (hl : ∀ y, y ∈ l ↔ ∃ x, q x ≠ 0 ∧ y = q x) : Sp80090b.minEntropy l h = minEntropy q := by
  refine IsLeast.unique ⟨?_, ?_⟩ (minEntropy_isLeast hq)
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.min_mem (l := l.map fun y => -logb 2 y) (by simpa using h.1))
    obtain ⟨x, hx, rfl⟩ := (hl y).1 hy
    exact ⟨x, hx, e.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact List.min_le_of_mem (List.mem_map_of_mem ((hl _).2 ⟨x, hx, rfl⟩))

theorem interfaces (σ : Type) (n : ℕ) : Function.Bijective fun i : Interfaces σ (Vector Bool n) =>
    ((i.1, i.2, i.3) : Sp80090b.GetEntropy σ × Sp80090b.GetNoise n σ × Sp80090b.HealthTest σ) :=
  ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases e; rfl, fun i => ⟨⟨i.1, i.2.1, i.2.2⟩, rfl⟩⟩

/-! ## 3.1.2 to 3.1.4 -/

theorem mayUseIID (e : Evidence) :
    Sp80090b.mayUseIID e.claimed e.sequential e.row e.column e.conditioned ↔ e.Permits .iid := by
  obtain ⟨_, _, _, _, _ | _ | _⟩ := e <;> simp [Sp80090b.mayUseIID, Evidence.Permits, and_assoc]

theorem H_I (binary : Bool) (a b s : ℝ) :
    Sp80090b.H_I binary n a b s = initialEstimate n a s (if binary then none else some b) := by cases binary <;> rfl

theorem rowDataset (M : Matrix A r c) : Sp80090b.rowDataset M = rowDataset M := (rowDataset_eq M).symm

theorem columnDataset (M : Matrix A r c) : Sp80090b.columnDataset M = columnDataset M := by
  rw [columnDataset_eq, rowDataset_eq, Sp80090b.columnDataset]; congr 1; ext; simp [Sp80090b.columns]

theorem factorial : Sp80090b.factorial n = factorial n := by
  simp [Sp80090b.factorial, Sp80090bSecond.factorial, interval, List.range'_eq_map_range, add_comm]

theorem choose : Sp80090b.choose n j = choose n j := by simp [Sp80090b.choose, Sp80090bSecond.choose, factorial]

theorem binomial : Sp80090b.binomial n p j = exactly n p j := by simp [Sp80090b.binomial, exactly, choose]

theorem tail : Sp80090b.tail n p j = atLeast n p j := by rw [Sp80090b.tail_eq, atLeast_eq]

variable [DecidableEq A]

/-- Steps 2 to 4 of 3.1.4.3. -/
theorem X_max (M : Matrix A r c) : max (((Sp80090b.columns M).map (Sp80090b.highestCount ·.toList)).foldl max 0)
    ((M.map (Sp80090b.highestCount ·.toList)).foldl max 0) = X_max M := by
  have fold (l : List ℕ) (b x : ℕ) : l.foldl max b ≤ x ↔ b ≤ x ∧ ∀ y ∈ l, y ≤ x := by
    induction l generalizing b <;> simp [*, and_assoc]
  refine eq_of_forall_ge_iff fun x => ?_
  rw [isLUB_le_iff (X_max_isGreatest M).isLUB]
  simp only [max_le_iff, ← Vector.foldl_toList, fold, Vector.toList_map, List.forall_mem_map, Sp80090b.highestCount_le,
    Sp80090b.columns, Vector.toList_ofFn, List.forall_mem_ofFn_iff, upperBounds, experiments]
  simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map, List.mem_finRange, true_and, zero_le]
  refine ⟨?_, fun h => ⟨fun j a => h (.inr ⟨_, .inr ⟨j, rfl⟩, a, rfl⟩),
    fun t ht a => h (.inr ⟨_, .inl ⟨t, ht, rfl⟩, a, rfl⟩)⟩⟩
  rintro ⟨h, h'⟩ _ (rfl | ⟨_, ⟨t, ht, rfl⟩ | ⟨j, rfl⟩, a, rfl⟩)
  exacts [Nat.zero_le _, h' t ht a, h j a]

theorem sanityCheck (M : Matrix A 1000 1000) (H : ℝ) :
    Sp80090b.sanityCheck M H = false ↔ SanityCheck.Fails ((2 : ℝ) ^ (-H)) M := by
  simp only [Sp80090b.sanityCheck, X_max, tail, ite_eq_left_iff, Bool.true_eq_false, imp_false, not_not]; rfl

open Classical in
theorem restartTests (M : Matrix A 1000 1000) (H a b : ℝ) : Sp80090b.restartTests M H a b =
    if SanityCheck.Fails ((2 : ℝ) ^ (-H)) M then none else restartEstimate a b H := by
  simp only [Sp80090b.restartTests, Bool.not_eq_true, sanityCheck]; rfl

theorem assessment (estimate : List A → ℝ) (H : ℝ) (M : Matrix A 1000 1000) (C : Conditioning) :
    assessment estimate H M n C = (Sp80090b.restartTests M H
      (estimate (Sp80090b.rowDataset M)) (estimate (Sp80090b.columnDataset M))).map (C.h_out n) := by
  rw [restartTests, rowDataset, columnDataset, apply_ite (Option.map _)]; rfl

/-! ## 3.1.5 and F -/

theorem conditioningInput {w : ℕ} (S : Vector (Vector Bool n) w) :
    (Sp80090b.conditioningInput S).toList = conditionerInput S ∧ len(conditionerInput S) = n_in w n := by
  have : (Sp80090b.conditioningInput S).toList = conditionerInput S := by
    obtain ⟨⟨S⟩, rfl⟩ := S
    simp [Sp80090b.conditioningInput, conditionerInput, bitstring, List.flatMap, Function.comp_def]; rfl
  exact ⟨this, by simp [← this, n_in]⟩

theorem extendedInput {w : ℕ} (S : Vector (Vector Bool n) w) (X) : Sp80090b.extendedInput S X = conditionerInput S X := by
  simp [Sp80090b.extendedInput, (conditioningInput S).1, conditionerInput]

theorem h_in (w : ℕ) (h : ℝ) : Sp80090b.h_in w h = h_in w h := rfl

theorem CBC_MAC (E : Sp80090a.BlockCipher) (Key X h) : Sp80090b.CBC_MAC E Key X h =
    CBC_MAC (E.Block_Encrypt Key) (len(X) / E.blocklen) (first _ X (Nat.mul_div_le ..)) := by
  simp only [CBC_MAC_eq, Sp80090b.CBC_MAC, List.forIn_pure_yield_eq_foldl, toList_first,
    Nat.mul_div_cancel' h.2, List.take_length]
  rfl

theorem isAES (a : Aes) : Sp80090b.IsAES a.blockCipher := by
  cases a
  exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]

/-- A vetted component in the form of the first text. The keys that HMAC takes are part of `Takes` in the second. -/
def component : (f : Vetted) → (∃ l, f.Takes l) → Sp80090b.Conditioning
  | .HMAC H Key, h => Sp80090b.Vetted.HMAC H.toApprovedHash H.order Key (let ⟨_, h⟩ := h; h.1)
  | .CMAC a Key, _ => Sp80090b.Vetted.CMAC a.blockCipher Key (isAES a)
  | .CBC_MAC a Key, _ => Sp80090b.Vetted.CBC_MAC a.blockCipher Key (isAES a)
  | .Hash H, _ => Sp80090b.Vetted.Hash H.toApprovedHash
  | .Hash_df H, _ => Sp80090b.Vetted.Hash_df H.toApprovedHash
  | .Block_Cipher_df a, _ => Sp80090b.Vetted.Block_Cipher_df a.blockCipher (isAES a)

theorem ciphers : [Aes.AES_128, .AES_192, .AES_256].map Aes.blockCipher =
    [Sp80090a.AES_128, Sp80090a.AES_192, Sp80090a.AES_256] := rfl

theorem vetted (f : Vetted) (h) : (component f h).nw = f.nw ∧ (component f h).n_out = f.n_out ∧
    (∀ l, (component f h).takes l ↔ f.Takes l) ∧
    ∀ X h₁ h₂, ((component f h).function X h₁).toList = (f.condition X h₂).toList := by
  cases f
  case HMAC => exact ⟨rfl, rfl, fun _ => ⟨fun h' => ⟨let ⟨_, h⟩ := h; h.1, h'⟩, (·.2)⟩, fun _ _ _ => rfl⟩
  case CBC_MAC a Key =>
    exact ⟨rfl, rfl, fun _ => .rfl, fun X h _ => congrArg _ (CBC_MAC a.blockCipher Key X ⟨rfl, h⟩)⟩
  all_goals exact ⟨rfl, rfl, fun _ => .rfl, fun _ _ _ => rfl⟩

theorem Output_Entropy (a b c : ℕ) (h : ℝ) (pos) : Sp80090b.Output_Entropy a b c h pos = Output_Entropy a b c h := by
  simp [Sp80090b.Output_Entropy_eq, Sp80090bSecond.Output_Entropy, ← rpow_intCast]

theorem h_truncated (m n : ℕ) (h : ℝ) (pos) : Sp80090b.h_truncated m n h pos = truncatedEntropy h n m := rfl

theorem h_vetted (f : Vetted) (t) (w m : ℕ) (h : ℝ) (pos) :
    (Conditioning.vetted f w m).h_out n h = truncatedEntropy (Sp80090b.h_vetted (component f t) w n h pos) f.n_out m := by
  rw [Sp80090b.h_vetted, Output_Entropy, (vetted f t).1, (vetted f t).2.1]; rfl

theorem h_nonVetted (a b c : ℕ) (h h' : ℝ) (pos) :
    Sp80090b.h_nonVetted a b c h h' pos = nonVettedEntropy (Sp80090bSecond.Output_Entropy a b c h) b h' := by
  rw [Sp80090b.h_nonVetted, Output_Entropy]; rfl

/-! ## 4 -/

omit [DecidableEq A] in
theorem Pr [Fintype A] [Inhabited A] (q : A → ℝ) (L : ℕ) (E : (Fin L → A) → Prop) [DecidablePred E] :
    Sp80090b.Pr q L E = Pr q L fun s => E (s ·) := by
  simp only [Sp80090b.Pr, Sp80090bSecond.Pr, Fin.is_lt, dite_true]

theorem repetitionCutoff {α H : ℝ} (h) : Sp80090b.RepetitionCount.cutoff α H h = RepetitionCount.realCutoff α H := by
  have ⟨a, b, c⟩ : 0 < α ∧ α < 1 ∧ 0 < H := by simpa using h
  have : 0 ≤ ⌈-logb 2 α / H⌉ := Int.ceil_nonneg (div_pos (neg_pos.2 (logb_neg one_lt_two a b)) c).le
  exact (Nat.cast_add ..).trans (congrArg _ (Int.toNat_of_nonneg this))

/-- For every `C`. -/
theorem repetitionCount (C : ℕ) (s : Samples A) (t : ℕ) :
    Sp80090b.RepetitionCount.test C s t ↔ RepetitionCount.Signals C s t := by
  obtain h | h := le_or_gt 2 C
  · obtain ⟨C, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < C by omega)
    rw [Sp80090b.RepetitionCount.test_iff (by omega), RepetitionCount.signals_iff h]; simp
  · cases t with
    | zero => simp [Sp80090b.RepetitionCount.test, Sp80090b.RepetitionCount.state, RepetitionCount.Signals]
    | succ t =>
      have := (Sp80090b.RepetitionCount.le_count C s t 0).1
      simp only [Sp80090b.RepetitionCount.test, Sp80090b.RepetitionCount.state, this]
      refine ⟨fun f => ⟨t, by omega, by omega, fun i _ _ => ?_⟩, fun ⟨a, _, _, e⟩ => ?_⟩
      · rw [show i = t by omega]; by_contra ne; simp [Ne.symm ne] at f
      · simp [e t (by omega) (by omega)]; omega

theorem windowSize (k h) : Sp80090b.AdaptiveProportion.windowSize k h = windowSize k h := rfl

theorem proportionCutoff (W : ℕ) {α : ℝ} (H : ℝ) (h) :
    Sp80090b.AdaptiveProportion.cutoff W α H h = AdaptiveProportion.cutoff W (2 ^ (-H)) α := by
  have hα : 0 ≤ α := by simpa using h
  have ⟨a, b⟩ := Sp80090b.AdaptiveProportion.cutoff_isLeast W H h
  simp only [tail] at a b
  refine ((AdaptiveProportion.cutoff_isLeast W hα).unique ⟨⟨a.1, a.2.2⟩, fun C hC => ?_⟩).symm
  exact (le_total C (W + 1)).elim (fun l => b ⟨hC.1, l, hC.2⟩) a.2.1.trans

theorem CRITBINOM (n : ℕ) (p β : ℝ) (h) : Sp80090b.AdaptiveProportion.CRITBINOM n p β h = CRITBINOM n p β := by
  have hβ : 0 ≤ 1 - β := by simpa using h
  have ⟨a, b⟩ := Sp80090b.AdaptiveProportion.CRITBINOM_isLeast n p β h
  have ⟨a', b'⟩ := AdaptiveProportion.cutoff_isLeast (p := p) n hβ
  have key x (hx : x ≤ n) := Sp80090b.AdaptiveProportion.cumulative_add_tail p hx
  simp only [AdaptiveProportion.cutoff, sub_sub_cancel, tail, add_comm 1] at a' b' key
  have le := b' (a := _ + 1) (And.intro (by simp) (by linarith [key _ a.1, a.2]))
  exact le_antisymm (b ⟨by have := a.1; omega, by linarith [key _ ((Nat.le_of_succ_le_succ le).trans a.1), a'.2]⟩)
    (by omega)

variable (C W : ℕ) [NeZero W]

theorem current (s : Samples A) (t : ℕ) : Sp80090b.AdaptiveProportion.current C W s t =
    let B := AdaptiveProportion.B W s (t / W) (t % W)
    (s (W * (t / W)), B, decide (t % W ≠ 0 ∧ C ≤ B)) := by
  have : ((t : ℤ) mod W).val = t % W := by simp only [Standards.mod]; norm_cast
  simp only [Sp80090b.AdaptiveProportion.current, Sp80090b.AdaptiveProportion.state_eq, AdaptiveProportion.B_eq, this,
    Nat.range_succ_eq_Icc_zero, add_zero]

theorem adaptiveProportion (s : Samples A) (t : ℕ) :
    Sp80090b.AdaptiveProportion.test C W s t ↔ AdaptiveProportion.Signals W C s t := by
  simp [Sp80090b.AdaptiveProportion.test, current, AdaptiveProportion.Signals]

theorem extendedTest (h : 2 ≤ W) (s : Samples Bool) (m : ℕ) :
    (∃ i < W, Sp80090b.AdaptiveProportion.extendedTest C W s (W * m + i)) ↔
      AdaptiveProportion.WindowFailsExtended W C s m := by
  have (i) (hi : i < W) : Sp80090b.AdaptiveProportion.extendedTest C W s (W * m + i) ↔
      AdaptiveProportion.Signals W C s (W * m + i) ∨ i = W - 1 ∧ C ≤ W - AdaptiveProportion.B W s m i := by
    have : ((W * m + i : ℕ) mod W).val = i := by simp only [Standards.mod]; norm_cast; simp [Nat.mod_eq_of_lt hi]
    simp only [Sp80090b.AdaptiveProportion.extendedTest, current, this, AdaptiveProportion.Signals,
      Nat.mul_add_div (NeZero.pos W), Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simp
  rw [AdaptiveProportion.WindowFailsExtended, AdaptiveProportion.windowFails_iff h]
  refine ⟨fun ⟨i, hi, f⟩ => ((this i hi).1 f).imp (⟨i, hi, ·⟩) fun ⟨e, f⟩ => e ▸ f, ?_⟩
  rintro (⟨i, hi, f⟩ | f)
  exacts [⟨i, hi, (this i hi).2 (.inl f)⟩, ⟨W - 1, by omega, (this _ (by omega)).2 (.inr ⟨rfl, f⟩)⟩]

theorem startupTests (C' : ℕ) (s : Samples A) (L h) :
    Sp80090b.startupTests [Sp80090b.RepetitionCount.test C' s, Sp80090b.AdaptiveProportion.test C W s] L h ↔
      Cutoffs.PassStartUp ⟨C', W, C⟩ s L := by
  simp [Sp80090b.startupTests, Cutoffs.PassStartUp, Cutoffs.Pass, ← repetitionCount, ← adaptiveProportion, h,
    forall_and]

/-! ## 6.4, D and E -/

theorem isRanking (contribution : Vector ℝ n) (place : Vector (Fin n) n) :
    Sp80090b.IsRanking (contribution[·]) place ↔ IsRanking contribution place := by
  refine and_congr ⟨fun h a => by simpa using h.mem_iff.2 (List.mem_finRange a), fun h => ?_⟩ ?_
  · exact ((List.subperm_of_subset (List.nodup_finRange n) fun a _ => by simpa using h a).perm_of_length_le
      (by simp)).symm
  · rw [List.pairwise_iff_getElem]
    refine ⟨fun h i j l => l.eq_or_lt.elim (· ▸ le_rfl) fun l => ?_, fun h i j hi hj l => ?_⟩
    · simpa using h i j (by simp) (by simp) l
    · simpa using h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ l.le

theorem reduce (place : Vector (Fin n) n) (m X h) : Sp80090b.reduce place m X h = reduce place m X h := rfl

theorem guessing : Sp80090b.W = Sp80090bSecond.W := rfl

theorem F (X h) : Sp80090b.F X h = Example.F X h := rfl

end Standards.Sp80090bSecond.Agree
