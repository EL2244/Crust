import Vrf.Hash.OneInput.Proof.Rows
/-! The count of valid digests, the mean of trials, the chance of a gap, and the level. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.Core Vrf.View Finset
open scoped ENNReal
variable {Msg : Type}

theorem share_page (h b) : share (page Msg h b) = 454918678781617793203528879683071744 / 2 ^ 128 :=
  congrArg (fun k : ℕ => (k : ℝ) / 2 ^ 128) (@count_bytes _ (_) fun _ => .rfl)
theorem pow_between {x : ℝ} (a b k : ℕ) (l : (a : ℝ) / 2 ^ 40 ≤ x) (u : x ≤ (b : ℝ) / 2 ^ 40) :
    ((a ^ k : ℕ) : ℝ) / (2 ^ (40 * k) : ℕ) ≤ x ^ k ∧ x ^ k ≤ ((b ^ k : ℕ) : ℝ) / (2 ^ (40 * k) : ℕ) := by
  have : 0 ≤ x := le_trans (by positivity) l
  simp only [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← div_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) l k, pow_le_pow_left₀ this u k⟩
theorem fail_page (h b) : let p := (1 - share (page Msg h b)) ^ 2 ^ 17; 1.02 / 2 ^ 253 < p ∧ p < 1.03 / 2 ^ 253 := by
  obtain ⟨l, u⟩ := pow_between (x := 1 - share (page Msg h b)) 1098041706247 1098041706248 (2 ^ 17) (by rw [share_page]; norm_num) (by rw [share_page]; norm_num)
  have a : 102 * 2 ^ (40 * 2 ^ 17) < 1098041706247 ^ 2 ^ 17 * (100 * 2 ^ 253) := by decide +kernel
  have b : 1098041706248 ^ 2 ^ 17 * (100 * 2 ^ 253) < 103 * 2 ^ (40 * 2 ^ 17) := by decide +kernel
  generalize 1098041706247 ^ 2 ^ 17 = A at *
  generalize 1098041706248 ^ 2 ^ 17 = B at *
  have p : 0 < 2 ^ (40 * 2 ^ 17) := Nat.two_pow_pos _
  generalize 2 ^ (40 * 2 ^ 17) = C at *
  refine ⟨lt_of_lt_of_le ?_ l, u.trans_lt ?_⟩
  · rw [show (1.02 : ℝ) / 2 ^ 253 = 102 / (100 * 2 ^ 253) by norm_num, div_lt_div_iff₀ (by positivity) (by exact_mod_cast p)]
    exact_mod_cast a
  · rw [show (1.03 : ℝ) / 2 ^ 253 = 103 / (100 * 2 ^ 253) by norm_num, div_lt_div_iff₀ (by exact_mod_cast p) (by positivity)]
    exact_mod_cast b
theorem miss_page [Nonempty Msg] (h b) : miss (page Msg h b) = (1 - share (page Msg h b)) ^ 2 ^ 17 :=
  if_neg fun k => k (Classical.arbitrary _) rfl
theorem miss_le (h b) : miss (page Msg h b) < 1.03 / 2 ^ 253 := by
  unfold miss; split
  exacts [by positivity, (fail_page h b).2]
theorem find_map {M : Type → Type _} [Monad M] {α β γ : Type} (f : β → M (Option γ)) (g : α → β) (l : List α) :
    (l.map g).findSomeM? f = l.findSomeM? (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.findSomeM?_cons, ih]; rfl
theorem mean_tries {Y β : Type} [Fintype Y] [Nonempty Y] {P : Type} {k : ℕ} (pt : Fin k → P) (f : Fin k → Y → Option β) (N : Y → Prop)
    (hf : ∀ t y, f t y = none ↔ N y) : mean (unif (Fin k → Y)) (fun r =>
      ((List.finRange k).findSomeM? (m := Log P) fun t => (f t (r t), [pt t])).2.length) = ∑ t ∈ range k, mean (unif Y) (fun y => ind (N y)) ^ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have (a : Y) (v : Fin k → Y) : ((((List.finRange (k + 1)).findSomeM? (m := Log P) fun t =>
        (f t ((Fin.cons a v : Fin (k + 1) → Y) t), [pt t])).2.length : ℕ) : ℝ≥0∞) = 1 + ind (N a) *
        ((List.finRange k).findSomeM? (m := Log P) fun t => (f t.succ (v t), [pt t.succ])).2.length := by
      erw [List.finRange_succ, find_cons, find_map]
      by_cases h : N a <;> simp [hf, h]
      exact add_comm ..
    simp only [mean_cons, this, mean_add, mean_const, mean_mul, mean_mul_const, ih _ _ fun t => hf t.succ, sum_range_succ', pow_succ', ← mul_sum]
    ring
theorem geom (s : Shape Msg) (h : 0 < share s) : ∑ t ∈ range s.tries, ENNReal.ofReal (1 - share s) ^ t =
    .ofReal ((1 - (1 - share s) ^ s.tries) / share s) := by
  have := sub_nonneg.2 (share_le s)
  simp only [← ENNReal.ofReal_pow this]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pow_nonneg this _, geom_sum_eq (by linarith), ← neg_div_neg_eq]; congr 2 <;> ring
theorem trials_eq (s : Shape Msg) (h : 0 < share s) (m) : trials s m = (1 - (1 - share s) ^ s.tries) / share s := by
  have := mean_tries (k := s.tries) id (test s) (fun y => ¬ s.Valid (s.read (cut 16 y))) fun _ _ => by simp [test]
  rw [mean_invalid, geom s h] at this
  rw [trials, ← ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (share_le s)) (by linarith))) h.le), ← this]
  refine congrArg _ (mean_congr _ fun r _ => congrArg (fun l : List _ => (l.length : ℝ≥0∞)) (List.append_nil _))
theorem ok_page {h} (hh : h ≤ 27) (b) : (page Msg h b).Ok :=
  ⟨hh, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, .inl ⟨le_rfl, fun _ _ => id, fun _ => rfl⟩⟩
theorem ok_ten {h} (hh : h ≤ 27) : (ten h).Ok :=
  ⟨hh, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, .inr ⟨rfl, fun _ _ k => congrFun (Option.some.inj k) 0, fun i =>
    ⟨_, rfl, by have := i.2; simp [Shape.Valid, Fin.sum_univ_two]; omega⟩⟩⟩
theorem numbers : Numbers := fun Msg _ h => by
  obtain ⟨l, u⟩ := fail_page (Msg := Msg) h true
  refine ⟨fun hh => ⟨ok_page hh _, ok_ten hh⟩, by rw [share_page]; norm_num, fun m => ?_, by rwa [miss_page], by rwa [miss_page],
    if_pos nofun, fun π k => ?_, fun π k => ?_, fun π k => ?_⟩
  · rw [trials_eq _ (by rw [share_page]; norm_num)]
    change _ < (1 - (1 - share (page Msg h)) ^ 2 ^ 17) / _ ∧ (1 - (1 - share (page Msg h)) ^ 2 ^ 17) / _ < _
    generalize (1 - share (page Msg h)) ^ 2 ^ 17 = p at *
    rw [share_page, lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> norm_num at * <;> linarith
  all_goals rw [Shape.size, k]; try rfl
theorem δ_page {n : ℕ} (hn : n ≤ 2 ^ 40) : δ (page Msg 20) n = 1 / 2 ^ 128 + 1 / 2 ^ 256 := by
  have : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  rw [δ, if_neg (by norm_num)]
  exact max_eq_left (le_trans (by gcongr) (by norm_num : (2 ^ 40 * 2 ^ 20 / 2 ^ 256 : ℝ) ≤ _))
theorem level : Level := fun Msg n N χ hn hN => by
  have n' : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have N' : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have m0 := miss_nonneg (page Msg 20)
  have m1 := (miss_le (Msg := Msg) 20 true).le
  have cl : ((n * 2 ^ 20) ^ 2 / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 136 := le_trans (by gcongr) (by norm_num : ((2 ^ 40 * 2 ^ 20) ^ 2 / 2 ^ 256 : ℝ) ≤ _)
  refine ⟨δ_page hn, ⟨max_le (by norm_num) (le_trans (by gcongr) (by norm_num : (2 ^ 40 * 2 ^ 10 / 2 ^ 256 : ℝ) ≤ _)), fun q d c => by
      rw [rest, show miss (ten 10) = 0 from if_pos nofun, mul_zero, add_zero, add_comm]
      exact add_le_add (le_trans (by gcongr) (by norm_num : ((2 ^ 40 * 2 ^ 10) ^ 2 / 2 ^ 256 : ℝ) ≤ _)) le_rfl⟩, ?_,
    fun c hc => ?_, fun q d c hd hq => ?_⟩
  · rintro rfl
    rw [Quantum.Textbook.pr, ← mean_ind]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (View.birthday.trans (le_of_eq ?_))
    rw [inv_half, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · have c' : (c : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hc
    have : work (0 : ℕ) (0 : ℕ) (c + N) * miss (page Msg 20) ≤ (2 ^ 120 + 2 ^ 64) * (1.03 / 2 ^ 253) := by
      rw [work, Nat.cast_zero, mul_zero, Real.sqrt_zero, mul_zero, add_zero, Real.sq_sqrt (by positivity)]; gcongr
    rw [δ_page hn, rest]; change _ + (_ + (n * 2 ^ 20) ^ 2 / 2 ^ 256 + _ : ℝ) ≤ _; linarith
  · have d' : (d : ℝ) ≤ q := by exact_mod_cast hd
    have q' : (q : ℝ) + c ≤ 2 ^ 64 := by exact_mod_cast hq
    have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
    have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
    have a : √(d * q * (1 / 2 ^ 128 + 1 / 2 ^ 256) : ℝ) ≤ q * (1 / 2 ^ 64 + 1 / 2 ^ 192) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq (q : ℝ)]; gcongr; norm_num⟩
    have : work q d (c + N) * miss (page Msg 20) ≤ (2 ^ 33 + 2 * 2 ^ 64) ^ 2 * (1.03 / 2 ^ 253) := by
      rw [work]; gcongr
      · exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
      · exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    rw [δ_page hn, rest]; change _ + (_ + (n * 2 ^ 20) ^ 2 / 2 ^ 256 + _ : ℝ) ≤ _; linarith
end Vrf.Hash.OneInput
