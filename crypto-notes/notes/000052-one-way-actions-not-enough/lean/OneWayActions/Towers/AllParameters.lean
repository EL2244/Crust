import OneWayActions.Towers.Product
import OneWayActions.Towers.OneVote
import OneWayActions.Towers.Predictors

/-!
# In any family of towers, the sample predicts the vote

This is a variant of Lemma 6.4, for our towers. The predictor has one long hash function and the hashes of the inputs. From
these it computes a sample of the short hash functions, with their hashes of the inputs, and holds the vote among the sample.
-/

noncomputable section
namespace OneWayActions.Towers
open Filter

variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω)

/-- The errors of Lemma 5.2 for a ballot of size `s`: an unlisted winner, an inaccurate sample, and a close vote. Here `N` is
`2 ^ g`, the threshold has `M` possible values, and the margin is `1 / q ^ 4`. -/
theorem errors_le {s q N M : ℝ} (pos : 0 < s) (small : s ≤ q) (large : 100 ≤ q) (gap : 100 * q ^ 7 ≤ N) (fine : q ^ 3 ≤ M) :
    (1 + s) * (s ^ 5 / N + 4096 * s ^ 7 / N ^ 3) + ((1 + s) * (16 * s) + 4 * s) * (s ^ 3 / N ^ 3) / (1 / q ^ 4) ^ 2 +
      4 * s * (2 * (1 / q ^ 4) * s + 1 / M) ≤ 1 / 2 / q := by
  have positive : 0 < q := by linarith
  have : 0 < N := lt_of_lt_of_le (by positivity) gap
  have : 0 < M := lt_of_lt_of_le (by positivity) fine
  have : 1 ≤ q := by linarith
  calc _ ≤ (q + q) * (q ^ 5 / (100 * q ^ 7) + 4096 * q ^ 7 / (100 * q ^ 7) ^ 3) +
        ((q + q) * (16 * q) + 4 * q) * (q ^ 3 / (100 * q ^ 7) ^ 3) / (1 / q ^ 4) ^ 2 +
        4 * q * (2 * (1 / q ^ 4) * q + 1 / q ^ 3) := by gcongr
    _ = (2 / 100 + (8192 / q ^ 12 + 32 / q ^ 7 + 4 / q ^ 8) / 10 ^ 6 + 12 / q) / q := by
        field_simp
        ring
    _ ≤ (2 / 100 + (8192 / 100 ^ 12 + 32 / 100 ^ 7 + 4 / 100 ^ 8) / 10 ^ 6 + 12 / 100) / q := by gcongr
    _ ≤ 1 / 2 / q := div_le_div_of_nonneg_right (by norm_num) positive.le

/-- The program of a ballot, as a voter, when its inputs stand for the positions `p`. -/
def voter (w : T.hashing.Ballot) (p : T.hashing.Decoded) : (T.onCandidates w.size w.size).Voter :=
  fun ω => (w.program (T.hashWith ω) fun y => (p y).map (T.hashWith ω)).map some

/-- Among all the keys, its shares are those of the ballot. -/
theorem share_voter (w : T.hashing.Ballot) (p : T.hashing.Decoded) (c : T.Standing w.size) :
    (T.onCandidates w.size w.size).share (T.voter w p) (T.keys w.size) c = w.share p c.1 :=
  (T.keys w.size).ex_congr fun ω =>
    (w.program (T.hashWith ω) fun y => (p y).map (T.hashWith ω)).pr_congr fun _ => Option.some_inj

/-- The voters in the sample need only the fine hashes of the inputs. -/
theorem share_voter_hashed (w : T.hashing.Ballot) {s' : ℕ} {sample : T.Keys s' → Law (T.Keys w.size)}
    (refines : (T.onCandidates w.size w.size).Refines (T.onCandidates w.size s') sample) {p : T.hashing.Decoded}
    (short : ∀ y z, p y = some z → T.length z.1 ≤ w.size) (ω' : T.Keys s') (c : T.Standing w.size) :
    (T.onCandidates w.size w.size).share (T.voter w fun y => (p y).map (T.hashWith ω')) (sample ω') c =
      (T.onCandidates w.size w.size).share (T.voter w p) (sample ω') c := by
  refine (sample ω').ex_congr_support fun ω mem => ?_
  suffices same : ∀ y, ((p y).map (T.hashWith ω')).map (T.hashWith ω) = (p y).map (T.hashWith ω) by simp only [voter, same]
  intro y
  cases input : p y with
  | none => rfl
  | some z =>
    have fits := short y z input
    exact congrArg some <| Sum.inr.inj <| refines ω' ω mem ⟨.inr (T.hashWith ω' z), by rintro _ ⟨⟩; exact fits⟩
      ⟨.inr z, by rintro _ ⟨⟩; exact fits⟩ (congrArg Sum.inr (T.hashWith_hashWith ω' z))

/-- The hashes of the true winners, in terms of that voter. -/
theorem image_elects (w : T.hashing.Ballot) (p : T.hashing.Decoded) {s' : ℕ} (ω' : T.Keys s') (τ : List Bool) :
    Sum.map id (T.hashWith ω') '' {c | w.Elects p τ c} = (T.onCandidates w.size s').hash ω' ''
      {c | w.threshold τ ≤ (T.onCandidates w.size w.size).share (T.voter w p) (T.keys w.size) c} := by
  simp only [T.share_voter w p]
  exact Set.ext fun _ => ⟨fun ⟨c, wins, eq⟩ => ⟨⟨c, wins.1⟩, wins.2, eq⟩, fun ⟨c, wins, eq⟩ => ⟨c.1, ⟨c.2, wins⟩, eq⟩⟩

/-- The vote among the sample predicts a ballot whose threshold has enough bits. This is Lemma 5.2, with `θ = 1 / w.size`
and the margin `η = 1 / q ^ 4`. -/
theorem predictedFrom_keys (w : T.hashing.Ballot) {q s' g : ℕ} (small : w.size ≤ q) (large : 100 ≤ q) (le : w.size ≤ s')
    (gap : levelOfSize w.size + 3 * g ≤ levelOfSize s') (apart : 8 * (levelOfSize w.size + 1) ≤ levelOfSize s')
    (wide : 100 * q ^ 7 ≤ 2 ^ g) (fine : q ^ 3 ≤ 2 ^ w.size) :
    w.PredictedFrom (T.keys s') T.hashWith (1 / 2 / q) := by
  obtain ⟨sample, refines, fair, lists⟩ := T.exists_sample w.size_pos le gap apart
  -- The predictor names the hashes of the candidates that pass the threshold in the sample.
  refine ⟨fun ω' a τ => (T.onCandidates w.size s').hash ω' ''
    {c | w.threshold τ ≤ (T.onCandidates w.size w.size).share (T.voter w a) (sample ω') c}, fun p short => ?_⟩
  simp only [T.share_voter_hashed w refines short, T.image_elects w p]
  have pos : (0 : ℝ) < w.size := Nat.cast_pos.2 w.size_pos
  have separates : (T.onCandidates w.size w.size).Separates ((1 / w.size / 2) ^ 2 / 2) :=
    ((T.separates_onCandidates _).of_level (inv_size_large w.size_pos)).mono (by linarith [sq_nonneg (1 / w.size : ℝ)])
  have margin : (0 : ℝ) < 1 / q ^ 4 := one_div_pos.2 (pow_pos (Nat.cast_pos.2 (by omega)) 4)
  have narrow : 1 / (q : ℝ) ^ 4 ≤ 1 / w.size / 2 := by
    rw [div_div, pow_succ']
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.mul_le_mul small (le_trans (by omega) (Nat.le_self_pow three_ne_zero q)))
  have high (t : ℝ) (mem : t ∈ ((randomString w.size).map w.threshold).support) : 1 / w.size ≤ t := by
    obtain ⟨τ, -, rfl⟩ := Law.mem_support_map.1 mem
    exact (w.le_threshold τ).trans'
      (one_div_le_one_div_of_le (Nat.cast_pos.2 w.precision_pos) (Nat.cast_le.2 w.precision_le_size))
  have wrong := lists.pr_mispredicted_le refines fair separates (T.voter w p) _ margin narrow high
    fun x => w.pr_threshold_near_le x margin.le
  rw [show (2 : ℝ) / (1 / w.size / 2) = 4 * w.size by field_simp; ring] at wrong
  exact wrong.trans (errors_le pos (mod_cast small) (mod_cast large) (mod_cast wide) (mod_cast fine))

/-- A ballot whose threshold has too few bits for that is so short that it can be predicted exactly. -/
theorem predictedFrom_of_tiny (w : T.hashing.Ballot) {q s' : ℕ} (pos : 0 < q) (long : q ^ 16 ≤ s')
    (tiny : 2 ^ w.size ≤ q ^ 3) : w.PredictedFrom (T.hashing.voters s') id (1 / q) := by
  have pos' : 0 < s' := (Nat.pow_pos pos).trans_le long
  have count : (2 ^ w.size) ^ 2 * q ≤ 1 * (2 * s' ^ 2) :=
    calc (2 ^ w.size) ^ 2 * q ≤ (q ^ 3) ^ 2 * q := by gcongr
      _ = q ^ 7 := by ring
      _ ≤ s' := (Nat.pow_le_pow_right pos (by norm_num)).trans long
      _ ≤ 1 * (2 * s' ^ 2) := (Nat.le_self_pow two_ne_zero s').trans (by omega)
  refine (w.predictedFrom_of_short pos').mono ?_
  have : (0 : ℝ) < s' := Nat.cast_pos.2 pos'
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 pos)]
  exact_mod_cast count

/-- The level for the size `q ^ 16` is far enough above that for `q`. -/
theorem exists_gap {s q s' : ℕ} (pos : 0 < s) (small : s ≤ q) (large : 100 ≤ q) (long : q ^ 16 ≤ s') :
    ∃ g, levelOfSize s + 3 * g ≤ levelOfSize s' ∧ 100 * q ^ 7 ≤ 2 ^ g := by
  refine ⟨Nat.clog 2 (100 * q ^ 7), (Nat.pow_le_pow_iff_right one_lt_two).1 ?_, Nat.le_pow_clog one_lt_two _⟩
  have rounded := (Nat.pow_clog_lt_mul one_lt_two (n := 100 * q ^ 7) (by positivity)).le
  rw [pow_add, pow_mul']
  calc _ ≤ 2 ^ 16 * q ^ 2 * (2 * (100 * q ^ 7)) ^ 3 :=
        Nat.mul_le_mul ((two_pow_levelOfSize_le pos).trans (by gcongr)) (Nat.pow_le_pow_left rounded 3)
    _ = 2 ^ 14 * (32 * 10 ^ 6 * q ^ 23) := by ring
    _ ≤ 2 ^ 14 * (q ^ 9 * q ^ 23) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left large 9)))
    _ = 2 ^ 14 * (q ^ 16) ^ 2 := by ring
    _ ≤ 2 ^ levelOfSize s' := le_trans (by gcongr) (le_two_pow_levelOfSize s')

/-- It also has eight times as many bits. -/
theorem eight_mul_levelOfSize_le {s q s' : ℕ} (small : s ≤ q) (large : 256 ≤ q) (long : q ^ 16 ≤ s') :
    8 * (levelOfSize s + 1) ≤ levelOfSize s' := by
  have bits : Nat.clog 2 s ≤ Nat.clog 2 q := Nat.clog_mono_right 2 small
  have eight : 8 ≤ Nat.log 2 q := Nat.le_log_of_pow_le one_lt_two large
  have near : Nat.clog 2 q ≤ Nat.log 2 q + 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.lt_pow_succ_log_self one_lt_two q).le
  have far : Nat.log 2 q * 16 ≤ Nat.clog 2 s' := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    (pow_mul 2 _ 16).trans_le <| (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 16).trans
      (long.trans (Nat.le_pow_clog one_lt_two s'))
  unfold levelOfSize
  omega

/-- **A variant of Lemma 6.4.** One hash function for the size `q ^ 16` predicts any vote of size `q`, except with probability
`1 / q`. -/
theorem predictable : T.hashing.Predictable := by
  filter_upwards [eventually_ge_atTop 256] with q larger s' long
  have large : 100 ≤ q := by omega
  have le : q ≤ s' := (Nat.le_self_pow (by norm_num) q).trans long
  refine Hashing.exists_predicts (H := T.hashing) fun w small => ?_
  rcases le_total (q ^ 3) (2 ^ w.size) with fine | tiny
  · obtain ⟨g, gap, wide⟩ := exists_gap w.size_pos small large long
    exact (T.predictedFrom_keys w small large (small.trans le) gap (eight_mul_levelOfSize_le small larger long)
      wide fine).forget_key.mono (le_of_eq (by ring))
  · exact T.predictedFrom_of_tiny w (by omega) long tiny

end OneWayActions.Towers
