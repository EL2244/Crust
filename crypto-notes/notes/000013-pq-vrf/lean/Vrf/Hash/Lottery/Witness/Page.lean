import Vrf.Hash.Lottery.Main
import Vrf.Hash.Bias.Witness.Page
/-! # Pins: the events and views inside the games, and the bounds at the rows of the table -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook Terms
/-- A fork may lie in any slot and any window. A pattern counts in full, and the ideal owner shows a key's candidates with
their own outputs. -/
def Events : Prop := ∀ T : Terms, (∀ l, T.Forked l ↔ (∃ t y y', (t, y) ∈ l ∧ (t, y') ∈ l ∧ y ≠ y') ∨
    ∃ w, T.m < ((l.map (·.1.2)).toFinset.filter (· / T.window = w)).card) ∧
  ∀ (X N Show : Type) (a : ℕ) (χ : Entry a N → PMF Beacons) (W : Pattern a N),
    (∀ V, steersWith (X := X) (Show := Show) χ W V = Bias.late χ fun f σ =>
      (fun L => ∃ w, (Function.Injective f.1.1 ∧ W f w) ∧ w ⊆ L) <$> V f σ) ∧
    T.allowed (X := X) (Show := Show) χ W = Bias.late χ fun f _ => (fun L => Function.Injective f.1.1 ∧ ∃ w, W f w ∧
      ∀ z ∈ w, ∃ n, (⟨z.1.2, n, z.2⟩ : Candidate) ∈ L z.1.1) <$> sample (each a fun _ => T.lottery)
/-- At the cap 1/2 the ideal lottery wins slot 1 at the rate 1/4 a quarter of the time. -/
def Rated : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 2 half
  |T.allowed twoBeacons (fun _ l => ∃ y, l = [((0, 1), y)] ∧ T.admits quarter y) (chooser e plain) - 1 / 4| ≤ 2 ^ (-256 : ℤ)
/-- The owners read the beacons that the attacker supplied. A slot's chain is that of its positions, and the simulator's
view keeps just the candidates below the bound of their chain. -/
def Seen : Prop := (∀ l k (h : k < l.length), known l k = l[k]) ∧ ∀ T : Terms,
  (∀ t < T.slots, ∀ n, T.chain t = (T.position (t / T.window) n).1) ∧
  ∀ n (L : Held n) upto i c, c ∈ T.below L upto i ↔ c ∈ L i ∧ c.slot < upto i (T.chain c.slot)
/-- The verifier makes at most `checks` calls. So the lists in which the claims find a collision are short. -/
def Short : Prop := ∀ (T : Terms), (∀ (X : Type) (e : Point Node Node Draw ↪ X) pk a β t r π,
    Law.Plain (fun _ => true) (T.verify (oracle e) pk a β t r π) T.checks) ∧
  ∀ g : Fn, (∀ pk a β t r π, (T.checked g pk a β t r π).length ≤ T.checks) ∧
    ∀ seed, (T.audit (noted g) seed).2.length ≤ T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1))
def rows : List Terms := [oneBeacon, oneChain, eightChains, sixteenChains]
/-- Slots, window, epoch, m, chains and cap. -/
def Rows : Prop := rows.map (fun T => (T.slots, T.window, T.epoch, T.m, 2 ^ T.h, T.cap.num, T.cap.den)) =
    [(2 ^ 20, 2 ^ 20, 2 ^ 20, 1498, 1, 1, 1000), (2 ^ 20, 8192, 1, 24, 1, 1, 1000), (2 ^ 20, 4096, 1, 16, 8, 1, 1000),
      (2 ^ 20, 256, 1, 6, 16, 1, 1000)] ∧ ∀ T : Terms, T.slip = 4 * T.epoch * (T.epoch + 1) / 2 ^ 256
/-- At each row, with 2^20 tickets and 2^100 calls, or 2^60 quantum ones: a fork has chance at most 2^-54 or 2^-70. With up
to 2^40 keys and beacons of chance 2^-200, the gain on the ideal lottery is at most 2^-54, or 2^-35 in the root. -/
def Owners : Prop := ∀ T ∈ rows, ∀ (X : Type) (e : Point Node Node Draw ↪ X),
  Bias.Witness.Large (fun _ => true) (T.forks e (2 ^ 20) · ≤ 1 / 2 ^ 54) (T.forks e (2 ^ 20) · ≤ 1 / 2 ^ 70) ∧
  ∀ (N : Type) (a : ℕ) (χ : Entry a N → PMF Beacons) W, a ≤ 2 ^ 40 →
    (∀ f, ∀ j < T.slots / T.epoch, ∀ b, pr (χ f) (· j = b) ≤ 1 / 2 ^ 200) →
    Bias.Witness.Large Sum.isLeft (fun A => T.steers e χ W (2 ^ 20) A ≤ T.allowed χ W A + 1 / 2 ^ 54)
      fun A => √(T.steers e χ W (2 ^ 20) A) ≤ √(T.allowed χ W A) + 1 / 2 ^ 35
/-- At each row, with 2^40 owners, the named simulator answers a hash by one call. It is within 2^-27 of the real game for
2^100 classical hashes, and within 2^-22 if 2^40 quantum ones are added. The reduction keeps the counts. -/
def Outsiders : Prop := ∀ T ∈ rows, ∀ (X : Type) (e : Point Node Node Draw ↪ X) (account : Fin (2 ^ 40) → Node),
  (T.named e account).Still T 1 ∧ ∀ A, let gap := |T.real e account A - (T.named e account).ideal T A|
    (Delay.Plays Sum.isLeft 0 0 (2 ^ 100) A → gap ≤ 1 / 2 ^ 27) ∧
    (Delay.Plays Sum.isLeft (2 ^ 40) (2 ^ 40) (2 ^ 100) A → gap ≤ 1 / 2 ^ 22) ∧
    ∀ q d h, Delay.Plays Sum.isLeft q d h A → Delay.Plays Sum.isLeft q d h ((T.layer e account).run A)
/-- At each row, in each window: under a hash with no collision among short lists of points, honest tickets are accepted, a
slot has one ticket, and a window has at most m. The schedule is within 2^-193 of the ideal lottery. -/
def Tickets : Prop := ∀ T ∈ rows, (∀ (g : Fn) account β,
    (∀ seed, let pk := ChainTree.key (M := Id) g T.shape seed; ¬ Clash g (T.audit (noted g) seed).2 → ∀ t r y π,
      T.claim (M := Id) g seed pk account β t r = some (y, π) → T.verify (M := Id) g pk account β t r π = some y) ∧
    ∀ pk (l : List (Fin T.slots × Rate × Ticket)), (∀ c ∈ l, T.verify (M := Id) g pk account β c.1 c.2.1 c.2.2 ≠ none) →
      ¬ Clash g (l.flatMap fun c => T.checked g pk account β c.1 c.2.1 c.2.2) → (∀ c ∈ l, ∀ c' ∈ l, c.1 = c'.1 → c.2.2 = c'.2.2) ∧
      ∀ w, (l.map Prod.fst).Nodup → (∀ c ∈ l, c.1 / T.window = w) → l.length ≤ T.m) ∧
  ∀ account β, statDist (random (T.schedule (M := Program _ Node) call account β T.slots (T.start 0))) T.lottery ≤ 2 ^ (-193 : ℤ)

theorem events : Events := fun _ => ⟨fun _ => .rfl, fun _ _ _ _ _ _ => ⟨fun _ => rfl, rfl⟩⟩
theorem rated : Rated := fun X e => by
  intro T
  have w := (values.2.2.2.2 T quarter).2.2 (by decide)
  have : T.allowed twoBeacons (fun _ l => ∃ y, l = [((0, 1), y)] ∧ T.admits quarter y) (chooser e plain) =
      pr T.trial fun v => ∃ y ∈ v, T.admits quarter y := by
    rw [Terms.allowed, late_chooser e (last' := fun _ _ => sample (T.lottery.map fun L => ∃ y n, ⟨1, n, y⟩ ∈ L ∧ T.admits quarter y))
      fun H pk β σ => ?_, late_sample, Bias.pr_mean, Bias.pr_mean]
    · have v (a b) : (∃ y n, ⟨1, n, y⟩ ∈ T.pick 0 0 [a, b] ∧ T.admits quarter y) ↔ ∃ y ∈ b, T.admits quarter y := by
        cases a <;> cases b <;> simp [T, pick, small]
      simp only [T, small_lottery, Common.mean_bind, Common.mean_map, id]
      simp only [T] at v
      simp only [v, Common.mean_const]
    · rw [Bias.fixed_map, fixed_sample, fixed_sample]
      show PMF.map _ (PMF.bind _ fun a => (PMF.pure _).bind _) = _
      simp only [PMF.pure_bind, PMF.map_bind]
      refine congrArg _ (funext fun L => (PMF.pure_map ..).trans (congrArg _ (propext ?_)))
      exact ⟨fun ⟨_, _, ⟨y, k, r⟩, a⟩ => (a ((0, 1), y) (by simp [k])).elim fun n c => ⟨y, n, c, r⟩,
        fun ⟨y, n, a, r⟩ => ⟨fun _ _ _ => Subsingleton.elim .., _, ⟨y, rfl, r⟩, fun z k => by cases List.mem_singleton.1 k; exact ⟨n, a⟩⟩⟩
  have q : quarter.real = 1 / 4 := by simp [quarter, Rate.real]
  rw [this, abs_le]; rw [q] at w
  have : (0 : ℝ) ≤ 2 ^ (-256 : ℤ) := by positivity
  constructor <;> linarith [w.1, w.2]
theorem seen : Seen := ⟨fun l k h => by simp [known, h], fun T => ⟨fun t h n => by
    obtain ⟨⟨a, ha⟩, -, b, hb⟩ := T.cuts
    have w : 0 < T.window := by have := T.places; omega
    have p : T.per = b := by rw [per, hb, Nat.mul_div_cancel_left _ (by positivity)]
    have : t / T.window < T.slots / T.window := by
      rw [Nat.div_lt_iff_lt_mul w, Nat.div_mul_cancel T.cuts.1]; exact h
    exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [p, mul_comm]; exact hb ▸ this))).symm,
  fun _ _ _ _ _ => by simp [below]⟩⟩
theorem plain_replay (T : Terms) {X : Type} {skip : State → Program X Node ℕ} (h : ∀ s, Law.Plain (fun _ => true) (skip s) 1) (t n s) :
    Law.Plain (fun _ => true) (T.replay skip t n s) (t + 1 - s.slot) := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ k ih =>
  rw [replay]
  split_ifs with c
  · refine ((h s).bind (b := k - 1) fun g => ?_).mono (by omega)
    have := T.lt_next s g
    split_ifs
    · trivial
    · exact (ih _ (by omega) _ rfl).mono (by omega)
  · trivial
theorem run_length {X α : Type} (H : X → Node) {p : Program X Node α} {n r} (h : Law.Plain (fun _ => true) p n)
    (k : Bias.run H p = some r) : r.2.length ≤ n := by
  induction p generalizing n r with
  | ret a => cases k; exact Nat.zero_le _
  | draw => cases k
  | ask x f ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 k
    have := ih _ (h.2.2 (H x)) hu; have := h.2.1
    simp only [List.length_cons]; omega
theorem plain_seek_then {X α : Type} (e : Point Node Node Draw ↪ X) (pk c path k n x) {f : Option ℕ → Program X Node α} {b}
    (hf : ∀ o, (∀ j ∈ o, j < n + k) → Law.Plain (fun _ => true) (f o) b) :
    Law.Plain (fun _ => true) (seek (oracle e) pk c path k n x >>= f) (k * (path.length + 1) + b) := by
  induction k generalizing n x with
  | zero => exact (hf none nofun).mono (by omega)
  | succ k ih =>
    rw [seek, LawfulMonad.bind_assoc]
    refine ((Bias.plain_climb (fun _ _ _ _ => Bias.plain_oracle e _) 0 c x path).bind
      (b := 1 + (k * (path.length + 1) + b)) fun y => ?_).mono (le_of_eq (by ring))
    split
    · exact (hf (some n) fun j hj => by cases hj; omega).mono (by omega)
    · rw [LawfulMonad.bind_assoc]; exact (Bias.plain_oracle e _).bind fun _ => ih _ _ fun o h => hf o fun j hj => by have := h j hj; omega
theorem plain_verify (T : Terms) {X : Type} (e : Point Node Node Draw ↪ X) (pk a β t r π) :
    Law.Plain (fun _ => true) (T.verify (oracle e) pk a β t r π) T.checks := by
  unfold Terms.verify; dsimp only
  split_ifs with l
  swap; · trivial
  have := (T.position (t / T.window) 0).2.2
  rw [LawfulMonad.bind_assoc]
  refine ((Bias.plain_walk (fun _ _ => Bias.plain_oracle e _) ..).bind fun _ =>
    plain_seek_then e _ _ _ _ _ _ (b := T.m + (T.window + 1)) fun n hn => ?_).mono (by rw [l.2, checks]; nlinarith)
  cases n with
  | none => trivial
  | some n =>
    have := hn n rfl; have := T.lt_wends ⟨t, 0⟩
    refine ((plain_trail e ..).bind fun _ => (plain_replay T (fun _ => plain_map (Bias.plain_oracle e _) _) ..).bind (b := 1)
      fun b => ?_).mono ?_
    · split
      · exact (Bias.plain_oracle e _).bind (b := 0) fun _ => trivial
      · trivial
    · simp only [wends, add_mul, start_slot] at *; omega
theorem short : Short := fun T => ⟨fun _ e => plain_verify T e, fun g => ⟨fun pk a β t r π => by
    have := run_length g (plain_verify T (.refl _) pk a β t r π) (show _ = _ from T.sim_verify (Bias.logged (Function.Embedding.refl _) g)
      (H := oracle (.refl _)) (H' := noted g) (fun _ => rfl) pk a β t r π)
    rwa [List.length_map] at this,
  fun seed => by
    have := run_length g (T.plain_audit (.refl _) seed) (T.run_audit (.refl _) g seed)
    rwa [List.length_map] at this⟩⟩
theorem table : Rows := ⟨rfl, fun _ => rfl⟩
theorem root_add {a b : ℝ} (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := Real.sqrt_le_iff.2 ⟨by positivity, by
  nlinarith [Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), Real.sq_sqrt' (x := a), le_max_left a 0]⟩
theorem owners : Owners := fun T hT X e => by
  obtain ⟨sl, hc, -⟩ := secrecy.2.2.2 T hT
  have hc : (T.checks : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hc.le
  have c0 : (0 : ℝ) ≤ T.checks := Nat.cast_nonneg _
  have f := games.2.1 X T e (2 ^ 20)
  refine ⟨⟨fun A c => (f.1 A _ c).trans ?_, fun A q d h c hq => (f.2 A q d h c).trans ?_⟩, fun N a χ W ha hχ => ?_⟩
  · rw [show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num, show ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 by norm_num]
    calc _ ≤ 3 * (2 ^ 100 + 2 ^ 20 * 2 ^ 21) ^ 2 / (2 ^ 256 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · have hq : ((q + h : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
    rw [show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num]
    calc _ ≤ 30 * (2 ^ 60 + 2 ^ 20 * 2 ^ 21) ^ 3 / (2 ^ 256 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have k := games.2.2 X N T e a (2 ^ 20) χ W _ (by positivity) hχ
  have ha : (a : ℝ) ≤ 2 ^ 40 := by exact_mod_cast ha
  have s0 : 0 ≤ T.slots * T.slip := mul_nonneg (Nat.cast_nonneg _) T.slip_nonneg
  have s : a * T.slots * T.slip ≤ 1 / 2 ^ 152 := by
    rw [mul_assoc]; exact (mul_le_mul ha sl.le s0 (by positivity)).trans (by norm_num)
  refine ⟨fun A c => (show _ ≤ _ from k.1 A _ c).trans ?_, fun A q d h c hq => (show _ ≤ _ from k.2 A q d h c).trans ?_⟩ <;>
    rw [show ((2 ^ 20 : ℕ) : ℝ) = 2 ^ 20 by norm_num]
  · rw [show ((2 ^ 100 : ℕ) : ℝ) = 2 ^ 100 by norm_num, add_assoc, add_assoc]
    refine add_le_add_right ?_ _
    calc _ ≤ 1 / 2 ^ 152 + ((2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 40) ^ 2 * (3 / 2 ^ 256 : ℝ) +
          (2 ^ 100 + 2 ^ 20 * 2 ^ 21 + 2 ^ 40) * (1 / 2 ^ 200)) := by gcongr
      _ ≤ _ := by norm_num
  · have hq : ((q + h : ℕ) : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hq
    have n : ((q + h : ℕ) : ℝ) + 2 ^ 20 * T.checks + a ≤ 2 ^ 60 + 2 ^ 42 := by linarith
    have := Bias.Witness.cubes (by positivity) n; have := Bias.Witness.guesses n
    have := root_add (a := T.allowed χ W (A.shadow ())) (b := a * T.slots * T.slip) (by rw [mul_assoc]; positivity)
    have : √(a * T.slots * T.slip) ≤ 1 / 2 ^ 76 := Real.sqrt_le_iff.2 ⟨by positivity, s.trans (by norm_num)⟩
    linarith [show (1 / 2 ^ 76 + 6 / 2 ^ 38 + 2 * (1 / 2 ^ 60) : ℝ) ≤ 1 / 2 ^ 35 by norm_num]
theorem outsiders : Outsiders := fun T hT X e account => by
  have k := (secrecy.2.2.2 T hT).2.2.2 X _ e account le_rfl
  refine ⟨(secrecy.2.1 X T _ e account).1, fun A => ⟨fun p => (k A _ _ _ p).trans (by norm_num), fun p => (k A _ _ _ p).trans ?_,
    (secrecy.1 X T _ e account A).1⟩⟩
  dsimp only
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]; norm_num
theorem sound : Tickets := fun T hT => ⟨fun g a β => ⟨fun seed no => ((tickets.1 T g seed).resolve_left no) a β, fun pk l h no =>
    ⟨fun ⟨t, r, π⟩ k ⟨_, r', π'⟩ k' e => by
      cases e
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h _ k); obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (h _ k')
      exact ((tickets.2.2.1 T g pk a β t r r' π π' y y' hy hy').resolve_right fun c => no (c.mono (List.append_subset.2
        ⟨fun _ x => List.mem_flatMap.2 ⟨_, k, x⟩, fun _ x => List.mem_flatMap.2 ⟨_, k', x⟩⟩))).1,
    fun w nd hw => (tickets.2.2.2.1 T g pk a β w l nd fun c k => ⟨hw c k, h c k⟩).resolve_right no⟩⟩,
  fun a β => (values.2.2.2.1 T a β).trans (secrecy.2.2.2 T hT).1.le⟩
theorem page : Events ∧ Rated ∧ Seen ∧ Short ∧ Rows ∧ Owners ∧ Outsiders ∧ Tickets :=
  ⟨events, rated, seen, short, table, owners, outsiders, sound⟩
end Vrf.Hash.Lottery.Witness
