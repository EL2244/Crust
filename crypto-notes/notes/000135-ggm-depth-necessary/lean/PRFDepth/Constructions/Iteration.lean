import PRFDepth.Constructions.Reductions
/-!
# Feeding the generator its own output

The steps of the hybrid argument attack the generator at different lengths, and at one length there can be steps from
several security parameters. Their advantages might cancel, so the reduction squares them first, as in Remark 6.3.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Filter Function

/-- The strings of at most `M` bits. -/
abbrev UpTo (M : ℕ) : Type := {p : Point // p.1 ≤ M}

/-- A string as one of at most `M` bits. A longer one, which no honest run meets, is thrown away. -/
def clip (M : ℕ) (p : Point) : UpTo M := if h : p.1 ≤ M then ⟨p, h⟩ else ⟨⟨0, 0⟩, M.zero_le⟩

variable {m r : ℕ → ℕ}

/-- The generator applied `j` times, for a result of `M` bits. -/
def feed (M : ℕ) (f : Oracle m) (j : ℕ) (p : UpTo M) : Str M := fun i => orZero ((fun p => clip M (f.answer p.1))^[j] p).1.2 i

/-- The generator applied `r n` times. -/
abbrev iterated (m r : ℕ → ℕ) : Construction m :=
  .generator (fun n => m^[r n] n) fun n f seed => feed _ f (r n) (clip _ ⟨n, seed⟩)

/-! ## Cost -/

theorem inRounds_feed (M j : ℕ) (p : UpTo M) : InRounds j 1 (fun q : Point => q.1 ≤ M) fun f : Oracle m => feed M f j p := by
  induction j generalizing p with
  | zero => exact .const fun i : Fin M => orZero p.1.2 i
  | succ j ih =>
    exact (InRounds.call (R := fun p : Point => Str (m p.1)) (allowed := (·.1 ≤ M)) p.1 p.2).bind fun y => ih (clip M ⟨_, y⟩)

theorem iterated_within : (iterated m r).Within r (fun _ => 1) fun n => m^[r n] n := fun _ _ _ => inRounds_feed ..

section
variable {α : Type} {e : α → Tree} {M j : α → ℕ}

@[ptime] theorem ptime_clip {p : α → Point} (hM : PTime e M) (hp : PTime e p) : PTime e fun a => clip (M a) (p a) :=
  have value : PTime e fun a => (clip (M a) (p a)).1 :=
    (PTime.ite (c := fun a => (p a).1 ≤ M a) (by ptime) hp (.const ⟨0, 0⟩)).congr fun a => by unfold clip; split <;> rfl
  value

theorem bounded_upTo (hM : PTime e M) : Bounded e fun a => UpTo (M a) :=
  .of_psize (psize_point (p := fun q : Σ a, UpTo (M a) => q.2.1) ((hM.pbound.pull Sigma.fst .self).of_le fun q => q.2.2))

theorem otime_feed {G : Game m} [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {w : α → G.World} {p : ∀ a, UpTo (M a)}
    (hm : PolyBounded m) (hM : PTime e M) (hj : PTime e j) (hp : PTime e p) :
    OTime e (fun a => feed (M a) (w a).oracle (j a) (p a)) fun a => (w a).both :=
  have call : OTime (ext e fun a => UpTo (M a)) (fun q => (w q.1).oracle.answer q.2.1) fun q => (w q.1).both :=
    otime_answer (by ptime) (pbound_comp hm (by ptime))
  (OTime.iterate (O := fun a => (w a).both) (f := fun a p => clip (M a) ((w a).oracle.answer p.1)) (bounded_upTo hM)
    (call.apply fun q => clip (M q.1)) hj hp).apply fun a p (i : Fin (M a)) => orZero p.1.2 i

end

theorem iterated_runsInPolyTime (hr : PolyTime r) (hM : PolyTime fun n => m^[r n] n) : (iterated m r).RunsInPolyTime r := by
  have hM' : PTime enc fun x : Σ n, Str n × Unit => m^[r x.1] x.1 := hM.call PTime.self.sigmaFst
  refine Construction.runsInPolyTime_of_states (fun x => UpTo (m^[r x.1] x.1)) (fun x => clip _ ⟨_, x.2.1⟩) (fun _ p => [p.1])
    (fun _ p round => clip _ (round.1.headD p.1)) (fun x p => ⟨m^[r x.1] x.1, fun i => orZero p.1.2 i⟩) (fun x f => ?correct)
    hr (bounded_upTo hM') ?_ ?_ ?_ ?_
  case correct =>
    exact congrArg (fun p : UpTo (m^[r x.1] x.1) => (⟨m^[r x.1] x.1, fun i => orZero p.1.2 i⟩ : Point))
      ((List.foldl_const (fun p => clip _ (f.answer p.1)) ..).trans (by rw [List.length_range]))
  all_goals dsimp only; ptime

/-! ## Security -/

/-- The advantage against the generator at `k` of the test that applies it `j` more times and then asks the
adversary at `n`. -/
def stepAdvantage (w : (iterated m r).prgGame.World) (n j k : ℕ) : ℝ :=
  w.advantage k fun y => w.adversary n ((), feed _ w.oracle j (clip _ ⟨m k, y⟩))

theorem exploits_stepAdvantage {α : Type} {e : α → Tree} {w : α → (iterated m r).prgGame.World} {n j k : α → ℕ}
    (stretch : PolyBounded m) (hn : PTime e n) (hj : PTime e j) (hk : PTime e k) (hm : PTime e fun a => m (k a))
    (hM : PTime e fun a => m^[r (n a)] (n a)) : Exploits e (fun a => stepAdvantage (w a) (n a) (j a) (k a) ^ 2) w k :=
  have output : OTime (ext e fun a => Str (m (k a)))
      (fun q => feed (m^[r (n q.1)] (n q.1)) (w q.1).oracle (j q.1) (clip _ ⟨_, q.2⟩)) fun q => (w q.1).both :=
    otime_feed stretch hM.weaken hj.weaken (ptime_clip hM.weaken (by ptime))
  .square _ hk hm (output.bind (fun q u => (w q.1).adversary (n q.1) ((), u))
    (otime_adversary hn.weaken.weaken ((PTime.const ()).pair .var)))

/-- **The hybrid argument.** -/
theorem iterated_advantage_le (grows : ∀ k, k ≤ m k) {w : (iterated m r).prgGame.World} {n : ℕ} {ε : ℝ}
    (steps : ∀ j < r n, ∀ k ≥ n, stepAdvantage w n j k ≤ ε) :
    (iterated m r).prgGame.advantage w.oracle n (w.adversary n) ≤ r n * ε := by
  let hybrid (j k : ℕ) := (unif (Str k)).pr fun z => w.adversary n ((), feed _ w.oracle j (clip _ ⟨k, z⟩)) = true
  have chain (j : ℕ) : j ≤ r n → ∀ k ≥ n, m^[j] k = m^[r n] n → hybrid j k - hybrid 0 (m^[r n] n) ≤ j * ε := by
    induction j with
    | zero => rintro - k - (rfl : k = _); simp
    | succ j ih =>
      intro hj k hk ends
      have fits (z : Str k) : clip (m^[r n] n) ⟨k, z⟩ = ⟨⟨k, z⟩, ends ▸ id_le_iterate_of_id_le grows (j + 1) k⟩ := dite_eq_left _
      have step : hybrid (j + 1) k - hybrid j (m k) ≤ ε := by
        simp only [hybrid, fits]
        exact steps j hj k hk
      push_cast
      linarith [ih (by omega) (m k) (le_trans hk (grows k)) ends]
  refine le_of_eq_of_le ((gap_without_public_string ..).trans ?_) (chain _ le_rfl n le_rfl rfl)
  have same (M : ℕ) (z : Str M) : feed M w.oracle 0 (clip M ⟨M, z⟩) = z := by
    rw [clip, dite_eq_left le_rfl]
    exact funext fun i => dite_eq_left i.2
  exact congrArg (hybrid (r n) n - ·) (by simp [hybrid, same])

/-- At the length `k`, the reduction guesses a parameter `n ≤ k` and a step `j`. If its advantage is negligible, then
so is that of every step, and hence that of the adversary. -/
theorem iterated_isPRG {advice : ℕ → Tree} (grows : ∀ k, k ≤ m k) (stretch : PolyBounded m) (rounds : PolyBounded r)
    (hk : PTime advice fun k => k) (hm : PTime advice m) (hr : PTime (ext advice fun _ => ℕ) fun p => r (min p.2 p.1))
    (hM : PTime (ext advice fun _ => ℕ) fun p => m^[r (min p.2 p.1)] (min p.2 p.1)) (c : ℕ) :
    (iterated m r).prgGame.ReducesWith advice c := by
  have forget := (PTree.self (e := fun a : (iterated m r).prgGame.World × ℕ => advice a.2)).ext_map fun _ => ℕ
  replace hk := (iterated m r).prgGame.inWorlds hk
  replace hm := (iterated m r).prgGame.inWorlds hm
  replace hr := hr.pull _ forget
  replace hM := hM.pull _ forget
  refine ⟨fun a => ∑ n ∈ .range (a.2 + 1), ∑ j ∈ .range (r (min n a.2)), stepAdvantage a.1 (min n a.2) j a.2 ^ 2,
    .sum (.sum ?_ hr) hk.succ, fun w useless breaks => breaks ?_⟩
  · exact exploits_stepAdvantage stretch (by ptime) .var hk.weaken.weaken hm.weaken.weaken hM.weaken
  obtain ⟨d, few⟩ := rounds.succ.exists_le_pow
  obtain ⟨N, small⟩ := eventually_atTop.1 (useless.abs_le_inv_pow ((d + c) * 2))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n large two
  have pos : (0 : ℝ) < n := by positivity
  refine not_le.2 ((iterated_advantage_le (ε := 1 / n ^ (d + c)) grows fun j hj k hk => ?_).trans_lt ?_)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc stepAdvantage w n j k ^ 2
        ≤ ∑ j ∈ .range (r (min n k)), stepAdvantage w (min n k) j k ^ 2 := by
          rw [min_eq_left hk]
          exact Finset.single_le_sum (f := (stepAdvantage w n · k ^ 2)) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hj)
      _ ≤ ∑ n ∈ .range (k + 1), ∑ j ∈ .range (r (min n k)), stepAdvantage w (min n k) j k ^ 2 :=
          Finset.single_le_sum (f := fun n => ∑ j ∈ .range (r (min n k)), stepAdvantage w (min n k) j k ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      _ ≤ 1 / k ^ ((d + c) * 2) := (le_abs_self _).trans (small k (large.trans hk))
      _ ≤ (1 / n ^ (d + c)) ^ 2 := by rw [one_div_pow, ← pow_mul]; gcongr
  · rw [pow_add, ← one_div_mul_one_div, ← mul_assoc, mul_one_div (r n : ℝ)]
    exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).2 (by exact_mod_cast few n two))

end PRFDepth
