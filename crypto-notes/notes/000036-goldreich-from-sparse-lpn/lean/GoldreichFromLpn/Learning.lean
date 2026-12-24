import GoldreichFromLpn.Consequences.Examples
import GoldreichFromLpn.Pseudorandomness
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Circuits of depth 3 are hard to learn (Corollary 3.5)

Turn the samples into examples, run the learner on all but one, and see whether its circuit predicts the last label. On
outputs of the generator it does so with probability 9/16, and on uniform samples with probability about 1/2.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter Shared

variable {K l n q : ℕ}

/-- An algorithm that sees `q` examples and outputs a circuit. -/
abbrev Learner (n q : ℕ) : Type := (Fin q → Str n × F2) → Law (Netlist (Fin n) Unit)

/-- With probability 3/4, the learner's circuit agrees with `f` on 3/4 of all strings. -/
def Learner.Learns (L : Learner n q) (f : Str n → F2) : Prop :=
  3 / 4 ≤ ((examples q f).bind L).pr fun H => 3 / 4 ≤ (unif (Str n)).pr fun z => H.run z () = f z

/-- The distinguisher that a learner gives. -/
def Learner.test (L : Learner n q) (fits : K * l ≤ n) (w : Samples (2 ^ l) (q + 1) K) : Law F2 :=
  (Law.pi fun i => law (toExample fits (w.1 i, w.2 i))).bind fun E =>
    (L fun i => E i.succ).map fun H => if H.run (E 0).1 () = (E 0).2 then 1 else 0

theorem Learner.pr_test (L : Learner n q) (fits : K * l ≤ n) (D : Law (Sample (2 ^ l) K)) :
    (((D.iid (Fin (q + 1))).map unzip).bind (L.test fits)).pr (· = 1) =
      (((D.bind fun w => law (toExample fits w)).iid (Fin q)).bind L).ex fun H =>
        (D.bind fun w => law (toExample fits w)).pr fun p => H.run p.1 () = p.2 := by
  have each := Law.pi_bind (fun _ : Fin (q + 1) => D) fun _ w => law (toExample fits w)
  generalize (D.bind fun w => law (toExample fits w)) = ν at each ⊢
  simp only [Law.map_bind, test, unzip, Prod.mk.eta]
  rw [← Law.bind_bind, ← each, Law.pi_finCons]
  simp only [Law.pr_bind, Law.pr_map, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  simp only [Law.pr_eq]
  rw [Law.ex_comm]
  simp only [Law.ex_bind, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- A learner for the functions `F_x` has an advantage of almost 1/16 against the generator. -/
theorem Learner.le_advantage (L : Learner n q) (fits : K * l ≤ n) (le : K ≤ 2 ^ l) {P : Str K → F2} {S : ℕ} {ε : ℝ}
    (learns : ∀ x, L.Learns (target fits P x)) (circuit : HasRandomCirc (L.test fits) S)
    (secure : (unif (Str (2 ^ l))).bind (goldreichSamples P (q + 1)) ≈[S, ε] uniformSamples (2 ^ l) (q + 1) K) :
    1 / 16 ≤ ε + K ^ 2 / (2 ^ l : ℕ) := by
  have real : 3 / 4 * (3 / 4) ≤
      (((unif (Str (2 ^ l))).bind (goldreichSamples P (q + 1))).bind (L.test fits)).pr (· = 1) := by
    rw [Law.bind_bind, Law.pr_bind]
    refine Law.const_le_ex _ fun x => ?_
    rw [goldreichSamples_eq, pr_test, goldreichSample_toExample fits le, Law.iid, ← law_pi_eq_pi]
    exact (le_div_iff₀ (by norm_num)).1 ((learns x).trans (Law.pr_ge_le _ (fun _ => Law.pr_nonneg ..) (by norm_num)))
  have uniform : ((uniformSamples (2 ^ l) (q + 1) K).bind (L.test fits)).pr (· = 1) ≤ 1 / 2 + K ^ 2 / (2 ^ l : ℕ) := by
    rw [uniformSamples_eq, pr_test]
    exact Law.ex_le_const _ fun H => pr_uniformSample_toExample_le fits (H.run · ())
  linarith [(abs_le.1 (secure.bind_random (S' := 0) circuit (by omega) (fun b => b) IsProj.id.hasCirc)).2]

/-! ## The size of the test -/

section
variable {α : Type} {e : α → Tree} {l n : α → ℕ} {fits : ∀ a, K * l a ≤ n a} {z : ∀ a, Str (n a)}
  (hl : PTime e l) (hn : PTime e n) (keys : PTime e fun a => 2 ^ l a) (hz : PTime e z)
include hl hz

include keys in
theorem ptime_tupleOf : PTime e fun a => tupleOf (fits a) (z a) :=
  have digits : PTime (ext e fun _ => Fin K) fun p b => z p.1 (digitAt (fits p.1) p.2 b) := by unfold digitAt; polytime
  .lam (.const _) <| .finMk <|
    (Noise.btime_num hl.weaken digits).ptime (keys.weaken.pbound.of_le fun _ => (num_lt _).le)

include hn keys in
theorem ptime_toExample {w : ∀ a, Sample (2 ^ l a) K} (hw : PTime e w) :
    PTime e fun a => toExample (fits a) (w a) (z a) := by
  have read := ptime_tupleOf (fits := fits) hl keys hz
  have written : PTime e fun a => withTuple (z a) (w a).1 := by
    unfold withTuple bin
    polytime [ptime_digit]
  refine .ite ?_ (written.pair hw.snd) (hz.pair (.const 0))
  generalize hf : (fun a => tupleOf (fits a) (z a)) = tuple at read
  simp only [congrFun hf, Function.Injective]
  polytime

omit hl in
theorem ptime_prediction {H : ∀ a, Netlist (Fin (n a)) Unit} (hH : PTime e H) : PTime e fun a => (H a).run (z a) () :=
  PTime.app _ (fun _ => ()) (hH.netlistRun hz) (.const _)

end

/-- The test of a polynomial-time learner has polynomial size. -/
theorem exists_test_circuit {d : ℕ} {L : ∀ n, Learner n (n ^ d)} (efficient : PPT L) {l : ℕ → ℕ}
    (short : PolyBounded fun n => 2 ^ l n) (fits : ∀ n, K * l n ≤ n) :
    ∃ s, PolyBounded s ∧ ∀ n, HasRandomCirc ((L n).test (fits n)) (s n) := by
  refine exists_hasRandomCirc _ (fun n => 2 ^ l n) (psize_of_polyBounded short) fun e hn keys => ?_
  have hl : PTime e l :=
    PTime.congr (f := fun n => Nat.log 2 (2 ^ l n)) (by polytime) fun n => (Nat.log_pow one_lt_two _).symm
  refine ⟨?_, by polytime, by polytime, by polytime⟩
  unfold Learner.test
  polytime [efficient.call, ptime_toExample, ptime_prediction]

/-! ## The corollary -/

/-- The key has `2 ^ l n` bits, which for large `n` is between `n / 2` and `n`. -/
theorem exists_key_length (K : ℕ) : ∃ l : ℕ → ℕ, (∀ n, K * l n ≤ n) ∧ Tendsto (fun n => 2 ^ l n) atTop atTop ∧
    ∀ᶠ n in atTop, 2 ^ l n ≤ n ∧ n ≤ 2 * 2 ^ l n := by
  have fits : ∀ᶠ n : ℕ in atTop, K * Nat.log 2 n ≤ n := by growth
  refine ⟨fun n => if K * Nat.log 2 n ≤ n then Nat.log 2 n else 0, by grind,
    Tendsto.congr' (f₁ := fun n => 2 ^ Nat.log 2 n) (fits.mono fun n h => by simp [h]) (by growth), ?_⟩
  filter_upwards [fits, eventually_ne_atTop 0] with n fits ne
  rw [ite_eq_left fits, ← pow_succ']
  exact ⟨Nat.pow_log_le_self 2 ne, (Nat.lt_pow_succ_log_self one_lt_two n).le⟩

/-- **Corollary 3.5.** -/
theorem depth_three_is_hard_to_learn : DepthThreeIsHardToLearn := by
  rintro assumption ⟨d, L, efficient, learns⟩
  -- Take a generator with more outputs than the learner has examples.
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  obtain ⟨k, -, r, -, secure⟩ := goldreich_from_weak_hardness (d + 5) (by linarith) (assumption _ (by linarith))
    (d + 2) ⟨by linarith, by linarith⟩ 1 ⟨one_pos, by linarith⟩
  generalize predicate k r = P at secure
  generalize arity k r = K at P secure
  have large : ∀ᶠ N : ℕ in atTop,
      K ≤ N ∧ (2 * N) ^ d + 1 ≤ ⌈(N : ℝ) ^ (d + 2 : ℝ)⌉₊ ∧ (N : ℝ) ^ (-1 : ℝ) + K ^ 2 / N < 1 / 16 := by growth
  -- Its key length is the largest power of two up to the number of variables.
  obtain ⟨l, fits, grows, keys⟩ := exists_key_length K
  obtain ⟨s, polynomial, circuit⟩ :=
    exists_test_circuit efficient (PolyBounded.id.of_eventually_le (keys.mono fun _ => And.left)) fits
  obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 polynomial
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [grows.eventually (secure.at_size (((PolyBounded.const 2).mul .id).pow c)), grows.eventually large,
    keys, small, learns, target_mem_depthThree P]
    with n secure ⟨long, outputs, advantage⟩ ⟨below, above⟩ small learns shallow
  exact advantage.not_ge <|
    Learner.le_advantage (L n) (fits n) long (fun x => learns _ (shallow _ below _ x)) (circuit n) <|
    (fewer_outputs (le_trans (by gcongr) outputs) secure).mono (small.trans (by gcongr)) le_rfl

end GoldreichFromLpn
