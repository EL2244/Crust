import PRFDepth.Main
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Part
/-!
# Checks on the model

The main check is that the classical constructions are fully black-box in our sense (folder `Constructions`). Here are
some smaller ones.
-/
namespace PRFDepth
open Cryptography Shared Filter

/-- With one call in each round, our trees compute the same functions as the shared library's query algorithms. -/
theorem inRounds_iff_hasQueries {Q R α : Type} {S : ℕ} {F : (Q → R) → α} :
    InRounds S 1 (fun _ => True) F ↔ HasQueries F S := by
  induction S generalizing F with
  | zero =>
    refine ⟨fun h => h.exists_const.elim fun a => (HasQueries.const a).congr, ?_⟩
    rintro ⟨a | _, few, computes⟩
    exacts [(InRounds.const a).congr computes, False.elim few]
  | succ S ih =>
    constructor
    · intro h
      obtain ⟨calls, next, narrow, -, rest, computes⟩ := h.exists_round
      exact (((HasQueries.pi fun q : calls => .query q.1).bind fun a => ih.1 (rest a)).mono
        (by rw [Fintype.card_coe]; omega)).congr computes
    · rintro ⟨a | ⟨q, next⟩, few, computes⟩
      · exact (InRounds.const a).congr computes
      · exact ((InRounds.call (R := fun _ => R) q trivial).bind fun a =>
          ih.2 (QueryAlg.atMost_ask_succ.1 few a).hasQueries).congr computes

/-- Width does not replace depth: `O (O 0)` cannot be computed in one round, however many calls it has. -/
theorem two_rounds_are_more_than_one (w : ℕ) : ¬InRounds 1 w (fun _ => True) fun O : ℕ → ℕ => O (O 0) := by
  intro h
  obtain ⟨calls, next, -, -, rest, computes⟩ := h.exists_round
  obtain ⟨N, hN⟩ := calls.exists_nat_subset_range
  obtain ⟨a, constant⟩ := (rest fun _ => N + 1).exists_const
  have wrong := computes fun q => if q = N + 1 then a + 1 else N + 1
  have missed (q : calls) : q.1 ≠ N + 1 := by have := Finset.mem_range.1 (hN q.2); omega
  simp [missed, ← constant] at wrong

/-- The adversaries against an ordinary pseudorandom function are the algorithms with `p` adaptive queries. -/
theorem hasQueries_iff_interact {X Y : Type} [Nonempty X] {p : ℕ} {F : (X → Y) → Bool} :
    HasQueries F p ↔ ∃ A, ∀ O, interact A O p [] = F O := by
  rw [← inRounds_iff_hasQueries]
  have shift (A : List Y → X × Bool) (y : Y) (O : X → Y) (p : ℕ) (ys : List Y) :
      interact A O p (y :: ys) = interact (fun l => A (y :: l)) O p ys := by
    induction p generalizing ys with
    | zero => rfl
    | succ p ih => exact ih _
  induction p generalizing F with
  | zero =>
    refine ⟨fun h => h.exists_const.elim fun a same => ⟨fun _ => (Classical.arbitrary X, a), same⟩, fun ⟨A, same⟩ => ?_⟩
    exact (InRounds.const (A []).2).congr same
  | succ p ih =>
    constructor
    · intro h
      obtain ⟨calls, next, narrow, -, rest, computes⟩ := h.exists_round
      obtain ⟨x, only⟩ : ∃ x, ∀ q ∈ calls, q = x := by
        rcases calls.eq_empty_or_nonempty with rfl | ⟨x, mem⟩
        exacts [⟨Classical.arbitrary X, by simp⟩, ⟨x, fun q hq => Finset.card_le_one.1 narrow q hq x mem⟩]
      choose A plays using fun y : Y => ih.1 (rest fun _ => y)
      refine ⟨fun | [] => (x, false) | y :: l => A y l, fun O => (shift _ (O x) O p []).trans ((plays (O x) O).trans ?_)⟩
      exact (congrArg (next · O) (funext fun q => congrArg O (only q q.2).symm)).trans (computes O)
    · rintro ⟨A, same⟩
      exact ((InRounds.call (R := fun _ => Y) (A []).1 trivial).bind fun y =>
        ih.2 ⟨fun l => A (y :: l), fun _ => rfl⟩).congr fun O => (shift A _ O p []).symm.trans (same O)

/-- A reduction can use its adversary: every game, one-wayness included, reduces to itself. -/
theorem Game.reducesTo_self {m : ℕ → ℕ} (G : Game m) (c : ℕ) : G.ReducesTo c G := by
  obtain ⟨R, polynomial, advantage⟩ := exists_reduction (G := G) (H := G) (fun _ => Law.pure ())
    (fun k _ y O => O (.adversary k y)) (PolyBounded.succ .id)
    fun k _ y => (InRounds.call (R := G.Answer) (.adversary k y) k.le_succ).of_le k.succ_pos
  refine ⟨R, polynomial, fun f A breaks => not_negligible_iff.2 ⟨c, Frequently.mono breaks fun n large => ?_⟩⟩
  rw [advantage]
  exact large.trans (le_abs_self _)

/-! ## The definition as the paper words it -/

variable {m : ℕ → ℕ}

/-- The first few of many examples are examples. -/
theorem pr_examples_take {X Y : Type} [Finite X] [Nonempty X] {p q : ℕ} (le : p ≤ q) (O : X → Y)
    (E : (Fin p → X × Y) → Prop) : ((examples q O).pr fun s => E (Fin.take p le s)) = (examples p O).pr E :=
  pr_unif_comp (law_restrict (Fin.castLE_injective le)) fun xs : Fin p → X => E fun i => (xs i, O (xs i))

/-- The paper's adversary against a weak pseudorandom function reads a list of samples. In the game the list has the length
`p n`, and a reduction may hand it one of any length. -/
noncomputable abbrev Construction.listGame (F : Construction m) (p : ℕ → ℕ) : Game m where
  Input n := List (F.Domain n × Str (F.outputLength n))
  Output _ := Bool
  advantage f n A := (F.weakPRFGame p).advantage f n fun samples => A (List.ofFn samples)

/-- Our fully black-box weak pseudorandom functions are those of Section 4, which speaks of all polynomials and of lists. -/
theorem Construction.isWeakPRFFrom_iff (F : Construction m) (H : Game m) : F.IsWeakPRFFrom H ↔
    ∀ p : Polynomial ℕ, p ≠ 0 → ∃ R : Reduction (F.listGame p.eval) H, R.IsPolynomial ∧ ∀ f A,
      (∃ᶠ n in atTop, 1 / (p.eval n : ℕ) ≤ (F.listGame p.eval).advantage f n (A n)) →
      ∃ c : ℕ, ∃ᶠ k : ℕ in atTop, 1 / (k : ℝ) ^ c ≤ |R.advantage f A k| := by
  refine ⟨fun secure p nonzero => ?_, fun secure c => ?_⟩
  · obtain ⟨c, below⟩ := polyBounded_iff_eventually.1 (polyBounded_eval p)
    obtain ⟨R, polynomial, wins⟩ := secure c
    obtain ⟨R', polynomial', same⟩ := polynomial.imitate (G' := F.listGame p.eval)
      (fun n samples => (List.ofFn samples).take (p.eval n)) fun _ _ b => b
    refine ⟨R', polynomial', fun f A breaks => not_negligible_iff.1 ?_⟩
    rw [same]
    refine wins f _ (breaks.mp ?_)
    filter_upwards [below, eventually_gt_atTop 0] with n le pos large
    refine le_trans ?_ (large.trans_eq ?_)
    · exact one_div_le_one_div_of_le (Nat.cast_pos.2 (eval_pos nonzero pos)) (by exact_mod_cast le)
    · simp only [gap, Law.pr_bind, ← pr_examples_take le, ← Fin.ofFn_take_eq_take_ofFn le]
  · have := secure (.X ^ c) (by simp)
    rw [show (Polynomial.X ^ c).eval = (· ^ c : ℕ → ℕ) by simp] at this
    obtain ⟨R, polynomial, wins⟩ := this
    obtain ⟨R', polynomial', same⟩ := polynomial.imitate (G' := F.weakPRFGame (· ^ c))
      (fun n => firstAnswers (n ^ c)) fun _ _ b => b
    refine ⟨R', polynomial', fun f A breaks => ?_⟩
    rw [Reduction.Wins, same]
    exact not_negligible_iff.2 (wins f _ (Frequently.mono breaks fun n large => by simpa [firstAnswers_ofFn] using large))

/-! ## Constructions that meet the hypotheses of the lower bounds -/

/-- The tree that is secure at every depth `ω(log n)` has few rounds at the depth `log n`. There it has no reduction, and some
adversary against it helps no machine. -/
theorem shallow_tree_fails : let F := hashedTree (2 * ·) (fun _ => 1) (Nat.log 2)
    F.HasPRFSizes ∧ F.HasFewRounds ∧ ¬F.IsWeakPRFFrom (pseudorandomness _) ∧ ¬F.IsPRFFrom (pseudorandomness _) ∧
      ∃ c, (F.prfGame (· ^ c)).DefeatsMachines c := by
  intro F
  have sizes : F.HasPRFSizes := Construction.function_sizes _
  have few : F.HasFewRounds := Construction.HasRounds.few_of_linear ⟨_, _, .const 1, .id, hashedTree_within⟩ (by growth)
    fun deep => by
      obtain ⟨n, large, le⟩ := ((eventually_ge_atTop 2).and (superlogarithmic_iff.1 deep 2)).exists
      have := Nat.log_pos one_lt_two large
      omega
  exact ⟨sizes, few, (no_prf_with_few_rounds _ F sizes few).1, (no_prf_with_few_rounds _ F sizes few).2,
    (no_machine_chosen_afterwards _ F (by fun_prop) sizes few).imp fun _ => And.right⟩

/-- Two calls in one round, at any two points that depend on the seed, give `4 n` bits and no generator. -/
theorem two_parallel_calls_fail (point : ∀ n, Str n → Fin 2 → Str n) :
    ¬(Construction.generator (m := (2 * ·)) (fun n => 2 * (2 * n)) fun n f seed =>
      concat fun i => f ⟨n, point n seed i⟩).IsPRGFrom (pseudorandomness _) := by
  intro secure
  have bound := each_round_at_most_doubles (fun _ => 1) _ (fun _ => rfl)
    ⟨fun _ => 2 * 1, fun n => n, .const _, .id, fun n seed _ => (InRounds.parallel fun i =>
      InRounds.call (R := fun p : Point => Str (2 * p.1)) (allowed := (·.1 ≤ n)) ⟨n, point n seed i⟩ le_rfl).map concat⟩
    secure (1 / 2) (by norm_num)
  obtain ⟨n, pos, le⟩ := ((eventually_gt_atTop 0).and bound).exists
  have : (0 : ℝ) < n := Nat.cast_pos.2 pos
  push_cast at le
  linarith

/-- One call at a point that depends on the key and the input, such as their sum, gives no pseudorandom function, whatever is
done with the answer and whatever polynomial stretch the generator has. -/
theorem one_call_fails (hm : PolyBounded m) (point : ∀ n, Str n → Str n → Str n)
    (output : ∀ n, Str n → Str n → Str (m n) → Str n) :
    let F := Construction.function (m := m) fun n f key x => output n key x (f ⟨n, point n key x⟩)
    ¬F.IsWeakPRFFrom (pseudorandomness m) ∧ ¬F.IsPRFFrom (pseudorandomness m) := by
  intro F
  refine no_prf_with_few_rounds m F (Construction.function_sizes _)
    (Construction.HasRounds.few_of_polynomial (r := fun _ => 1) ⟨fun _ => 1, fun n => n, .const 1, .id, fun n key x => ?_⟩ hm
      (not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds))
  exact (InRounds.call (R := fun p : Point => Str (m p.1)) (allowed := (·.1 ≤ n)) ⟨n, point n key x⟩ le_rfl).map
    (output n key x)

/-! ## What the reductions have to face -/

/-- The construction with the oracle fixed in advance. -/
abbrev Construction.withOracle (F : Construction m) (f : Oracle m) : Construction m := { F with eval n _ := F.eval n f }

theorem Construction.withOracle_within (F : Construction m) (f : Oracle m) : (F.withOracle f).Within 0 0 0 :=
  fun _ _ _ => .const _

/-- For every oracle some slow adversary breaks the function. So a reduction has to win against every oracle. -/
theorem Construction.HasPRFSizes.exists_breaks {F : Construction m} (sizes : F.HasPRFSizes) (f : Oracle m) :
    ∃ c, (∃ A, (F.weakPRFGame (· ^ c)).Breaks c f A) ∧ ∃ A, (F.prfGame (· ^ c)).Breaks c f A := by
  obtain ⟨c, weak, ordinary⟩ := no_reduction_chosen_afterwards m (F.withOracle f) ⟨sizes.key, sizes.domain, sizes.output⟩
    ⟨0, 0, 0, 1, 0, F.withOracle_within f, .const 0, fun _ => le_rfl, fun _ _ pos le => absurd (pos.trans le) (by simp),
      .of_forall (by simp)⟩
  have breaks {G : Game m} (h : G.Defeats c (pseudorandomness m)) : ∃ f A, G.Breaks c f A := by
    obtain ⟨idle, few, -⟩ := exists_reduction (G := G) (H := pseudorandomness m) (fun _ => Law.pure ())
      (fun _ _ _ _ => false) (.const 0) fun _ _ _ => .const _
    exact (h (fun _ => idle) fun _ => few).imp fun _ => Exists.imp fun _ => And.left
  exact ⟨c, (breaks weak).elim fun _ => id, (breaks ordinary).elim fun _ => id⟩

/-- The same for a generator that stretches its seed. -/
theorem Construction.exists_breaks {G : Construction m} (longer : ∃ᶠ n in atTop, G.keyLength n < G.outputLength n)
    (f : Oracle m) : ∃ c A, G.prgGame.Breaks c f A := by
  by_contra none
  obtain ⟨idle, few, -⟩ := exists_reduction (G := (G.withOracle f).prgGame) (H := pseudorandomness m) (fun _ => Law.pure ())
    (fun _ _ _ _ => false) (.const 0) fun _ _ _ => .const _
  have secure : (G.withOracle f).IsPRGFrom (pseudorandomness m) := fun c =>
    ⟨idle, few, fun _ A breaks => absurd ⟨c, A, breaks⟩ none⟩
  obtain ⟨n, lt, le⟩ := (longer.and_eventually (secure.output_le (G.withOracle_within f) (B := fun _ => m 0)
    fun _ _ zero => Nat.le_zero.1 zero ▸ le_rfl)).exists
  simp at le
  omega

open Complexity

/-- Every game has machines. -/
theorem Machine.nonempty (G : Game m) [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] : Nonempty (Machine G) :=
  ⟨⟨fun _ => 0, ⟨fun _ => 0, fun _ _ => .inl ⟨0, 0⟩, fun _ _ => false⟩, by polytime,
    ⟨by polytime, by polytime, by polytime, 0, by simp⟩⟩⟩

/-- The game for an adversary that is asked any code, well-formed or not. -/
abbrev Game.onCodes (G : Game m) [∀ n, Coded (G.Input n)] : Game m where
  Input _ := Complexity.Tree
  Output := G.Output
  advantage f n A := G.advantage f n fun x => A (enc x)

theorem Game.Defeats.onCodes {G H : Game m} [∀ n, Coded (G.Input n)] [∀ n, Nonempty (G.Input n)] {c : ℕ}
    (h : G.Defeats c H) : G.onCodes.Defeats c H := by
  intro R hR
  choose R' polynomial same using fun i => (hR i).imitate (G' := G) (fun _ => Function.invFun enc) fun _ _ b => b
  obtain ⟨f, A, breaks, useless⟩ := h R' polynomial
  refine ⟨f, fun n t => A n (Function.invFun enc t), ?_, fun i wins => useless i (by rwa [Reduction.Wins, same])⟩
  simpa only [Game.Breaks, Function.leftInverse_invFun enc_injective _] using breaks

/-- Remark 6.3 also holds for machines that put ill-formed questions to the adversary. -/
theorem ill_formed_questions_do_not_help (F : Construction m) [∀ n, Coded (F.Domain n)] (hm : PolyBounded m)
    (sizes : F.HasPRFSizes) (few : F.HasFewRounds) :
    ∃ c, (F.weakPRFGame (· ^ c)).onCodes.DefeatsMachines c ∧ (F.prfGame (· ^ c)).onCodes.DefeatsMachines c :=
  let ⟨c, weak, ordinary⟩ := no_reduction_chosen_afterwards m F sizes few
  ⟨c, weak.onCodes.machines hm, ordinary.onCodes.machines hm⟩

end PRFDepth
