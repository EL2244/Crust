import OTCombiners.Converse
import OTCombiners.RandomOracle.Mean
/-!
# The definition in the random oracle model can be met

The combiners of Proposition 7.4 are also combiners in the model of Remark 7.2. Their reductions run the adversary step
by step and pass its queries on to `H`.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared

variable {Q : Type}

/-- The answers alternate between a step of the adversary and a value of `H`. Keep the values that it asked for. -/
def hashAnswers (l : List Bitstring) : List Bool :=
  (List.range (l.length / 2)).flatMap fun i =>
    if (l.getD (2 * i) []).headD false then [(l.getD (2 * i + 1) []).headD false] else []

theorem hashAnswers_append {l : List Bitstring} {i : ℕ} (even : l.length = 2 * i) (step value : Bitstring) :
    hashAnswers (l ++ [step] ++ [value]) = hashAnswers l ++ if step.headD false then [value.headD false] else [] := by
  rw [hashAnswers, hashAnswers, List.append_assoc, show (l ++ ([step] ++ [value])).length / 2 = i + 1 by simp [even],
    show l.length / 2 = i by omega, List.range_succ, List.flatMap_append]
  refine congrArg₂ _ (List.flatMap_congr fun j hj => ?_) (by simp [even])
  have := List.mem_range.1 hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

/-- Run the adversary with the true `H`. The length of the advice bounds the number and the lengths of its queries. -/
def relay : OracleAlgorithm (Bitstring × View) ((Q ⊕ Bitstring) ⊕ View × List Bool) Bitstring Bool where
  rounds a := 2 * a.1.length + 1
  query a l := if l.length % 2 = 0 then .inr (a.2, (hashAnswers l).take a.1.length)
    else .inl (.inr ((l.getD (l.length - 1) []).tail.take a.1.length))
  output _ l := (l.getD (l.length - 1) []).getD 1 false

theorem run_relay (O : Q → Bitstring) (H : Bitstring → Bool) (Z : HashAdversary) {advice : Bitstring} {v : View}
    (few : Z.rounds v ≤ advice.length) (short : ∀ l, (Z.query v l).length ≤ advice.length) :
    relay.run (Sum.elim (Sum.elim O fun x => [H x]) Z.step) (advice, v) = Z.run H v := by
  let answers := relay.answers (Sum.elim (Sum.elim O fun x => [H x]) Z.step) (advice, v)
  have length (i) : (answers i).length = i := OracleAlgorithm.length_answers ..
  have succ (i) : answers (i + 1) =
      answers i ++ [Sum.elim (Sum.elim O fun x => [H x]) Z.step (relay.query (advice, v) (answers i))] := rfl
  have step (i) (h : hashAnswers (answers (2 * i)) = Z.answers H v (min i (Z.rounds v))) :
      answers (2 * i + 1) = answers (2 * i) ++ [Z.step (v, Z.answers H v (min i (Z.rounds v)))] := by
    simp [succ, relay, length, h, List.take_of_length_le, few]
  have right (i) : hashAnswers (answers (2 * i)) = Z.answers H v (min i (Z.rounds v)) := by
    induction i with
    | zero => simp [answers, hashAnswers, OracleAlgorithm.answers]
    | succ i ih =>
      rw [Nat.mul_succ, succ, step i ih, hashAnswers_append (length _), ih]
      obtain early | late := Nat.lt_or_ge i (Z.rounds v)
      · rw [min_eq_left early.le, min_eq_left early]
        simp [HashAdversary.step, early, relay, length, List.take_of_length_le (short _), OracleAlgorithm.answers]
      · simp [HashAdversary.step, late, Nat.le_succ_of_le late]
  show relay.output (Q := (Q ⊕ Bitstring) ⊕ View × List Bool) (advice, v) (answers (2 * advice.length + 1)) = _
  simp [step _ (right _), relay, few, HashAdversary.step, OracleAlgorithm.run]

theorem le_pow_of_le_mul {x n : ℕ} (c : ℕ) (h : x ≤ c * n) : x ≤ (n + 1) ^ c := by
  have bernoulli : 1 + c * n ≤ (1 + n) ^ c := one_add_le_pow_of_two_add_nonneg (Nat.zero_le _) c
  rw [add_comm]
  omega

theorem relay_isPolyTime [Coded Q] : (relay (Q := Q)).IsPolyTime := by
  have : PolyTime hashAnswers := by polytime
  refine ⟨by dsimp only [relay]; polytime, by dsimp only [relay]; polytime, by dsimp only [relay]; polytime,
    10, fun (advice, v) l _ => le_pow_of_le_mul 10 ?_⟩
  have cut (x : Bitstring) := codeLength_bitstring_le (List.length_take_le advice.length x)
  have := length_lt_codeLength advice
  have := cut (hashAnswers l)
  have := cut (l.getD (l.length - 1) []).tail
  dsimp only [relay]
  split_ifs <;> simp only [codeLength_inl, codeLength_inr, codeLength_pair] <;> omega

/-! ## Replacing the oracle -/

section
variable {α X Y Q' : Type}

/-- The same algorithm, next to a second oracle that it does not call. -/
def ignoring (Q' : Type) (M : OracleAlgorithm X Q Bitstring Y) : OracleAlgorithm X (Q ⊕ Q') Bitstring Y :=
  ⟨M.rounds, fun x l => .inl (M.query x l), M.output⟩

theorem run_ignoring (M : OracleAlgorithm X Q Bitstring Y) (O : Q → Bitstring) (O' : Q' → Bitstring) :
    (ignoring Q' M).run (Sum.elim O O') = M.run O := by
  have answers (x i) : (ignoring Q' M).answers (Sum.elim O O') x i = M.answers O x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [OracleAlgorithm.answers, ih]; rfl
  exact funext fun x => congrArg (M.output x) (answers x _)

variable [Coded X] [Coded Y] [Coded Q] [Coded Q'] {M : OracleAlgorithm X Q Bitstring Y} (fast : M.IsPolyTime)
include fast

theorem ignoring_isPolyTime : (ignoring Q' M).IsPolyTime := by
  obtain ⟨rounds, query, output, c, short⟩ := fast
  refine ⟨rounds, by dsimp only [ignoring]; polytime, output, c + 2, fun x l hl => ?_⟩
  have := short x l hl
  have := Nat.mul_le_mul_left ((codeLength x + 1) ^ c)
    (show 4 ≤ (codeLength x + 1) ^ 2 from Nat.pow_le_pow_left (Nat.succ_le_succ (codeLength_pos x)) 2)
  have : 0 < (codeLength x + 1) ^ c := by positivity
  rw [show (ignoring Q' M).query x l = .inl (M.query x l) from rfl, codeLength_inl, pow_add]
  omega

/-- Run an algorithm, and compute each answer with the help of another oracle. -/
theorem oTime_run {e : α → Complexity.Tree} {x : α → X} (hx : PTime e x) {O : α → Q → Bitstring}
    {O' : α → Q' → Bitstring} (hO : OTime (ext e fun _ => Q) (fun p => O p.1 p.2) fun p => O' p.1) :
    OTime e (fun a => M.run (O a) (x a)) O' := by
  obtain ⟨c, short⟩ := fast.short
  have rounds : PTime e fun a => M.rounds (x a) := fast.rounds.ptime.pull x hx
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := fun a q => (enc (O a q)).size) hO.size ((hx.size.add (.const 1)).pow c)
  have small (a i) (hi : i ≤ M.rounds (x a)) : ∀ r ∈ M.answers (O a) (x a) i, (enc r).size ≤ b a := by
    induction i with
    | zero => exact fun _ h => absurd h List.not_mem_nil
    | succ i ih =>
      refine List.forall_mem_append.2 ⟨ih (by omega), List.forall_mem_singleton.2 (le a _ ?_)⟩
      simpa only [codeLength_eq] using short (x a) _ ((M.length_answers ..).trans_lt hi)
  have answers := OTime.recurrence_of_small (O := O') (σ := fun a => M.answers (O a) (x a))
    (fun a _ l => l ++ [O a (M.query (x a) l)]) (fun _ _ _ => rfl) rounds PTime.nil
    ((hO.pull (e' := ext (ext e fun _ => ℕ) fun _ => List Bitstring) (fun p => ⟨p.1.1, M.query (x p.1.1) p.2⟩)
      (PTree.self.fst.fst.node (fast.query.ptime.pull (fun p : Σ _ : Σ _ : α, ℕ, List Bitstring => (x p.1.1, p.2))
        (hx.weaken.weaken.pair .var)))).apply fun p r => p.2 ++ [r])
    ((rounds.pbound.mul (hb.add (.const 1))).add (.const 1))
    fun a i hi => (size_enc_list_le (small a i hi)).trans (by rw [M.length_answers]; gcongr)
  exact answers.apply (fun a l => M.output (x a) l)
    (fast.output.ptime.pull (fun p : Σ _ : α, List Bitstring => (x p.1, p.2)) (hx.weaken.pair .var))

end

/-! ## From an adversary with coins to one with a random oracle -/

variable {m : ℕ} {s : Shape}

/-- The answers of the candidates, of `H` and of the adversary's steps are short. -/
theorem oTime_ask (hs : s.IsPolyTime) (candidates : Fin m → OT s) (Z : HashAdversary) {β : Type}
    {e : β → Complexity.Tree} (H : β → Bitstring → Bool) {x : β → (Call m ⊕ Bitstring) ⊕ View × List Bool}
    (hx : PTime e x) : OTime e (fun b => Sum.elim (callOrHash candidates (H b)) Z.step (x b))
      fun b => Sum.elim (callOrHash candidates (H b)) Z.step := by
  obtain ⟨q, hq, few⟩ := Z.few
  obtain ⟨L, hL, mono, le⟩ := ((polyBounded_of_polyTime hs.length).add hq).exists_monotone
  obtain ⟨c, hc⟩ := polyBounded_iff_le_pow.1 (show PolyBounded fun n => (L n + 2) * 4 + 1 by fun_prop)
  have short (H x) : (enc (Sum.elim (callOrHash candidates H) Z.step x)).size ≤ ((enc x).size + 2) ^ c := by
    refine (codeLength_eq _).ge.trans ((codeLength_bitstring_le ?_).trans
      ((hc (codeLength x)).trans_eq (by rw [codeLength_eq])))
    obtain (⟨j, v | v⟩ | x) | ⟨v, l⟩ := x
    · refine List.length_ofFn.trans_le (le_add_right (((Nat.le_add_right _ _).trans (le _)).trans (mono ?_)))
      have := v.κ_le_codeLength
      simp only [codeLength_inl, codeLength_pair]
      omega
    · exact le_add_left one_le_two
    · exact le_add_left one_le_two
    · have : L v.κ ≤ L (codeLength (.inr (v, l) : (Call m ⊕ Bitstring) ⊕ View × List Bool)) := mono <| by
        have := v.κ_le_codeLength
        simp only [codeLength_inr, codeLength_pair]
        omega
      have := (few v).2 l
      have := le v.κ
      simp only [Sum.elim_inr, HashAdversary.step]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact .ask_of_short (O := fun b => Sum.elim (callOrHash candidates (H b)) Z.step) hx
    (((hx.size.add (.const 2)).pow c).of_le fun b => short _ _)

/-- One algorithm runs the reduction, and relays those of its calls to the adversary that have its own security
parameter. -/
theorem exists_relaying (hs : s.IsPolyTime) (j₀ : Fin m) (candidates : Fin m → OT s) (Z : HashAdversary)
    (R : UniformReduction (Call m ⊕ View)) :
    ∃ M : OracleAlgorithm (Bitstring × View) ((Call m ⊕ Bitstring) ⊕ View × List Bool) Bitstring Bool, M.IsPolyTime ∧
      ∀ H advice v, M.run (Sum.elim (callOrHash candidates H) Z.step) (advice, v) =
        R.algorithm.run (Sum.elim (call candidates) fun u =>
          [decide (u.κ = v.κ) && relay.run (Sum.elim (callOrHash candidates H) Z.step) (advice, u)])
          (advice.take (R.coins v.κ), v) := by
  let O (H : Bitstring → Bool) := Sum.elim (callOrHash candidates H) Z.step
  have relayed {β : Type} {e : β → Complexity.Tree} (H : β → Bitstring → Bool) {x} (hx : PTime e x) :=
    oTime_run relay_isPolyTime (O := fun b => O (H b)) (O' := fun b => O (H b)) hx
      (oTime_ask hs candidates Z (fun p : Σ _ : β, _ => H p.1) (x := fun p => p.2) .var)
  let A := (Bitstring → Bool) × Bitstring × View
  let e := ext (fun a : A => enc a.2) fun _ => Call m ⊕ View
  have whole : PTime (fun a : A => enc a.2) fun a => a.2 := PTree.self
  have input : PTime e fun p => p.1.2 := whole.weaken
  have asked : PTime e fun p => p.2 := .var
  have called := oTime_ask hs candidates Z (e := e) (fun p => p.1.1)
    (x := fun p => .inl (.inl (p.2.elim id fun v => (j₀, .inr v)))) (by polytime)
  have view : PTime e fun p => (p.1.2.1, p.2.elim (fun _ => default) id) := by polytime
  have answer : OTime e (fun p => Sum.elim (call candidates)
      (fun u => [decide (u.κ = p.1.2.2.κ) && relay.run (O p.1.1) (p.1.2.1, u)]) p.2) fun p => O p.1.1 :=
    ((called.pair (relayed (fun p => p.1.1) view)).apply
      (fun p r => p.2.elim (fun _ => r.1) fun u => [decide (u.κ = p.1.2.2.κ) && r.2])
      (by have := input.weaken (ι := fun _ => Bitstring × Bool)
          have := asked.weaken (ι := fun _ => Bitstring × Bool)
          polytime)).congr (by rintro ⟨_, _ | _⟩ <;> rfl)
  have coins : PTime (fun a : A => enc a.2) fun a => (a.2.1.take (R.coins a.2.2.κ), a.2.2) := by
    have := R.few
    polytime
  obtain ⟨M, fast, run, -⟩ := (oTime_run R.fast (O := fun a : A => Sum.elim (call candidates) fun u =>
    [decide (u.κ = a.2.2.κ) && relay.run (O a.1) (a.2.1, u)]) (O' := fun a => O a.1) coins
      answer).exists_algorithm_of_short (.inl (.inr [])) false ((Bounded.const Bool).psize_list (.const 1))
  exact ⟨M, fast, fun H advice v => run (H, advice, v)⟩

theorem OT.advantage_congr (P : OT s) (p : Party) {κ : ℕ} {z z' : View → Bool} (h : ∀ v, v.κ = κ → z v = z' v) :
    P.advantage p z κ = P.advantage p z' κ :=
  congrArg (· - 1 / 2) (Law.pr_congr _ fun e => Eq.congr_left (h _ (P.allows_view p e).parameter))

/-- **A combiner with uniform reductions is also a combiner in the random oracle model.** The values of `H` on short
strings are the coins of the adversary. -/
theorem IsUniformCombiner.isHashCombiner {𝒜 ℬ : Set (Finset (Fin m))} {C ℛ} (h : IsUniformCombiner 𝒜 ℬ s C ℛ)
    (h𝒜 : IsAdversaryStructure 𝒜) (hℬ : IsAdversaryStructure ℬ) (hs : s.IsPolyTime) :
    IsHashCombiner 𝒜 ℬ s ⟨C.shape, ignoring _ C.next, ignoring _ C.output⟩ := by
  refine ⟨⟨h.fast.shape, ignoring_isPolyTime h.fast.next, ignoring_isPolyTime h.fast.output⟩,
    fun candidates correct Z => ?_⟩
  obtain ⟨q, hq, few⟩ := Z.few
  let z (κ) (table : Short (q κ) → Bool) (v : View) : Bool := decide (v.κ = κ) && Z.run (extendHash table) v
  have restrict (H v) : Z.run (extendHash fun x : Short (q v.κ) => H x) v = Z.run H v := by
    have answers (i) : Z.answers (extendHash fun x : Short (q v.κ) => H x) v i = Z.answers H v i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [OracleAlgorithm.answers, ih, extendHash_restrict H ((few v).2 _)]; rfl
    exact congrArg (Z.output v) (answers _)
  have attack (p) (breaks : BrokenOverH (fun H => Construction.run ⟨C.shape, ignoring _ C.next, ignoring _ C.output⟩
      (callOrHash candidates H)) p Z.run) : (C.run (call candidates)).BrokenOnAverage p fun κ => law (z κ) := by
    refine NonNegligible.of_le breaks fun κ _ => (integral_randomH_of_short _ fun H => ?_).le
    simp only [Construction.run, callOrHash, run_ignoring]
    refine congrArg (· + _) (OT.advantage_congr _ p ?_)
    rintro v rfl
    simp [z, restrict]
  have subset : brokenBy ℛ candidates (fun κ => law (z κ)) ⊆ brokenOverH candidates Z := by
    intro j
    simp only [brokenBy, brokenOverH, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨p, R, -, breaks⟩
    obtain ⟨M, fast, run⟩ := exists_relaying hs j candidates Z R
    choose coins best using fun κ => (unif (Tape (R.coins κ))).exists_ex_le fun coins => (unif _).ex fun table =>
      (candidates j).advantage p (fun v => R.algorithm.run (Sum.elim (call candidates) fun v => [z κ table v])
        (List.ofFn coins, v)) κ + (candidates j).error κ
    refine ⟨p, ⟨M, fun κ => List.ofFn (coins κ) ++ List.replicate (q κ) false, fast,
      by simpa using (polyBounded_of_polyTime R.few).add hq⟩, NonNegligible.of_le breaks fun κ _ =>
        ((Law.ex_comm _ _ _).trans_le (best κ)).trans (integral_randomH_of_short _ fun H => ?_).ge⟩
    refine congrArg (· + _) (OT.advantage_congr _ p ?_)
    rintro v rfl
    refine (run H _ v).trans ?_
    rw [List.take_left' List.length_ofFn]
    refine congrArg (fun f => R.algorithm.run (Sum.elim _ fun u => [f u]) _) (funext fun u => ?_)
    by_cases same : u.κ = v.κ
    · have long : q u.κ ≤ (List.ofFn (coins v.κ) ++ List.replicate (q v.κ) false).length := by simp [same]
      rw [callOrHash, run_relay _ H Z ((few u).1.trans long) fun l => ((few u).2 l).trans long, ← restrict]
      dsimp only [z]
      rw [same]
    · simp [z, same]
  exact (h.secure candidates correct fun κ => law (z κ)).imp
    (fun secure breaks mem => secure (attack _ breaks) (h𝒜.closed subset mem))
    fun secure breaks mem => secure (attack _ breaks) (hℬ.closed subset mem)

/-- **If the candidates cannot be divided, there is a combiner in the random oracle model.** -/
theorem exists_hashCombiner {𝒜 ℬ : Set (Finset (Fin m))} (h𝒜 : IsAdversaryStructure 𝒜) (hℬ : IsAdversaryStructure ℬ)
    (h : ¬ Cover 𝒜 ℬ) (hs : s.IsPolyTime) : ∃ C, IsHashCombiner 𝒜 ℬ s C :=
  let ⟨_, _, combiner⟩ := uniform_reductions_suffice m 𝒜 ℬ h𝒜 hℬ h s hs
  ⟨_, combiner.isHashCombiner h𝒜 hℬ hs⟩

end OTCombiners
