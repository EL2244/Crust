import ConstantNoise.Simulation.FailureShare
import ConstantNoise.Simulation.FreshBlocks

/-!
# The search for a decryption failure

This is the bad event (g), and the reason why Slow is slow. Whether an input fails depends on its value of Slow, which is
uniform until the attacker has seen the last of eight ends. So each try costs 2^24 hash queries.
-/

noncomputable section
namespace ConstantNoise
variable {U c B Q qD : ℕ} {μ : Law Hash} {H : Hash} {ξ : Str 704} {history : List Query}

/-- The attacker has asked for all 2^24 steps of Slow(ξ). -/
def AskedSlow (H : Hash) (ξ : Str 704) (history : List Query) : Prop :=
  ∀ i : Fin 8, ∀ j < chainLength i.castSucc, Asked H (ξ, i.castSucc) j history

/-- **A try.** The attacker computes Slow(ξ), and the end that it sees last is that of chain `i`. -/
def FinishesSlow (H : Hash) (ξ : Str 704) (i : Fin 8) : List Query → Prop :=
  Before (IsStep H (ξ, i.castSucc) (lastStep i.castSucc)) fun earlier q => AskedSlow H ξ (q :: earlier)

/-- Without an early query, there is no shorter way to the eight ends. -/
theorem exists_finishesSlow (orderly : ¬ Early H history)
    (ends : ∀ i : Fin 8, Asked H (ξ, i.castSucc) (lastStep i.castSucc) history) : ∃ i, FinishesSlow H ξ i history := by
  obtain ⟨earlier, q, suffix, missing, ends⟩ := happens_first
    (P := fun history => ∀ i : Fin 8, Asked H (ξ, i.castSucc) (lastStep i.castSucc) history) (by simp [Asked]) ends
  obtain ⟨last, missing⟩ := not_forall.1 missing
  exact ⟨last, earlier, q, suffix, missing, fun i j lt =>
    asked_of_complete (complete_of_asked 0 (fun early => orderly (early.later suffix)) (ends i)) lt⟩

/-- One input is tried only once. -/
theorem FinishesSlow.unique {i i' : Fin 8} (h : FinishesSlow H ξ i history) (h' : FinishesSlow H ξ i' history) : i = i' := by
  -- Of two tries, the first already has all ends. So both ask for their last end by the same query.
  have first {i i' : Fin 8} {earlier q earlier' q'} (le : q :: earlier <:+ q' :: earlier') (all : AskedSlow H ξ (q :: earlier))
      (new : ¬ Asked H (ξ, i.castSucc) (lastStep i.castSucc) earlier)
      (new' : ¬ Asked H (ξ, i'.castSucc) (lastStep i'.castSucc) earlier') : i = i' := by
    have inside : earlier <:+ earlier' := by
      rcases List.suffix_cons_iff.1 le with same | le
      · rw [(List.cons.inj same).2]
      · exact (List.suffix_cons _ _).trans le
    have step := (all i _ (lastStep_lt _)).latest new
    have step' := (all i' _ (lastStep_lt _)).latest fun asked => new' (asked.later inside)
    exact Fin.castSucc_inj.1 (Prod.mk.inj (step.unique step' (lastStep_lt _) (lastStep_lt _)).1).2
  obtain ⟨earlier, q, suffix, new, all⟩ := h
  obtain ⟨earlier', q', suffix', new', all'⟩ := h'
  rcases List.suffix_or_suffix_of_suffix suffix suffix' with le | le
  · exact first le all new new'
  · exact (first le all' new' new).symm

/-- **Each try costs 2^24 queries**, and no query serves two tries. -/
theorem few_finishesSlow {A : Strategy Query} {O} (asks : A.AsksAtMost Query.IsHash Q) (mem : history ∈ (A.queries O).support)
    (tries : Finset (Str 704 × Fin 8)) (tried : ∀ a ∈ tries, FinishesSlow H a.1 a.2 history) : tries.card ≤ Q / 2 ^ 24 := by
  obtain ⟨steps, card, lt⟩ : ∃ steps : Finset (Fin 8 × ℕ), steps.card = 2 ^ 24 ∧ ∀ z ∈ steps, z.2 < chainLength z.1.castSucc :=
    ⟨.univ ×ˢ .range (2 ^ 21), by simp, fun z hz => by simpa [chainLength_slow] using hz⟩
  rw [Nat.le_div_iff_mul_le (by positivity), ← card, ← Finset.card_product]
  refine (asks.card_le mem (fun (z : (Str 704 × Fin 8) × Fin 8 × ℕ) => IsStep H (z.1.1, z.2.1.castSucc) z.2.2) (fun _ => ())
    (fun z hz => ?needs) ?unique).trans (by simp)
  case needs =>
    rw [Finset.mem_product] at hz
    obtain ⟨earlier, q, suffix, -, all⟩ := tried _ hz.1
    obtain ⟨p, mem, step⟩ := all _ _ (lt _ hz.2)
    exact ⟨p, suffix.subset mem, isHash_of_chainInput step, step⟩
  case unique =>
    rintro ⟨⟨ξ, last⟩, i, j⟩ ha ⟨⟨ξ', last'⟩, i', j'⟩ hb q step step' -
    rw [Finset.mem_product] at ha hb
    obtain ⟨e, rfl : j = j'⟩ := step.unique step' (lt _ ha.2) (lt _ hb.2)
    obtain ⟨rfl : ξ = ξ', e⟩ := Prod.mk.inj e
    obtain rfl : i = i' := Fin.castSucc_inj.1 e
    obtain rfl : last = last' := (tried _ ha.1).unique (tried _ hb.1)
    rfl

/-- The queries of a try do not depend on the end that it sees last. -/
theorem askedSlow_withBlock (H : Hash) (ξ : Str 704) (last : Fin 8) (v : Str 1088) :
    AskedSlow (H.withBlock (ξ, last.castSucc) (lastStep last.castSucc) v) ξ = AskedSlow H ξ := by
  funext history
  refine propext (forall₃_congr fun i j lt => ?_)
  have before (e : (ξ, i.castSucc) = (ξ, last.castSucc)) : j ≤ lastStep last.castSucc := by
    have := lastStep_succ i.castSucc
    rw [← (Prod.mk.inj e).2]
    omega
  unfold Asked IsStep
  rw [stepInput_withBlock (ch := (ξ, last.castSucc)) (ch' := (ξ, i.castSucc)) H v (lastStep_lt _) lt.le before]

/-- If that end is drawn again, the input fails as often as a uniform value of Slow does. -/
theorem World.pr_failsAt_withBlock (W : World U c) (H : Hash) (ξ : Str 704) (last : Fin 8) (ν : Fin U) (m : Message) :
    ((unif _).pr fun v =>
      let H' := H.withBlock (ξ, last.castSucc) (lastStep last.castSucc) v
      (W.withOracle H').FailsAt ν m (slowParts H' ξ)) = failureShare H (W.seedA ν) (W.x ν) m := by
  rw [failureShare, ← pr_unif_comp (law_slow_withBlock H ξ last)]
  refine Law.pr_congr _ fun v => ?_
  have differs := withBlock_differs H v (ξ, last.castSucc) (lastStep last.castSucc)
  have blocks (r₀ rnd) := differs.randomness (r₀ := r₀) (rnd := rnd) fun u used e => by rwa [e] at used
  simp only [World.FailsAt, World.M, idealMatrix, blocks, differs.matrixA (seedA := W.seedA ν) (by simp)]

/-- (g) There are Q / 2^24 tries, and each fails under the key `ν` with hardly more than the probability f(x_ν). -/
theorem failure_is_rare {A : Attacker U} (random : IsRandom μ B) (asks : A.QueriesAtMost Q qD) (x : Fin U → SecretSets) :
    eventChance (c := c) A μ x (fun W history => ¬ Early W.H history ∧ W.Failure history) ≤
      Q / 2 ^ 24 * ∑ ν, (33 / 32 * worstFailure (x ν) + 1 / 2 ^ 122) := eventChance_le fun W sets => by
  subst sets
  choose p share mean using fun ν => random.failureShare_le (W.seedA ν) (W.x ν)
  have nonneg (H) : 0 ≤ ∑ ν, p ν H := Finset.sum_nonneg fun ν _ => (Law.pr_nonneg _ _).trans (share ν H 0)
  refine (random.fresh_block A W (J := Str 704 × Fin 8) (fun a => (a.1, a.2.castSucc)) (fun a => lastStep a.2.castSucc)
    (fun a => lastStep_lt _)
    (tried := fun a H earlier q => AskedSlow H a.1 (q :: earlier))
    (lucky := fun a H => ∃ ν, (W.withOracle H).FailsAt ν (messageParts a.1).2.2 (slowParts H a.1))
    (count := Q / 2 ^ 24) nonneg ?shape (fun a H v => by simp only [askedSlow_withBlock]) (fun a H => ?rare)
    fun H history mem => few_finishesSlow (H := H) (asks.hashes _) mem).trans ?total
  case shape =>
    rintro H history ⟨orderly, ν, salt, m, ends, fails⟩
    obtain ⟨last, finishes⟩ := exists_finishesSlow (H := H) orderly ends
    exact ⟨(messageInput ((W.withOracle H).h ν) salt m, last), finishes, ν, by rwa [messageParts_messageInput]⟩
  case rare =>
    refine (Law.pr_exists_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    exact (W.pr_failsAt_withBlock H a.1 a.2 ν _).trans_le (share ν H _)
  case total =>
    refine mul_le_mul (Nat.cast_div_le.trans (by norm_num)) ?_ (Law.const_le_ex _ nonneg) (by positivity)
    rw [Law.ex_sum]
    exact Finset.sum_le_sum fun ν _ => mean ν

end ConstantNoise
