import EvaluationWithoutOT.Coin.Forging
import EvaluationWithoutOT.Coin.Play

/-!
# The coin is fair under every source (Proposition 8.2)

The cheater cannot name the honest key, so he has one role in each of its sessions, and these are fresh. He may look at
many of them before he sends his public key. We therefore add up, over all his keys and both masks, what he gains beyond
the bound when he picks that key and that mask. Each of these terms concerns a single session, where it is negligible.
-/

noncomputable section
namespace EvaluationWithoutOT.Coin
open Classical Dealer
open Cryptography (QueryAlg HasQueries)

variable (d : Dealer) (κ : ℕ) (j : Role)

/-- A cheater who has the oracle. -/
abbrev Cheater := List BitString → QueryAlg (Query Request) (Answer (Option Reply)) (Option BitString)

/-- In the transcript `t`, the cheater's public key and the mask satisfy `picks`, and the honest party enters the
phase `v` with a word that is valid in `x`. -/
def Enters (picks : ℕ → Bool → Prop) (x : Session) (t : List BitString) (v : ℕ) : Prop :=
  picks (keyIn (width d κ) t !j) (maskIn t) ∧
    entry d j v < t.length ∧ (wordIn (width d κ) t).take (entry d j v) = tags x (entry d j v)

/-- The first `n` rounds, when the cheater has the oracle `o`. -/
def toss (p : Party) (C : Cheater) (mask : Bool) (x : Surroundings Addr) (o : Query Request → Answer (Option Reply))
    (n : ℕ) : List BitString :=
  play (2 * width d κ + 1) p (speak d κ j (holderIn d κ j x) mask) (fun t => (C t).run o) n

/-- The cheater's gain in the transcript `t`. A party without a backup bit tosses a fair coin, which gives him none. -/
def gainIn (c : Bool) (x : Surroundings Addr) (t : List BitString) : ℝ :=
  (result d κ j (holderIn d κ j x) t).elim 0 (gain c)

variable {d κ j} {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {known : Finset Key} {p : Party} {C : Cheater} {mask : Bool}
  {ok : Set (Query Request)} {a q : ℕ}

theorem gainIn_range (c : Bool) (x : Surroundings Addr) (t : List BitString) :
    -1 / 2 ≤ gainIn d κ j c x t ∧ gainIn d κ j c x t ≤ 1 / 2 := by
  unfold gainIn
  rcases result _ _ _ _ _ with _ | b
  exacts [by norm_num, gain_range c b]

/-! ## The execution before a phase begins -/

/-- Whether a phase is entered is settled once the honest party has sent its tag. -/
theorem enters_take {picks : ℕ → Bool → Prop} {x : Session} {t : List BitString} {v : ℕ} :
    Enters d κ j picks x (t.take (entry d j v + 1)) v ↔ Enters d κ j picks x t v := by
  have key : keyIn (width d κ) (t.take (entry d j v + 1)) (!j) = keyIn (width d κ) t (!j) := by
    rw [keyIn, keyIn, List.getElem?_take_of_lt]
    have := turn_entry d j v
    cases j <;> simp [turn] at this ⊢
    omega
  have mask : maskIn (t.take (entry d j v + 1)) = maskIn t := by cases t <;> rfl
  have word : (wordIn (width d κ) (t.take (entry d j v + 1))).take (entry d j v) =
      (wordIn (width d κ) t).take (entry d j v) := by
    cases t <;> simp [wordIn, List.take_take]
  simp only [Enters, key, mask, word, List.length_take, lt_min_iff, Nat.lt_succ_self, true_and]

theorem hasQueries_toss (few : ∀ t, (C t).AsksWithin ok q) (x : Surroundings Addr) (n : ℕ) :
    HasQueries (toss d κ j p C mask x · n) (n * q) :=
  (queryable_play (H := fun _ => speak d κ j (holderIn d κ j x) mask) (C := fun o t => (C t).run o)
    (fun _ => .const _) (fun t => .run (few t)) n).imp fun _ => .imp_left (·.atMost)

/-- The first `m + 1` messages of the honest party depend on only `m` tags of a session. -/
theorem speak_congr (O : Tables Addr) (k : Key) (sk : Role → ℕ) {x y : Session} {m : ℕ} (same : tags x m = tags y m)
    {t : List BitString} (early : t.length < m + 1) :
    speak d κ j (holderIn d κ j (surroundings (services Δ) (replaceSession O κ sk x) k)) mask t =
      speak d κ j (holderIn d κ j (surroundings (services Δ) (replaceSession O κ sk y) k)) mask t := by
  refine congrArg (message _ mask (O (.gen k))) (ite_congr rfl (fun _ => rfl) fun started => ?_)
  have short : (wordIn (width d κ) t).length < m := by
    have := List.length_pos_iff.2 started
    simp only [wordIn, List.length_map, List.length_drop]
    omega
  simp only [holderIn, surroundings, sessionOf, resolve_replaceSession, replaceSession_gen]
  generalize wordIn (width d κ) t = w at short
  rcases resolve (services Δ) O _ with _ | sk'
  · rfl
  by_cases ours : sk' = sk
  · have agree := tags_eq_iff.1 same
    have valid : d.Valid w x ↔ d.Valid w y :=
      ⟨(·.congr fun i _ => agree i (by omega)), (·.congr fun i _ => (agree i (by omega)).symm)⟩
    have far : d.reach {j} w.length ≤ w.length + 1 := reach_le_succ (j := !j) (by simp)
    simp only [ours, Option.map_some, Option.bind_some, session_replaceSession, serve, valid]
    split_ifs
    exacts [congrArg (List.getLastD · 0) (tags_eq_iff.2 fun i _ => agree i (by omega)), rfl]
  · simp only [Option.map_some, session_replaceSession_of_ne O _ fun h : κ = κ ∧ sk' = sk => ours h.2]

/-! ## One term for each session -/

variable (Δ κ j p C mask a) in
/-- The transcript when the honest key is `a` and the oracle refuses that key to the cheater. -/
def censoredToss (O : Tables Addr) : List BitString :=
  toss (Δ κ) κ j p C mask (surroundings (services Δ) O ⟨κ, j, a⟩) (censored (services Δ) ⟨κ, j, a⟩ O)
    ((Δ κ).length + 1)

variable (Δ κ j a) in
/-- The cheater's public key leads to the session of his key `b`, and the mask is `β`. -/
def Picks (O : Tables Addr) (b : ℕ) (β : Bool) (other : ℕ) (mask : Bool) : Prop :=
  resolve (services Δ) O ⟨κ, pairFor j (O (.gen ⟨κ, j, a⟩)) other⟩ = some (pairFor j a b) ∧ mask = β

variable (Δ κ j a) in
/-- What the cheater gains beyond the bound in the transcript `t`, if he picks the key `b` and the mask `β`. -/
def surplusFrom (c : Bool) (O : Tables Addr) (t : List BitString) (b : ℕ) (β : Bool) : ℝ :=
  surplus (Δ κ) j (xor β c) (Enters (Δ κ) κ j (Picks κ j Δ a O b β) (session O κ (pairFor j a b)) t)
    (session O κ (pairFor j a b))

section
variable {c β : Bool} {O : Tables Addr} {t : List BitString} {b : ℕ}

theorem surplusFrom_of_not_picks (h : ¬Picks κ j Δ a O b β (keyIn (width (Δ κ) κ) t !j) (maskIn t)) :
    surplusFrom κ j Δ a c O t b β = 0 := by
  have unused :
      firstFailure ((Δ κ).W + 1) (Enters (Δ κ) κ j (Picks κ j Δ a O b β) (session O κ (pairFor j a b)) t) = 0 :=
    Nat.eq_zero_of_not_pos fun pos => h ((lt_firstFailure.1 pos).2 0 le_rfl).1
  simp [surplusFrom, surplus, gainAfter, unused]

theorem gainIn_le_of_picks (picks : Picks κ j Δ a O b (maskIn t) (keyIn (width (Δ κ) κ) t !j) (maskIn t)) :
    gainIn (Δ κ) κ j c (surroundings (services Δ) O ⟨κ, j, a⟩) t ≤
      unfairness (Δ κ) + surplusFrom κ j Δ a c O t b (maskIn t) := by
  rw [gainIn, result, lastBit_eq (z := backup (session O κ (pairFor j a b)) j)
    (E := Enters (Δ κ) κ j (Picks κ j Δ a O b (maskIn t)) (session O κ (pairFor j a b)) t) fun v le => ?_]
  · simp only [surplusFrom, surplus, gainAfter]
    rcases firstFailure _ _ with _ | r
    · simpa using unfairness_nonneg (Δ κ)
    · generalize backup _ _ _ = bit
      cases bit <;> cases maskIn t <;> cases c <;> simp [gain]
  · rw [backupIn_eq (x := session O κ (pairFor j a b)) le fun w => by simp [holderIn, surroundings, sessionOf, picks.1]]
    simp only [Enters, picks, true_and]

end

/-- The cheater picks at most one key and one mask. -/
theorem gainIn_le_sum (valid : a < (Δ κ).keys) (c : Bool) (O : Tables Addr) (t : List BitString) :
    gainIn (Δ κ) κ j c (surroundings (services Δ) O ⟨κ, j, a⟩) t ≤
      unfairness (Δ κ) + ∑ i ∈ Finset.range (Δ κ).keys ×ˢ Finset.univ, surplusFrom κ j Δ a c O t i.1 i.2 := by
  cases found : resolve (services Δ) O ⟨κ, pairFor j (O (.gen ⟨κ, j, a⟩)) (keyIn (width (Δ κ) κ) t !j)⟩ with
  | none =>
    -- His public key leads to no session, so the honest party tosses its own coin.
    have lost : backupIn (Δ κ) κ j (holderIn (Δ κ) κ j (surroundings (services Δ) O ⟨κ, j, a⟩)) t = fun _ => none :=
      funext fun v => by simp [backupIn, holderIn, surroundings, sessionOf, found]
    rw [Finset.sum_eq_zero fun i _ => surplusFrom_of_not_picks fun h => by simp [Picks, found] at h, gainIn, result,
      lost, lastBit]
    split <;> simpa using unfairness_nonneg (Δ κ)
  | some sk =>
    have own : sk j = a := eq_of_resolve found ⟨valid, (ite_eq_left rfl).symm⟩
    have keys : sk = pairFor j a (sk !j) := funext fun i => by rw [← own]; cases i <;> cases j <;> rfl
    have only {b β} (h : Picks κ j Δ a O b β (keyIn (width (Δ κ) κ) t !j) (maskIn t)) : (b, β) = (sk !j, maskIn t) :=
      Prod.ext (by simp [Option.some.inj (found.symm.trans h.1), pairFor]) h.2.symm
    rw [Finset.sum_eq_single_of_mem (sk !j, maskIn t) (by simpa [service] using ((theOnly_eq_some.1 found).1 !j).1)
      fun i _ ne => surplusFrom_of_not_picks fun h => ne (only h)]
    exact gainIn_le_of_picks ⟨found.trans (congrArg some keys), rfl⟩

variable (Δ κ j p C mask a) in
/-- The cheater as the session `x` of his key `b` sees him. The rest of the oracle is fixed, and `sim` answers his
queries by requests to that session. -/
def cheatingIn (O : Tables Addr) (b : ℕ) (β : Bool)
    (sim : Query Request → QueryAlg (Bool × Request) (Option Reply) (Answer (Option Reply))) (v : ℕ) (x : Session)
    (access : Bool × Request → Option Reply) : Prop :=
  Enters (Δ κ) κ j (Picks κ j Δ a O b β) x
    (toss (Δ κ) κ j p C mask (surroundings (services Δ) (replaceSession O κ (pairFor j a b) x) ⟨κ, j, a⟩)
      (fun q => (sim q).run access) (entry (Δ κ) j v + 1)) v

theorem isCheating (few : ∀ t, (C t).AsksWithin ok q) (O : Tables Addr) (b : ℕ) (β : Bool) {sim}
    (once : ∀ q, QueryAlg.AtMost (sim q) 1) :
    IsCheating (Δ κ) j (((Δ κ).length + 1) * q) (cheatingIn κ j Δ p C mask a O b β sim) where
  few v le x :=
    (((hasQueries_toss few _ _).comp fun q => (once q).hasQueries).map
      (Enters (Δ κ) κ j (Picks κ j Δ a O b β) x · v)).mono
        ((Nat.mul_one _).trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_succ (entry_lt le).le)))
  blind v x y same := funext fun access => by
    simp only [cheatingIn, Enters, same, toss,
      play_congr fun t early _ => ⟨speak_congr O ⟨κ, j, a⟩ (pairFor j a b) same early, rfl⟩]

/-- Each term is small, because its session is fresh. -/
theorem ex_surplusFrom (src : IsSource (services Δ) κ μ known) (small : unfairness (Δ κ) ≤ 1)
    (few : ∀ t, (C t).AsksWithin ok q) (va : a < (Δ κ).keys) (new : ⟨κ, j, a⟩ ∉ known) (c : Bool) {b : ℕ}
    (vb : b < (Δ κ).keys) (β : Bool) :
    (μ.ex fun O => surplusFrom κ j Δ a c O (censoredToss κ j Δ p C mask a O) b β) ≤
      2 * (((Δ κ).W + 1) * ((((Δ κ).length + 1) * q : ℕ) / (2 * (Δ κ).keys ^ 2 + 1 : ℕ))) := by
  have own : pairFor j a b j = a := ite_eq_left rfl
  rw [src.ex_replaceSession le_rfl (sk := pairFor j a b) (fun i => by unfold pairFor; split_ifs; exacts [va, vb])
    ⟨j, by rwa [own]⟩]
  refine Law.ex_le_const _ fun O => ?_
  choose sim once run using censored_by_access (S := services Δ) O κ (pairFor j a b) (!j)
  simp only [Bool.not_not, own] at run
  refine le_of_eq_of_le (Law.ex_congr _ fun x => ?_)
    ((isCheating (j := j) (p := p) (mask := mask) (a := a) few O b β once).surplus_le small (xor β c))
  simp only [surplusFrom, cheatingIn, session_replaceSession, run]
  refine surplus_congr _ fun v le => ?_
  rw [← enters_take, censoredToss, toss, take_play _ _ _ _ (Nat.succ_le_succ (entry_lt le).le)]
  rfl

/-! ## Adding up -/

/-- The tags are long enough to pay for the sum over all the cheater's keys. -/
private theorem sum_over_keys {N W Q : ℕ} (pos : 0 < N) :
    ∑ _i ∈ Finset.range N ×ˢ (Finset.univ : Finset Bool), (2 * ((W + 1) * (Q / (2 * N ^ 2 + 1 : ℕ))) : ℝ) ≤
      2 * ((W + 1) * Q) / N := by
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp
  linarith [Q.cast_nonneg (α := ℝ)]

/-- The cheater gains little if the oracle refuses him the honest key. -/
theorem ex_gain_censored (src : IsSource (services Δ) κ μ known) (small : unfairness (Δ κ) ≤ 1)
    (few : ∀ t, (C t).AsksWithin ok q) (valid : a < (Δ κ).keys) (new : ⟨κ, j, a⟩ ∉ known) (c : Bool) :
    (μ.ex fun O => gainIn (Δ κ) κ j c (surroundings (services Δ) O ⟨κ, j, a⟩) (censoredToss κ j Δ p C mask a O)) ≤
      unfairness (Δ κ) + 2 * (((Δ κ).W + 1) * (((Δ κ).length + 1) * q : ℕ)) / (Δ κ).keys := by
  refine (Law.ex_mono _ fun O => gainIn_le_sum valid c O _).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_sum]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun i hi => ex_surplusFrom src small few valid new c
    (Finset.mem_range.1 (Finset.mem_product.1 hi).1) i.2).trans (sum_over_keys (by omega)))

/-- He gains little more with the true oracle, since he is unlikely to name the honest key. -/
theorem ex_gain_le (src : IsSource (services Δ) κ μ known) (small : unfairness (Δ κ) ≤ 1)
    (few : ∀ t, (C t).AsksWithin ok q) (pos : 0 < (Δ κ).keys) (c : Bool) :
    ((uniformBelow (Δ κ).keys).ex fun a => μ.ex fun O =>
      let x := surroundings (services Δ) O ⟨κ, j, a⟩
      gainIn (Δ κ) κ j c x (toss (Δ κ) κ j p C mask x (oracle (services Δ) O) ((Δ κ).length + 1))) ≤
      unfairness (Δ κ) + 2 * (((Δ κ).W + 2) * (((Δ κ).length + 1) * q : ℕ) + known.card) / (Δ κ).keys := by
  let value (x : Surroundings Addr) (o : Query Request → Answer (Option Reply)) : ℝ :=
    gainIn (Δ κ) κ j c x (toss (Δ κ) κ j p C mask x o ((Δ κ).length + 1))
  let real (a O) := value (surroundings (services Δ) O ⟨κ, j, a⟩) (oracle (services Δ) O)
  let ideal (a O) := value (surroundings (services Δ) O ⟨κ, j, a⟩) (censored (services Δ) ⟨κ, j, a⟩ O)
  let Exposed (a O) := ⟨κ, j, a⟩ ∈ known ∨ ideal a O ≠ real a O
  let bound := unfairness (Δ κ) + 2 * (((Δ κ).W + 1) * (((Δ κ).length + 1) * q : ℕ)) / (Δ κ).keys
  have hidden := src.censor le_rfl pos j value fun x => (hasQueries_toss few x _).map (gainIn (Δ κ) κ j c x)
  have each (a) (valid : a < (Δ κ).keys) : μ.ex (real a) ≤ bound + μ.pr (Exposed a) := by
    have high (O) : real a O ≤ 1 / 2 := (gainIn_range ..).2
    have low (O) : -1 / 2 ≤ ideal a O := (gainIn_range ..).1
    by_cases old : (⟨κ, j, a⟩ : Key) ∈ known
    · have nonneg : 0 ≤ bound := add_nonneg (unfairness_nonneg _) (by positivity)
      linarith [μ.ex_le_const high, μ.pr_eq_one (E := Exposed a) fun _ => .inl old]
    · have censored : μ.ex (ideal a) ≤ bound := ex_gain_censored src small few valid old c
      linarith [ex_le_ex_add_mul_pr μ (φ := real a) (ψ := ideal a) (c := 1) (Exposed a)
        (fun O => by linarith [high O, low O]) fun O safe => (not_not.1 (not_or.1 safe).2).symm]
  refine (Law.ex_mono_support _ fun a ha => each a ((mem_support_uniformBelow pos).1 ha)).trans ?_
  rw [Law.ex_add, Law.ex_const]
  exact (add_le_add le_rfl hidden).trans_eq (by simp only [bound, service]; ring)

/-- The honest party outputs `c` with probability 1/2 plus the cheater's mean gain. -/
theorem pr_output_eq (power : (Δ κ).keys = 2 ^ keyBits (Δ κ)) (O : Tables Addr) (c : Bool) :
    ((randomString (2 * width (Δ κ) κ + 1)).pr fun r => (protocol (Δ κ) κ (oracle (services Δ) O)).outputAgainst p
      (fun t => (C t).run (oracle (services Δ) O)) r = c) =
    (unif Bool).ex fun mask => (uniformBelow (Δ κ).keys).ex fun a =>
      let x := surroundings (services Δ) O ⟨κ, !p, a⟩
      1 / 2 + gainIn (Δ κ) κ (!p) c x (toss (Δ κ) κ (!p) p C mask x (oracle (services Δ) O) ((Δ κ).length + 1)) := by
  rw [Law.ex_comm]
  simp only [Law.pr_eq, outputAgainst_eq]
  refine (ex_tape power fun a mask own => if (result (Δ κ) κ (!p) (holder κ (!p) (oracle (services Δ) O) a)
    (play (2 * width (Δ κ) κ + 1) p (speak (Δ κ) κ (!p) (holder κ (!p) (oracle (services Δ) O) a) mask)
      (fun t => (C t).run (oracle (services Δ) O)) ((Δ κ).length + 1))).getD own = c then 1 else 0).trans ?_
  refine Law.ex_congr_support _ fun a ha => Law.ex_congr _ fun mask => ?_
  have valid : a < (Δ κ).keys := (mem_support_uniformBelow (power ▸ Nat.two_pow_pos _)).1 ha
  simp only [holder_oracle O valid, gainIn, toss]
  rcases result _ _ _ _ _ with _ | _ | _ <;> cases c <;> norm_num [ex_unif_bool, gain]

/-- **Proposition 8.2,** under a source (equation 8.2). The cheater makes `q` queries in each round. -/
theorem fair (src : IsSource (services Δ) κ μ known) (power : (Δ κ).keys = 2 ^ keyBits (Δ κ))
    (few : ∀ t, (C t).AsksWithin ok q) (p : Party) (c : Bool) :
    (μ.ex fun O => (randomString (2 * width (Δ κ) κ + 1)).pr fun r =>
      (protocol (Δ κ) κ (oracle (services Δ) O)).outputAgainst p (fun t => (C t).run (oracle (services Δ) O)) r = c) ≤
      1 / 2 + unfairness (Δ κ) + 2 * (((Δ κ).W + 2) * (((Δ κ).length + 1) * q : ℕ) + known.card) / (Δ κ).keys := by
  obtain large | small := lt_or_ge 1 (unfairness (Δ κ))
  · exact Law.ex_le_const _ fun _ => (Law.pr_le_one ..).trans (le_add_of_le_of_nonneg (by linarith) (by positivity))
  have pos : 0 < (Δ κ).keys := power ▸ Nat.two_pow_pos _
  rw [Law.ex_congr _ fun O => pr_output_eq power O c, Law.ex_comm, add_assoc]
  refine Law.ex_le_const _ fun mask => ?_
  rw [Law.ex_comm]
  simp only [Law.ex_add, Law.ex_const]
  exact add_le_add le_rfl (ex_gain_le src small few pos c)

end EvaluationWithoutOT.Coin
