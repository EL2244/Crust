import EvaluationWithoutOT.Dealer.Replay

/-!
# Adequate hints (Lemma 9.5(b) and (c))

An attacker can compute the imitated record if, in every refereed session, her hint is at most two tags behind the
opened words. The last two opened tags were obtained by the two parties. So any hint is adequate that contains the words
that both parties have presented.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Shared

/-- An algorithm that queries the coin-tossing oracle. -/
abbrev Algorithm := Cryptography.QueryAlg (Query Request) (Answer (Option Reply))

/-- A bound on the number of words that a plan of size `N` opens. -/
def wordBound (N : ℕ) : ℕ := N * N * (N + 1)

/-- A bound on the number and the prices of the requests for one observation. -/
def lookCost (N : ℕ) : ℕ := N + 2 * wordBound N + 1

/-- A bound on the number and the prices of the queries that compute one imitated record. -/
def replayCost (N : ℕ) : ℕ := (N * N + 1) * (N * N * (lookCost N + 3)) + (N + lookCost N)

theorem le_replayCost (N : ℕ) : N ≤ replayCost N := by unfold replayCost; omega

theorem polyBounded_replayCost : PolyBounded replayCost := by unfold replayCost lookCost wordBound; fun_prop

/-- With one key, a party cannot obtain a tag without presenting all the tags before it. -/
theorem presented_of_obtained {d : Dealer} {l i : ℕ} {J : Set Role} {j : Role} {r : Request} {x : Session}
    (single : J ⊆ {j}) (obtained : tags x (i + 1) <+: (d.analysis l).obtained (d.serve J r x)) :
    tags x i <+: (d.analysis l).word r := by
  have long : (tags x (i + 1)).length ≤ (((d.serve J r x).elim [] (·.tags)).take _).length := obtained.length_le
  by_cases valid : d.Valid r.word x
  · have near := reach_le_succ (d := d) (k := r.word.length) (j := !j) (J := J) fun h => by simpa using single h
    simp only [serve, ite_eq_left valid, Option.elim, reply, List.length_take, length_tags] at long
    exact (valid.tags_prefix (by omega)).trans (by simp [analysis, List.take_of_length_le valid.1])
  · simp [serve, valid] at long

namespace Setting
variable {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {Msg : Type} {N g e : ℕ} (X : Setting Δ μ Msg N g)
  {O O' O₀ : Tables Addr} {hint hint' : Hint} {σ : Record Msg Observation} {l : List Msg}

/-! ## With an adequate hint, the record can be computed -/

/-- The hint has few words for each header. -/
def FewWords (hint : Hint) : Prop := ∀ H : Header, H.κ ≤ X.s → Few (hint H) (wordBound N)

/-- **Definition 9.4.** At every point in the making of the record `σ`, the hint is at most two tags behind. -/
structure Adequate (O : Tables Addr) (hint : Hint) (σ : Record Msg Observation) : Prop where
  collisionFree : ∀ κ ≤ X.s, CollisionFree (services Δ) O κ
  near : ∀ M, M <:+ σ.marks → ∀ H sk, resolve (services Δ) O H = some sk → Refereed (status X.known M H sk) →
    (Δ H.κ).position (openedWords M H) (session O H.κ sk) ≤ (Δ H.κ).position (hint H) (session O H.κ sk) + 2

variable {X} in
theorem Adequate.mono (h : X.Adequate O hint σ) (alike : X.Alike O O') (sub : ∀ H, hint H ⊆ hint' H) :
    X.Adequate O' hint' σ := by
  refine ⟨by simpa only [CollisionFree, alike.isKeyFor] using h.collisionFree, fun M suffix H sk found refereed => ?_⟩
  simp only [← position_of_hidden (alike.session_eq H.κ sk)]
  exact (h.near M suffix H sk (alike.resolve_eq.trans found) refereed).trans
    (Nat.add_le_add_right (position_mono _ (sub H) _) 2)

/-- With an adequate hint, the attacker's observations give the imitated record. -/
theorem record_replayed {c : Header → Coins} (he : e < g)
    (adequate : X.Adequate O hint (X.imitatedRecord c hint e O l)) :
    record X.plan (look (services Δ) X.known (fun H => (Δ H.κ).replayed (X.level H.κ) e (c H) (hint H)) O) l =
      X.imitatedRecord c hint e O l :=
  record_congr fun M suffix =>
    Alike.look_eq (X := X) (fun _ _ => rfl) (fun m hm => (X.bounded.marks _ l).2 m (suffix.subset hm))
      fun H sk _ _ live => ite_eq_left fun refereed =>
        have live := live refereed
        ⟨live.spare.1, Nat.lt_of_lt_of_le he live.spare.2, adequate.near M suffix H sk live.resolves refereed⟩

/-- **Lemma 9.5(b).** An efficient algorithm computes the imitated record whenever the hint is adequate. -/
theorem exists_replay (c : Header → Coins) (hint : Hint) (e : ℕ) (l : List Msg) :
    ∃ A : Algorithm (Record Msg Observation), A.AsksWithin (cheap (services Δ) (replayCost N)) (replayCost N) ∧
      ∀ O₀ ∈ μ.support, ∀ O, X.Alike O₀ O → l.length ≤ N → X.FewWords hint → e < g →
        X.Adequate O hint (X.imitatedRecord c hint e O l) →
          A.run (oracle (services Δ) O) = X.imitatedRecord c hint e O l := by
  by_cases small : l.length ≤ N ∧ X.FewWords hint
  swap
  · exact ⟨.ret ⟨[], [], []⟩, by simp, fun _ _ _ _ short few => absurd ⟨short, few⟩ small⟩
  obtain ⟨short, few⟩ := small
  have observable (H : Header) (st : Status) (hκ : H.κ ≤ X.s)
      (marked : Few {w | w ∈ st.noted ∨ w ∈ st.opened} (wordBound N)) :
      Observable (services Δ H.κ) st.known (lookCost N) ((Δ H.κ).replayed (X.level H.κ) e (c H) (hint H) st) :=
    observable_replayed _ (X.level_le _ hκ)
      (((Few.single []).union (marked.union (few H hκ))).mono (fun _ => Or.imp_right (Or.imp_left Or.inr))
        (by unfold lookCost; omega))
      fun l hl => (X.price_le _ hκ l hl).trans (by unfold lookCost; omega)
  -- The attacker is the general eavesdropper with these observations. The source fixes the known public keys.
  obtain ⟨O₁, h₁⟩ := μ.support_nonempty
  obtain ⟨see, queryable, right⟩ := exists_eve (services Δ) X.known (fun k => O₁ (.gen k))
    (fun H => (Δ H.κ).replayed (X.level H.κ) e (c H) (hint H)) X.bounded observable
  obtain ⟨A, within, run⟩ := queryable l short
  refine ⟨A, within.mono (fun q h => Nat.le_trans h (by have := X.s_le; unfold replayCost; omega))
    (Nat.le_add_right ..), fun O₀ h₀ O alike _ _ he adequate => (run _).trans ?_⟩
  exact (right O (fun k hk => (alike.gen_eq k).symm.trans (X.source.fixed k hk _ h₀ _ h₁)) adequate.collisionFree l
    short).trans (X.record_replayed he adequate)

/-- That algorithm, given the attacker's coins, a hint, a leak and the messages. -/
def replay (c : Header → Coins) (hint : Hint) (e : ℕ) (l : List Msg) : Algorithm (Record Msg Observation) :=
  (X.exists_replay c hint e l).choose

theorem replay_asksWithin {c : Header → Coins} :
    (X.replay c hint e l).AsksWithin (cheap (services Δ) (replayCost N)) (replayCost N) :=
  (X.exists_replay c hint e l).choose_spec.1

/-! ## The words that both parties have presented are an adequate hint -/

abbrev analyses (κ : ℕ) : Analysis Addr Request (Option Reply) Observation := (Δ κ).analysis (X.level κ)

/-- The words that a party has presented in its queries. -/
def presented (asked : List (Query Request)) : Hint := fun H => {w | Presents X.analyses asked H w}

/-- The words that both parties have presented. -/
def common (asked : Party → List (Query Request)) : Hint := fun H => {w | ∀ p, w ∈ X.presented (asked p) H}

theorem fewWords_presented {asked : List (Query Request)} (few : asked.length ≤ N) :
    X.FewWords (X.presented asked) := by
  intro H hκ
  let word : Query Request → Word := fun | .ask _ _ r => r.word.take (Δ H.κ).length | _ => []
  have short (q) : (word q).length ≤ N := by
    cases q
    exacts [Nat.zero_le N, Nat.zero_le N, (List.length_take_le ..).trans (X.length_le _ hκ)]
  exact ((Few.list asked).bind fun q _ => Few.prefixes (short q)).mono (fun w ⟨_, _, mem, pre⟩ => ⟨_, mem, pre⟩)
    (Nat.mul_le_mul_right _ (few.trans (Nat.le_mul_self N)))

theorem fewWords_opened (O : Tables Addr) (short : l.length ≤ N) : X.FewWords (openedWords (X.realRecord O l).marks) :=
  have ⟨few, small⟩ := X.bounded.marks (X.sight (fun H => (Δ H.κ).speaks) O) l
  fun H _ => (few_openedWords small H).of_le (Nat.mul_le_mul_right _ (few.trans (Nat.mul_le_mul_right N short)))

/-- **Lemma 9.5(c).** If Eve is not ahead of the parties, then both have presented all but the last two opened tags. -/
theorem adequate_of_notAhead {asked : Party → List (Query Request)} (free : ∀ κ ≤ X.s, CollisionFree (services Δ) O κ)
    (h : ∀ M, M <:+ σ.marks → NotAhead (services Δ) X.analyses X.known O M asked) :
    X.Adequate O (X.common asked) σ := by
  refine ⟨free, fun M suffix H sk found refereed => Nat.le_of_not_lt fun far => ?_⟩
  have earned := h M suffix H sk found refereed.split refereed.unknown
  generalize session O H.κ sk = x at far earned
  obtain ⟨k, hk⟩ : ∃ k, (Δ H.κ).position (openedWords M H) x = k + 2 := Nat.exists_eq_add_of_le' (by omega)
  have le := (Δ H.κ).position_le (openedWords M H) x
  obtain ⟨w, marked, opened⟩ := position_mem (d := Δ H.κ) (words := openedWords M H) (x := x) (by omega)
  suffices tags x k ∈ X.common asked H by have := le_position (d := Δ H.κ) (by omega) this; omega
  intro p
  -- One of the last two opened tags belongs to the role of `p`, who has therefore presented or obtained it.
  obtain ⟨j, reached⟩ := earned p
  obtain ⟨i, hi, turn⟩ : ∃ i, (k ≤ i ∧ i ≤ k + 1) ∧ turn i = j :=
    (turn_eq_or j k).elim (fun h => ⟨k, by omega, h⟩) fun h => ⟨k + 1, by omega, h⟩
  obtain ⟨shown, r, asked, presented | ⟨J, single, obtained⟩⟩ :=
    reached (tags x (i + 1)) ⟨w, marked, (tags_prefix (by omega)).trans opened⟩ rfl ⟨i, by omega, turn, rfl⟩
  · exact ⟨shown, r, asked, (tags_prefix (by omega)).trans presented⟩
  · exact ⟨shown, r, asked, (tags_prefix hi.1).trans (presented_of_obtained (l := X.level H.κ) single obtained)⟩

end Setting
end EvaluationWithoutOT.Dealer
