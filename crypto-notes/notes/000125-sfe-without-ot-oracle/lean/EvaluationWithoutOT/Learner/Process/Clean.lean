import EvaluationWithoutOT.Learner.Process.Luck

/-!
# Without accidents, the process is the real execution

A state is *clean* if nothing has gone wrong so far. It stays clean after a query that is not lucky and meets no private
item of the other party, and after a mark that is not lucky and gets the owners right. This is the last paragraph of the
proof of Lemma 7.6, and Lemma 9.3.
-/

namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs : Type} (E : Setting Addr Req Ans Obs)

def asked (log : Party → Log Req Ans) (p : Party) : List (Query Req) := (log p).map (·.query)

/-- Eve has not guessed any tags. If an opened stem is authentic for a key that she does not know, then a party with
that key has reached it. -/
def Earned (M : List Mark) (log : Party → Log Req Ans) (O : Tables Addr) : Prop :=
  ∀ H sk, resolve E.S O H = some sk → ∀ j, ⟨H.κ, j, sk j⟩ ∉ E.knownKeys M → ∀ w ∈ openedWords M H,
    (E.A H.κ).stem w = w → (E.A H.κ).Authentic j w (session O H.κ sk) →
    ∃ p, ⟨H.κ, j, sk j⟩ ∈ E.has M (log p) ∧ .opened H w ∈ E.coarse (log p)

structure Clean (M : List Mark) (log : Party → Log Req Ans) (O : Tables Addr) : Prop where
  possible : O ∈ E.μ.support
  free : ∀ κ ≤ E.s, CollisionFree E.S O κ
  separate : ∀ p, E.Separate M (log p) (log !p)
  owned : ∀ p pk a, owner M pk = some p → IsKeyFor E.S O pk a → keyOf pk a ∈ E.has M (log p)
  /-- The pretended answers have all been true. -/
  truthful : ∀ p, ∀ e ∈ log p, e.answer = oracle E.S O e.query
  notBehind : NotBehind E.A M (asked log)
  earned : Earned E M log O
  earlier : ∀ M', M' <:+ M → M' ≠ M → NotAhead E.S E.A E.known O M' (asked log)

/-- The log shows a secret key for `pk` that Eve does not know. -/
def Holds (M : List Mark) (log : Log Req Ans) (pk : PublicKey) : Prop :=
  ∃ e ∈ log, ∃ a < (E.S pk.κ).keys, e.gen (keyOf pk a) = some pk.val ∧ keyOf pk a ∉ E.knownKeys M

variable {E} {M : List Mark} {log log' : Party → Log Req Ans} {O : Tables Addr} {q : Query Req} {p : Party}

theorem holds_iff {log : Log Req Ans} (fits : E.Fits log O) {pk : PublicKey} :
    Holds E M log pk ↔ ∃ a, IsKeyFor E.S O pk a ∧ keyOf pk a ∈ E.has M log ∧ keyOf pk a ∉ E.knownKeys M := by
  constructor
  · rintro ⟨e, he, a, valid, gen, hidden⟩
    obtain ⟨used, value⟩ := (fits.gen he).1 gen
    exact ⟨a, ⟨valid, value⟩, .inr ⟨e, he, used⟩, hidden⟩
  · rintro ⟨a, key, mem, hidden⟩
    obtain ⟨e, he, used⟩ := mem.resolve_left hidden
    exact ⟨e, he, a, key.1, (fits.gen he).2 ⟨used, key.2⟩, hidden⟩

/-! ## A pretended answer is true -/

/-- Unless a key is stray, the parties between them can find a session. -/
theorem resolves_of_unlucky {H : Header} {w : Word} {sk : Role → ℕ} (unlucky : ¬E.Lucky M log O (.opened H w))
    (found : resolve E.S O H = some sk) : resolveWith E.S M {k | ∃ p, k ∈ E.has M (log p)} O H = some sk :=
  have ⟨key, only⟩ := theOnly_eq_some.1 found
  theOnly_eq_some.2 ⟨fun j => ⟨key j, fun own => by_contra fun no =>
    unlucky (.stray (pk := H.key j) rfl ⟨own, sk j, key j, not_exists.1 no⟩)⟩, fun sk' h => only sk' fun j => (h j).1⟩

/-- A party finds every secret key that its query needs. Otherwise the key would be stray, or the other party would hold
it although Eve has not marked it. -/
theorem finds_of_unlucky (fits : ∀ p, E.Fits (log p) O) (unlucky : ¬E.Lucky M log O (E.target q))
    (missed : ∀ x ∈ E.touches q, x ∈ E.coarse (log !p) → E.Public M x) {pk : PublicKey} (names : (E.target q).Names pk)
    (a : ℕ) : E.Finds M {k | k ∈ E.has M (log p) ∨ Uses q k} O pk a ↔ IsKeyFor E.S O pk a := by
  refine and_iff_left_of_imp fun key own => .inl (by_contra fun no => unlucky (.stray names ⟨own, a, key, ?_⟩))
  intro p' has
  rcases Bool.eq_or_eq_not p' p with rfl | rfl
  · exact no has
  obtain ⟨e, he, used⟩ := has.resolve_left (mt Or.inl no)
  obtain ⟨m, hm, item⟩ := (missed (.held pk) (.inl ⟨pk, names, rfl⟩)
    ⟨e, he, .inl ⟨_, _, ((fits _).gen he).2 ⟨used, key.2⟩, rfl⟩⟩).resolve_right (by simp)
  exact owner_eq_none.1 own m hm (by rw [item]; exact rfl)

/-- A query gets its true answer, unless it is lucky or touches a private coarse item of the other party. -/
theorem answer_eq (fits : ∀ p, E.Fits (log p) O) (allowed : E.Allowed q) (unlucky : ¬E.Lucky M log O (E.target q))
    (missed : ∀ x ∈ E.touches q, x ∈ E.coarse (log !p) → E.Public M x) :
    (E.entry M {k | k ∈ E.has M (log p) ∨ Uses q k} q O).answer = oracle E.S O q := by
  have finds (pk) := finds_of_unlucky fits unlucky missed (pk := pk)
  cases q with
  | gen k => simp [entry, Entry.answer, oracle, Uses]
  | test pk => exact congrArg Answer.bit ((@decide_eq_decide _ _ (_) (_)).2 (by simp [entry, finds pk rfl]))
  | ask H shown r =>
    have same : resolveWith E.S M {k | k ∈ E.has M (log p) ∨ Uses (.ask H shown r) k} O H = resolve E.S O H :=
      congrArg theOnly (funext fun sk => propext (forall_congr' fun j => finds (H.key j) rfl _))
    cases found : resolve E.S O H with
    | none => simp [entry, Entry.answer, oracle, same, found]
    | some sk =>
      simp only [entry, Entry.answer, oracle, same, found, Option.map_some, Answer.reply.injEq, Option.some.injEq]
      have sound := E.sound (κ := H.κ) allowed.small
      refine sound.faithful _ _ _ (fun j hj => .inr ⟨rfl, hj⟩) r (allowed.request _ _ _ rfl) _
        fun w pre j no authentic => by_contra fun unopened => ?_
      -- The other party has not reached the stem of `w`, or it would be open. So the last tags of `w` were guessed.
      refine unlucky (.guessed pre ⟨resolves_of_unlucky unlucky found, fun h => no (.inl (.inl h)), unopened,
        fun p' has item => ?_, authentic⟩)
      rcases Bool.eq_or_eq_not p' p with rfl | rfl
      · exact no (.inl has)
      have isPublic := missed _ (.inr ⟨H, shown, r, _, rfl, (sound.stem_prefix w).trans pre, rfl⟩) item
      exact unopened ⟨_, isPublic.resolve_right (by simp), List.prefix_refl _⟩

/-! ## Clean states -/

namespace Clean

theorem start (possible : O ∈ E.μ.support) (free : ∀ κ ≤ E.s, CollisionFree E.S O κ) : Clean E [] (fun _ => []) O where
  possible := possible
  free := free
  separate := by simp [Separate, fine]
  owned := by simp [owner]
  truthful := by simp
  notBehind := by simp [NotBehind, Presents, asked]
  earned := by simp [Earned, openedWords, Marked]
  earlier _ h ne := absurd (List.suffix_nil.1 h) ne

theorem good (h : Clean E M log O) (before : ∀ p, E.Before (log p) M) (small : ∀ m ∈ M, m.item.Small E.s E.t) :
    E.Good M log O := by
  refine ⟨h.separate alice, fun p => ⟨fun pk a b ha hb ka kb => ?_, h.owned p⟩⟩
  by_cases hκ : pk.κ ≤ E.s
  · exact h.free _ hκ pk.role pk.val a b ka kb
  have known {a} : keyOf pk a ∈ E.has M (log p) → keyOf pk a ∈ E.known := by
    rintro ((known | marked) | ⟨e, he, used⟩)
    · exact known
    · exact absurd (marked.small small) hκ
    · exact absurd ((κ_of_uses used).trans_le (before p e he).allowed.small) hκ
  exact E.learnable.source.distinct O h.possible pk a b (known ha) (known hb) ka kb

theorem notAhead (h : Clean E M log O) (M' : List Mark) (early : M' <:+ M) :
    NotAhead E.S E.A E.known O M' (asked log) := by
  rcases ne_or_eq M' M with ne | rfl
  · exact h.earlier M' early ne
  rintro H sk found ⟨p₀, own₁, own₂⟩ unknown p
  have hidden (j) : ⟨H.κ, j, sk j⟩ ∉ E.knownKeys M' := (Set.ext_iff.1 unknown j).1
  obtain ⟨j, mine, theirs⟩ : ∃ j, owner M' (H.key j) = some p ∧ owner M' (H.key !j) = some !p := by
    rcases Bool.eq_or_eq_not p p₀ with rfl | rfl
    exacts [⟨false, own₁, own₂⟩, ⟨true, own₂, by simpa using own₁⟩]
  have key := (theOnly_eq_some.1 found).1
  refine ⟨j, fun w opened stem authentic => ?_⟩
  -- Some party with the key of the role `j` has reached `w`, and only `p` has that key.
  obtain ⟨p', has, e, he, item⟩ := h.earned H sk found j (hidden j) w opened stem authentic
  obtain rfl : p' = p := (Bool.eq_or_eq_not p' p).resolve_right fun other =>
    hidden j ((h.separate p).known (h.owned _ _ _ mine (key j)) (other ▸ has))
  obtain ⟨_, _, _, ⟨⟩⟩ | ⟨_, shown, r, _, hq, reached, ⟨⟩⟩ := item
  -- If `w` came in an answer, then that answer was true, and `p` did not show the other key.
  refine ⟨shown, r, List.mem_map.2 ⟨e, he, hq⟩, reached.imp_right fun ⟨c, call, pre⟩ =>
    ⟨{i | shown i = some (sk i)}, fun i hi => (Bool.eq_or_eq_not i j).resolve_right ?_, ?_⟩⟩
  · rintro rfl
    exact hidden _ ((h.separate p').known (.inr ⟨e, he, by rw [hq]; exact ⟨rfl, hi⟩⟩) (h.owned _ _ _ theirs (key _)))
  · have truthful := h.truthful p' e he
    simp only [Entry.answer, hq, call, oracle, found, Option.map_some, Answer.reply.injEq, Option.some.injEq]
      at truthful
    exact truthful ▸ pre

/-- The party `p` adds the entry `e` to its log. -/
theorem move (h : Clean E M log O) {e : Entry Req Ans} (grows : ∀ p' e', e' ∈ log' p' ↔ e' ∈ log p' ∨ p' = p ∧ e' = e)
    (truthful : e.answer = oracle E.S O e.query) (fresh : ∀ x ∈ E.fineOf e.query, x ∈ E.fine (log !p) → E.Public M x)
    (missed : ∀ x ∈ E.touches e.query, x ∈ E.coarse (log !p) → E.Public M x) : Clean E M log' O := by
  have old {p e} (he : e ∈ log p) : e ∈ log' p := (grows _ _).2 (.inl he)
  have has {p k} (hk : k ∈ E.has M (log p)) : k ∈ E.has M (log' p) := hk.imp_right fun ⟨e, he, u⟩ => ⟨e, old he, u⟩
  refine ⟨h.possible, h.free, ?separate, fun p pk a own key => has (h.owned p pk a own key),
    fun p' e' he => ((grows _ _).1 he).elim (h.truthful p' e') (·.2 ▸ truthful), ?notBehind, ?earned, ?earlier⟩
  case separate =>
    rintro p' x ⟨a, ha, xa⟩ ⟨b, hb, xb⟩
    rcases (grows _ _).1 ha with ha | ⟨rfl, rfl⟩ <;> rcases (grows _ _).1 hb with hb | ⟨same, rfl⟩
    · exact h.separate p' x ⟨a, ha, xa⟩ ⟨b, hb, xb⟩
    · exact fresh x xb ⟨a, by simpa [← same] using ha, xa⟩
    · exact fresh x xa ⟨b, hb, xb⟩
    · simp at same
  case notBehind =>
    intro H w both
    obtain ⟨shown, r, mem, pre⟩ := both p
    obtain ⟨shown', r', mem', pre'⟩ := both !p
    obtain ⟨a, ha, qa⟩ := List.mem_map.1 mem
    obtain ⟨b, hb, qb⟩ := List.mem_map.1 mem'
    replace hb := ((grows _ _).1 hb).resolve_right (by simp)
    rcases (grows _ _).1 ha with ha | ⟨-, rfl⟩
    · refine h.notBehind H w fun p' => ?_
      rcases Bool.eq_or_eq_not p' p with rfl | rfl
      exacts [⟨shown, r, List.mem_map.2 ⟨a, ha, qa⟩, pre⟩, ⟨shown', r', List.mem_map.2 ⟨b, hb, qb⟩, pre'⟩]
    · exact ⟨w, (missed _ (.inr ⟨H, shown, r, w, qa, pre, rfl⟩)
        ⟨b, hb, .inr ⟨H, shown', r', w, qb, .inl pre', rfl⟩⟩).resolve_right (by simp), List.prefix_refl w⟩
  case earned =>
    intro H sk found j hidden w opened stem authentic
    obtain ⟨p, key, e, he, item⟩ := h.earned H sk found j hidden w opened stem authentic
    exact ⟨p, has key, e, old he, item⟩
  case earlier =>
    refine fun M' early _ H sk found split unknown p => (h.notAhead M' early H sk found split unknown p).imp
      fun j hj w opened stem authentic => ?_
    obtain ⟨shown, r, mem, reached⟩ := hj w opened stem authentic
    obtain ⟨e, he, hq⟩ := List.mem_map.1 mem
    exact ⟨shown, r, List.mem_map.2 ⟨e, old he, hq⟩, reached⟩

/-- Eve makes the mark `m`. -/
theorem mark (h : Clean E M log O) (fits : ∀ p, E.Fits (log p) O) {m : Mark} (unlucky : ¬E.Lucky M log O m.item)
    (right : ∀ pk, m.item.Names pk → ¬Holds E M (log !m.owner pk.role) pk) : Clean E (m :: M) log O := by
  have early := List.suffix_cons m M
  have has {p k} (hk : k ∈ E.has M (log p)) : k ∈ E.has (m :: M) (log p) := hk.imp_left (knownKeys_mono early ·)
  refine ⟨h.possible, h.free, fun p x a b => (h.separate p x a b).imp_left (marked_mono early), ?owned, h.truthful,
    fun H w both => openedWords_mono early H (h.notBehind H w both), ?earned,
    fun M' early ne => h.notAhead M' ((List.suffix_cons_iff.1 early).resolve_left ne)⟩
  case owned =>
    intro p pk a own key
    cases before : owner M pk with
    | some p' => exact has (h.owned p pk a (before.trans ((owner_mono early before).symm.trans own)) key)
    | none =>
      -- If the new owner did not have the key, it would be stray.
      obtain ⟨names, rfl⟩ : m.item.Names pk ∧ m.owner pk.role = p := by simpa [owner, before] using own
      refine has (by_contra fun no => unlucky (.stray names ⟨before, a, key, fun p' mem => ?_⟩))
      rcases Bool.eq_or_eq_not p' (m.owner pk.role) with rfl | rfl
      exacts [no mem, right pk names ((holds_iff (fits _)).2 ⟨a, key, mem, mt Or.inl no⟩)]
  case earned =>
    -- If no party had reached a newly opened stem, it would have been guessed.
    rintro H sk found j hidden w ⟨w', ⟨m', hm, item⟩, pre⟩ stem authentic
    replace hidden := mt (knownKeys_mono early ·) hidden
    by_contra no
    have unopened : w ∉ openedWords M H := fun opened =>
      no ((h.earned H sk found j hidden w opened stem authentic).imp fun _ => And.imp_left has)
    obtain rfl := (List.mem_cons.1 hm).resolve_right fun hm => unopened ⟨w', ⟨m', hm, item⟩, pre⟩
    rw [item] at unlucky
    exact unlucky (.guessed pre ⟨resolves_of_unlucky unlucky found, hidden, by rwa [stem],
      fun p key reached => no ⟨p, has key, by rwa [stem] at reached⟩, authentic⟩)

end Clean
end EvaluationWithoutOT.Process
