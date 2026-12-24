import EvaluationWithoutOT.Learner.Process.Logs

/-!
# What a view says about the tables

A view says two kinds of things: facts about keys, and facts about the sessions that its headers lead to. It does not
say where those sessions are, since the keys of the other party are hidden. Here we separate the two kinds, first for a
party's log (`fits_iff`) and then for Eve's sights (`sameSights_iff`).
-/

noncomputable section
namespace EvaluationWithoutOT.Process.Setting

variable {Addr Req Ans Obs : Type} (E : Setting Addr Req Ans Obs)

/-- Somebody with the keys `has` finds at most one secret key for each public key. -/
def Unambiguous (M : List Mark) (has : Set Key) (O : Tables Addr) : Prop :=
  ∀ p a b, E.Finds M has O p a → E.Finds M has O p b → a = b

/-- The keys of `O` and `O'` look alike to somebody who has the keys `has`. -/
structure Alike (M : List Mark) (has : Set Key) (O O' : Tables Addr) : Prop where
  gen : ∀ k ∈ has, O (.gen k) = O' (.gen k)
  found : ∀ p, owner M p ≠ none → ((∃ s, IsKeyFor E.S O p s) ↔ ∃ s, IsKeyFor E.S O' p s)
  left : E.Unambiguous M has O
  right : E.Unambiguous M has O'

/-- The session `x` would have answered the party's calls with the header `H` as they were answered. -/
def Explains (log : Log Req Ans) (H : Header) (x : Addr → ℕ) : Prop :=
  ∀ c ∈ calls log H, (E.A H.κ).pretend c.opened c.has c.shown c.req x = c.ans

/-- What Eve sees of the tables, given her marks. -/
def see : Tables Addr → List Mark → Sight Obs := look E.S E.known fun H => (E.A H.κ).observe

/-- Up to the marks `M`, Eve sees the same in `O'` as in `O`. -/
def SameSights (M : List Mark) (O O' : Tables Addr) : Prop := ∀ M', M' <:+ M → E.see O' M' = E.see O M'

/-- The session `x` looks to Eve like the session of `H` in `O`. -/
def Seen (M : List Mark) (O : Tables Addr) (H : Header) (x : Addr → ℕ) : Prop :=
  ∀ M', M' <:+ M → Touched M' H → ∀ sk, resolveWith E.S M' (E.knownKeys M') O H = some sk →
    (E.A H.κ).observe (status E.known M' H sk) x = (E.A H.κ).observe (status E.known M' H sk) (session O H.κ sk)

variable {E} {M M' : List Mark} {K K' : Set Key} {O O' : Tables Addr} {H : Header} {sk sk' : Role → ℕ} {p : PublicKey}
  {a b : ℕ} {log : Log Req Ans}

theorem isKeyFor_congr (h : O (.gen (keyOf p a)) = O' (.gen (keyOf p a))) (k : IsKeyFor E.S O p a) :
    IsKeyFor E.S O' p a := ⟨k.1, h.symm.trans k.2⟩

theorem Finds.mono (h : E.Finds M' K' O p a) (early : M' <:+ M) (sub : K' ⊆ K) : E.Finds M K O p a :=
  ⟨h.1, fun e => sub (h.2 (owner_none early e))⟩

theorem finds_of_resolves (h : resolveWith E.S M K O H = some sk) (j : Role) : E.Finds M K O (H.key j) (sk j) :=
  (theOnly_eq_some.1 h).1 j

theorem Unambiguous.mono (h : E.Unambiguous M K O) (early : M' <:+ M) (sub : K' ⊆ K) : E.Unambiguous M' K' O :=
  fun p a b ha hb => h p a b (ha.mono early sub) (hb.mono early sub)

theorem Unambiguous.resolves (h : E.Unambiguous M K O) (f : ∀ j, E.Finds M K O (H.key j) (sk j)) :
    resolveWith E.S M K O H = some sk :=
  theOnly_eq_some.2 ⟨f, fun _ f' => funext fun j => h (H.key j) _ _ (f' j) (f j)⟩

/-- A session that has been found stays found. -/
theorem Unambiguous.later (h : E.Unambiguous M K O) (early : M' <:+ M) (sub : K' ⊆ K)
    (e : resolveWith E.S M' K' O H = some sk) : resolveWith E.S M K O H = some sk :=
  h.resolves fun j => (finds_of_resolves e j).mono early sub

theorem Good.unambiguous {log : Party → Log Req Ans} (h : E.Good M log O) (p : Party) :
    E.Unambiguous M (E.has M (log p)) O := by
  intro pk a b ha hb
  cases e : owner M pk with
  | none => exact (h.owns p).distinct pk a b (ha.2 e) (hb.2 e) ha.1 hb.1
  | some o => exact (h.owns o).distinct pk a b ((h.owns o).owned pk a e ha.1) ((h.owns o).owned pk b e hb.1) ha.1 hb.1

namespace Alike

theorem symm (h : E.Alike M K O O') : E.Alike M K O' O :=
  ⟨fun k hk => (h.gen k hk).symm, fun p hp => (h.found p hp).symm, h.right, h.left⟩

theorem mono (h : E.Alike M K O O') (early : M' <:+ M) (sub : K' ⊆ K) : E.Alike M' K' O O' :=
  ⟨fun k hk => h.gen k (sub hk), fun p hp => h.found p (mt (owner_none early) hp), h.left.mono early sub,
    h.right.mono early sub⟩

theorem finds (h : E.Alike M K O O') (f : E.Finds M K O p a) : ∃ b, E.Finds M K O' p b := by
  by_cases e : owner M p = none
  · exact ⟨a, isKeyFor_congr (h.gen _ (f.2 e)) f.1, f.2⟩
  · exact ((h.found p e).1 ⟨a, f.1⟩).imp fun b hb => ⟨hb, (absurd · e)⟩

theorem same (h : E.Alike M K O O') (f : E.Finds M K O p a) (f' : E.Finds M K O' p b) (mem : keyOf p a ∈ K) : a = b :=
  h.right p a b ⟨isKeyFor_congr (h.gen _ mem) f.1, fun _ => mem⟩ f'

/-- A header that leads to a session in `O` leads to one in `O'`, and the keys differ only where they are hidden. -/
theorem resolves (h : E.Alike M K O O') (e : resolveWith E.S M K O H = some sk) :
    ∃ sk', resolveWith E.S M K O' H = some sk' ∧ ∀ P : Role → ℕ → Prop, (∀ j a, P j a → ⟨H.κ, j, a⟩ ∈ K) →
      {j | P j (sk' j)} = {j | P j (sk j)} := by
  choose sk' f using fun j => h.finds (finds_of_resolves e j)
  refine ⟨sk', h.right.resolves f, fun P sub => Set.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · exact (congrArg (P j) (h.symm.same (f j) (finds_of_resolves e j) (sub j _ hj))).mp hj
  · exact (congrArg (P j) (h.same (finds_of_resolves e j) (f j) (sub j _ hj))).mp hj

theorem unresolved (h : E.Alike M K O O') (e : resolveWith E.S M K O H = none) : resolveWith E.S M K O' H = none := by
  cases e' : resolveWith E.S M K O' H with
  | none => rfl
  | some sk => obtain ⟨_, h', -⟩ := h.symm.resolves e'; simp [e] at h'

/-- Eve knows the keys of the same roles in the two sessions. -/
theorem sameStatus (h : E.Alike M (E.knownKeys M) O O') (e : resolveWith E.S M (E.knownKeys M) O H = some sk) :
    ∃ sk', resolveWith E.S M (E.knownKeys M) O' H = some sk' ∧ status E.known M H sk' = status E.known M H sk :=
  (h.resolves e).imp fun _ h' =>
    ⟨h'.1, congrArg (Status.mk · _ _ _) (h'.2 (fun j a => ⟨H.κ, j, a⟩ ∈ E.knownKeys M) fun _ _ => id)⟩

end Alike

/-! ## A party's log -/

theorem Fits.gen (h : E.Fits log O) {e : Entry Req Ans} (he : e ∈ log) {k : Key} {v : ℕ} :
    e.gen k = some v ↔ Uses e.query k ∧ O (.gen k) = v := by
  rw [← congrArg Entry.gen (h e he)]
  simp [entry]

theorem Fits.query (fits : E.Fits log O) {c : Call Req Ans} (hc : c ∈ calls log H) :
    ∃ e ∈ log, ∃ shown, e.query = .ask H shown c.req ∧ e.call = some c := by
  obtain ⟨e, he, shown, r, hq, hc⟩ := hc
  refine ⟨e, he, shown, ?_, hc⟩
  rw [← fits e he, hq] at hc
  obtain ⟨sk, -, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact hq

/-- A call in a log was made to the session that the party would find now, with no more than it has now. -/
theorem Fits.call (fits : E.Fits log O) (before : E.Before log M) (clear : E.Unambiguous M (E.has M log) O)
    {c : Call Req Ans} (hc : c ∈ calls log H) :
    ∃ sk, resolveWith E.S M (E.has M log) O H = some sk ∧
      (E.A H.κ).pretend c.opened c.has c.shown c.req (session O H.κ sk) = c.ans ∧ c.req ∈ (E.A H.κ).allowed ∧
      c.opened ⊆ openedWords M H ∧ c.shown ⊆ c.has ∧ c.has ⊆ {j | ⟨H.κ, j, sk j⟩ ∈ E.has M log} := by
  obtain ⟨e, he, shown, r, hq, hc⟩ := hc
  obtain ⟨early, sub, used, allowed⟩ := before e he
  rw [← fits e he, hq] at hc
  obtain ⟨sk, found, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact ⟨sk, clear.later early sub found, rfl, allowed.request H shown r hq, openedWords_mono early H,
    fun j hj => used _ (by rw [hq]; exact ⟨rfl, hj⟩), fun j hj => sub hj⟩

/-- If the keys look alike, then a query leaves the same entry, provided that a request gets the same answer. -/
theorem Alike.entry_eq (h : E.Alike M K O O') {q : Query Req} (used : ∀ k, Uses q k → k ∈ K)
    (answer : ∀ H shown r sk c, q = .ask H shown r → resolveWith E.S M K O' H = some sk →
      (E.entry M K q O).call = some c → (E.A H.κ).pretend c.opened c.has c.shown c.req (session O' H.κ sk) = c.ans) :
    E.entry M K q O' = E.entry M K q O := by
  refine Entry.ext rfl rfl rfl (funext fun k => ?_) ?_ ?_
  · by_cases hk : Uses q k
    · simp [entry, hk, h.gen k (used k hk)]
    · simp [entry, hk]
  · exact propext (exists_congr fun p => and_congr_right fun _ =>
      ⟨fun ⟨_, f⟩ => h.symm.finds f, fun ⟨_, f⟩ => h.finds f⟩)
  rcases q with _ | _ | ⟨H, shown, r⟩
  · rfl
  · rfl
  cases found : resolveWith E.S M K O H with
  | none => simp [entry, found, h.unresolved found]
  | some sk =>
    obtain ⟨sk', found', same⟩ := h.resolves found
    have roles := same (fun j a => ⟨H.κ, j, a⟩ ∈ K) fun _ _ => id
    have keys := same (fun j a => shown j = some a) fun j a hj => used _ ⟨rfl, hj⟩
    have answer := answer H shown r sk' (E.callOf M K H shown r sk (session O H.κ sk)) rfl found'
      (by simp [entry, found])
    simp only [entry, found, found', Option.map_some, callOf] at answer ⊢
    rw [roles, keys, answer]

/-- Once the keys look right, a log says only that each session explains the calls made to it. -/
theorem fits_iff (fits : E.Fits log O) (before : E.Before log M) (h : E.Alike M (E.has M log) O O') :
    E.Fits log O' ↔
      ∀ H sk, resolveWith E.S M (E.has M log) O' H = some sk → E.Explains log H (session O' H.κ sk) := by
  refine ⟨fun fits' H sk found c hc => ?_, fun explains e he => ?_⟩
  · obtain ⟨sk', found', same, -⟩ := fits'.call before h.right hc
    exact Option.some.inj (found'.symm.trans found) ▸ same
  obtain ⟨early, sub, used, -⟩ := before e he
  refine ((h.mono early sub).entry_eq used fun H shown r sk c hq found call => ?_).trans (fits e he)
  exact explains H sk (h.right.later early sub found) c ⟨e, he, shown, r, hq, by rwa [fits e he] at call⟩

/-! ## Eve's sights -/

theorem SameSights.gen (h : E.SameSights M O O') {k : Key} (hk : k ∈ E.knownKeys M) : O' (.gen k) = O (.gen k) := by
  simpa [see, look, hk] using congrArg (·.gen k) (h M (List.suffix_refl M))

theorem SameSights.found (h : E.SameSights M O O') (hp : owner M p ≠ none) :
    (∃ s, IsKeyFor E.S O' p s) ↔ ∃ s, IsKeyFor E.S O p s :=
  and_congr_right_iff.1 (congrArg (·.found p) (h M (List.suffix_refl M))).to_iff hp

/-- Once the keys look right, Eve's sights say only that each session looks right. -/
theorem sameSights_iff (h : E.Alike M (E.knownKeys M) O O') :
    E.SameSights M O O' ↔
      ∀ H sk, resolveWith E.S M (E.knownKeys M) O' H = some sk → E.Seen M O H (session O' H.κ sk) := by
  refine ⟨fun same H sk' found' M' early touched sk found => ?_, fun seen M' early => ?_⟩
  · obtain ⟨sk'', found'', st⟩ := (h.mono early (knownKeys_mono early)).sameStatus found
    obtain rfl := Option.some.inj ((h.right.later early (knownKeys_mono early) found'').symm.trans found')
    simpa [see, look, touched, found, found'', st] using congrArg (·.session H) (same M' early)
  have alike := h.mono early (knownKeys_mono early)
  refine Sight.ext (funext fun k => ?_) (funext fun p => ?_) (funext fun H => ?_)
  · by_cases hk : k ∈ E.knownKeys M'
    · simp [see, look, hk, alike.gen k hk]
    · simp [see, look, hk]
  · exact propext (and_congr_right fun hp => (alike.found p hp).symm)
  by_cases touched : Touched M' H
  · cases found : resolveWith E.S M' (E.knownKeys M') O H with
    | none => simp [see, look, found, alike.unresolved found]
    | some sk =>
      obtain ⟨sk', found', st⟩ := alike.sameStatus found
      simpa [see, look, touched, found, found', st] using
        seen H sk' (h.right.later early (knownKeys_mono early) found') M' early touched sk found
  · simp [see, look, touched]

end EvaluationWithoutOT.Process.Setting
