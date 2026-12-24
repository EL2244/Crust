import EvaluationWithoutOT.Learner.Process.Evidence

/-! # A party has few items, and they are small -/

namespace EvaluationWithoutOT.Process

variable {Addr Req Ans Obs : Type} {M : List Mark} {log : Log Req Ans} {O : Tables Addr} {q : Query Req} {t : ℕ}

theorem few_uses (q : Query Req) : Few {k | Uses q k} 2 := by
  cases q with
  | gen k => exact (Few.single k).of_le (by omega)
  | test p => exact Few.empty fun _ => id
  | ask H shown r =>
    exact (Few.bool.image fun j => (⟨H.κ, j, (shown j).getD 0⟩ : Key)).mono
      (fun k e => ⟨k.role, trivial, Key.ext e.1.symm rfl (by simp [e.2])⟩) le_rfl

theorem κ_of_uses {k : Key} (h : Uses q k) : k.κ = q.κ := by
  cases q
  exacts [congrArg Key.κ h, h.elim, h.1]

/-- A request has one item of the kind `f` for each prefix of a short word. -/
theorem few_words (f : Header → Word → Item) {word : Header → Req → Word}
    (short : ∀ H r, H.κ = q.κ → (word H r).length ≤ t) :
    Few {x | ∃ H shown r w, q = .ask H shown r ∧ w <+: word H r ∧ x = f H w} (t + 1) := by
  cases q with
  | ask H shown r =>
    refine ((Few.prefixes (short H r rfl)).image (f H)).mono ?_ le_rfl
    rintro _ ⟨_, _, _, w, ⟨⟩, pre, rfl⟩
    exact ⟨w, pre, rfl⟩
  | _ => exact Few.empty (by simp)

namespace Setting
variable (E : Setting Addr Req Ans Obs)

/-- A bound on the number of items in one query. -/
def perQuery : ℕ := 2 * E.t + 4

/-- A bound on the number of a party's items. -/
def N : ℕ := (E.t + 1) * E.perQuery

/-- The item that a query is about. -/
def target : Query Req → Item
  | .gen k => .key k
  | .test p => .held p
  | .ask H _ r => .opened H ((E.A H.κ).word r)

/-- The coarse items of the other party on which the true answer to a query may depend. -/
def touches (q : Query Req) : Set Item :=
  Item.held '' {pk | (E.target q).Names pk} ∪
    {x | ∃ H shown r w, q = .ask H shown r ∧ w <+: (E.A H.κ).word r ∧ x = .opened H w}

/-- `I` gives each query few items, all small. -/
structure Modest (I : Log Req Ans → Set Item) : Prop where
  few : ∀ {log M O}, E.Before log M → E.Fits log O → Few (I log) (log.length * E.perQuery)
  small : ∀ {log M O}, E.Before log M → E.Fits log O → ∀ x ∈ I log, x.Small E.s E.t

variable {E}

theorem target_small (h : q.κ ≤ E.s) : (E.target q).Small E.s E.t := by
  cases q
  exacts [h, h, ⟨h, (E.sound h).word_short _⟩]

theorem few_fineOf (h : q.κ ≤ E.s) : Few (E.fineOf q) E.perQuery :=
  (((few_uses q).image Item.key).union (few_words (q := q) .noted fun _ r e =>
    (E.sound (e.trans_le h)).word_short r)).of_le (by unfold perQuery; omega)

theorem few_touches (h : q.κ ≤ E.s) : Few (E.touches q) E.perQuery :=
  (((few_names (E.target q)).image Item.held).union (few_words (q := q) .opened fun _ r e =>
    (E.sound (e.trans_le h)).word_short r)).of_le (by unfold perQuery; omega)

theorem few_coarseOf (fits : E.Fits log O) {e : Entry Req Ans} (he : e ∈ log) (small : e.query.κ ≤ E.s) :
    Few (E.coarseOf e) E.perQuery := by
  have sound (H : Header) (h : H.κ = e.query.κ) := E.sound (h.trans_le small)
  have held := (few_uses e.query).image fun k => Item.held ⟨k.κ, k.role, O (.gen k)⟩
  have presented := few_words .opened fun H r h => (sound H h).word_short r
  have obtained := few_words (q := e.query) (t := E.t) .opened
    (word := fun H _ => e.call.elim [] fun c => (E.A H.κ).obtained c.ans)
    fun H _ h => by cases e.call <;> simp [(sound H h).obtained_short]
  refine (held.union (presented.union obtained)).mono ?_ (by unfold perQuery; omega)
  rintro _ (⟨k, v, hk, rfl⟩ | ⟨H, shown, r, w, hq, pre | ⟨c, hc, pre⟩, rfl⟩)
  · obtain ⟨used, rfl⟩ := (fits.gen he).1 hk
    exact .inl ⟨k, used, rfl⟩
  · exact .inr (.inl ⟨H, shown, r, w, hq, pre, rfl⟩)
  · exact .inr (.inr ⟨H, shown, r, w, hq, by simpa [hc] using pre, rfl⟩)

theorem modest_fine : E.Modest E.fine where
  few before _ := (Few.list _).bind fun e he => few_fineOf (before e he).allowed.small
  small before _ := by
    rintro _ ⟨e, he, ⟨k, hk, rfl⟩ | ⟨H, shown, r, w, hq, pre, rfl⟩⟩ <;> have small := (before e he).allowed.small
    · exact (κ_of_uses hk).trans_le small
    · rw [hq] at small
      exact ⟨small, pre.length_le.trans ((E.sound small).word_short r)⟩

theorem modest_coarse : E.Modest E.coarse where
  few before fits := (Few.list _).bind fun e he => few_coarseOf fits he (before e he).allowed.small
  small before fits := by
    rintro _ ⟨e, he, ⟨k, v, hk, rfl⟩ | ⟨H, shown, r, w, hq, pre, rfl⟩⟩ <;> have small := (before e he).allowed.small
    · exact (κ_of_uses ((fits.gen he).1 hk).1).trans_le small
    · rw [hq] at small
      exact ⟨small, pre.elim (·.length_le.trans ((E.sound small).word_short r))
        fun ⟨_, _, pre⟩ => pre.length_le.trans ((E.sound small).obtained_short _)⟩

theorem mem_coarse_of_reached {H : Header} {J : Set Role} {w : Word} (h : w ∈ (E.A H.κ).reached ⟨J, calls log H⟩)
    (fits : E.Fits log O) : Item.opened H w ∈ E.coarse log := by
  obtain ⟨c, hc, pre⟩ := h
  obtain ⟨e, he, shown, hq, call⟩ := fits.query hc
  exact ⟨e, he, .inr ⟨H, shown, c.req, w, hq, pre.imp_right (⟨c, call, ·⟩), rfl⟩⟩

end Setting
end EvaluationWithoutOT.Process
