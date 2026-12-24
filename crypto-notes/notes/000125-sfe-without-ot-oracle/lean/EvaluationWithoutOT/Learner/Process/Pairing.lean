import EvaluationWithoutOT.Learner.Process.Evidence

/-!
# When two views occur together

Take a view of Alice and a view of Bob, each of which occurs with a given record, and which share no private item. The
event that they occur together is a conjunction of one condition for each key and one for each session (`happens_iff`).
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs : Type} (E : Setting Addr Req Ans Obs) (M : List Mark) (O₀ : Tables Addr)

/-- With the tables `O`, the log of `p` occurs in a good state in which Eve sees what she would see in `O₀`. -/
structure Occurs (p : Party) (log : Log Req Ans) (O : Tables Addr) : Prop where
  sights : E.SameSights M O₀ O
  fits : E.Fits log O
  before : E.Before log M
  owns : E.Owns M p (E.has M log) O
  clear : E.Unambiguous M (E.has M log) O
  /-- The party has no private key that the other party owns. -/
  others : ∀ pk a, owner M pk = some (!p) → IsKeyFor E.S O pk a → keyOf pk a ∈ E.has M log →
    keyOf pk a ∈ E.knownKeys M

/-- Two logs that share nothing in private, each with tables under which it occurs. -/
structure Pairing where
  log : Party → Log Req Ans
  witness : Party → Tables Addr
  occurs : ∀ p, Occurs E M O₀ p (log p) (witness p)
  separate : E.Separate M (log alice) (log bob)
  clear : E.Unambiguous M (E.knownKeys M) O₀

namespace Pairing
variable {E M O₀} (P : Pairing E M O₀)

abbrev has (p : Party) : Set Key := E.has M (P.log p)

/-- The two logs occur together, in a good state. -/
def Happens (O : Tables Addr) : Prop := E.SameSights M O₀ O ∧ (∀ p, E.Fits (P.log p) O) ∧ E.Good M P.log O

/-- The key `k` could have the public key `v`. If nobody has `k`, this only means that `v` has no owner. -/
def KeyFits (k : Key) (v : ℕ) : Prop :=
  (∀ p, k ∈ P.has p → v = P.witness p (.gen k)) ∧ (k.Valid E.S → (∀ p, k ∉ P.has p) → owner M ⟨k.κ, k.role, v⟩ = none)

/-- The keys of `O` agree with both logs. -/
def KeysFit (O : Tables Addr) : Prop := ∀ k, P.KeyFits k (O (.gen k))

/-- The sessions of `O`, located by the keys of `O₁`, explain what everybody has learned with the header `H`. -/
def Explained (O₁ : Tables Addr) (H : Header) (O : Tables Addr) : Prop :=
  (∀ sk, resolveWith E.S M (E.knownKeys M) O₁ H = some sk → E.Seen M O₀ H (session O H.κ sk)) ∧
    ∀ p sk, resolveWith E.S M (P.has p) O₁ H = some sk → E.Explains (P.log p) H (session O H.κ sk)

/-- Whoever finds a session for `H` finds the one with the keys `sk`. -/
def OnlyAt (O₁ : Tables Addr) (H : Header) (sk : Role → ℕ) : Prop :=
  ∀ p sk', resolveWith E.S M (P.has p) O₁ H = some sk' → sk' = sk

/-- What the party `p` has had to do with the session of the keys `sk`. -/
def dealings (H : Header) (sk : Role → ℕ) (p : Party) : Dealings Req Ans :=
  ⟨{j | ⟨H.κ, j, sk j⟩ ∈ P.has p}, calls (P.log p) H⟩

theorem known_subset (p : Party) : E.knownKeys M ⊆ P.has p := fun _ => Or.inl

variable {P} {O O₁ : Tables Addr} {pk : PublicKey} {a : ℕ} {o : Party} {H : Header} {sk : Role → ℕ}

/-! ## Tables whose keys agree with both logs -/

namespace KeysFit

theorem owned (h : P.KeysFit O) (own : owner M pk = some o) (key : IsKeyFor E.S O pk a) : keyOf pk a ∈ P.has o := by
  obtain ⟨p, hp⟩ : ∃ p, keyOf pk a ∈ P.has p := by
    by_contra no
    have := (h (keyOf pk a)).2 key.1 (not_exists.1 no)
    rw [show O (.gen (keyOf pk a)) = pk.val from key.2] at this
    exact absurd (own.symm.trans this) (by simp)
  rcases Bool.eq_or_eq_not o p with rfl | rfl
  · exact hp
  · exact P.known_subset _ ((P.occurs p).others pk a own (isKeyFor_congr ((h _).1 p hp) key) hp)

theorem isKeyFor (h : P.KeysFit O) (own : owner M pk = some o) :
    IsKeyFor E.S O pk a ↔ IsKeyFor E.S (P.witness o) pk a :=
  ⟨fun key => isKeyFor_congr ((h _).1 o (h.owned own key)) key,
    fun key => isKeyFor_congr ((h _).1 o ((P.occurs o).owns.owned pk a own key)).symm key⟩

theorem good (h : P.KeysFit O) : E.Good M P.log O :=
  ⟨P.separate, fun p => ⟨fun pk a b ha hb ka kb => (P.occurs p).owns.distinct pk a b ha hb
    (isKeyFor_congr ((h _).1 p ha) ka) (isKeyFor_congr ((h _).1 p hb) kb), fun _ _ => h.owned⟩⟩

theorem alike_public (h : P.KeysFit O) : E.Alike M (E.knownKeys M) O₀ O := by
  refine ⟨fun k hk => (((h k).1 alice (.inl hk)).trans ((P.occurs alice).sights.gen hk)).symm, fun pk hp => ?_, P.clear,
    (h.good.unambiguous alice).mono (List.suffix_refl M) (P.known_subset _)⟩
  obtain ⟨o, own⟩ := Option.ne_none_iff_exists'.1 hp
  exact ((exists_congr fun _ => h.isKeyFor own).trans ((P.occurs o).sights.found hp)).symm

theorem alike (h : P.KeysFit O) (p : Party) : E.Alike M (P.has p) (P.witness p) O :=
  ⟨fun k hk => ((h k).1 p hk).symm, fun pk hp => ((P.occurs p).sights.found hp).trans (h.alike_public.found pk hp),
    (P.occurs p).clear, h.good.unambiguous p⟩

/-- The two views together determine where every session lies. -/
theorem resolveWith_eq (h : P.KeysFit O) (h₁ : P.KeysFit O₁) {K : Set Key} (sub : ∀ k ∈ K, ∃ p, k ∈ P.has p) :
    resolveWith E.S M K O H = resolveWith E.S M K O₁ H := by
  have one {O O₁} (h : P.KeysFit O) (h₁ : P.KeysFit O₁) {pk a} (f : E.Finds M K O pk a) : E.Finds M K O₁ pk a := by
    refine ⟨?_, f.2⟩
    cases own : owner M pk with
    | none =>
      obtain ⟨p, hp⟩ := sub _ (f.2 own)
      exact isKeyFor_congr (((h _).1 p hp).trans ((h₁ _).1 p hp).symm) f.1
    | some o => exact (h₁.isKeyFor own).2 ((h.isKeyFor own).1 f.1)
  exact congrArg theOnly (funext fun sk => propext (forall_congr' fun j =>
    ⟨one h h₁ (pk := H.key j), one h₁ h (pk := H.key j)⟩))

/-- If Eve finds no session for a header, she has seen nothing of it. -/
theorem seen_of_unresolved (h : P.KeysFit O₁) (e : resolveWith E.S M (E.knownKeys M) O₁ H = none) (x : Addr → ℕ) :
    E.Seen M O₀ H x := fun _ early _ _ found => by
  simpa [h.alike_public.symm.unresolved e] using P.clear.later early (knownKeys_mono early) found

/-- Likewise for a party. -/
theorem explains_of_unresolved (h : P.KeysFit O₁) {p : Party} (e : resolveWith E.S M (P.has p) O₁ H = none)
    (x : Addr → ℕ) : E.Explains (P.log p) H x := fun _ hc => by
  obtain ⟨sk, found, -⟩ := (P.occurs p).fits.call (P.occurs p).before (P.occurs p).clear hc
  exact absurd (found.symm.trans ((h.alike p).symm.unresolved e)) (by simp)

theorem finds_public (h : P.KeysFit O₁) (e : resolveWith E.S M (E.knownKeys M) O₁ H = some sk) (p : Party) :
    resolveWith E.S M (P.has p) O₁ H = some sk :=
  (h.good.unambiguous p).later (List.suffix_refl M) (P.known_subset p) e

/-! If there is only one session for the header, then we are in the situation of `Analysis.Separates`. -/

theorem explained_iff (h : P.KeysFit O₁) (only : P.OnlyAt O₁ H sk) :
    P.Explained O₁ H O ↔ E.Seen M O₀ H (session O H.κ sk) ∧ ∀ p, E.Explains (P.log p) H (session O H.κ sk) := by
  refine and_congr ?_ (forall_congr' fun p => ?_)
  · cases e : resolveWith E.S M (E.knownKeys M) O₁ H with
    | none => simp [h.seen_of_unresolved e]
    | some sk' => simp [only _ _ (h.finds_public e alice)]
  · cases e : resolveWith E.S M (P.has p) O₁ H with
    | none => simp [h.explains_of_unresolved e]
    | some sk' => simp [only _ _ e]

theorem possible (h : P.KeysFit O₁) (only : P.OnlyAt O₁ H sk) (p : Party) :
    (E.A H.κ).Possible (status E.known M H sk) (P.dealings H sk p) := by
  refine ⟨fun _ => Or.inl, fun c hc => ?_⟩
  obtain ⟨sk₀, found, -, allowed, opened, shown, sub⟩ :=
    (P.occurs p).fits.call (P.occurs p).before (P.occurs p).clear hc
  obtain ⟨sk', found', same⟩ := (h.alike p).resolves found
  obtain rfl := only _ _ found'
  have roles := same (fun j a => Key.mk H.κ j a ∈ P.has p) fun _ _ => id
  exact ⟨allowed, opened, shown, fun j hj => (Set.ext_iff.1 roles j).2 (sub hj)⟩

theorem isPublic (h : P.KeysFit O₁) (only : P.OnlyAt O₁ H sk) :
    (E.A H.κ).IsPublic (status E.known M H sk) (E.Seen M O₀ H) := by
  intro x y hx same M' early touched sk₀ found
  obtain ⟨sk', found', st⟩ := (h.alike_public.mono early (knownKeys_mono early)).sameStatus found
  obtain rfl := only _ _ (h.finds_public (h.alike_public.right.later early (knownKeys_mono early) found') alice)
  exact (same _ (st ▸ status_mono early H sk')).symm.trans (hx M' early touched sk₀ found)

end KeysFit

/-! ## The event that the two logs occur together -/

theorem Happens.keysFit (h : P.Happens O) : P.KeysFit O := by
  obtain ⟨sights, fits, good⟩ := h
  refine fun k => ⟨fun p hk => ?_, fun valid no => ?_⟩
  · rcases hk with hk | ⟨e, he, hk⟩
    · exact (sights.gen hk).trans ((P.occurs p).sights.gen hk).symm
    · exact (((fits p).gen he).1 (((P.occurs p).fits.gen he).2 ⟨hk, rfl⟩)).2
  · cases own : owner M ⟨k.κ, k.role, O (.gen k)⟩ with
    | none => rfl
    | some o => exact absurd ((good.owns o).owned _ k.val own ⟨valid, rfl⟩) (no o)

theorem happens_iff (h₁ : P.KeysFit O₁) : P.Happens O ↔ P.KeysFit O ∧ ∀ H, P.Explained O₁ H O := by
  suffices ∀ _ : P.KeysFit O, P.Happens O ↔ ∀ H, P.Explained O₁ H O from
    ⟨fun h => ⟨h.keysFit, (this h.keysFit).1 h⟩, fun h => (this h.1).2 h.2⟩
  intro h
  have eve (H) := h.resolveWith_eq h₁ (H := H) (K := E.knownKeys M) fun k hk => ⟨alice, .inl hk⟩
  have party (p H) := h.resolveWith_eq h₁ (H := H) (K := E.has M (P.log p)) fun k hk => ⟨p, hk⟩
  have fits (p) := fits_iff (P.occurs p).fits (P.occurs p).before (h.alike p)
  simp only [Happens, sameSights_iff h.alike_public, fits, eve, party]
  exact ⟨fun ⟨seen, explains, _⟩ H => ⟨seen H, fun p => explains p H⟩,
    fun e => ⟨fun H => (e H).1, fun p H => (e H).2 p, h.good⟩⟩

/-! ## These conditions concern disjoint sets of cells -/

variable (E) in
/-- The cells of all sessions that have the header `H`. -/
def cellsOf (O₁ : Tables Addr) (H : Header) : Set (Cell Addr) :=
  {c | ∃ sk a, c = .data H.κ sk a ∧ ∀ j, IsKeyFor E.S O₁ (H.key j) (sk j)}

theorem eq_of_mem_cellsOf {H H' : Header} {c : Cell Addr} (h : c ∈ cellsOf E O₁ H) (h' : c ∈ cellsOf E O₁ H') :
    H = H' := by
  obtain ⟨κ, pk⟩ := H
  obtain ⟨κ', pk'⟩ := H'
  obtain ⟨sk, a, rfl, key⟩ := h
  obtain ⟨_, _, ⟨⟩, key'⟩ := h'
  exact congrArg _ (funext fun j => (key j).2.symm.trans (key' j).2)

theorem dependsOn_explained : DependsOn (P.Explained O₁ H) (cellsOf E O₁ H) := by
  intro x y same
  have (K sk) (e : resolveWith E.S M K O₁ H = some sk) : session x H.κ sk = session y H.κ sk :=
    funext fun a => same _ ⟨sk, a, rfl, fun j => (finds_of_resolves e j).1⟩
  exact propext (and_congr (forall₂_congr fun sk e => by rw [this _ sk e])
    (forall₃_congr fun p sk e => by rw [this _ sk e]))

theorem dependsOn_keysFit : DependsOn P.KeysFit (Set.range Cell.gen) :=
  fun _ _ same => propext (forall_congr' fun k => by rw [same _ ⟨k, rfl⟩])

theorem dependsOn_all_explained (T : Header → Prop) :
    DependsOn (fun O => ∀ H, T H → P.Explained O₁ H O) (Set.range Cell.gen)ᶜ := fun _ _ same =>
  propext (forall₂_congr fun _ _ => (dependsOn_explained fun c ⟨_, _, e, _⟩ => same c (by simp [e])).to_iff)

end Pairing
end EvaluationWithoutOT.Process
