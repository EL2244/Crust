import EvaluationWithoutOT.Dealer.Imitation

/-!
# Imitating the referees of all sessions (Section 9.4)

The record that makes the views independent includes the statements of the referees, which no query reveals. These
depend on *hidden* cells, which the parties never read, and so do the leaks of the next level. We fix all the other
cells (the paper's `ω`), and with them the whole execution. Whatever the hint, the record then has the same law with
imitated referees as with real ones.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer

/-- The cells that parties who stay at the level `l` never read, and that the attack uses. -/
def hiddenAt (l : ℕ) : Set Addr := {a | match a with | .referee _ _ => True | .leak l' _ => l' = l | _ => False}

section OneSession
variable {d : Dealer} {x y : Session} {l e : ℕ} {st : Status} {ρ ρ' : Finset ℕ}

theorem not_hidden {a : Addr} (h : d.Visible l a) : a ∉ hiddenAt l := by
  cases a with
  | referee => exact h.elim
  | leak => exact Nat.ne_of_lt h.1
  | _ => exact id

theorem position_of_hidden (h : Set.EqOn x y (hiddenAt l)ᶜ) (words : Set Word) :
    d.position words x = d.position words y :=
  position_congr (d.position_le ..) (d.position_le ..) fun _ _ => h id

theorem backup_of_hidden (h : Set.EqOn x y (hiddenAt l)ᶜ) : backup x = backup y :=
  backup_congr fun a ha => h (by cases a <;> first | exact ha.elim | exact id)

/-- Apart from the referee's decisions, the public learns nothing about the hidden cells. -/
theorem observeWith_of_hidden (h : Set.EqOn x y (hiddenAt l)ᶜ) (hl : l ≤ d.levels)
    (same : Refereed st → ρ = ρ') : d.observeWith l ρ st x = d.observeWith l ρ' st y := by
  have reply {k} := reply_of_visible (k := k) (fun _ ha => h (not_hidden ha)) st.known hl
  exact (observeWith_eq_iff rfl).2 ⟨(position_of_hidden h _).symm, reply (reach_le_length _ (d.position_le ..)),
    fun _ => revealed_of_reply (reply next_le), fun refereed => by rw [same refereed, backup_of_hidden h]⟩

open Classical in
/-- Lemma 9.5(a) for one session, whose hidden cells are drawn afresh. -/
theorem ex_imitated (hl : l < d.levels) (he : e < d.groups) (hint : Set Word) (x : Session) (φ : Finset ℕ → ℝ) :
    (d.service.sessionLaw.ex fun y => d.coinLaw.ex fun c => φ (d.imitated l e c hint ((hiddenAt l).piecewise y x))) =
      d.service.sessionLaw.ex fun y => φ (d.speaks ((hiddenAt l).piecewise y x)) := by
  have rest (y : Session) := (hiddenAt l).piecewise_eqOn_compl y x
  have leak (y : Session) : (hiddenAt l).piecewise y x (.leak l e) = y (.leak l e) := ite_eq_left rfl
  have referee (y : Session) (m z) : (hiddenAt l).piecewise y x (.referee m z) = y (.referee m z) := ite_eq_left trivial
  have phase : d.phase (d.position hint x + 3) ≤ d.W + 1 :=
    d.phase_length ▸ d.phase_le_succ (by have := d.position_le hint x; omega)
  have law : (d.leakLaw.ex fun V => d.coinLaw.ex _) = _ := d.exists_coins.choose_spec _ phase (backup x) φ
  rw [← show _ = d.leakLaw from d.map_cell (a := .leak l e) ⟨hl, he⟩, Law.ex_map] at law
  simp only [imitated, speaks, position_of_hidden (rest _), backup_of_hidden (rest _), leak, law]
  simp only [decisions, referee]

end OneSession

/-- A set of words for each header. -/
abbrev Hint := Header → Set Word

/-- An eavesdropper's plan of size `N`, against parties who stay within the security parameter `s` and the given levels.
Wherever a key is unknown, the next level exists and has at least `g` leaks. -/
structure Setting (Δ : ℕ → Dealer) (μ : Law (Tables Addr)) (Msg : Type) (N g : ℕ) where
  s : ℕ
  /-- The highest level that the parties can afford, at each security parameter. This is the paper's `λ`. -/
  level : ℕ → ℕ
  /-- The keys that the source has given away. -/
  known : Finset Key
  plan : Plan Msg Observation
  source : IsSource (services Δ) s μ known
  bounded : plan.Bounded s N N
  s_le : s ≤ N
  level_le : ∀ κ ≤ s, level κ ≤ (Δ κ).levels
  length_le : ∀ κ ≤ s, (Δ κ).length ≤ N
  price_le : ∀ κ ≤ s, ∀ l ≤ level κ + 1, (Δ κ).base ^ l ≤ N
  spare : ∀ k : Key, k.κ ≤ s → k.Valid (services Δ) → k ∉ known →
    level k.κ < (Δ k.κ).levels ∧ g ≤ (Δ k.κ).groups

namespace Setting
variable {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {Msg : Type} {N g e : ℕ} (X : Setting Δ μ Msg N g)
  {O O' O₀ : Tables Addr} {H : Header} {sk : Role → ℕ} {M : List Mark} {f f' : Header → Session → Finset ℕ}

/-- What Eve sees if the referee of each session speaks in the steps that `f` gives. -/
def sight (f : Header → Session → Finset ℕ) : Tables Addr → List Mark → Sight Observation :=
  look (services Δ) X.known fun H st x => (Δ H.κ).observeWith (X.level H.κ) (f H x) st x

/-- Her record with the real referees. -/
def realRecord (O : Tables Addr) (l : List Msg) : Record Msg Observation :=
  record X.plan (X.sight (fun H => (Δ H.κ).speaks) O) l

/-- Her record with imitated referees, who use the coins `c` and the leak `e` of the next level. -/
def imitatedRecord (c : Header → Coins) (hint : Hint) (e : ℕ) (O : Tables Addr) (l : List Msg) :
    Record Msg Observation :=
  record X.plan (X.sight (fun H => (Δ H.κ).imitated (X.level H.κ) e (c H) (hint H)) O) l

/-! ## The hidden cells matter only through the referees' decisions -/

/-- The hidden cells of all sessions. -/
def hidden : Set (Cell Addr) := {c | match c with | .gen _ => False | .data κ _ a => a ∈ hiddenAt (X.level κ)}

/-- The tables differ only in hidden cells. -/
def Alike (O O' : Tables Addr) : Prop := Set.EqOn O O' X.hiddenᶜ

/-- The header names a session that the parties can use, and that has not been given away. -/
structure Live (O : Tables Addr) (H : Header) (sk : Role → ℕ) : Prop where
  small : H.κ ≤ X.s
  resolves : resolve (services Δ) O H = some sk
  unknown : ∃ j, ⟨H.κ, j, sk j⟩ ∉ X.known

open Classical in
/-- The tables `O₀` with their hidden cells drawn again. -/
def redraw (O₀ : Tables Addr) : Law (Tables Addr) := μ.map (X.hidden.piecewise · O₀)

variable {X}

theorem Alike.gen_eq (h : X.Alike O O') (k : Key) : O (.gen k) = O' (.gen k) := h id

theorem Alike.isKeyFor (h : X.Alike O O') : IsKeyFor (services Δ) O = IsKeyFor (services Δ) O' := by
  funext p s
  rw [IsKeyFor, IsKeyFor, h.gen_eq]

theorem Alike.resolve_eq (h : X.Alike O O') : resolve (services Δ) O H = resolve (services Δ) O' H := by
  rw [resolve, resolve, h.isKeyFor]

theorem Alike.session_eq (h : X.Alike O O') (κ : ℕ) (sk : Role → ℕ) :
    Set.EqOn (session O κ sk) (session O' κ sk) (hiddenAt (X.level κ))ᶜ := fun _ ha => h ha

open Classical in
theorem alike_piecewise (y : Tables Addr) : X.Alike O₀ (X.hidden.piecewise y O₀) :=
  (X.hidden.piecewise_eqOn_compl y O₀).symm

theorem alike_of_mem (h : O ∈ (X.redraw O₀).support) : X.Alike O₀ O := by
  obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 h
  exact alike_piecewise y

theorem Live.isKeyFor (h : X.Live O H sk) (j : Role) : IsKeyFor (services Δ) O (H.key j) (sk j) :=
  (theOnly_eq_some.1 h.resolves).1 j

theorem Live.header_eq (h : X.Live O H sk) : H = ⟨H.κ, fun j => O (.gen ⟨H.κ, j, sk j⟩)⟩ :=
  Header.ext rfl (funext fun j => (h.isKeyFor j).2.symm)

theorem Live.spare (h : X.Live O H sk) : X.level H.κ < (Δ H.κ).levels ∧ g ≤ (Δ H.κ).groups :=
  h.unknown.elim fun j new => X.spare ⟨H.κ, j, sk j⟩ h.small (h.isKeyFor j).1 new

/-- Only live sessions have a referee. -/
theorem live_of_refereed (small : H.κ ≤ X.s) (found : resolveWith (services Δ) M (knownKeys X.known M) O H = some sk)
    (refereed : Refereed (status X.known M H sk)) : X.Live O H sk := by
  obtain ⟨⟨p, first, second⟩, unknown⟩ := refereed
  have owned (j) : owner M (H.key j) ≠ none := by cases j <;> simp [first, second]
  exact ⟨small, by simpa only [resolveWith, resolve, owned, false_imp_iff, and_true] using found,
    false, fun h => (unknown ▸ Or.inl h : false ∈ (∅ : Set Role))⟩

/-- Two ways of observing give the same sight if they agree on the touched sessions. -/
theorem Alike.look_eq {observe observe' : Header → Status → Session → Observation} (alike : X.Alike O O')
    (small : ∀ m ∈ M, m.item.Small X.s N)
    (h : ∀ H sk, H.κ ≤ X.s → Touched M H → (Refereed (status X.known M H sk) → X.Live O H sk) →
      observe H (status X.known M H sk) (session O H.κ sk) = observe' H (status X.known M H sk) (session O' H.κ sk)) :
    look (services Δ) X.known observe O M = look (services Δ) X.known observe' O' M := by
  refine Sight.ext (funext fun k => ?_) (by simp only [look, alike.isKeyFor]) (funext fun H => ?_)
  · simp only [look, alike.gen_eq]
  have same : resolveWith (services Δ) M (knownKeys X.known M) O' H =
      resolveWith (services Δ) M (knownKeys X.known M) O H := by
    rw [resolveWith, resolveWith, alike.isKeyFor]
  simp only [look, same]
  split_ifs with touched
  · have hκ := touched.small small
    exact Option.map_congr fun sk found => h H sk hκ touched (live_of_refereed hκ found)
  · rfl

theorem Alike.sight_eq (alike : X.Alike O O') (small : ∀ m ∈ M, m.item.Small X.s N)
    (h : ∀ H sk, Touched M H → X.Live O H sk → f H (session O H.κ sk) = f' H (session O' H.κ sk)) :
    X.sight f O M = X.sight f' O' M :=
  alike.look_eq small fun H sk hκ touched live =>
    observeWith_of_hidden (alike.session_eq _ _) (X.level_le _ hκ) fun refereed => h H sk touched (live refereed)

/-- Hidden cells enter the record only through the decisions of the referees of live sessions. -/
theorem Alike.record_eq (alike : X.Alike O O') (l : List Msg)
    (h : ∀ H sk, X.Live O H sk → f H (session O H.κ sk) = f' H (session O' H.κ sk)) :
    record X.plan (X.sight f O) l = record X.plan (X.sight f' O') l :=
  record_congr fun _ suffix => alike.sight_eq (fun m hm => (X.bounded.marks _ l).2 m (suffix.subset hm))
    fun H sk _ => h H sk

/-! ## The imitated record has the right law -/

variable (X)

/-- The attacker has independent coins for all headers that can be live. -/
theorem exists_coins : ∃ coins : Law (Header → Coins), IndepCells coins ∧
    ∀ O ∈ μ.support, ∀ H sk, X.Live O H sk → coins.map (· H) = (Δ H.κ).coinLaw := by
  classical
  let headers : Finset Header := μ.support.biUnion fun O => (Finset.range (X.s + 1)).biUnion fun κ =>
    (Fintype.piFinset fun _ : Role => Finset.range (Δ κ).keys).image fun sk => ⟨κ, fun j => O (.gen ⟨κ, j, sk j⟩)⟩
  obtain ⟨coins, indep, law⟩ := exists_indepCells headers fun H => (Δ H.κ).coinLaw
  refine ⟨coins, indep, fun O hO H sk live => law H ?_⟩
  simp only [headers, Finset.mem_biUnion, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨O, hO, H.κ, Nat.lt_succ_of_le live.small, sk, fun j => (live.isKeyFor j).1, live.header_eq.symm⟩

def coins : Law (Header → Coins) := X.exists_coins.choose

/-- The law of the real record, given all cells that are not hidden. -/
def target (O₀ : Tables Addr) (l : List Msg) : Law (Record Msg Observation) := (X.redraw O₀).map (X.realRecord · l)

open Classical in
/-- The live session of a header, if it has one, with the hidden cells taken from `y` and the others from `O₀`. -/
def liveSession (O₀ y : Tables Addr) (H : Header) : Option Session :=
  (theOnly (X.Live O₀ H)).map (session (X.hidden.piecewise y O₀) H.κ)

theorem theOnly_live : theOnly (X.Live O₀ H) = some sk ↔ X.Live O₀ H sk :=
  theOnly_eq_some.trans (and_iff_left_of_imp fun h _ h' => Option.some.inj (h'.resolves.symm.trans h.resolves))

/-- Different headers have different sessions, which are therefore independent. -/
theorem indepCells_liveSession (O₀ : Tables Addr) : IndepCells (μ.map (X.liveSession O₀)) := by
  refine X.source.indep.blocks (fun H y => X.liveSession O₀ y H)
    (fun H => {c | ∃ sk a, X.Live O₀ H sk ∧ c = .data H.κ sk a})
    (fun H y y' same => Option.map_congr fun sk h => funext fun a => ?_) ?_
  · simp only [session, Set.piecewise, same _ ⟨sk, a, X.theOnly_live.1 h, rfl⟩]
  · rintro H H' _ ⟨sk, a, h, rfl⟩ ⟨sk', a', h', e⟩
    obtain ⟨hκ, rfl, -⟩ := Cell.data.inj e
    exact h.header_eq.trans (Eq.trans (by rw [hκ]) h'.header_eq.symm)

/-- So the decisions of all the imitated referees have the right joint law, since each has the right law. -/
theorem imitated_law (h₀ : O₀ ∈ μ.support) (he : e < g) (hint : Hint) :
    ((μ.map (X.liveSession O₀)).bind fun x => X.coins.map fun c H =>
        (x H).elim ∅ ((Δ H.κ).imitated (X.level H.κ) e (c H) (hint H))) =
      (μ.map (X.liveSession O₀)).bind fun x => X.coins.map fun _ H => (x H).elim ∅ (Δ H.κ).speaks := by
  obtain ⟨indepCoins, coinLaw⟩ := X.exists_coins.choose_spec
  have indep := (X.indepCells_liveSession O₀).combine (γ := Finset ℕ) indepCoins
  refine (indep fun H x c => x.elim ∅ ((Δ H.κ).imitated (X.level H.κ) e c (hint H))).ext
    (indep fun H x _ => x.elim ∅ (Δ H.κ).speaks) fun H => Law.ext' fun φ => ?_
  simp only [Law.ex_bind, Law.ex_map, liveSession]
  cases found : theOnly (X.Live O₀ H) with
  | none => rfl
  | some sk =>
    have live := X.theOnly_live.1 found
    have right := ex_imitated live.spare.1 (Nat.lt_of_lt_of_le he live.spare.2) (hint H) (session O₀ H.κ sk) φ
    rw [← X.source.fresh H.κ live.small sk (fun j => (live.isKeyFor j).1) live.unknown, ← coinLaw O₀ h₀ H sk live]
      at right
    simp only [Law.ex_const]
    exact right

/-- **Lemma 9.5(a).** With any fixed hint and any one leak, the imitated record has exactly the law of the real one. -/
theorem imitatedRecord_law (h₀ : O₀ ∈ μ.support) (he : e < g) (hint : Hint) (l : List Msg) :
    ((X.redraw O₀).bind fun O => X.coins.map fun c => X.imitatedRecord c hint e O l) = X.target O₀ l := by
  classical
  -- Both records are the same function of the decisions.
  have through (f : Header → Session → Finset ℕ) (y) : record X.plan (X.sight f (X.hidden.piecewise y O₀)) l =
      record X.plan (X.sight (fun H _ => (X.liveSession O₀ y H).elim ∅ (f H)) O₀) l :=
    ((alike_piecewise (X := X) (O₀ := O₀) y).record_eq (f := fun H _ => (X.liveSession O₀ y H).elim ∅ (f H)) (f' := f) l
      fun H sk h => by simp only [liveSession, X.theOnly_live.2 h]; rfl).symm
  refine Law.ext' fun φ => ?_
  simpa only [target, redraw, imitatedRecord, realRecord, Law.ex_bind, Law.ex_map, Law.ex_const, through] using
    congrArg (·.ex fun ρ => φ (record X.plan (X.sight (fun H _ => ρ H) O₀) l)) (X.imitated_law h₀ he hint)

end Setting
end EvaluationWithoutOT.Dealer
