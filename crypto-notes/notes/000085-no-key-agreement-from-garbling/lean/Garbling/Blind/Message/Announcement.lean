import Garbling.Blind.Leads
import Garbling.Blind.Potentials

/-!
# Announcements by one party

Both parts of a message step, the sender's turn and the examination of a query, have the same form: one party computes
something from its own view and announces it. If the new board depends on one view only, then the two views stay exactly
independent (Lemma A.7(a)). Eve conditions that party's law on the announcement, and leaves the other's alone.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting}

/-- From its view and the table of undrawn entries, a party computes the new board and its new view. -/
abbrev Act (σ : Setting) : Type := View σ → Table → Board σ × View σ

/-- The view holds the query, and has reserved it if it is deferred. In a configuration that tracks the real execution
this is the same as holding it. The paper gets the same effect by aborting, in (M1), a sender who makes a deferred query
that it does not hold. -/
def Board.Claims (B : Board σ) (w : View σ) (q : Query) : Prop := B.Holds w q ∧ (q ∈ B.deferred → q ∈ w.reserved)

theorem Tracks.claims {B : Board σ} {v H ω p q} (h : Tracks B v H ω) (held : B.Holds (v p) q) : B.Claims (v p) q :=
  ⟨held, fun deferred => h.reserves p q deferred held⟩

namespace State
variable (S : State σ) (p : Party) (act : Act σ)

/-- The joint law of the new board and the acting party's new view. -/
def acting : Law (Board σ × View σ) := (S.law p).bind fun w => σ.table.map (act w)

/-- The state after the party `p` has announced the board `B`. -/
def after (B : Board σ) : State σ := ⟨B, p.pair (((S.acting p act).cond (·.1 = B)).map Prod.snd) (S.law p.other)⟩

/-- The law of the state after the announcement. -/
def announce : Law (State σ) := ((S.acting p act).map Prod.fst).map (S.after p act)

/-- **Lemma A.7(a).** Drawing independent views from the new state is the same as drawing them from the old one and
letting `p` act. -/
theorem ex_announce (φ : State σ → (Party → View σ) → ℝ) :
    ((S.announce p act).ex fun S' => S'.views.ex (φ S')) = S.views.ex fun v => σ.table.ex fun H =>
      φ (S.after p act (act (v p) H).1) (p.pair (act (v p) H).2 (v p.other)) := by
  have := (S.acting p act).ex_ex_cond Prod.fst fun B out =>
    (S.law p.other).ex fun b => φ (S.after p act B) (p.pair out.2 b)
  simp only [announce, Law.ex_map, views, Party.ex_pi p, Party.pair_self, Party.pair_other,
    (S.law p.other).ex_comm σ.table] at this ⊢
  refine Eq.trans ?_ this
  simp only [after, Party.pair_self, Party.pair_other, Law.ex_map]

/-- The same for the acting party alone. -/
theorem ex_announce_law (φ : Board σ → View σ → ℝ) : ((S.announce p act).ex fun S' => (S'.law p).ex (φ S'.board)) =
    (S.law p).ex fun w => σ.table.ex fun H => φ (act w H).1 (act w H).2 := by
  have := S.ex_announce p act fun S' v => φ S'.board (v p)
  simpa only [views, Party.ex_pi p, Party.pair_self, Law.ex_const, after] using this

variable {S p act} {S' : State σ}

theorem law_other_of_announce (h : S' ∈ (S.announce p act).support) : S'.law p.other = S.law p.other := by
  obtain ⟨B, -, rfl⟩ := Law.mem_support_map.1 h
  exact p.pair_other _ _

/-- Every view that is possible after the announcement comes from one that was possible before it. -/
theorem view_of_announce (h : S' ∈ (S.announce p act).support) {w' : View σ} (mem : w' ∈ (S'.law p).support) :
    ∃ w ∈ (S.law p).support, ∃ H ∈ σ.table.support, act w H = (S'.board, w') := by
  obtain ⟨B, hB, rfl⟩ := Law.mem_support_map.1 h
  obtain ⟨out, hout, rfl⟩ := Law.mem_support_map.1 hB
  simp only [after, Party.pair_self] at mem
  obtain ⟨out', given, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨mem, same⟩ := (Law.mem_support_cond (Law.pr_fiber_pos Prod.fst hout)).1 given
  obtain ⟨w, hw, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨H, hH, eq⟩ := Law.mem_support_map.1 mem
  exact ⟨w, hw, H, hH, eq.trans (Prod.ext same rfl)⟩

theorem board_of_announce (h : S' ∈ (S.announce p act).support) :
    ∃ w ∈ (S.law p).support, ∃ H, S'.board = (act w H).1 := by
  obtain ⟨w', mem⟩ := (S'.law p).support_nonempty
  obtain ⟨w, hw, H, -, eq⟩ := view_of_announce h mem
  exact ⟨w, hw, H, by rw [eq]⟩

end State

/-! ## What a lawful announcement preserves -/

/-- The later board has the same deferred queries, and makes no view hold more. -/
structure Board.Extends (B' B : Board σ) : Prop where
  proper : B'.Proper
  settled : B'.Settled
  deferred : B'.deferred = B.deferred
  public_mono : ∀ q, B.Public q → B'.Public q
  allows : ∀ w, B.Allows w → B'.Allows w
  holds : ∀ w q, B'.Holds w q → B.Holds w q

/-- The act follows the rules: it extends the board, keeps the view allowed, and reserves nothing. -/
def Act.Lawful (act : Act σ) (B : Board σ) : Prop := ∀ w, B.Allows w → ∀ H ∈ σ.table.support,
  (act w H).1.Extends B ∧ (act w H).1.Allows (act w H).2 ∧ (act w H).2.reserved = w.reserved

variable {S S' : State σ} {p : Party} {act : Act σ}

namespace Act.Lawful

theorem extends_board (h : act.Lawful S.board) (proper : S.Proper) (mem : S' ∈ (S.announce p act).support) :
    S'.board.Extends S.board := by
  obtain ⟨w', hw'⟩ := (S'.law p).support_nonempty
  obtain ⟨w, hw, H, hH, eq⟩ := State.view_of_announce mem hw'
  simpa only [eq] using (h w (proper.views p w hw) H hH).1

theorem proper (h : act.Lawful S.board) (proper : S.Proper) (mem : S' ∈ (S.announce p act).support) : S'.Proper := by
  have board := h.extends_board proper mem
  refine ⟨board.proper, fun p' w' hw' => ?_⟩
  rcases p.eq_or_other p' with rfl | rfl
  · obtain ⟨w, hw, H, hH, eq⟩ := State.view_of_announce mem hw'
    simpa only [eq] using (h w (proper.views _ w hw) H hH).2.1
  · exact board.allows _ (proper.views _ w' (State.law_other_of_announce mem ▸ hw'))

/-- The weights of the other party do not rise. -/
theorem light (h : act.Lawful S.board) (proper : S.Proper) (mem : S' ∈ (S.announce p act).support) {ε : ℝ}
    (light : S.Light p.other ε) : S'.Light p.other ε := fun q out => by
  have board := h.extends_board proper mem
  refine le_trans ?_ (light q (board.deferred ▸ out))
  rw [State.weight, State.law_other_of_announce mem]
  exact Law.pr_mono _ fun w => board.holds w q

/-- On average, the parties become no more likely to have reserved a common query. -/
theorem ex_Γ_le (h : act.Lawful S.board) (proper : S.Proper) (p : Party) : (S.announce p act).ex State.Γ ≤ S.Γ := by
  refine (S.ex_announce p act _).le.trans (Law.ex_mono_support _ fun v hv => Law.ex_le_const_support _ fun H hH => ?_)
  obtain ⟨board, -, same⟩ := h _ (proper.allows hv p) H hH
  beta_reduce
  split_ifs with common before <;> try norm_num
  obtain ⟨q, secret, all⟩ := common
  refine before ⟨q, mt (board.public_mono q) secret, fun p' => ?_⟩
  rcases p.eq_or_other p' with rfl | rfl
  · simpa [same] using all p'
  · simpa using all p.other

end Act.Lawful

/-- **An announcement is a step of the attack,** if Eve can find the new board. She needs no coins, and loses nothing to
dependence between the views, so the only error is the bad event. -/
theorem leads_announce {c : ℕ} {δ : ℝ} {drawn : View σ → Table → Finset Query} (reads : ∀ w, Reads (act w) (drawn w))
    (eve : Plan σ (QueryAlg Request Answer (Board σ × (GarbledPair → Answer)))) (bad : View σ → View σ → Table → Prop)
    (sound : ∀ v ∈ S.views.support, ∀ H ω, Tracks S.board v H ω → ¬bad (v p) (v p.other) H →
      ∃ stored, Yields (eve ω.outcome.1 ω.stored) ω c ((act (v p) H).1, stored) ∧
        ∀ H', (∀ q ∉ drawn (v p) H, H' q = H q) →
          Tracks (act (v p) H).1 (p.pair (act (v p) H).2 (v p.other)) H' { ω with stored })
    (rare : ∀ w ∈ (S.law p).support, ((S.law p.other).ex fun b => σ.table.pr (bad w b)) ≤ δ) :
    Leads S (S.announce p act) c δ := by
  let s : Step S Unit c :=
    { coins := .pure ()
      next := fun _ v H => (S.after p act (act (v p) H).1, p.pair (act (v p) H).2 (v p.other))
      drawn := fun _ v => drawn (v p)
      reads := fun _ v H H' same => by simp only [(reads _ H H' same).1, (reads _ H H' same).2, and_self]
      eve := fun _ tr stored => (eve tr stored).map fun out => (S.after p act out.1, out.2)
      bad := fun _ v => bad (v p) (v p.other)
      unlucky := fun _ _ _ => False
      sound := fun _ _ v hv H _ ω tracks good _ =>
        let ⟨stored, yields, later⟩ := sound v hv H ω tracks good; ⟨stored, yields.map rfl, later⟩ }
  refine (s.leads (δ₁ := 0) (δ₂ := δ) (δ₃ := 0) (.of_eq (Law.ext' fun φ => ?_) le_rfl) ?_ le_rfl
    (by simp [s])).mono le_rfl (by simp)
  · exact (S.ex_announce p act fun S' v => φ (S', v)).symm
  · simp only [s, Law.ex_pure, State.views, Party.ex_pi p, Party.pair_self, Party.pair_other]
    exact Law.ex_le_const_support _ rare

end Garbling.Blind
