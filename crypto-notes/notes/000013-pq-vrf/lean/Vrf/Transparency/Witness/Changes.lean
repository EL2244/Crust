import Vrf.Transparency.Main.Changes
import Vrf.Transparency.Witness.Anchored
/-! # The changed carry check: the pin to Theorem 3, small runs with marks, and forks that pass once a check is left out -/
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Classical Common Vrf.Nizk Vrf.Core Alternating Toy

section Pin
variable {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] (c : Cipher Key F Sh) (H : Hash X S F C Sd)
def Says.full : Says S F Sh (Fin 4 → F) → Anchored.Says S F Sh
  | .direct p l => .direct p l | .anchors p l => .anchors p l | .carry p p' γ l => .carry p p' γ l
def none' (F C A : Type) : Rule F C A := ⟨fun _ => false, fun _ _ => false⟩
omit [Field F] in
theorem record_none {a : Entry F C} : (none' F C A).Record a ↔ a.kind ≠ .carried := by simp [Rule.Record, none']
omit [Field F] in
theorem marked_none {a : Entry F C} : ¬ (none' F C A).Marked a := by simp [Rule.Marked, none']
omit [AddCommGroup Sh] in
theorem mem_full {shown : List (Says S F Sh (Fin 4 → F))} {s} : s.full ∈ shown.map (·.full) ↔ s ∈ shown :=
  List.mem_map_of_injective fun a b e => by cases a <;> cases b <;> cases e <;> rfl
theorem follow_none (x p) : ∀ y d l, follow c H (none' F C A) x p y d l = Anchored.follow c H x p y d l
  | _, _, [] => rfl
  | y, d, o :: l => by simp only [follow, Anchored.follow, follow_none x p _ _ l, record_none]; by_cases q : o.kind = .carried <;> simp [rebuild, q]
theorem back_none (st x) : ∀ d l, Back c H (none' F C A) st x d l ↔ Anchored.Back c H st x d l
  | _, [] => .rfl
  | d, a :: l => by
    simp only [Back, Anchored.Back, back_none st x _ l, record_none]; cases q : a.2.2.2.kind <;> simp [rebuild, q]
theorem history_none (x p a) : history c H (none' F C A) x p a = a.history c H x p := by
  cases a <;> simp [history, Answer.history, rebuilt, Answer.rebuilt, follow_none, record_none]
/-- With no mark, nothing left out and the page's `G`, the relation, the carry check and the client are those of Theorem 3. -/
theorem unchanged (h2 : ∀ s : Sh, s + s = 0) (shown : List (Says S F Sh (Fin 4 → F))) (g g' : Gen S F Sh C A) :
    (∀ (s : Says S F Sh (Fin 4 → F)) w, rel c (.ofSum c.G) s w ↔ c.rel s.full w) ∧
    (∀ γ, Carried H (none' F C A) shown g g' γ ↔ H.Carried (shown.map (·.full)) g g' γ) ∧
    ∀ st e x a, (Accepts c H (none' F C A) st shown g e x a ↔ Anchored.Accepts c H st (shown.map (·.full)) g e x a) ∧
      history c H (none' F C A) x g.pk a = a.history c H x g.pk := by
  refine ⟨fun s w => ?_, fun γ => ?_, fun st e x a => ⟨?_, history_none ..⟩⟩
  · have sw (a b m : Sh) : a + m = b ↔ a = b + m := ⟨fun e => by rw [← e, add_assoc, h2, add_zero], fun e => by rw [e, add_assoc, h2, add_zero]⟩
    cases s with
    | carry p p' γ l =>
      simp only [rel, Says.plain, Says.full, Cipher.rel, List.not_mem_nil, false_imp_iff, implies_true, and_true, Says.carry.injEq, and_imp,
        and_assoc, Cipher.carryOk]
      refine and_congr_right' (and_congr_right' ⟨fun h a m => ?_, fun h _ _ _ _ _ _ e e' a m => ?_⟩)
      · have := h _ _ _ _ rfl rfl rfl rfl a m
        refine ⟨this.1, ((sw ..).1 this.2).trans ?_⟩
        cases q : a.gives <;> cases q' : a.takes <;> simp [links, q, q']
      · subst e e'
        refine ⟨(h a m).1, (sw ..).2 ((h a m).2.trans ?_)⟩
        cases q : a.gives <;> cases q' : a.takes <;> simp [links, q, q']
    | _ => simp [rel, Says.plain, Says.full]
  · have l : (none' F C A).left g g' = g := by simp [Rule.left, Rule.kept, none']
    have r (o i a) : carryRow H (none' F C A) g g' γ.2 o i a = H.carryRow g g' γ.2 o i a := by
      simp [carryRow, l]; simp [Hash.carryRow, none']
    have m {p p' l} : Anchored.Says.carry p p' γ.1 l ∈ shown.map (·.full) ↔ Says.carry p p' γ.1 l ∈ shown := mem_full (s := .carry ..)
    constructor
    · rintro ⟨a, b, -, d, e, f, h⟩
      simp only [l, r, ← m] at e f h
      exact ⟨a, b, fun x hx q => marked_none ((d x hx).2 q), e, f, h⟩
    · rintro ⟨a, b, d, e, f, h⟩
      refine ⟨a, b, fun x hx y hy _ q => d x hx (q ▸ List.mem_map_of_mem (l ▸ hy)), fun x hx => iff_of_false marked_none (d x hx),
        ?_, ?_, ?_⟩ <;> simp only [l, r, ← m] <;> assumption
  · have m {p l} : Anchored.Says.direct p l ∈ shown.map (·.full) ↔ Says.direct p l ∈ shown := mem_full (s := .direct ..)
    cases a <;> simp only [Accepts, Anchored.Accepts, Reads, Anchored.Reads, history_none, follow_none, back_none, m]
end Pin

/-! ## The audit with one check left out -/
section Lax
variable {X Key S F Sh Ch C Sd A P : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd) (ρ : Rule F C A)
inductive Check | nothing | apart | marks deriving DecidableEq
structure LaxCarried (z : Check) (shown : List (Says S F Sh Ch)) (g g' : Gen S F Sh C A) (γ : Ch × Sd) : Prop where
  count : g'.carried.length = g.anchors.length
  distinct : (g'.carried.map fun a => g'.closing a.1).Nodup
  apart : z ≠ .apart → ∀ a ∈ g'.carried, ∀ b ∈ (ρ.left g g').entries, b.2.kind = .update → g'.closing a.1 ≠ b.1
  marks : z ≠ .marks → ∀ a ∈ g'.carried, ρ.Marked a.2 ↔ g'.closing a.1 ∈ g.entries.map (·.1)
  sum : ∑ i ∈ Finset.range ((ρ.left g g').entries.length + g'.carried.length), g'.share i = 0
  old : ∀ a ∈ (ρ.left g g').entries.zipIdx,
    ∃ l, .carry (H.pub g.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ carryRow H ρ g g' γ.2 true a.2 a.1 ∈ l
  new : ∀ a ∈ g'.carried.zipIdx (ρ.left g g').entries.length,
    ∃ l, .carry (H.pub g'.pk) (H.pub g'.pk) γ.1 l ∈ shown ∧ carryRow H ρ g g' γ.2 false a.2 a.1 ∈ l
def Fork.Lax (z : Check) (o : Fork X Key S F Sh Ch C A P n) (shown : List (Says S F Sh Ch)) (γ : Fin n → Ch × Sd) : Prop :=
  ((o.g 0).carried = [] ∧ H.Audited (shown.map (·.plain)) (o.g (.last n)) (o.top + 1) ∧ ∀ j : Fin n,
    (o.g j.castSucc).start < (o.g j.succ).start ∧ H.Audited (shown.map (·.plain)) (o.g j.castSucc) (o.g j.succ).start ∧
    LaxCarried H ρ z shown (o.g j.castSucc) (o.g j.succ) (γ j)) ∧
  o.e ≤ o.e' ∧ o.e' ≤ o.top ∧ During o.g o.j o.e ∧ During o.g o.j' o.e' ∧
  Accepts c H ρ o.part shown (o.g o.j) o.e o.x o.a ∧ Accepts c H ρ false shown (o.g o.j') o.e' o.x o.a'
/-- With nothing left out this is the audit of `Changed.Grows`. -/
theorem lax_nothing (o : Fork X Key S F Sh Ch C A P n) (shown γ) : o.Lax c H ρ .nothing shown γ ↔ o.Passes c H ρ shown γ :=
  and_congr_left' ⟨fun ⟨a, b, d⟩ => ⟨a, b, fun j => let ⟨s, b, r⟩ := d j; ⟨s, b, r.1, r.2, r.3 nofun, r.4 nofun, r.5, r.6, r.7⟩⟩,
    fun ⟨a, b, d⟩ => ⟨a, b, fun j => let ⟨s, b, r⟩ := d j; ⟨s, b, r.1, r.2, fun _ => r.3, fun _ => r.4, r.5, r.6, r.7⟩⟩⟩
end Lax

namespace Small
open Anchored.Small (c hash key entry p₀ p₁ H₀ H₁ T₀)
abbrev Gn := Gen Bool F8 F8 F8 (List F8)
abbrev Fk (Ch : Type) := Fork F8 F8 Bool F8 F8 Ch F8 (List F8) (F8 × F8) 1
/-- The commitment 7 is the mark, and the rest lists the labels left out. -/
def ρ : Rule F8 F8 (List F8) := ⟨(· = 7), fun l y => y ∈ l⟩
variable {Ch : Type} (G : Ch → Link F8 → F8) (H : Hash F8 Bool F8 F8 Unit) (γ : Ch)
def olds (g g' : Gn) := (ρ.left g g').entries.zipIdx.map fun a => carryRow H ρ g g' () true a.2 a.1
def news (g g' : Gn) := (g'.carried.zipIdx (ρ.left g g').entries.length).map fun a => carryRow H ρ g g' () false a.2 a.1
def share (k k' : F8) (a : CarryRow F8 F8) : F8 := ((links c k a).map (G γ)).sum + c.short (c.E k' a.m₀ + c.E k' a.m₁)
def shared (g g' : Gn) : Gn := { g' with
  share := fun i => ((olds H g g').map (share G γ g.pk.c g'.pk.c) ++ (news H g g').map (share G γ g'.pk.c g'.pk.c)).getD i 0 }
def anchorsOf (g : Gn) : Says Bool F8 F8 Ch × F8 × F8 := (.anchors (H.pub g.pk) (g.anchors.map (H.anchorRow g.pk)), g.pk.c, g.pk.c)
def proofs (g g' : Gn) : List (Says Bool F8 F8 Ch × F8 × F8) := [anchorsOf H g, anchorsOf H g',
  (.carry (H.pub g.pk) (H.pub g'.pk) γ (olds H g g'), g.pk.c, g'.pk.c), (.carry (H.pub g'.pk) (H.pub g'.pk) γ (news H g g'), g'.pk.c, g'.pk.c),
  (.direct (H.pub g.pk) [], g.pk.c, g.pk.c), (.direct (H.pub g'.pk) [], g'.pk.c, g'.pk.c)]
instance (s w) : Decidable (rel (S := Bool) c (.ofSum G) s w) := match s with
  | .direct p l => decidable_of_iff (c.rel (.direct p l) w) (by simp [rel, Says.plain])
  | .anchors p l => decidable_of_iff (c.rel (.anchors p l) w) (by simp [rel, Says.plain])
  | .carry p p' γ l => decidable_of_iff (c.rel (.carry p p' 0 []) w ∧ ∀ a ∈ l, c.E (c.r w.1 (a.h 0)) (a.h 1) = a.t ∧
      a.share + c.short (c.E w.2 a.m₀ + c.E w.2 a.m₁) = ((links c w.1 a).map (G γ)).sum)
      (and_congr_right' ⟨fun h _ _ _ _ e => by cases e; exact h, fun h => h _ _ _ _ rfl⟩)
instance back (st x) : ∀ d l, Decidable (Back c H ρ st x d l)
  | _, [] => by unfold Back; infer_instance
  | _, a :: l => by unfold Back; have := back st x a.2.2.1 l; exact instDecidableAnd (dq := instDecidableAnd
      (dq := if h : a.2.2.2.kind = .registered then decidable_of_iff (l.isEmpty = true) (by simp [rebuild, h])
        else decidable_of_iff _ (iff_of_eq (if_neg h).symm)))
/-- Two generations with the shares and proofs of an honest prover, and a lookup in each. -/
def two (g g' : Gn) (top : ℕ) (x : F8) (e : ℕ) (a a' : Answer F8 Bool F8 F8) : Fk Ch :=
  ⟨![g, shared G H γ g g'], top, proofs H γ g (shared G H γ g g'), x, 0, 1, e, top, a, a', false⟩
instance (g : Fin 2 → Gn) (j e) : Decidable (During g j e) := by unfold During; infer_instance
set_option synthInstance.maxSize 1024 in
instance (o : Fk Ch) (h h') : Decidable (o.Keeps ρ h h') := decidable_of_iff (((∀ r ∈ h', ρ.Marked r.2.2 → r.2.2.epoch ≤ o.e) →
    if o.part then h <:+ h'.filter (·.2.2.epoch ≤ o.e) else h = h'.filter (·.2.2.epoch ≤ o.e)) ∧
  (∀ r ∈ h, r.2.2.kind ≠ .update ∨ r.2.2.epoch < (o.g o.j).start → r ∈ h') ∧ (o.e + 1 = (o.g o.j').start →
    (∀ r ∈ h, r.2.2.kind = .update → (o.g o.j).start ≤ r.2.2.epoch → ¬ ρ.out (o.g o.j').rest r.2.1) →
    ∀ r ∈ h', ρ.Marked r.2.2 → r.2.2.epoch ≤ o.e)) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
instance (o : Fk Ch) : Decidable (o.Agrees c H ρ) := by unfold Fork.Agrees; infer_instance
/-- What a client checks of a present name, in a form that can be computed. -/
def Present (g : Gn) (e : ℕ) (x : F8) : Answer F8 Bool F8 F8 → Prop
  | .present y d (o :: l) past => g.start ≤ e ∧
    ((history c H ρ x g.pk (.present y d (o :: l) past)).map (·.2.2.epoch)).Pairwise (· < ·) ∧
    (history c H ρ x g.pk (.present y d (o :: l) past)).length ≠ 0 ∧ o.kind ≠ .update ∧ (∀ o' ∈ l, o'.kind = .update) ∧ (if o.kind = .carried then Back c H ρ false x d past else past.isEmpty) ∧
    ∀ b ∈ ((follow c H ρ x g.pk y d (o :: l)).2, none) :: (follow c H ρ x g.pk y d (o :: l)).1.map fun b => (b.1.2.1, some (H.digest b.1)),
      ((g.entries.find? fun a => a.1 = b.1 ∧ a.2.epoch ≤ e).map (·.2)).map (fun a => H.digest (g.pk, b.1, a)) = b.2
  | _ => False
instance (g e x a) : Decidable (Present H g e x a) := by unfold Present; split <;> infer_instance
def Tidy (g : Gn) (stop : ℕ) : Prop := g.pk.odd = false ∧ (g.entries.map (·.1)).Nodup ∧
  (∀ a ∈ g.entries, g.start ≤ a.2.epoch ∧ a.2.epoch < stop) ∧ ∀ a ∈ g.carried, a.2.epoch = g.start
/-- All proofs hold, the checks without `z` pass, and the digests that the clients read do not clash. -/
def Checks (z : Check) (o : Fk Ch) : Prop := let g := o.g 0; let g' := o.g 1
  (∀ x ∈ o.proofs, rel c (.ofSum G) x.1 x.2) ∧ g.carried.isEmpty ∧ g.start < g'.start ∧ Tidy g g'.start ∧ Tidy g' (o.top + 1) ∧
  (g'.carried.length = g.anchors.length ∧ (g'.carried.map fun a => g'.closing a.1).Nodup ∧
    (z ≠ .apart → ∀ a ∈ g'.carried, ∀ b ∈ (ρ.left g g').entries, b.2.kind = .update → g'.closing a.1 ≠ b.1) ∧
    (z ≠ .marks → ∀ a ∈ g'.carried, ρ.Marked a.2 ↔ g'.closing a.1 ∈ g.entries.map (·.1)) ∧
    ((List.range ((ρ.left g g').entries.length + g'.carried.length)).map g'.share).sum = 0) ∧
  o.e ≤ o.top ∧ During o.g 0 o.e ∧ During o.g 1 o.top ∧ Present H g o.e o.x o.a ∧ Present H g' o.top o.x o.a' ∧
  let seen := (rebuilt c H ρ o.x g.pk o.a ++ rebuilt c H ρ o.x g'.pk o.a').map (·.1)
  ∀ a ∈ seen, ∀ b ∈ seen ++ (List.finRange 2).flatMap fun j => (o.g j).entries.map ((o.g j).pk, ·), H.digest a = H.digest b → a = b
instance (z o) : Decidable (Checks G H z o) := by unfold Checks Tidy; infer_instance
/-- The premises of `Grows` without the check `z` and without the one on the challenge. -/
def Stands (z : Check) (o : Fk Ch) : Prop := ∃ w : Proved c (.ofSum G) Bool, w.shown = o.proofs.map (·.1) ∧
  o.Lax c H ρ z w.shown (fun _ => (γ, ())) ∧ ∀ b ∈ o.suspects c H ρ w.keys, ¬ b.Holds c H
variable {G H γ}
theorem accepts {shown : List (Says Bool F8 F8 Ch)} {g e x a} (h : Present H g e x a) : Accepts c H ρ false shown g e x a := by
  unfold Present at h; split at h
  · simp only [List.forall_mem_cons, List.forall_mem_map, ← at_eq, List.isEmpty_iff] at h
    obtain ⟨a, b, n, d, e, f, g⟩ := h
    exact ⟨a, b, fun z => n (congrArg _ z), _, _, rfl, d, e, f, g.2, g.1⟩
  · exact h.elim
theorem no_break {ks} {g : Fin 2 → Gn} {seen : List (Placed Bool F8 F8 × F8)}
    (h : ∀ a ∈ seen.map (·.1), ∀ b ∈ seen.map (·.1) ++ (List.finRange 2).flatMap fun j => (g j).entries.map ((g j).pk, ·),
      H.digest a = H.digest b → a = b) : ∀ b ∈ suspects c H ks g seen, ¬ b.Holds c H := by
  intro b m hb
  rcases b with _ | _ | ⟨a, b⟩
  · exact hb.1 (F8.E_key _ _ _ hb.2)
  · exact hb.1 (F8.E_key _ _ _ hb.2)
  · simp only [suspects, List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false, false_or,
      Break.digest.injEq] at m h
    obtain ⟨x, hx, y, hy, rfl, rfl⟩ := m
    exact hb.1 (h _ ⟨x, hx, rfl⟩ _ hy hb.2)
theorem lax {z g g' top x e a a'} (h : Checks G H z (two G H γ g g' top x e a a')) :
    (two G H γ g g' top x e a a').Lax c H ρ z ((two G H γ g g' top x e a a').proofs.map (·.1)) fun _ => (γ, ()) :=
  let ⟨_, f, s, u, u', ca, d1, d2, d3, ac, ac', _⟩ := h
  ⟨⟨List.isEmpty_iff.1 f, ⟨u'.1, u'.2.1, u'.2.2.1, u'.2.2.2, fun _ a => ⟨_, .tail _ (.head _), List.mem_map_of_mem a⟩⟩,
    Fin.forall_fin_one.2 ⟨s, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2, fun _ a => ⟨_, .head _, List.mem_map_of_mem a⟩⟩,
      ca.1, ca.2.1, ca.2.2.1, ca.2.2.2.1, ca.2.2.2.2, fun _ a => ⟨_, .tail _ (.tail _ (.head _)), List.mem_map_of_mem a⟩,
      fun _ a => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), List.mem_map_of_mem a⟩⟩⟩, d1, le_rfl, d2, d3, accepts ac, accepts ac'⟩
theorem stands {z g g' top x e a a'} (h : Checks G H z (two G H γ g g' top x e a a')) : Stands G H γ z (two G H γ g g' top x e a a') := by
  have e : Proved.shown c _ (List.attachWith _ _ h.1) = (two G H γ g g' top x e a a').proofs.map (·.1) := by
    simp [Proved.shown, List.map_attachWith, List.attach_map_val (f := fun x : Says Bool F8 F8 Ch × F8 × F8 => x.1)]
  exact ⟨_, e, e ▸ lax h, no_break h.2.2.2.2.2.2.2.2.2.2.2⟩
theorem cancels {x : Closing Bool F8 F8 (List F8)} (s : H.seed = fun _ => 0) {t : Test Ch F8 F8} (h : Cancels c t H ρ x γ) :
    t.Fooled (rows c H ρ x.1.c x.2.1.c x) γ := by
  obtain ⟨k, k', o, o', h⟩ := h
  have e (k : F8) : F8.E k 0 = k := by revert k; decide +kernel
  obtain rfl : k = x.1.c := (e k).symm.trans (by simpa [Cipher.opens, Hash.pub, s, c] using o)
  obtain rfl : k' = x.2.1.c := (e k').symm.trans (by simpa [Cipher.opens, Hash.pub, s, c] using o')
  exact h
theorem no_cancel {o : Fk Ch} (s : H.seed = fun _ => 0) (h : let l := (rows c H ρ (o.g 0).pk.c (o.g 1).pk.c (o.closing 0)).flatten
    ∀ z ∈ l, ¬ Odd (l.count z)) (t : Test Ch F8 F8) : ∀ i γ, ¬ Cancels c t H ρ (o.closing i) γ :=
  Fin.forall_fin_one.2 fun _ q => by
    obtain ⟨z, m⟩ := (cancels s q).1
    have m : Odd ((rows c H ρ (o.g 0).pk.c (o.g 1).pk.c (o.closing 0)).flatten.count z) := by convert m <;> rfl
    exact h z (List.count_pos_iff.1 m.pos) m

/-- A function of a challenge in the small field. -/
def G₀ (γ : F8) : Link F8 → F8 := c.G ![1, γ, γ * γ, γ * γ * γ]
def reg := entry H₀ p₀ 3 1 0 .registered 1 0
def upd := entry H₀ p₀ 6 1 1 .update 2 1
def first : Answer F8 Bool F8 F8 := .present 3 0 [key H₀ p₀ 3 .registered 1 0] []
def both : Answer F8 Bool F8 F8 := .present 3 0 [key H₀ p₀ 3 .registered 1 0, key H₀ p₀ 6 .update 2 1] []
def back₀ : List (Pk Bool F8 × F8 × F8 × Opening F8 F8) := [(p₀, 3, 0, key H₀ p₀ 3 .registered 1 0)]

/-! ## A malformed update
The names 1 and 2 are registered at epoch 0. At epoch 1 the second is updated, and an entry with a false `t` appears at the first's
pointer. The rotation leaves it out and marks the first name, which is updated again at epoch 3. -/
def bad : F8 × Entry F8 F8 := (6, { upd.2 with t := upd.2.t + 1, com := 0 })
def old : Gn := ⟨p₀, 0, [entry H₀ p₀ 1 2 5 .update 2 1, reg, entry H₀ p₀ 5 2 0 .registered 5 0, bad], id, fun _ => 0, []⟩
def new : Gn := ⟨p₁, 2, [entry H₀ p₁ 1 1 1 .carried 7 2, entry H₀ p₁ 2 1 7 .update 4 3, entry H₀ p₁ 7 2 2 .carried 6 2],
  fun y => if y = 1 then 6 else 2, fun _ => 0, [6]⟩
def hit : Fk F8 := two G₀ H₀ 2 old new 3 1 0 first (.present 1 1 [key H₀ p₁ 1 .carried 7 2, key H₀ p₁ 2 .update 4 3] back₀)
def other : Fk F8 := two G₀ H₀ 2 old new 3 2 1 (.present 5 0 [key H₀ p₀ 5 .registered 5 0, key H₀ p₀ 1 .update 2 1] [])
  (.present 7 2 [key H₀ p₁ 7 .carried 6 2] [(p₀, 1, 5, key H₀ p₀ 1 .update 2 1), (p₀, 5, 0, key H₀ p₀ 5 .registered 5 0)])
/-- The premises of `Grows` hold together. The entry fails the check on `t`, and the history shows the mark between the records. -/
theorem malformed : Stands G₀ H₀ 2 .nothing hit ∧ (∀ i γ, ¬ Cancels c (.ofSum G₀) H₀ ρ (hit.closing i) γ) ∧ hit.Small 8 ∧
    hit.Knows H₀ (fun _ => ((1, 1), (3, 3))) ∧ c.E (c.r 1 (H₀.points p₀ 6 0)) (H₀.points p₀ 6 1) ≠ bad.2.t ∧
    (history c H₀ ρ 1 p₁ hit.a').map (·.2.2.com) = [1, 7, 4] :=
  ⟨stands (by decide +kernel), no_cancel rfl (by decide +kernel) _, by unfold Fork.Small; decide +kernel,
    Fin.forall_fin_one.2 (List.subset_append_right (List.take 4 hit.proofs) _), by decide +kernel, by decide +kernel⟩
/-- The old tree meets the premises of `Confines`. -/
theorem confined : ρ.mark.Surjective ∧ (∀ l : List F8, ∃ r, ∀ y, ρ.out r y ↔ y ∈ l) ∧ c.opens (H₀.pub old.pk) 1 ∧ c.opens (H₀.pub p₁) 3 ∧
    (old.entries.map (·.1)).Nodup ∧ (∀ a ∈ old.anchors, c.anchorOk (H₀.pub old.pk) 1 (H₀.anchorRow old.pk a)) ∧
    (old.entries.map fun a => (gives c H₀ ρ 1 (old.pk, a)).1).Nodup :=
  ⟨by unfold Function.Surjective; decide +kernel, fun l => ⟨l, by simp [ρ]⟩, by unfold Cipher.opens Cipher.anchorOk; decide +kernel⟩
/-- The other name meets the premises of `spared` and of `grows`, and keeps its two records. -/
theorem spared : Stands G₀ H₀ 2 .nothing other ∧ other.e + 1 = (other.g 1).start ∧
    (∀ r ∈ history c H₀ ρ 2 p₀ other.a, ¬ ρ.out new.rest r.2.1) ∧ (∀ r ∈ history c H₀ ρ 2 p₁ other.a', ¬ ρ.Marked r.2.2) ∧
    history c H₀ ρ 2 p₀ other.a = history c H₀ ρ 2 p₁ other.a' ∧ (history c H₀ ρ 2 p₀ other.a).length = 2 :=
  ⟨stands (by decide +kernel), by decide +kernel⟩

def all (g : Gn) (e : ℕ) := (List.finRange 8).map fun i => T₀.path ⟨i⟩ T₀.bits (g.leaves H₀ e)
def rooted : Rooted F8 F8 Bool F8 F8 F8 F8 (List F8) (F8 × F8) (Free (Pk Bool F8) F8 F8) 1 :=
  ⟨hit, fun e => if e < 2 then T₀.root p₀ (old.leaves H₀ e) else T₀.root p₁ (new.leaves H₀ e), p₀, p₁, all old 0, all new 3⟩
theorem reads {st} {shown : List (Says Bool F8 F8 Ch)} {g : Gn} {e x a} (nd : (g.entries.map (·.1)).Nodup)
    (h : Accepts c H₀ ρ st shown g e x a) : Reads c H₀ ρ st shown g.pk (T₀.Shows (T₀.root g.pk (g.leaves H₀ e)) g.pk (all g e)) x a :=
  (h.2.mono fun y _ v => by
    have := shows (T := T₀) free_apart g.pk (leaves_nodup (H := H₀) nd e) (ys := (List.finRange 8).map F8.mk)
      (List.mem_map_of_mem (List.mem_finRange y.v))
    rw [List.map_map, find_leaves] at this
    exact v ▸ this).1
/-- The same run passes for clients that see only roots and paths. -/
theorem malformed_rooted : ∃ w : Proved c (.ofSum G₀) Bool, T₀.Apart ∧ rooted.Passes c H₀ ρ T₀ w.shown (fun _ => (2, ())) ∧
    ∀ b ∈ rooted.suspects c H₀ ρ T₀ w.keys, ¬ Sum.elim (·.Holds c H₀) T₀.Holds b := by
  obtain ⟨⟨w, -, p, nb⟩, -⟩ := malformed
  obtain ⟨p, l1, l2, d1, d2, a1, a2⟩ := (lax_nothing ..).1 p
  refine ⟨w, free_apart, ⟨p, Fin.forall_fin_two.2 ⟨fun e d _ => if_pos (d.2 1 (by decide)), fun e d _ => if_neg (not_lt.2 d.1)⟩,
    l1, l2, d1, d2, reads (by decide +kernel) a1, reads (g := shared G₀ H₀ 2 old new) (by decide +kernel) a2⟩, ?_⟩
  exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 nb, List.forall_mem_map.2 fun b _ => free_safe _ b⟩

/-! ## A well-formed update is dropped -/
def drop (com : F8) : Fk F8 := two G₀ H₀ 2 ⟨p₀, 0, [reg, upd], id, fun _ => 0, []⟩
  ⟨p₁, 2, [entry H₀ p₁ 1 1 1 .carried com 2], fun _ => 6, fun _ => 0, [6]⟩ 2 1 1 both (.present 1 1 [key H₀ p₁ 1 .carried com 2] back₀)
/-- With a mark all checks pass, and the record before the mark is not the last key that was given out. -/
theorem dropped : Stands G₀ H₀ 2 .nothing (drop 7) ∧ (∀ i γ, ¬ Cancels c (.ofSum G₀) H₀ ρ ((drop 7).closing i) γ) ∧
    (history c H₀ ρ 1 p₀ (drop 7).a).map (·.2.2.com) = [1, 2] ∧ (history c H₀ ρ 1 p₁ (drop 7).a').map (·.2.2.com) = [1, 7] :=
  ⟨stands (by decide +kernel), no_cancel rfl (by decide +kernel) _, by decide +kernel⟩
theorem without_marks : Stands G₀ H₀ 2 .marks (drop 3) ∧ (∀ i γ, ¬ Cancels c (.ofSum G₀) H₀ ρ ((drop 3).closing i) γ) ∧
    ¬ (drop 3).Agrees c H₀ ρ := ⟨stands (by decide +kernel), no_cancel rfl (by decide +kernel) _, by decide +kernel⟩
/-- The new anchor closes at an update that is left in. It is marked, and yet leads back to another registration. -/
def closed : Fk F8 := two G₀ H₁ 2
  ⟨p₀, 0, [entry H₁ p₀ 3 1 0 .registered 1 0, entry H₁ p₀ 5 1 4 .update 2 1, entry H₁ p₀ 6 1 1 .update 2 1], id, fun _ => 0, []⟩
  ⟨p₁, 2, [entry H₁ p₁ 1 1 4 .carried 7 2], fun _ => 5, fun _ => 0, []⟩ 2 1 0 (.present 3 0 [key H₁ p₀ 3 .registered 1 0] [])
  (.present 1 4 [key H₁ p₁ 1 .carried 7 2] [(p₀, 3, 0, key H₁ p₀ 3 .registered 4 0)])
theorem without_apart : Stands G₀ H₁ 2 .apart closed ∧ (∀ i γ, ¬ Cancels c (.ofSum G₀) H₁ ρ (closed.closing i) γ) ∧
    ¬ closed.Agrees c H₁ ρ := ⟨stands (by decide +kernel), no_cancel rfl (by decide +kernel) _, by decide +kernel⟩

/-! ## The choice is made after the challenge
Three updates are planted, and the new anchor drops the name's update with no mark. Only the choice `out` and the shares vary. -/
def planted (G : Ch → Link F8 → F8) (γ : Ch) (out : List F8) : Fk Ch := two G H₀ γ
  ⟨p₀, 0, [entry H₀ p₀ 0 2 0 .update 4 1, entry H₀ p₀ 1 4 5 .update 4 1, entry H₀ p₀ 2 4 6 .update 5 1, reg, upd], id, fun _ => 0, []⟩
  ⟨p₁, 2, [entry H₀ p₁ 1 1 1 .carried 3 2], fun _ => 4, fun _ => 0, out⟩ 2 1 1 both (.present 1 1 [key H₀ p₁ 1 .carried 3 2] back₀)
def choice (γ : F8) : List F8 := [[6, 2], [6, 0, 1], [], [6], [0], [1], [6, 1], []].getD γ.v []
theorem planted_checks : ∀ γ, Checks G₀ H₀ .nothing (planted G₀ γ (choice γ)) ∧ ¬ (planted G₀ γ (choice γ)).Agrees c H₀ ρ := by
  decide +kernel
/-- For every challenge some choice forks, though each choice passes for at most two of the eight challenges. -/
theorem late_choice : (∀ γ, Stands G₀ H₀ γ .nothing (planted G₀ γ (choice γ)) ∧ ¬ (planted G₀ γ (choice γ)).Agrees c H₀ ρ) ∧
    ∀ out ∈ [0, 1, 2, 6].sublists, (Finset.univ.filter fun γ => Checks G₀ H₀ .nothing (planted G₀ γ out)).card ≤ 2 :=
  ⟨fun γ => ⟨stands (planted_checks γ).1, (planted_checks γ).2⟩, by decide +kernel⟩
/-- The game of `Bound` is won against a test that accepts everything. -/
theorem game_won (E) : wins (sent _) E (challenged (G := Empty) (R := fun _ => Unit) (Sd := Unit) id (pure (planted (fun _ _ => 0) () [])))
    (·.1.proofs) (fun r => r.1.Small 10 ∧ r.1.Knows H₀ (fun _ => ((1, 1), (3, 3))) ∧
      r.1.Passes c H₀ ρ (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees c H₀ ρ) (rel := rel c (.ofSum fun _ _ => 0)) = 1 :=
  have h : Checks (fun _ _ => 0) H₀ .nothing (planted (fun _ _ => 0) () []) := by decide +kernel
  have n : ¬ (planted (fun _ _ => 0) () []).Agrees c H₀ ρ := by decide +kernel
  wins_one E fun _ => ⟨h.1, Fin.forall_fin_two.2 ⟨le_rfl, by show 2 * 1 ≤ 10; decide⟩,
    Fin.forall_fin_one.2 (List.subset_append_right (List.take 4 (planted (fun _ _ => 0) () []).proofs) _), (lax_nothing ..).1 (lax h), n⟩
/-- The game with a challenge that does not hash the choice, and a server that reads the challenge first. -/
def blind (x : Closing Bool F8 F8 (List F8)) : Closing Bool F8 F8 (List F8) := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, [])
abbrev Wd := World (Others (fun _ : Empty => Unit) Bool F8 F8 F8 (List F8) Unit) fun _ : Empty => Unit
def unhashed (B : Wd (Fk F8)) : Wd (Fk F8 × (Fin 1 → F8 × Unit)) := do
  let o ← B
  (o, ·) <$> each 1 fun i => call (Sum.inl (Sum.inr (blind (o.closing i))))
def reader : Wd (Fk F8) := (fun γ : F8 × Unit => planted G₀ γ.1 (choice γ.1)) <$> call (Sum.inl (Sum.inr ((planted G₀ 0 []).closing 0)))
theorem unhashed_won (E ν) : wins (sent _) (rom (beside E (.random fun _ => unif _)) ν) (unhashed reader) (·.1.proofs)
    (fun r => r.1.Small 10 ∧ r.1.Passes c H₀ ρ (r.1.proofs.map (·.1)) r.2 ∧ ¬ r.1.Agrees c H₀ ρ) (rel := rel c (.ofSum G₀)) = 1 := by
  have ok {l : List (Says Bool F8 F8 F8 × F8 × F8)} (r : ∀ x ∈ l, rel c (.ofSum G₀) x.1 x.2) :
      Leaves (fun ok => ∀ v ∈ ok, v = true) ((sent (rel c (.ofSum G₀))).verdicts l : Wd _) := by
    induction l with
    | nil => exact nofun
    | cons x l ih =>
      rw [System.verdicts_cons]
      exact leaves_map_iff.2 (leaves_mono (ih fun y m => r y (.tail _ m)) fun _ h => List.forall_mem_cons.2 ⟨@decide_eq_true _ (propDecidable _) (r x (.head _)), h⟩)
  rw [wins, Env.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun u _ =>
    (mean_congr _ (g' := fun _ => 1) fun r m => ind_pos ?_).trans (mean_const ..), mean_const, ENNReal.toReal_one]
  rw [Game.rom_eq] at m
  obtain ⟨a, ma, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨o, mo, ma⟩ := mem_lawWith_seq.1 ma
  obtain ⟨γ, mγ, rfl⟩ := mem_lawWith_map.1 mo
  obtain ⟨v, mv, rfl⟩ := mem_lawWith_map.1 ma
  obtain ⟨γ', m', mv⟩ := mem_lawWith_seq.1 mv
  obtain rfl := mem_lawWith_pure.1 mv
  erw [lawWith_call] at mγ m'
  obtain ⟨_, b', rfl⟩ := (PMF.mem_support_map_iff ..).1 mγ
  obtain ⟨b, mb, rfl⟩ := (PMF.mem_support_map_iff ..).1 b'
  obtain ⟨_, d', rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  obtain ⟨d, md, rfl⟩ := (PMF.mem_support_map_iff ..).1 d'
  have e : d.1 = b.1 := (mem_ro _ md).2 _ (Game.ro_ext _ mb).2
  have h := planted_checks b.1.1
  refine lawWith_leaves (P := id) ?_ _ _ m
  refine Hop.leaves_bind (ok h.1.1) fun _ k => leaves_pure.2 ⟨k, ?_, (lax_nothing ..).1 ?_, h.2⟩
  · exact Fin.forall_fin_two.2 ⟨le_rfl, by show 2 * 1 ≤ 10; decide⟩
  · rw [show Fin.cons _ _ = fun _ : Fin 1 => (b.1.1, ()) from funext (Fin.forall_fin_one.2 e)]; exact lax h.1
end Small

/-! ## Inverses -/
section Inverse
variable {F W : Type} [AddCommGroup F] [Module (ZMod 2) F] [Field W] [Algebra (ZMod 2) W]
/-- A row that gives and takes one link with image zero accepts any share. So the test is fooled though the inverses on the links
that occur an odd number of times do not sum to zero. -/
theorem zero_image {γ : (Link F →ₗ[ZMod 2] W) × W} {l l' : Link F} (h : γ.1 l + γ.2 = 0) (h' : γ.1 l' + γ.2 ≠ 0) :
    (inverse F W).Fooled [[l, l], [l']] γ ∧ odds [[l, l], [l']] = {l'} ∧ (γ.1 l' + γ.2)⁻¹ ≠ 0 := by
  have ne : l ≠ l' := fun e => h' (e ▸ h)
  refine ⟨⟨⟨l', by simp [ne]⟩, [(γ.1 l' + γ.2)⁻¹, (γ.1 l' + γ.2)⁻¹], .cons (by simp [inverse, h]) (.cons (inv_mul_cancel₀ h') .nil),
    by simpa using two_zero _⟩, ?_, inv_ne_zero h'⟩
  ext z
  by_cases a : z = l
  · subst a; simp [odds, ne]
  · by_cases b : z = l'
    · subst b; simp [odds, ne]
    · simp [odds, a, b]
end Inverse
/-- Fields of the page's sizes meet the premises of `Inverse`. -/
theorem inverse_sizes : ∃ (F W : Type) (_ : Field F) (_ : Module (ZMod 2) F) (_ : Field W) (_ : Algebra (ZMod 2) W) (_ : Fintype W)
    (_ : Fintype (Link F →ₗ[ZMod 2] W)), Nat.card F = 2 ^ 320 ∧ CharP F 2 ∧ Fintype.card W = 2 ^ 176 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Link (GaloisField 2 320) →ₗ[ZMod 2] GaloisField 2 176) := .of_injective _ DFunLike.coe_injective
  exact ⟨GaloisField 2 320, GaloisField 2 176, inferInstance, inferInstance, inferInstance, inferInstance, .ofFinite _, .ofFinite _,
    GaloisField.card 2 320 (by decide), inferInstance, Fintype.card_eq_nat_card.trans (GaloisField.card 2 176 (by decide))⟩
end Vrf.Transparency.Anchored.Changed
