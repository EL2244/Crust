import Ledger.DummySearch
/-! The founding claims, symbolic. Off collisions of G and H on the calls made, off a guess of τ, off Thf and Dev. -/
open Classical
set_option linter.deprecated false
namespace WitnessLedger.Par
variable {W : Type} {P : Par W}
structure Roster (W Nm Sh : Type) where
  name : Nm
  t : ℕ
  lines : List (W × Sh)
/-- Members M (one seed each), their keys and shares by name, bytes X, the roles of G, any tests of a roster. -/
structure Fnd (P : Par W) where
  (M Nm Sh X Wd : Type)
  [fin : Fintype M]
  Y : M → Nm → P.Yt
  uw : M → Nm → W
  sh : M → Nm → Sh
  parse : X → Option (Roster W Nm Sh)
  /-- hv = G(vr), vr = G(pid, roster); Wd = G(kd, X) -/
  hv : Roster W Nm Sh → W
  wd : W → X → Wd
  test : Roster W Nm Sh → Prop
  honest : M → Prop
  store : M → X → Prop
  /-- what the founders mean -/
  (name : Nm) (t : ℕ)
attribute [instance] Fnd.fin
namespace Fnd
variable (F : Fnd P)
abbrev R := Roster W F.Nm F.Sh
def line (m : F.M) (n : F.Nm) : W × F.Sh := (P.kdp (F.Y m n) (F.uw m n), F.sh m n)
def leaf (ρ : F.R) (p : ℕ) : W := (ρ.lines[p]?).elim (P.h (.pp p)) (·.1)
def po (ρ : F.R) : P.Cl := .po (P.tn 2 (F.leaf ρ) 4 0) (F.hv ρ) (2 ^ ρ.t - 1)
def kd (ρ : F.R) : W := P.h (F.po ρ)
/-- A call that a device answers: member, bytes, place, and the roster it builds. -/
structure Call where
  m : F.M
  x : F.X
  p : ℕ
  (ρ0 ρ : F.R)
  parsed : F.parse x = some ρ0
  /-- premise: the place lies below N -/
  place : p < ρ0.lines.length
  wrote : ρ = {ρ0 with lines := ρ0.lines.set p (F.line m ρ0.name)}
  tested : F.test ρ
variable {F}
def Call.wd (c : F.Call) : F.Wd := F.wd (F.kd c.ρ) c.x
theorem Call.own (c : F.Call) : c.ρ.lines[c.p]? = some (F.line c.m c.ρ.name) := by rw [c.wrote]; exact List.getElem?_set_self c.place
variable (F) in
/-- A run: the calls of Confirm, those pressed, the calls of Addr that showed a string. -/
structure Run where
  (conf press addr : F.Call → Prop)
  pressed : ∀ c, press c → conf c
  stored : ∀ c, conf c → F.honest c.m → F.store c.m c.x
  /-- only on the meant name, t, N, and one Wd on all meant members' (true) screens -/
  meant : ∀ c, press c → F.honest c.m → c.ρ.name = F.name → c.ρ.t = F.t ∧ c.ρ.lines.length = Fintype.card F.M ∧
    ∀ j, F.honest j → ∃ d, conf d ∧ d.m = j ∧ d.wd = c.wd
  /-- premise: Addr tests τ on the name and Wd of its OWN call; τ is not guessed -/
  tau : ∀ c, addr c → F.honest c.m → ∃ d, press d ∧ d.m = c.m ∧ d.ρ.name = c.ρ.name ∧ d.wd = c.wd
  /-- no collision: Wd, po, hv on calls made; leaves of two honest seeds differ -/
  wd_inj : ∀ c d, conf c ∨ addr c → conf d → c.wd = d.wd → F.kd c.ρ = F.kd d.ρ ∧ c.x = d.x
  po_inj : ∀ c d, conf c ∨ addr c → conf d → F.kd c.ρ = F.kd d.ρ → F.po c.ρ = F.po d.ρ
  hv_inj : ∀ c d, conf c ∨ addr c → conf d → F.hv c.ρ = F.hv d.ρ → c.ρ = d.ρ
  apart : ∀ i j, F.honest i → F.honest j → (F.line i F.name).1 = (F.line j F.name).1 → i = j
variable (F) in
/-- The claim that founded proves. -/
structure Good (ρ : F.R) : Prop where
  name : ρ.name = F.name
  t : ρ.t = F.t
  N : ρ.lines.length = Fintype.card F.M
  test : F.test ρ
  own : ∃ pl : F.M → ℕ, (∀ j, F.honest j → ρ.lines[pl j]? = some (F.line j F.name)) ∧ ∀ i j, F.honest i → F.honest j → pl i = pl j → i = j
namespace Run
variable (U : F.Run)
theorem same {c d} (h : U.conf c ∨ U.addr c) (h' : U.conf d) (e : c.wd = d.wd) : c.ρ = d.ρ ∧ c.x = d.x :=
  ⟨U.hv_inj c d h h' (Call.po.inj (U.po_inj c d h h' (U.wd_inj c d h h' e).1)).2.1, (U.wd_inj c d h h' e).2⟩
/-- **A pressed roster of an honest member under the meant name is good.** -/
theorem founded {c} (pr : U.press c) (ho : F.honest c.m) (nm : c.ρ.name = F.name) : F.Good c.ρ ∧ (∀ j, F.honest j → F.store j c.x) ∧
    ((∃ j, F.honest j ∧ j ≠ c.m) → F.parse c.x = some c.ρ) := by
  obtain ⟨t, N, all⟩ := U.meant c pr ho nm
  have k : ∀ j, ∃ d : F.Call, F.honest j → U.conf d ∧ d.m = j ∧ c.ρ = d.ρ ∧ c.x = d.x := fun j => by
    by_cases h : F.honest j
    · obtain ⟨d, a, b, e⟩ := all j h
      exact ⟨d, fun _ => ⟨a, b, U.same (.inl (U.pressed c pr)) a e.symm⟩⟩
    · exact ⟨c, (absurd · h)⟩
  choose d hd using k
  have own : ∀ j, F.honest j → c.ρ.lines[(d j).p]? = some (F.line j F.name) := fun j h => by
    have := (d j).own
    rwa [← (hd j h).2.2.1, (hd j h).2.1, nm] at this
  have inj : ∀ i j, F.honest i → F.honest j → ∀ {p : ℕ}, c.ρ.lines[p]? = some (F.line i F.name) → c.ρ.lines[p]? = some (F.line j F.name) → i = j :=
    fun i j a b _ x y => U.apart i j a b (congrArg Prod.fst (Option.some.inj (x.symm.trans y)))
  refine ⟨⟨nm, t, N, c.tested, fun j => (d j).p, own, fun i j a b (e : (d i).p = (d j).p) => inj i j a b (own i a) (e ▸ own j b)⟩,
    fun j h => ?_, fun ⟨j, h, n⟩ => ?_⟩
  · have := U.stored _ (hd j h).1 ((hd j h).2.1.symm ▸ h)
    rwa [(hd j h).2.1, ← (hd j h).2.2.2] at this
  have e0 : (d j).ρ0 = c.ρ0 := Option.some.inj ((d j).parsed.symm.trans ((hd j h).2.2.2 ▸ c.parsed))
  have ne : (d j).p ≠ c.p := fun e => n (inj _ _ h ho (own j h) (e ▸ nm ▸ c.own))
  have x : c.ρ0.lines[c.p]? = c.ρ.lines[c.p]? := by rw [(hd j h).2.2.1, (d j).wrote, e0]; exact (List.getElem?_set_ne ne).symm
  rw [c.parsed, c.wrote]
  congr 1
  have : c.ρ0.lines.set c.p (F.line c.m c.ρ0.name) = c.ρ0.lines := List.ext_getElem? fun i => by
    by_cases e : c.p = i
    · subst e; rw [x, c.wrote]
    · exact List.getElem?_set_ne e
  rw [this]
/-- A string or handle shown by an honest screen under the meant name lies on a good roster. -/
theorem shown {c} (ad : U.addr c) (ho : F.honest c.m) (nm : c.ρ.name = F.name) : F.Good c.ρ := by
  obtain ⟨d, pr, m, n, e⟩ := U.tau c ad ho
  rw [(U.same (.inr ad) (U.pressed d pr) e.symm).1]
  exact (U.founded pr (m ▸ ho) (n.trans nm)).1
end Run
/-- The roster's own policy: the place pl j of each honest member j is opened to j's key, and no other place is opened. -/
noncomputable def file (ρ : F.R) (pl : F.M → ℕ) (y0 : P.Yt) : P.File :=
  ⟨ρ.t, ρ.lines.length, fun p => if h : ∃ j, F.honest j ∧ pl j = p then F.Y h.choose F.name else y0,
    fun p => if h : ∃ j, F.honest j ∧ pl j = p then F.uw h.choose F.name else P.zero, F.hv ρ,
    fun p => if ∃ j, F.honest j ∧ pl j = p then none else some (F.leaf ρ p)⟩
/-- pl gives each honest member a place of its own, which holds its line. Good.own says that there is such a map. -/
structure Places (ρ : F.R) (pl : F.M → ℕ) : Prop where
  own : ∀ j, F.honest j → ρ.lines[pl j]? = some (F.line j F.name)
  inj : ∀ i j, F.honest i → F.honest j → pl i = pl j → i = j
theorem Good.places {ρ : F.R} (g : F.Good ρ) : ∃ pl, Places ρ pl := let ⟨pl, a, b⟩ := g.own; ⟨pl, a, b⟩
theorem Places.kd {ρ : F.R} {pl} (s : Places ρ pl) (y0 : P.Yt) : (file ρ pl y0).kd = F.kd ρ := by
  have own := s.own
  have : (file ρ pl y0).lf = F.leaf ρ := funext fun p => by
    by_cases h : ∃ j, F.honest j ∧ pl j = p
    · have a := own _ h.choose_spec.1
      rw [h.choose_spec.2] at a
      have lt := (List.getElem?_eq_some_iff.mp a).1
      simp only [File.lf, File.lc, file, h, if_true, dif_pos, lt, leaf, a]; rfl
    · by_cases lt : p < ρ.lines.length
      · simp [File.lf, file, h, lt, Option.filter, leaf]
      · simp [File.lf, File.lc, file, h, lt, Option.filter, leaf]
  rw [File.kd, File.rt, this]; rfl
variable (F) in
/-- The members that are not honest, with the honest ones that logged this m and this input, number at least t. -/
def Approved (V : View P) (x : P.Mined) (i : ℕ) (o : P.Opening) : Prop :=
  F.t ≤ (Finset.univ.filter fun j => ¬ F.honest j).card + (Finset.univ.filter fun j => F.honest j ∧
    ∃ r, (F.Y j F.name, r) ∈ V.lg ∧ P.tid r.sd = P.tid x.f.sd ∧ r.c i = some o.cm).card
/-- **Moving.** With the roster's own policy named, off Thf, any spend has t - t' honest entries on its m and input. -/
theorem moves {ρ : F.R} (g : F.Good ρ) {pl} (s : Places ρ pl) {y0 : P.Yt} {V : View P} {Hon : P.Yt → Prop}
    (hon : ∀ j, F.honest j → Hon (F.Y j F.name)) (m : file ρ pl y0 ∈ V.files) (nt : ¬ V.Thf Hon) {o} (ho : o ∈ V.named) (e : o.kd = F.kd ρ)
    {x} (hx : x ∈ V.ch) {i} (sh : Shows x.f i o) : F.Approved V x i o := by
  obtain ⟨own, inj⟩ := id s
  refine by_contra fun n => nt ⟨_, m, o, ho, e.trans (s.kd y0).symm, x, hx, i, sh, fun S h => ?_⟩
  refine lt_of_le_of_lt ?_ ((not_le.mp n).trans_eq g.t.symm)
  let H := Finset.univ.filter F.honest
  have c1 : (H.image pl).card = H.card := Finset.card_image_of_injOn fun a x b y => inj a b (by simpa [H] using x) (by simpa [H] using y)
  have c2 : H.image pl ⊆ Finset.range ρ.lines.length := Finset.image_subset_iff.mpr fun j x =>
    Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp (own j (by simpa [H] using x))).1
  have c3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) F.honest
  have c4 : (S \ H.image pl).card ≤ (Finset.range ρ.lines.length \ H.image pl).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (fun p x => Finset.mem_range.mpr (h p x).1) le_rfl)
  rw [Finset.card_sdiff_of_subset c2, Finset.card_range, c1, g.N, ← Finset.card_univ] at c4
  have c5 : (S ∩ H.image pl).card ≤ _ := (Finset.card_le_card (t := (Finset.univ.filter fun j => F.honest j ∧
      ∃ r, (F.Y j F.name, r) ∈ V.lg ∧ P.tid r.sd = P.tid x.f.sd ∧ r.c i = some o.cm).image pl) fun p x => by
    obtain ⟨a, b⟩ := Finset.mem_inter.mp x
    have e : ∃ j, F.honest j ∧ pl j = p := by simpa [H] using b
    have y : (file ρ pl y0).Y p = F.Y e.choose F.name := dif_pos e
    refine Finset.mem_image.mpr ⟨e.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.choose_spec.1, y ▸ (h p a).2.resolve_left
      (· ⟨if_pos e, y ▸ hon _ e.choose_spec.1⟩)⟩, e.choose_spec.2⟩).trans Finset.card_image_le
  have := Finset.card_sdiff_add_card_inter S (H.image pl)
  simp only [H] at *
  omega
end Fnd
/-- The opening of output j of a request that put ow on (kd, bl, nk, rcm). -/
def Req.made (r : P.Req) (fee j : ℕ) (kd : W) (bl nk rcm : P.K) : P.Opening :=
  ⟨kd, bl, nk, rcm, P.al r.as (j / 2), if j = 0 then r.w - fee else r.v j, j % 2⟩
/-- **Paid.** Off Dev, an output that a logged request built from a string on kd is a note on kd at its value. -/
theorem View.paid {V : View P} (nd : ¬ V.Dev) {x z} (hx : x ∈ V.ch) (hz : z ∈ V.lg) (em : P.tid x.f.sd = P.tid z.2.sd) {j kd bl nk rcm}
    (lt : j < z.2.n) (ow : z.2.ow j = P.h (.ow rcm (P.pk kd bl nk))) : x.f.cms[j]? = some (z.2.made x.f.fee j kd bl nk rcm).cm := by
  rw [(View.as_logged nd hx hz em).2.2.2]
  rcases j with _ | j
  · simp [Req.out, Req.made, Opening.cm, Opening.ow, ow]
  · have : j < z.2.n - 1 := by omega
    simp [Req.out, Req.made, Opening.cm, Opening.ow, ← ow, this, add_comm]
/-- **Kept.** An entry that holds o as an input is on o's kd; so is its change, which Approve puts on its keys. -/
theorem Req.kept {r : P.Req} (ok : r.Ok) {o : P.Opening} {i} (c : r.c i = some o.cm) {C} (nc : NC P C) (h : o.calls ⊆ C)
    (h' : ∀ o', r.ins i = some o' → o'.calls ⊆ C) : r.kd = o.kd := by
  obtain ⟨o', a, b⟩ := Option.map_eq_some_iff.mp c
  rw [← (ok.ins i o' a).2.1, opening_eq nc (h' o' a) h b]
/-- **The step.** With t' < t, the change of a spend of a note on a good kd is the note on kd that an honest entry on m built.
keys r are the blind, nullifier key and randomness that the device derives for the change of r. -/
theorem Fnd.change {F : Fnd P} {ρ : F.R} (g : F.Good ρ) {pl} (s : Fnd.Places ρ pl) (few : (Finset.univ.filter fun j => ¬ F.honest j).card < F.t)
    {y0 : P.Yt} {V : View P} {Hon : P.Yt → Prop} (hon : ∀ j, F.honest j → Hon (F.Y j F.name)) (m : Fnd.file ρ pl y0 ∈ V.files)
    (nt : ¬ V.Thf Hon) (nd : ¬ V.Dev) {C} (nc : NC P C) (keys : P.Req → P.K × P.K × P.K)
    (dev : ∀ z ∈ V.lg, Hon z.1 → z.2.Ok ∧ (∀ i o, z.2.ins i = some o → o.calls ⊆ C) ∧
      z.2.ow 0 = P.h (.ow (keys z.2).2.2 (P.pk z.2.kd (keys z.2).1 (keys z.2).2.1)))
    {o} (ho : o ∈ V.named) (oc : o.calls ⊆ C) (e : o.kd = F.kd ρ) {x} (hx : x ∈ V.ch) {i} (sh : Shows x.f i o) :
    ∃ j r, F.honest j ∧ (F.Y j F.name, r) ∈ V.lg ∧ P.tid r.sd = P.tid x.f.sd ∧ r.kd = F.kd ρ ∧
      x.f.cm0 = (r.made x.f.fee 0 (F.kd ρ) (keys r).1 (keys r).2.1 (keys r).2.2).cm := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_lt_add_right (few.trans_le (Fnd.moves g s hon m nt ho e hx sh)))
  obtain ⟨-, a, r, lg, em, c⟩ := Finset.mem_filter.mp hj
  obtain ⟨ok, ins, ow⟩ := dev _ lg (hon j a)
  have k := (Req.kept ok c nc oc (ins i)).trans e
  exact ⟨j, r, a, lg, em, k, k ▸ Option.some.inj (View.paid nd hx lg em.symm (lt_of_lt_of_le two_pos ok.two) ow)⟩
end WitnessLedger.Par
#print axioms WitnessLedger.Par.Fnd.Run.founded
#print axioms WitnessLedger.Par.Fnd.Run.shown
#print axioms WitnessLedger.Par.Fnd.moves
#print axioms WitnessLedger.Par.View.paid
#print axioms WitnessLedger.Par.Req.kept
#print axioms WitnessLedger.Par.Fnd.change
