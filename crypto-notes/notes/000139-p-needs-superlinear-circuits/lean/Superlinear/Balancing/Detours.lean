import Superlinear.Networks.Basic

/-! # Sending the bits of a network on detours

The wires of a network are replaced by new *links* between the same nodes. Every bit of an old wire travels over three
links, which may depend on the data (Figure 5 of the paper). A link lists the bits that it carries in some fixed order,
and is cut into parallel wires of `u` bits (Lemma 12.4).

This file says which bit is where. `Balancing/Rerouted.lean` builds the new network, `Balancing/Links.lean` chooses the
links, and `Balancing/Wires.lean` shows that they have enough room. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ]

/-- The link `l`, at some site, has an end at the node `v`, at some site. -/
def Touches {Link U : Type} (node : Link × Bool → U) (offset : Link × Bool → G) (l : Link × G) (v : U × G) : Prop :=
  ∃ side, node (l.1, side) = v.1 ∧ v.2 + offset (l.1, side) = l.2

/-- A plan of detours for the network `N`. Each wire is divided into parts, and each part has a path of three links. -/
structure Detours (N : Network G Δ) : Type 1 where
  (Link Part : Type)
  [finiteLink : Fintype Link] [decLink : DecidableEq Link] [finitePart : Fintype Part] [decPart : DecidableEq Part]
  /-- The ends of the links are attached to nodes, as those of the wires of a network are. -/
  node : Link × Bool → N.Node
  offset : Link × Bool → G
  /-- The number of bits for which a link has room. -/
  capacity : Link → ℕ
  /-- The path of a part of a wire: a link `some side` from each end of the wire, and the link `none` in the middle. -/
  path : N.Wire × G → Part → Option Bool → Link × G
  /-- All sites have the same paths. -/
  path_shift : ∀ e a b p hop, path (e, a + b) p hop = ((path (e, a) p hop).1, (path (e, a) p hop).2 + b)
  /-- The two outer links begin at the ends of the wire, -/
  path_ends : ∀ w p side, Touches node offset (path w p (some side)) (N.node (w.1, side), w.2 - N.offset (w.1, side))
  /-- and each of them meets the middle link. -/
  path_middle : ∀ w p hop, ∃ v, Touches node offset (path w p hop) v ∧ Touches node offset (path w p none) v
  /-- The part to which a bit of a wire belongs. Only this depends on the data. -/
  part : N.Wire → Δ → ℕ → Part

attribute [instance] Detours.finiteLink Detours.decLink Detours.finitePart Detours.decPart

namespace Detours
variable {N : Network G Δ} (T : Detours N) (A : Translations G Δ) (u : ℕ)

/-- The parts whose paths use a link. -/
def users (l : T.Link × G) : Finset ((N.Wire × G) × T.Part) := univ.filter fun x => ∃ hop, T.path x.1 x.2 hop = l

/-- The bits of one part. -/
def bitsOfPart (δ : Δ) (x : (N.Wire × G) × T.Part) : Finset ℕ :=
  (range (N.load x.1.1 (A.act x.1.2 δ))).filter fun i => T.part x.1.1 (A.act x.1.2 δ) i = x.2

/-- The bits that a link has to carry. A bit is named by its wire and its index. -/
def cargo (δ : Δ) (l : T.Link × G) : Finset ((N.Wire × G) × ℕ) :=
  (T.users l).biUnion fun x => (T.bitsOfPart A δ x).image (x.1, ·)

/-- No link has to carry more than its capacity. -/
def Uncongested (δ : Δ) : Prop := ∀ l, ∑ x ∈ T.users l, (T.bitsOfPart A δ x).card ≤ T.capacity l.1

/-- A link carries the bits whose paths use it. -/
theorem mem_cargo {δ : Δ} {l : T.Link × G} {x : (N.Wire × G) × ℕ} : x ∈ T.cargo A δ l ↔
    x.2 < N.load x.1.1 (A.act x.1.2 δ) ∧ ∃ hop, T.path x.1 (T.part x.1.1 (A.act x.1.2 δ) x.2) hop = l := by
  simp only [cargo, users, bitsOfPart, mem_biUnion, mem_image, mem_filter, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨y, path, i, ⟨active, part⟩, rfl⟩
    exact ⟨active, by rwa [part]⟩
  · exact fun h => ⟨(x.1, _), h.2, x.2, ⟨h.1, rfl⟩, rfl⟩

theorem mem_cargo_shift {δ : Δ} {l : T.Link} {e : N.Wire} {a b : G} {i : ℕ} :
    ((e, a), i) ∈ T.cargo A (A.act b δ) (l, 0) ↔ ((e, a + b), i) ∈ T.cargo A δ (l, b) := by
  simp only [mem_cargo, act_act, T.path_shift, Prod.ext_iff, add_eq_right]

/-! ## The places of the bits on the new wires -/

/-- The wires of `u` bits into which the links are cut. -/
abbrev Wire : Type := Σ l, Fin (T.capacity l / u + 1)

/-- A new wire, its site, and one of its bits. -/
abbrev Place : Type := (T.Wire u × G) × Fin u

/-- The place `s` carries the old bit `x`. A link lists its cargo as it is seen from its own site, so that all sites use
the same order. -/
def Carries (δ : Δ) (s : T.Place u) (x : (N.Wire × G) × ℕ) : Prop :=
  (T.cargo A (A.act s.1.2 δ) (s.1.1.1, 0)).toList[u * s.1.1.2 + s.2]? = some ((x.1.1, x.1.2 - s.1.2), x.2)

/-- The place lies on a wire at the node `v`. -/
def Sees (v : N.Node × G) (s : T.Place u) : Prop := Touches T.node T.offset (s.1.1.1, s.1.2) v

variable {T A u} {δ : Δ} {s s' : T.Place u} {x y : (N.Wire × G) × ℕ}

theorem carries_act (a : G) : T.Carries A u (A.act a δ) s x ↔
    T.Carries A u δ ((s.1.1, a + s.1.2), s.2) ((x.1.1, a + x.1.2), x.2) := by
  simp only [Carries, act_act, add_comm a, add_sub_add_right_eq_sub]

theorem Carries.unique (hx : T.Carries A u δ s x) (hy : T.Carries A u δ s y) : x = y := by
  simpa [Prod.ext_iff] using hx.symm.trans hy

theorem Carries.mem (h : T.Carries A u δ s x) : x ∈ T.cargo A δ (s.1.1.1, s.1.2) := by
  simpa using (T.mem_cargo_shift A).1 (mem_toList.1 (List.mem_of_getElem? h))

theorem Uncongested.card_cargo_le (h : T.Uncongested A δ) (l : T.Link × G) :
    (T.cargo A (A.act l.2 δ) (l.1, 0)).card ≤ T.capacity l.1 :=
  calc _ ≤ (T.cargo A δ l).card :=
        card_le_card_of_injOn (fun x => ((x.1.1, x.1.2 + l.2), x.2)) (fun x hx => (T.mem_cargo_shift A).1 hx)
          fun x _ y _ same => by simpa [Prod.ext_iff] using same
    _ ≤ ∑ x ∈ T.users l, (T.bitsOfPart A δ x).card := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    _ ≤ T.capacity l.1 := h l

/-- Without congestion, every bit finds a place on each link of its path. -/
theorem Uncongested.exists_place (h : T.Uncongested A δ) (u0 : 0 < u) (active : x.2 < N.load x.1.1 (A.act x.1.2 δ))
    (hop : Option Bool) :
    ∃ s, T.Carries A u δ s x ∧ (s.1.1.1, s.1.2) = T.path x.1 (T.part x.1.1 (A.act x.1.2 δ) x.2) hop := by
  have member := (T.mem_cargo A).2 ⟨active, hop, rfl⟩
  generalize T.path x.1 (T.part x.1.1 (A.act x.1.2 δ) x.2) hop = l at member
  have listed : ((x.1.1, x.1.2 - l.2), x.2) ∈ T.cargo A (A.act l.2 δ) (l.1, 0) :=
    (T.mem_cargo_shift A).2 (by simpa using member)
  -- Entry `i` of the list is bit `i % u` of wire `i / u`.
  obtain ⟨i, hi, found⟩ := List.getElem_of_mem (mem_toList.2 listed)
  have fits : i ≤ T.capacity l.1 := (length_toList _ ▸ hi).le.trans (h.card_cargo_le l)
  refine ⟨((⟨l.1, i / u, Nat.lt_succ_of_le (Nat.div_le_div_right fits)⟩, l.2), ⟨i % u, Nat.mod_lt i u0⟩), ?_, rfl⟩
  simp only [Carries, Nat.div_add_mod, List.getElem?_eq_getElem hi, found]

/-- Both end nodes of a wire see each of its bits. -/
theorem Uncongested.seen_at_end (h : T.Uncongested A δ) (u0 : 0 < u) (active : x.2 < N.load x.1.1 (A.act x.1.2 δ))
    (side : Bool) : ∃ s, T.Carries A u δ s x ∧ T.Sees u (N.node (x.1.1, side), x.1.2 - N.offset (x.1.1, side)) s :=
  (h.exists_place u0 active (some side)).imp fun s hs => ⟨hs.1, by rw [Sees, hs.2]; exact T.path_ends ..⟩

/-- If each node finds its own copies of a bit equal, all copies are equal. Here `on` says which places hold a 1. -/
theorem Uncongested.connected (h : T.Uncongested A δ) (u0 : 0 < u) {on : T.Place u → Prop}
    (locally : ∀ v s s', T.Sees u v s → T.Sees u v s' → T.Carries A u δ s x → T.Carries A u δ s' x → on s → on s')
    (hs : T.Carries A u δ s x) (hs' : T.Carries A u δ s' x) (start : on s) : on s' := by
  obtain ⟨middle, carries, link⟩ := h.exists_place u0 ((T.mem_cargo A).1 hs.mem).1 none
  have meets {s} (hs : T.Carries A u δ s x) : ∃ v, T.Sees u v s ∧ T.Sees u v middle := by
    obtain ⟨-, hop, path⟩ := (T.mem_cargo A).1 hs.mem
    simp only [Sees, link, ← path]
    exact T.path_middle ..
  obtain ⟨v, first, second⟩ := meets hs
  obtain ⟨v', last, third⟩ := meets hs'
  exact locally v' _ _ third last carries hs' (locally v _ _ first second hs carries start)

/-- What a link carries depends only on the wires that may use it. -/
theorem cargo_reads {c : ℕ} (loads : ∀ e, Reads c (N.load e)) (parts : ∀ e, Reads c (T.part e)) (l : T.Link × G) :
    Reads ((T.users l).card * (c + c)) (T.cargo A · l) :=
  .of_family (T.users l) (fun x => ((loads x.1.1).pair (parts x.1.1)).comp (A.wiring x.1.2)) fun δ δ' same =>
    biUnion_congr rfl fun x hx => by simp only [bitsOfPart, (Prod.mk.inj (same x hx)).1, (Prod.mk.inj (same x hx)).2]

end Detours
end Superlinear
