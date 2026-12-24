import ThreeXors.Compression.NoiseSpaces.WindowsAndSpaces
import ThreeXors.Compression.RunningTime.BindingsAndOptions
import ThreeXors.Compression.RunningTime.GridsAndAtoms

/-! # The indices of a noise design as data

The noise products, carriers, names and cofactor indices of Definition 24.43, and the factor contents, helper names,
helper indices and window indices of Construction 24.46, are represented as trees. The lemmas are the rules by which the
tactic `ptime` builds them, takes them apart and distinguishes their cases in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Pke.Keys Unif Time

section
variable {p : Consts} {Nd : Type} {C : Codes} [Coded Nd] [C.IsCoded]

noncomputable instance : Coded (Plane p) :=
  .comap (fun x => (x.chain, x.level, x.pass, x.slot, x.kind, x.id))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ => by simp

/-- The symbol of a space of a noise design, represented as a tree. -/
noncomputable def Spc.code : Spc p → Unif.Tree
  | .S => tagged 0 .nil
  | .P => tagged 1 .nil
  | .L l => tagged 2 (enc l)
  | .C l => tagged 3 (enc l)
  | .B l => tagged 4 (enc l)
  | .Q l s => tagged 5 (enc (l, s))
  | .H g => tagged 6 (enc g)
  | .M g => tagged 7 (enc g)
noncomputable instance : Coded (Spc p) :=
  ⟨Spc.code, fun x y => by cases x <;> cases y <;> simp [Spc.code, enc_injective.eq_iff]⟩
noncomputable instance : Coded Sym := .ofFinite Sym

/-- A carrier, represented as a tree. -/
noncomputable def Cont.code : Cont p Nd C → Unif.Tree
  | .state Y => tagged 0 (enc Y)
  | .win x => tagged 1 (enc x)
noncomputable instance : Coded (Cont p Nd C) :=
  ⟨Cont.code, fun x y => by cases x <;> cases y <;> simp [Cont.code, enc_injective.eq_iff]⟩
noncomputable instance : Coded (Name p Nd C) :=
  .comap (fun x => (x.plane, x.x, x.j)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp
noncomputable instance : Coded (Leg p Nd C) :=
  .comap (fun x => (x.y, x.a, x.K, x.ϑ)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp
noncomputable instance : Coded (LCont p Nd C) :=
  .comap (fun x => (x.d, x.ς)) fun ⟨_, _⟩ ⟨_, _⟩ => by simp
noncomputable instance : Coded (HName p Nd C) :=
  .comap (fun x => (x.c, x.t, x.e, x.j)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp
noncomputable instance : Coded (HelperIndex p Nd C) :=
  .comap (fun x => (x.toHName, x.lam)) fun ⟨_, _⟩ ⟨_, _⟩ => by simp

/-- A window index, represented as a tree. -/
noncomputable def WIdx.code : WIdx p Nd C → Unif.Tree
  | .atom b => tagged 0 (enc b)
  | .set θ => tagged 1 (enc θ)
  | .base θ => tagged 2 (enc θ)
  | .leg d => tagged 3 (enc d)
  | .cont c => tagged 4 (enc c)
  | .helper s v => tagged 5 (enc (s, v))
noncomputable instance : Coded (WIdx p Nd C) :=
  ⟨WIdx.code, fun x y => by cases x <;> cases y <;> simp [WIdx.code, enc_injective.eq_iff]⟩

end

variable {α : Type} {e : α → Unif.Tree} {p : α → Consts} {Nd β : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Coded (β a)] {s s' : α → Bool}

/-! ## Noise products, noise factors and the symbols of the spaces -/
section Plane
variable {π : ∀ a, Plane (p a)} {l : ∀ a, Lane (p a)} {V : α → Sym}

@[ptime] theorem Plane.ptime_chain (h : PTime e π) : PTime e fun a => (π a).chain := PTree.fst h
@[ptime] theorem Plane.ptime_level (h : PTime e π) : PTime e fun a => (π a).level := (PTree.snd h).fst
@[ptime] theorem Plane.ptime_pass (h : PTime e π) : PTime e fun a => (π a).pass := (PTree.snd h).snd.fst
@[ptime] theorem Plane.ptime_slot (h : PTime e π) : PTime e fun a => (π a).slot := (PTree.snd h).snd.snd.fst
@[ptime] theorem Plane.ptime_kind (h : PTime e π) : PTime e fun a => (π a).kind := (PTree.snd h).snd.snd.snd.fst
@[ptime] theorem Plane.ptime_id (h : PTime e π) : PTime e fun a => (π a).id := (PTree.snd h).snd.snd.snd.snd
@[ptime] theorem Plane.ptime_mk {x0 : ∀ a, Fam (p a).R} {x1 : α → ℕ} {x2 : α → ℕ} {x3 : α → Slot} {x4 : α → ℕ}
    {x5 : α → ℕ} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) (h4 : PTime e x4)
    (h5 : PTime e x5) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a, x4 a, x5 a⟩ : Plane (p a)) :=
  h0.pair (h1.pair (h2.pair (h3.pair (h4.pair h5))))
@[ptime] theorem Slot.ptime_type {g : α → Slot} (hs : PTime e s) (hg : PTime e g) :
    PTime e fun a => (g a).type (s a) :=
  PTime.app (fun _ (x : Bool × Slot) => x.2.type x.1) _ (.const _) (hs.pair hg)
@[ptime] theorem Lane.ptime_frame (h : PTime e l) : PTime e fun a => (l a).frame := by
  unfold Lane.frame
  ptimes
@[ptime] theorem Lane.ptime_sort (hs : PTime e s) (h : PTime e l) : PTime e fun a => (l a).sort (s a) := by
  unfold Lane.sort
  ptimes
@[ptime] theorem Lane.ptime_helper (hs : PTime e s) (h : PTime e l) (hs' : PTime e s') :
    PTime e fun a => (l a).helper (s a) (s' a) := by
  unfold Lane.helper
  ptimes

@[ptime] theorem Spc.ptime_S : PTime e fun a => (.S : Spc (p a)) := PTree.const _
@[ptime] theorem Spc.ptime_P : PTime e fun a => (.P : Spc (p a)) := PTree.const _
@[ptime] theorem Spc.ptime_L {l : ∀ a, Lane (p a)} (h0 : PTime e l) :
    PTime e fun a => (.L (l a) : Spc (p a)) := .tagged 2 h0
@[ptime] theorem Spc.ptime_C {l : ∀ a, Lane (p a)} (h0 : PTime e l) :
    PTime e fun a => (.C (l a) : Spc (p a)) := .tagged 3 h0
@[ptime] theorem Spc.ptime_B {l : ∀ a, Lane (p a)} (h0 : PTime e l) :
    PTime e fun a => (.B (l a) : Spc (p a)) := .tagged 4 h0
@[ptime] theorem Spc.ptime_Q {l : ∀ a, Lane (p a)} {s : α → Bool} (h0 : PTime e l) (h1 : PTime e s) :
    PTime e fun a => (.Q (l a) (s a) : Spc (p a)) := .tagged 5 (h0.pair h1)
@[ptime] theorem Spc.ptime_H {g : α → Frame} (h0 : PTime e g) :
    PTime e fun a => (.H (g a) : Spc (p a)) := .tagged 6 h0
@[ptime] theorem Spc.ptime_M {g : α → Frame} (h0 : PTime e g) :
    PTime e fun a => (.M (g a) : Spc (p a)) := .tagged 7 h0

/-- A function of the symbol of a space is computed in polynomial time if it is so for each of the eight letters. -/
theorem Spc.ptimeCases {y : ∀ a, Spc (p a)} {f : ∀ a, Spc (p a) → β a} (hy : PTime e y)
    (h0 : PTime (sub e fun a => y a = .S) fun p => f p.1 .S)
    (h1 : PTime (sub e fun a => y a = .P) fun p => f p.1 .P)
    (h2 : PTime (sub (ext e fun a => Lane (p a)) fun p => y p.1 = .L p.2) fun p => f p.1.1 (.L p.1.2))
    (h3 : PTime (sub (ext e fun a => Lane (p a)) fun p => y p.1 = .C p.2) fun p => f p.1.1 (.C p.1.2))
    (h4 : PTime (sub (ext e fun a => Lane (p a)) fun p => y p.1 = .B p.2) fun p => f p.1.1 (.B p.1.2))
    (h5 : PTime (sub (ext e fun a => Lane (p a) × Bool) fun p => y p.1 = .Q p.2.1 p.2.2)
      fun p => f p.1.1 (.Q p.1.2.1 p.1.2.2))
    (h6 : PTime (sub (ext e fun _ => Frame) fun p => y p.1 = .H p.2) fun p => f p.1.1 (.H p.1.2))
    (h7 : PTime (sub (ext e fun _ => Frame) fun p => y p.1 = .M p.2) fun p => f p.1.1 (.M p.1.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step₀ hy h0 (by tags) <| .step₀ hy h1 (by tags) <| .step hy h2 (by tags) <|
    .step hy h3 (by tags) <| .step hy h4 (by tags) <| .step hy h5 (by tags) <|
    .step hy h6 (by tags) <| .step hy h7 (by tags) <| .stop (by tags)) (by tags)

/-- A function of one of the four spaces of a noise factor is computed in polynomial time if it is so for each. -/
theorem Sym.ptime_cases {f : ∀ a, Sym → β a} (hV : PTime e V) (h : ∀ V, PTime e fun a => f a V) :
    PTime e fun a => f a (V a) := .app f V (.pi_const h) hV
@[ptime] theorem Sym.ptime_spc (h : PTime e l) (hV : PTime e V) : PTime e fun a => (V a).spc (l a) :=
  Sym.ptime_cases (f := fun a => Sym.spc (l a)) hV fun V => by cases V <;> unfold Sym.spc <;> ptime
end Plane

/-! ## Carriers, names, cofactor indices, factor contents and helper names -/

variable {y : ∀ a, Name (p a) (Nd a) (C a)} {d : ∀ a, Leg (p a) (Nd a) (C a)} {c : ∀ a, LCont (p a) (Nd a) (C a)}
  {v : ∀ a, HName (p a) (Nd a) (C a)} {u : ∀ a, HelperIndex (p a) (Nd a) (C a)}

@[ptime] theorem Cont.ptime_state {Y : ∀ a, Triple (Atom (p a) (Nd a) (C a))} (h0 : PTime e Y) :
    PTime e fun a => (.state (Y a) : Cont (p a) (Nd a) (C a)) := .tagged 0 h0
@[ptime] theorem Cont.ptime_win {x : ∀ a, Grid (p a) (Nd a) (C a)} (h0 : PTime e x) :
    PTime e fun a => (.win (x a) : Cont (p a) (Nd a) (C a)) := .tagged 1 h0

/-- A function of a carrier is computed in polynomial time if it is so for states and for grids. -/
theorem Cont.ptimeCases {y : ∀ a, Cont (p a) (Nd a) (C a)} {f : ∀ a, Cont (p a) (Nd a) (C a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Triple (Atom (p a) (Nd a) (C a))) fun p => y p.1 = .state p.2)
      fun p => f p.1.1 (.state p.1.2))
    (h1 : PTime (sub (ext e fun a => Grid (p a) (Nd a) (C a)) fun p => y p.1 = .win p.2)
      fun p => f p.1.1 (.win p.1.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .stop (by tags)) (by tags)
@[ptime] theorem Cont.ptime_prestate {x : ∀ a, Cont (p a) (Nd a) (C a)} {θ : ∀ a, Finset (Atom (p a) (Nd a) (C a))}
    (h : PTime e x) (hθ : PTime e θ) : PTime e fun a => (x a).prestate (θ a) := by
  unfold Cont.prestate
  ptimes

@[ptime] theorem Name.ptime_plane (h : PTime e y) : PTime e fun a => (y a).plane := PTree.fst h
@[ptime] theorem Name.ptime_x (h : PTime e y) : PTime e fun a => (y a).x := (PTree.snd h).fst
@[ptime] theorem Name.ptime_j (h : PTime e y) : PTime e fun a => (y a).j := (PTree.snd h).snd
@[ptime] theorem Name.ptime_mk {x0 : ∀ a, Plane (p a)} {x1 : ∀ a, Cont (p a) (Nd a) (C a)} {x2 : α → ℕ}
    (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a⟩ : Name (p a) (Nd a) (C a)) := h0.pair (h1.pair h2)

@[ptime] theorem Leg.ptime_y (h : PTime e d) : PTime e fun a => (d a).y := PTree.fst h
@[ptime] theorem Leg.ptime_a (h : PTime e d) : PTime e fun a => (d a).a := (PTree.snd h).fst
@[ptime] theorem Leg.ptime_K (h : PTime e d) : PTime e fun a => (d a).K := (PTree.snd h).snd.fst
@[ptime] theorem Leg.ptime_ϑ (h : PTime e d) : PTime e fun a => (d a).ϑ := (PTree.snd h).snd.snd
@[ptime] theorem Leg.ptime_mk {x0 : ∀ a, Name (p a) (Nd a) (C a)} {x1 : α → Bool}
    {x2 : ∀ a, Finset (Lit (Nd a) (C a))} {x3 : ∀ a, Grid (p a) (Nd a) (C a)} (h0 : PTime e x0) (h1 : PTime e x1)
    (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a⟩ : Leg (p a) (Nd a) (C a)) := h0.pair (h1.pair (h2.pair h3))
@[ptime] theorem Leg.ptime_lane (h : PTime e d) : PTime e fun a => (d a).lane := by
  unfold Leg.lane
  ptimes
@[ptime] theorem Leg.ptime_taggedState (h : PTime e d) : PTime e fun a => (d a).taggedState := by
  unfold Leg.taggedState
  ptimes

@[ptime] theorem LCont.ptime_d (h : PTime e c) : PTime e fun a => (c a).d := PTree.fst h
@[ptime] theorem LCont.ptime_ς (h : PTime e c) : PTime e fun a => (c a).ς := PTree.snd h
@[ptime] theorem LCont.ptime_mk {x0 : ∀ a, Leg (p a) (Nd a) (C a)} {x1 : ∀ a, Opt (C a) (Atom (p a) (Nd a) (C a))}
    (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (⟨x0 a, x1 a⟩ : LCont (p a) (Nd a) (C a)) := h0.pair h1
@[ptime] theorem LCont.ptime_lane (h : PTime e c) : PTime e fun a => (c a).lane := Leg.ptime_lane (LCont.ptime_d h)

@[ptime] theorem HName.ptime_c (h : PTime e v) : PTime e fun a => (v a).c := PTree.fst h
@[ptime] theorem HName.ptime_t (h : PTime e v) : PTime e fun a => (v a).t := (PTree.snd h).fst
@[ptime] theorem HName.ptime_e (h : PTime e v) : PTime e fun a => (v a).e := (PTree.snd h).snd.fst
@[ptime] theorem HName.ptime_mk {x0 : ∀ a, LCont (p a) (Nd a) (C a)} {x1 : ∀ a, HTag (C a) (Atom (p a) (Nd a) (C a))}
    {x2 : α → Bool} {x3 : α → ℕ} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a⟩ : HName (p a) (Nd a) (C a)) := h0.pair (h1.pair (h2.pair h3))
@[ptime] theorem HName.ptime_lane (h : PTime e v) : PTime e fun a => (v a).lane := LCont.ptime_lane (HName.ptime_c h)
@[ptime] theorem HName.ptime_helper (hs : PTime e s) (h : PTime e v) : PTime e fun a => (v a).helper (s a) := by
  unfold HName.helper
  ptimes
@[ptime] theorem HName.ptime_frame (hs : PTime e s) (h : PTime e v) : PTime e fun a => (v a).frame (s a) := by
  unfold HName.frame
  ptimes

@[ptime] theorem HelperIndex.ptime_toHName (h : PTime e u) : PTime e fun a => (u a).toHName := PTree.fst h
@[ptime] theorem HelperIndex.ptime_lam (h : PTime e u) : PTime e fun a => (u a).lam := PTree.snd h
@[ptime] theorem HelperIndex.ptime_mk {x0 : ∀ a, HName (p a) (Nd a) (C a)} {x1 : ∀ a, Finset (Atom (p a) (Nd a) (C a))}
    (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (⟨x0 a, x1 a⟩ : HelperIndex (p a) (Nd a) (C a)) := h0.pair h1

/-! ## Window indices -/

@[ptime] theorem WIdx.ptime_atom {b : ∀ a, Atom (p a) (Nd a) (C a)} (h0 : PTime e b) :
    PTime e fun a => (.atom (b a) : WIdx (p a) (Nd a) (C a)) := .tagged 0 h0
@[ptime] theorem WIdx.ptime_set {θ : ∀ a, Finset (Atom (p a) (Nd a) (C a))} (h0 : PTime e θ) :
    PTime e fun a => (.set (θ a) : WIdx (p a) (Nd a) (C a)) := .tagged 1 h0
@[ptime] theorem WIdx.ptime_base {θ : ∀ a, Finset (Atom (p a) (Nd a) (C a))} (h0 : PTime e θ) :
    PTime e fun a => (.base (θ a) : WIdx (p a) (Nd a) (C a)) := .tagged 2 h0
@[ptime] theorem WIdx.ptime_leg {d : ∀ a, Leg (p a) (Nd a) (C a)} (h0 : PTime e d) :
    PTime e fun a => (.leg (d a) : WIdx (p a) (Nd a) (C a)) := .tagged 3 h0
@[ptime] theorem WIdx.ptime_cont {c : ∀ a, LCont (p a) (Nd a) (C a)} (h0 : PTime e c) :
    PTime e fun a => (.cont (c a) : WIdx (p a) (Nd a) (C a)) := .tagged 4 h0
@[ptime] theorem WIdx.ptime_helper {s : α → Bool} {v : ∀ a, HelperIndex (p a) (Nd a) (C a)} (h0 : PTime e s)
    (h1 : PTime e v) :
    PTime e fun a => (.helper (s a) (v a) : WIdx (p a) (Nd a) (C a)) := .tagged 5 (h0.pair h1)

/-- A function of a window index is computed in polynomial time if it is so in each of the six cases. -/
theorem WIdx.ptimeCases {y : ∀ a, WIdx (p a) (Nd a) (C a)} {f : ∀ a, WIdx (p a) (Nd a) (C a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Atom (p a) (Nd a) (C a)) fun p => y p.1 = .atom p.2)
      fun p => f p.1.1 (.atom p.1.2))
    (h1 : PTime (sub (ext e fun a => Finset (Atom (p a) (Nd a) (C a))) fun p => y p.1 = .set p.2)
      fun p => f p.1.1 (.set p.1.2))
    (h2 : PTime (sub (ext e fun a => Finset (Atom (p a) (Nd a) (C a))) fun p => y p.1 = .base p.2)
      fun p => f p.1.1 (.base p.1.2))
    (h3 : PTime (sub (ext e fun a => Leg (p a) (Nd a) (C a)) fun p => y p.1 = .leg p.2)
      fun p => f p.1.1 (.leg p.1.2))
    (h4 : PTime (sub (ext e fun a => LCont (p a) (Nd a) (C a)) fun p => y p.1 = .cont p.2)
      fun p => f p.1.1 (.cont p.1.2))
    (h5 : PTime (sub (ext e fun a => Bool × HelperIndex (p a) (Nd a) (C a)) fun p => y p.1 = .helper p.2.1 p.2.2)
      fun p => f p.1.1 (.helper p.1.2.1 p.1.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <|
    .step hy h3 (by tags) <| .step hy h4 (by tags) <| .step hy h5 (by tags) <|
    .stop (by tags)) (by tags)

end Pke.IndependentFactors.Noise
