import Mathlib
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.IndependentFactors.RunningTime.RootCodesAndSupports
import ThreeXors.IndependentFactors.RunningTime.TargetsOfCodes
import Foundations.PolyTime.Calculus.Multiset

/-! # Writing down the objects of the reduction

Before an algorithm can list the objects of Section 26.4, they need encodings as binary trees (`Coded`). Items, formats,
batches, headers and terminals are encoded as the tuples of their fields. Leaves, wires, edges, unknowns and roots are
encoded as the number of a constructor followed by its arguments. A junta needs more care, since its function is defined
on exponentially many vectors: it is encoded by its support and its ones there.

The second half of the file has one routine rule for each constructor, each projection and each case distinction, saying
that it takes polynomial time. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Unif Time Classical

/-- Encodings of all the basic index sets of a setting. -/
class Setting.IsCoded (T : Setting) : Type where
  [nd : Coded T.Nd] [x : Coded T.X] [codes : T.C.IsCoded] [src : Coded T.Src] [ty : Coded T.Ty] [cmp : Coded T.Cmp]
  [stair : ∀ i, (T.stair i).toFall.IsCoded] [v : Coded T.V] [w₀ : Coded T.W₀] [w₁ : Coded T.W₁] [j : Coded T.J]

attribute [instance_reducible, instance] Setting.IsCoded.nd Setting.IsCoded.x Setting.IsCoded.codes Setting.IsCoded.src
  Setting.IsCoded.ty Setting.IsCoded.cmp Setting.IsCoded.stair Setting.IsCoded.v Setting.IsCoded.w₀ Setting.IsCoded.w₁
  Setting.IsCoded.j

/-- The symbols of the sharings of pass `i`. -/
abbrev Setting.SIdx (T : Setting) (i : ℕ) : Type := (T.stair i).OriginSymbol T.ht T.Short T.NodeSets

/-- The shares of pass `i`. -/
abbrev Setting.PassShare (T : Setting) (i : ℕ) : Type := (T.stair i).Out T.ht T.Short T.NodeSets

/-- The pieces of a share of pass `i`. -/
abbrev Setting.PassPiece (T : Setting) (i : ℕ) : Type := (T.stair i).Cp T.ht

section
variable {T : Setting}

/-- The function reads only the bits in its support, as a junta should. -/
def Sel.Local (s : Sel T) : Prop := ∀ c, s.f c = s.f (Obf.restrictTo s.S c)

/-- The truth table of a junta, as the set of the vectors inside its support at which it is 1. A function that is not
local gets all its ones, so that the encoding is injective. -/
noncomputable def Sel.ones (s : Sel T) : Finset T.Vec := {b | (s.Local → b ∈ Obf.cube s.S) ∧ s.f b = 1}

/-- The junta with the support `S` and the truth table `A`. -/
noncomputable def Sel.ofOnes (S : Finset T.V) (A : Finset T.Vec) : Sel T :=
  ⟨S, fun c => if Obf.restrictTo S c ∈ A then 1 else 0⟩

theorem Sel.local_ofOnes (S : Finset T.V) (A : Finset T.Vec) : (ofOnes S A).Local := fun c => by
  have : Obf.restrictTo S (Obf.restrictTo S c) = Obf.restrictTo S c :=
    funext fun v => by by_cases h : v ∈ S <;> simp [Obf.restrictTo, h]
  simp only [ofOnes, this]

/-- A junta is determined by its support and its truth table. -/
theorem Sel.Local.ofOnes_ones {s : Sel T} (h : s.Local) : ofOnes s.S s.ones = s := by
  refine congrArg (Sel.mk s.S) (funext fun c => ?_)
  by_cases e : s.f c = 1 <;> simp [ones, Obf.restrictTo_mem_cube, ← h c, e, F2.ne_one_iff.1]

theorem Sel.ones_ofOnes (S : Finset T.V) (A : Finset T.Vec) :
    (ofOnes S A).ones = A.filter (· ∈ Obf.cube S) := by
  ext b
  have (h : b ∈ Obf.cube S) : Obf.restrictTo S b = b :=
    funext fun v => by by_cases hv : v ∈ S <;> simp [Obf.restrictTo, hv, Obf.mem_cube.1 h v]
  simp only [ones, local_ofOnes, Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  by_cases h : b ∈ Obf.cube S <;> simp [ofOnes, h, this]

variable [T.IsCoded]

noncomputable instance : Coded (Sel T) :=
  .comap (fun s => (s.S, decide s.Local, s.ones)) fun s s' h => by
    obtain ⟨eS, eL, eO⟩ : s.S = s'.S ∧ (s.Local ↔ s'.Local) ∧ s.ones = s'.ones := by simpa using h
    by_cases loc : s.Local
    · rw [← loc.ofOnes_ones, eS, eO, (eL.1 loc).ofOnes_ones]
    · obtain ⟨S, f⟩ := s
      obtain ⟨S', f'⟩ := s'
      congr
      funext c
      have : f c = 1 ↔ f' c = 1 := by simpa [Sel.ones, loc, mt eL.2 loc] using Finset.ext_iff.1 eO c
      revert this
      generalize f c = x, f' c = y
      decide +revert
noncomputable instance : Coded (Item T) :=
  .comap (fun x => (x.y, x.a, x.K, x.sel)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

/-- The encoding of a leaf. -/
noncomputable def Leaf.code : Leaf T → Unif.Tree
  | .tree i β => tagged 0 (enc (i, β))
  | .fin s g x => tagged 1 (enc (s, g, x))
  | .lane c v lam a => tagged 2 (enc (c, v, lam, a))
noncomputable instance : Coded (Leaf T) :=
  ⟨Leaf.code, fun x y => by cases x <;> cases y <;> simp [Leaf.code, enc_injective.eq_iff]⟩

/-- The encoding of a wire. -/
noncomputable def Wire.code : Wire T → Unif.Tree
  | .node i β => tagged 0 (enc (i, β))
  | .leaf l => tagged 1 (enc l)
  | .slot l b e w => tagged 2 (enc (l, b, e, w))
noncomputable instance : Coded (Wire T) :=
  ⟨Wire.code, fun x y => by cases x <;> cases y <;> simp [Wire.code, enc_injective.eq_iff]⟩

/-- The encoding of an edge. -/
noncomputable def Edge.code : Edge T → Unif.Tree
  | .first w => tagged 0 (enc w)
  | .prod ty w w' => tagged 1 (enc (ty, w, w'))
  | .vec b => tagged 2 (enc b)
  | .pair w w' => tagged 3 (enc (w, w'))
noncomputable instance : Coded (Edge T) :=
  ⟨Edge.code, fun x y => by cases x <;> cases y <;> simp [Edge.code, enc_injective.eq_iff]⟩

/-- The encoding of an unknown. -/
noncomputable def Payee.code : Payee T → Unif.Tree
  | .pair g => tagged 0 (enc g)
  | .sel s => tagged 1 (enc s)
noncomputable instance : Coded (Payee T) :=
  ⟨Payee.code, fun x y => by cases x <;> cases y <;> simp [Payee.code, enc_injective.eq_iff]⟩
noncomputable instance : Coded (BatchFormat T) :=
  .comap (fun x => (x.dep, x.depT, x.grade, x.TM, x.TN)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ => by simp
noncomputable instance : Coded (Use T) :=
  .comap (fun x => (x.chain, x.level, x.pass, x.slot, x.id, x.kind)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ => by
    simp
noncomputable instance : Coded (Head T) :=
  .comap (fun x => (x.use, x.pay, x.Y, x.ka, x.be, x.mu)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ => by simp
noncomputable instance : Coded (Final T) :=
  .comap (fun x => (x.chain, x.level, x.pay, x.g, x.x)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ => by simp

mutual

/-- The encoding of a root. It is recursive, because the roots of renamings and normal forms contain vertices under
earlier roots. -/
noncomputable def Root.code : Root T → Unif.Tree
  | .cell l V o => tagged 0 (enc (l, V, o))
  | .real g o => tagged 1 (enc (g, o))
  | .copy h g o => tagged 2 (enc (h, g, o))
  | .shift o => tagged 3 (enc o)
  | .lane v β lam => tagged 4 (enc (v, β, lam))
  | .rek y a K e => tagged 5 (enc (y, a, K, e))
  | .ren u j r β st ty h => tagged 6 (.node (enc u) (.node (enc j) (.node r.code (enc (β, st, ty, h)))))
  | .nrm d N τ Y h => tagged 7 (.node (enc d) (.node (Root.codes N) (enc (τ, Y, h))))
  | .shr u ty y i => tagged 8 (enc (⟨u, ty, y, i⟩ : Σ u : Use T, T.Ty × Tg T × T.SIdx u.pass))
  | .cp u ty y j c =>
    tagged 9 (enc (⟨u, ty, y, j, c⟩ : Σ u : Use T, T.Ty × Tg T × T.PassShare u.pass × T.PassPiece u.pass))

/-- The encoding of a list of vertices. -/
noncomputable def Root.codes : List (Root T × T.Path) → Unif.Tree
  | [] => .nil
  | ν :: N => .node (Root.codeNode ν) (Root.codes N)

/-- The encoding of a vertex, which is a root and a path. -/
noncomputable def Root.codeNode : Root T × T.Path → Unif.Tree
  | (r, β) => .node r.code (enc β)
end

theorem Root.code_inj (x y : Root T) (h : x.code = y.code) : x = y := by
  induction x using Root.rec (motive_2 := fun N => ∀ N', codes (T := T) N = codes N' → N = N')
    (motive_3 := fun ν => ∀ ν', codeNode (T := T) ν = codeNode ν' → ν = ν') generalizing y with
  | shr | cp =>
    cases y <;> first | exact absurd (tagged_inj.1 h).1 (by decide) | cases enc_injective (tagged_inj.1 h).2; rfl
  | nil N h => cases N <;> simp [codes] at h ⊢
  | cons _ _ ih ih' N h =>
    cases N
    exacts [by simp [codes] at h, congrArg₂ _ (ih _ (Unif.Tree.node.inj h).1) (ih' _ (Unif.Tree.node.inj h).2)]
  | mk _ _ ih ν h => cases ν; exact Prod.ext (ih _ (Unif.Tree.node.inj h).1) (enc_injective (Unif.Tree.node.inj h).2)
  | ren _ _ _ _ _ _ _ ih =>
    cases y <;>
      simp only [code, tagged_inj, Unif.Tree.node.injEq, enc_injective.eq_iff, Nat.reduceEqDiff, false_and] at h
    obtain ⟨-, rfl, rfl, e, e'⟩ := h
    cases ih _ e
    cases enc_injective e'
    rfl
  | nrm _ _ _ _ _ ih =>
    cases y <;> simp [code, enc_injective.eq_iff] at h ⊢
    exact ⟨h.1, by simpa [*] using ih _ (by tauto)⟩
  | _ => cases y <;> simp_all [code, enc_injective.eq_iff]
noncomputable instance : Coded (Root T) := ⟨Root.code, Root.code_inj⟩

/-- The root of a normal form is encoded like any other constructor, by its number and its arguments. -/
theorem Root.enc_nrm (d : Head T) (N : List (Node T)) (τ Y h) :
    enc (Root.nrm d N τ Y h) = tagged 7 (enc (d, N, τ, Y, h)) := by
  have : codes N = enc N := by
    induction N with
    | nil => rfl
    | cons ν N ih => cases ν; exact congrArg (Unif.Tree.node _) ih
  exact congrArg (fun t => tagged 7 (.node _ (.node t _))) this

end

/-! ## Constructors, projections and case distinctions -/

variable {α : Type} {e : α → Unif.Tree} {T : α → Setting} [∀ a, (T a).IsCoded] {β : α → Type} [∀ a, Coded (β a)]

/-- The support of a junta. -/
@[ptime] theorem Sel.ptime_S {s : ∀ a, Sel (T a)} (h : PTime e s) : PTime e fun a => (s a).S := PTree.fst h
@[ptime] theorem Sel.pdec_local {s : ∀ a, Sel (T a)} (h : PTime e s) : PDec e fun a => (s a).Local :=
  (PTree.snd h).fst

/-- A junta is computable from its support and its truth table. -/
@[ptime] theorem Sel.ptime_ofOnes {S : ∀ a, Finset (T a).V} {A : ∀ a, Finset (T a).Vec} (hS : PTime e S)
    (hA : PTime e A) : PTime e fun a => Sel.ofOnes (S a) (A a) :=
  PTime.congr (f := fun a => (S a, true, (A a).filter (· ∈ Obf.cube (S a)))) (by ptime [PDec.mem_cube]) fun a =>
    Prod.ext rfl (by simp [Sel.ones_ofOnes, Sel.local_ofOnes])

@[ptime] theorem Item.ptime_mk {x0 : ∀ a, (T a).ProductName} {x1 : α → Bool} {x2 : ∀ a, (T a).LitSet}
    {x3 : ∀ a, Sel (T a)} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a⟩ : Item (T a)) := h0.pair (h1.pair (h2.pair h3))
@[ptime] theorem Item.ptime_y {y : ∀ a, Item (T a)} (h : PTime e y) : PTime e fun a => (y a).y := PTree.fst h
@[ptime] theorem Item.ptime_a {y : ∀ a, Item (T a)} (h : PTime e y) : PTime e fun a => (y a).a := (PTree.snd h).fst
@[ptime] theorem Item.ptime_K {y : ∀ a, Item (T a)} (h : PTime e y) : PTime e fun a => (y a).K := (PTree.snd h).snd.fst
@[ptime] theorem Item.ptime_sel {y : ∀ a, Item (T a)} (h : PTime e y) : PTime e fun a => (y a).sel :=
  (PTree.snd h).snd.snd

@[ptime] theorem Leaf.ptime_tree {x0 : ∀ a, Item (T a)} {x1 : ∀ a, (T a).Path} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.tree (x0 a) (x1 a) : Leaf (T a)) := .tagged 0 (h0.pair h1)
@[ptime] theorem Leaf.ptime_fin {x0 : ∀ a, Sel (T a)} {x1 : α → Frame} {x2 : ∀ a, (T a).GridOf} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (.fin (x0 a) (x1 a) (x2 a) : Leaf (T a)) := .tagged 1 (h0.pair (h1.pair h2))
@[ptime] theorem Leaf.ptime_lane {x0 : ∀ a, LCont (T a).p (T a).Nd (T a).C} {x1 : ∀ a, (T a).V}
    {x2 : ∀ a, Lane.Cores (T a).w (T a).J} {x3 : α → Bool} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2)
    (h3 : PTime e x3) :
    PTime e fun a => (.lane (x0 a) (x1 a) (x2 a) (x3 a) : Leaf (T a)) := .tagged 2 (h0.pair (h1.pair (h2.pair h3)))

/-- A function of a computable leaf is computable if it is so in the case of each constructor. -/
theorem Leaf.ptimeCases {y : ∀ a, Leaf (T a)} {f : ∀ a, Leaf (T a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Item (T a) × (T a).Path) fun p => y p.1 = .tree p.2.1 p.2.2)
      fun p => f p.1.1 (.tree p.1.2.1 p.1.2.2))
    (h1 : PTime (sub (ext e fun a => Sel (T a) × Frame × (T a).GridOf) fun p => y p.1 = .fin p.2.1 p.2.2.1 p.2.2.2)
      fun p => f p.1.1 (.fin p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h2 : PTime (sub (ext e fun a => LCont (T a).p (T a).Nd (T a).C × (T a).V × Lane.Cores (T a).w (T a).J × Bool)
      fun p => y p.1 = .lane p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.lane p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <| .stop (by tags)) (by tags)

@[ptime] theorem Wire.ptime_node {x0 : ∀ a, Item (T a)} {x1 : ∀ a, (T a).Path} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.node (x0 a) (x1 a) : Wire (T a)) := .tagged 0 (h0.pair h1)
@[ptime] theorem Wire.ptime_leaf {x0 : ∀ a, Leaf (T a)} (h0 : PTime e x0) :
    PTime e fun a => (.leaf (x0 a) : Wire (T a)) := .tagged 1 h0
@[ptime] theorem Wire.ptime_slot {x0 : ∀ a, Leaf (T a)} {x1 : ∀ a, Fin (T a).t → F2} {x2 : α → ℕ}
    {x3 : ∀ a, (T a).DecWire} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (.slot (x0 a) (x1 a) (x2 a) (x3 a) : Wire (T a)) := .tagged 2 (h0.pair (h1.pair (h2.pair h3)))

/-- A function of a computable wire is computable if it is so in the case of each constructor. -/
theorem Wire.ptimeCases {y : ∀ a, Wire (T a)} {f : ∀ a, Wire (T a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Item (T a) × (T a).Path) fun p => y p.1 = .node p.2.1 p.2.2)
      fun p => f p.1.1 (.node p.1.2.1 p.1.2.2))
    (h1 : PTime (sub (ext e fun a => Leaf (T a)) fun p => y p.1 = .leaf p.2) fun p => f p.1.1 (.leaf p.1.2))
    (h2 : PTime (sub (ext e fun a => Leaf (T a) × (Fin (T a).t → F2) × ℕ × (T a).DecWire)
      fun p => y p.1 = .slot p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.slot p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <| .stop (by tags)) (by tags)

@[ptime] theorem Edge.ptime_first {x0 : ∀ a, (T a).Cmp} (h0 : PTime e x0) :
    PTime e fun a => (.first (x0 a) : Edge (T a)) := .tagged 0 h0
@[ptime] theorem Edge.ptime_prod {x0 : ∀ a, (T a).Ty} {x1 : ∀ a, (T a).Cmp} {x2 : ∀ a, (T a).Cmp} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (.prod (x0 a) (x1 a) (x2 a) : Edge (T a)) := .tagged 1 (h0.pair (h1.pair h2))
@[ptime] theorem Edge.ptime_vec {x0 : ∀ a, Fin (T a).t → F2} (h0 : PTime e x0) :
    PTime e fun a => (.vec (x0 a) : Edge (T a)) := .tagged 2 h0
@[ptime] theorem Edge.ptime_pair {x0 : ∀ a, Option (T a).DecWire} {x1 : ∀ a, Option (T a).DecWire} (h0 : PTime e x0)
    (h1 : PTime e x1) :
    PTime e fun a => (.pair (x0 a) (x1 a) : Edge (T a)) := .tagged 3 (h0.pair h1)

/-- A function of a computable edge is computable if it is so in the case of each constructor. -/
theorem Edge.ptimeCases {y : ∀ a, Edge (T a)} {f : ∀ a, Edge (T a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => (T a).Cmp) fun p => y p.1 = .first p.2) fun p => f p.1.1 (.first p.1.2))
    (h1 : PTime (sub (ext e fun a => (T a).Ty × (T a).Cmp × (T a).Cmp) fun p => y p.1 = .prod p.2.1 p.2.2.1 p.2.2.2)
      fun p => f p.1.1 (.prod p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h2 : PTime (sub (ext e fun a => Fin (T a).t → F2) fun p => y p.1 = .vec p.2) fun p => f p.1.1 (.vec p.1.2))
    (h3 : PTime (sub (ext e fun a => Option (T a).DecWire × Option (T a).DecWire) fun p => y p.1 = .pair p.2.1 p.2.2)
      fun p => f p.1.1 (.pair p.1.2.1 p.1.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <| .step hy h3 (by tags) <| .stop
      (by tags)) (by tags)

@[ptime] theorem Payee.ptime_pair {x0 : ∀ a, Bool → Option (Wire (T a))} (h0 : PTime e x0) :
    PTime e fun a => (.pair (x0 a) : Payee (T a)) := .tagged 0 h0
@[ptime] theorem Payee.ptime_sel {x0 : ∀ a, Sel (T a)} (h0 : PTime e x0) :
    PTime e fun a => (.sel (x0 a) : Payee (T a)) := .tagged 1 h0

/-- A function of a computable unknown is computable if it is so for pairs of wires and for juntas. -/
theorem Payee.ptimeCases {y : ∀ a, Payee (T a)} {f : ∀ a, Payee (T a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Bool → Option (Wire (T a))) fun p => y p.1 = .pair p.2)
      fun p => f p.1.1 (.pair p.1.2))
    (h1 : PTime (sub (ext e fun a => Sel (T a)) fun p => y p.1 = .sel p.2) fun p => f p.1.1 (.sel p.1.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .stop (by tags)) (by tags)

@[ptime] theorem BatchFormat.ptime_mk {x0 : ∀ a, (T a).p.Ix → ℕ} {x1 : ∀ a, (T a).p.Ix → ℕ} {x2 : α → ℕ}
    {x3 : ∀ a, Multiset (T a).Cl} {x4 : ∀ a, List (T a).Cl} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2)
    (h3 : PTime e x3) (h4 : PTime e x4) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a, x4 a⟩ : BatchFormat (T a)) := h0.pair (h1.pair (h2.pair (h3.pair h4)))
@[ptime] theorem BatchFormat.ptime_dep {y : ∀ a, BatchFormat (T a)} (h : PTime e y) : PTime e fun a => (y a).dep :=
  PTree.fst h
@[ptime] theorem BatchFormat.ptime_depT {y : ∀ a, BatchFormat (T a)} (h : PTime e y) : PTime e fun a => (y a).depT :=
  (PTree.snd h).fst
@[ptime] theorem BatchFormat.ptime_grade {y : ∀ a, BatchFormat (T a)} (h : PTime e y) : PTime e fun a => (y a).grade :=
  (PTree.snd h).snd.fst
@[ptime] theorem BatchFormat.ptime_TM {y : ∀ a, BatchFormat (T a)} (h : PTime e y) : PTime e fun a => (y a).TM :=
  (PTree.snd h).snd.snd.fst
@[ptime] theorem BatchFormat.ptime_TN {y : ∀ a, BatchFormat (T a)} (h : PTime e y) : PTime e fun a => (y a).TN :=
  (PTree.snd h).snd.snd.snd

@[ptime] theorem Use.ptime_mk {x0 : ∀ a, Fam (T a).R} {x1 : α → ℕ} {x2 : α → ℕ} {x3 : α → Slot} {x4 : α → ℕ}
    {x5 : ∀ a, BatchFormat (T a)} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3)
    (h4 : PTime e x4) (h5 : PTime e x5) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a, x4 a, x5 a⟩ : Use (T a)) :=
  h0.pair (h1.pair (h2.pair (h3.pair (h4.pair h5))))
@[ptime] theorem Use.ptime_chain {y : ∀ a, Use (T a)} (h : PTime e y) : PTime e fun a => (y a).chain := PTree.fst h
@[ptime] theorem Use.ptime_level {y : ∀ a, Use (T a)} (h : PTime e y) : PTime e fun a => (y a).level :=
  (PTree.snd h).fst
@[ptime] theorem Use.ptime_pass {y : ∀ a, Use (T a)} (h : PTime e y) : PTime e fun a => (y a).pass :=
  (PTree.snd h).snd.fst
@[ptime] theorem Use.ptime_slot {y : ∀ a, Use (T a)} (h : PTime e y) : PTime e fun a => (y a).slot :=
  (PTree.snd h).snd.snd.fst
@[ptime] theorem Use.ptime_id {y : ∀ a, Use (T a)} (h : PTime e y) : PTime e fun a => (y a).id :=
  (PTree.snd h).snd.snd.snd.fst
@[ptime] theorem Use.ptime_kind {y : ∀ a, Use (T a)} (h : PTime e y) : PTime e fun a => (y a).kind :=
  (PTree.snd h).snd.snd.snd.snd

@[ptime] theorem Head.ptime_mk {x0 : ∀ a, Use (T a)} {x1 : ∀ a, Payee (T a)} {x2 : ∀ a, (T a).Carriers}
    {x3 : ∀ a, (T a).GridOf} {x4 : ∀ a, (T a).LitSet} {x5 : ∀ a, (T a).LitSet} (h0 : PTime e x0) (h1 : PTime e x1)
    (h2 : PTime e x2) (h3 : PTime e x3) (h4 : PTime e x4) (h5 : PTime e x5) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a, x4 a, x5 a⟩ : Head (T a)) :=
  h0.pair (h1.pair (h2.pair (h3.pair (h4.pair h5))))
@[ptime] theorem Head.ptime_use {y : ∀ a, Head (T a)} (h : PTime e y) : PTime e fun a => (y a).use := PTree.fst h
@[ptime] theorem Head.ptime_pay {y : ∀ a, Head (T a)} (h : PTime e y) : PTime e fun a => (y a).pay := (PTree.snd h).fst
@[ptime] theorem Head.ptime_Y {y : ∀ a, Head (T a)} (h : PTime e y) : PTime e fun a => (y a).Y := (PTree.snd h).snd.fst
@[ptime] theorem Head.ptime_ka {y : ∀ a, Head (T a)} (h : PTime e y) : PTime e fun a => (y a).ka :=
  (PTree.snd h).snd.snd.fst
@[ptime] theorem Head.ptime_be {y : ∀ a, Head (T a)} (h : PTime e y) : PTime e fun a => (y a).be :=
  (PTree.snd h).snd.snd.snd.fst
@[ptime] theorem Head.ptime_mu {y : ∀ a, Head (T a)} (h : PTime e y) : PTime e fun a => (y a).mu :=
  (PTree.snd h).snd.snd.snd.snd

@[ptime] theorem Final.ptime_mk {x0 : ∀ a, Fam (T a).R} {x1 : α → ℕ} {x2 : ∀ a, Payee (T a)} {x3 : α → Frame}
    {x4 : ∀ a, (T a).GridOf} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) (h4 : PTime e x4) :
    PTime e fun a => (⟨x0 a, x1 a, x2 a, x3 a, x4 a⟩ : Final (T a)) := h0.pair (h1.pair (h2.pair (h3.pair h4)))
@[ptime] theorem Final.ptime_chain {y : ∀ a, Final (T a)} (h : PTime e y) : PTime e fun a => (y a).chain := PTree.fst h
@[ptime] theorem Final.ptime_level {y : ∀ a, Final (T a)} (h : PTime e y) : PTime e fun a => (y a).level :=
  (PTree.snd h).fst
@[ptime] theorem Final.ptime_pay {y : ∀ a, Final (T a)} (h : PTime e y) : PTime e fun a => (y a).pay :=
  (PTree.snd h).snd.fst
@[ptime] theorem Final.ptime_g {y : ∀ a, Final (T a)} (h : PTime e y) : PTime e fun a => (y a).g :=
  (PTree.snd h).snd.snd.fst
@[ptime] theorem Final.ptime_x {y : ∀ a, Final (T a)} (h : PTime e y) : PTime e fun a => (y a).x :=
  (PTree.snd h).snd.snd.snd

/-- The values tagged with a given number are the values of one constructor. -/
local macro "onto" : tactic => `(tactic| (intro _ y _ h; cases y <;> first
  | exact absurd (tagged_inj.1 h).1 (by decide) | exact ⟨⟨_, _, _, _, _, _, _⟩, rfl⟩ | exact ⟨⟨_, _, _, _, _⟩, rfl⟩
  | exact ⟨⟨_, _, _, _⟩, rfl⟩))

@[ptime] theorem Root.ptime_cell {x0 : ∀ a, Lane (T a).p} {x1 : α → Noise.Sym} {x2 : ∀ a, (T a).Ix} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (.cell (x0 a) (x1 a) (x2 a) : Root (T a)) := .tagged 0 (h0.pair (h1.pair h2))
@[ptime] theorem Root.ptime_real {x0 : α → Frame} {x1 : ∀ a, (T a).Ix} (h0 : PTime e x0) (h1 : PTime e x1) :
    PTime e fun a => (.real (x0 a) (x1 a) : Root (T a)) := .tagged 1 (h0.pair h1)
@[ptime] theorem Root.ptime_copy {x0 : ∀ a, Fam (T a).R} {x1 : α → Frame} {x2 : ∀ a, (T a).Ix} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (.copy (x0 a) (x1 a) (x2 a) : Root (T a)) := .tagged 2 (h0.pair (h1.pair h2))
@[ptime] theorem Root.ptime_shift {x0 : ∀ a, (T a).Ix} (h0 : PTime e x0) :
    PTime e fun a => (.shift (x0 a) : Root (T a)) := .tagged 3 h0
@[ptime] theorem Root.ptime_lane {x0 : ∀ a, HelperIndex (T a).p (T a).Nd (T a).C} {x1 : α → Option F2}
    {x2 : ∀ a, Lane.Cores (T a).w (T a).J} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) :
    PTime e fun a => (.lane (x0 a) (x1 a) (x2 a) : Root (T a)) := .tagged 4 (h0.pair (h1.pair h2))
@[ptime] theorem Root.ptime_rek {x0 : ∀ a, (T a).ProductName} {x1 : α → Bool} {x2 : ∀ a, (T a).LitSet} {x3 : α → F2}
    (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (.rek (x0 a) (x1 a) (x2 a) (x3 a) : Root (T a)) := .tagged 5 (h0.pair (h1.pair (h2.pair h3)))
@[ptime] theorem Root.ptime_ren {x0 : ∀ a, Use (T a)} {x1 : α → ℕ} {x2 : ∀ a, Root (T a)} {x3 : ∀ a, (T a).Path}
    {x4 : ∀ a, Step ((T a).m (x0 a).pass)} {x5 : ∀ a, (T a).Ty} {x6 : ∀ a, RComp (T a)} (h0 : PTime e x0)
    (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) (h4 : PTime e x4) (h5 : PTime e x5) (h6 : PTime e x6) :
    PTime e fun a => (.ren (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a) : Root (T a)) :=
  (PTree.const _).node (PTree.node h0 (h1.pair (h2.pair (h3.pair (h4.pair (h5.pair h6))))))
@[ptime] theorem Root.ptime_nrm {x0 : ∀ a, Head (T a)} {x1 : ∀ a, List (Node (T a))} {x2 : ∀ a, List (Option (T a).Ty)}
    {x3 : ∀ a, (T a).Carriers} {x4 : ∀ a, List ((T a).LitSet × RComp (T a))} (h0 : PTime e x0) (h1 : PTime e x1)
    (h2 : PTime e x2) (h3 : PTime e x3) (h4 : PTime e x4) :
    PTime e fun a => (.nrm (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) : Root (T a)) :=
  PTree.congr (PTime.tagged 7 (h0.pair (h1.pair (h2.pair (h3.pair h4))))) fun _ => Root.enc_nrm ..
@[ptime] theorem Root.ptime_shr {x0 : ∀ a, Use (T a)} {x1 : ∀ a, (T a).Ty} {x2 : ∀ a, Tg (T a)}
    {x3 : ∀ a, (T a).SIdx (x0 a).pass} (h0 : PTime e x0) (h1 : PTime e x1) (h2 : PTime e x2) (h3 : PTime e x3) :
    PTime e fun a => (.shr (x0 a) (x1 a) (x2 a) (x3 a) : Root (T a)) :=
  (PTree.const _).node (PTree.node h0 (h1.pair (h2.pair h3)))
@[ptime] theorem Root.ptime_cp {x0 : ∀ a, Use (T a)} {x1 : ∀ a, (T a).Ty} {x2 : ∀ a, Tg (T a)}
    {x3 : ∀ a, (T a).PassShare (x0 a).pass} {x4 : ∀ a, (T a).PassPiece (x0 a).pass} (h0 : PTime e x0) (h1 : PTime e x1)
    (h2 : PTime e x2) (h3 : PTime e x3) (h4 : PTime e x4) :
    PTime e fun a => (.cp (x0 a) (x1 a) (x2 a) (x3 a) (x4 a) : Root (T a)) :=
  (PTree.const _).node (PTree.node h0 (h1.pair (h2.pair (h3.pair h4))))

/-- A function of a computable root is computable if it is so in the case of each constructor. -/
theorem Root.ptimeCases {y : ∀ a, Root (T a)} {f : ∀ a, Root (T a) → β a} (hy : PTime e y)
    (h0 : PTime (sub (ext e fun a => Lane (T a).p × Noise.Sym × (T a).Ix) fun p => y p.1 = .cell p.2.1 p.2.2.1 p.2.2.2)
      fun p => f p.1.1 (.cell p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h1 : PTime (sub (ext e fun a => Frame × (T a).Ix) fun p => y p.1 = .real p.2.1 p.2.2)
      fun p => f p.1.1 (.real p.1.2.1 p.1.2.2))
    (h2 : PTime (sub (ext e fun a => Fam (T a).R × Frame × (T a).Ix) fun p => y p.1 = .copy p.2.1 p.2.2.1 p.2.2.2)
      fun p => f p.1.1 (.copy p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h3 : PTime (sub (ext e fun a => (T a).Ix) fun p => y p.1 = .shift p.2) fun p => f p.1.1 (.shift p.1.2))
    (h4 : PTime (sub (ext e fun a => HelperIndex (T a).p (T a).Nd (T a).C × Option F2 × Lane.Cores (T a).w (T a).J)
      fun p => y p.1 = .lane p.2.1 p.2.2.1 p.2.2.2) fun p => f p.1.1 (.lane p.1.2.1 p.1.2.2.1 p.1.2.2.2))
    (h5 : PTime (sub (ext e fun a => (T a).ProductName × Bool × (T a).LitSet × F2)
      fun p => y p.1 = .rek p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.rek p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2))
    (h6 : PTime (sub (ext e fun a => Σ u : Use (T a),
        ℕ × Root (T a) × (T a).Path × Step ((T a).m u.pass) × (T a).Ty × RComp (T a))
      fun p => y p.1 = .ren p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2)
      fun p => f p.1.1 (.ren p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1
      p.1.2.2.2.2.2.2.2))
    (h7 : PTime (sub (ext e fun a => Head (T a) × List (Node (T a)) × List (Option (T a).Ty) × (T a).Carriers ×
      List ((T a).LitSet × RComp (T a))) fun p => y p.1 = .nrm p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      fun p => f p.1.1 (.nrm p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2))
    (h8 : PTime (sub (ext e fun a => Σ u : Use (T a), (T a).Ty × Tg (T a) × (T a).SIdx u.pass)
      fun p => y p.1 = .shr p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      fun p => f p.1.1 (.shr p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2))
    (h9 : PTime (sub (ext e fun a => Σ u : Use (T a),
        (T a).Ty × Tg (T a) × (T a).PassShare u.pass × (T a).PassPiece u.pass)
      fun p => y p.1 = .cp p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      fun p => f p.1.1 (.cp p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2)) :
    PTime e fun a => f a (y a) :=
  PFrom.all (.step hy h0 (by tags) <| .step hy h1 (by tags) <| .step hy h2 (by tags) <| .step hy h3 (by tags) <|
    .step hy h4 (by tags) <| .step hy h5 (by tags) <| .step hy h6 ⟨fun _ => rfl, by onto⟩ <|
    .step hy h7 ⟨fun _ => Root.enc_nrm .., by onto⟩ <| .step hy h8 ⟨fun _ => rfl, by onto⟩ <|
    .step hy h9 ⟨fun _ => rfl, by onto⟩ <| .stop (by tags)) (by tags)

end Pke.IndependentFactors.Shift
