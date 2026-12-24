import ThreeXors.Compression.RunningTime.WindowsOfNoiseSpaces
import ThreeXors.IndependentFactors.RunningTime.ListingSmallSubcubes
import ThreeXors.IndependentFactors.RunningTime.PrescribedCutsAndForests
import ThreeXors.IndependentFactors.RunningTime.RepresentingShiftIndices
import ThreeXors.IndependentFactors.Shifts.Reduction.FinitelyManyCodeOwners
import ThreeXors.IndependentFactors.Shifts.Reduction.RoughValidity

/-! # Settings that can be computed

`USetting` says that a setting of the reduction (Definition 26.8) is computable in polynomial time, as far as indices
and windows depend on it. This file derives what needs no naming: the numbers of the setting, lists of its basic index
sets, the holders with their colors and pools, the wires and edges of the circuit, and the list of all juntas. Most
lists are short because some length is bounded by a constant, which is what `UConst` says. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {T : α → Setting} [∀ a, (T a).IsCoded]

/-- A setting is computable in polynomial time: its two noise designs, its generator family, its codes, its staircase
data and the shape of its circuits. The height and the bounds on term widths are constants. -/
structure USetting (e : α → Unif.Tree) (T : α → Setting) [∀ a, (T a).IsCoded] : Prop where
  /-- The two noise designs. -/
  A : USys e fun a => (T a).A
  B : USys e fun a => (T a).B
  /-- The generator family. -/
  law : UCutLaw e fun a => (T a).law
  /-- The source and the code of each class, and the codes of the renamings and of the bins at the inputs. -/
  srcs : PTime (ext e fun a => (T a).Cl) fun q => (T q.1).src q.2
  codes : PTime (ext e fun a => (T a).Cl) fun q => (T q.1).code q.2
  renCodes : PTime (ext e fun a => Fam (T a).R × ℕ × ℕ × Bool) fun q =>
    (T q.1).renCode q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  shCodes : PTime (ext e fun _ => ℕ) fun q => (T q.1).shCode q.2
  /-- The staircase data of each pass, whose height is a constant. -/
  stairs : UStair (ext e fun _ => ℕ) fun q => (T q.1).stair q.2
  height : ∃ k, ∀ a, (T a).ht = k
  /-- The bounds on open vertices and on term widths depend only on the constants, and are bounded. -/
  bounds : ∃ f : ∀ p : Consts, (ℕ → ℕ) × (ℕ → ℕ) × (Fam p.R → ℕ → ℕ), ∀ a, ((T a).sN, (T a).wB, (T a).wD) = f (T a).p
  bounded : ∃ c, ∀ a, ∃ k, (T a).Bounded k c
  /-- All names can be listed. -/
  chunks : Unif.Listed e fun a => (T a).Chunks
  /-- The number of strings in a renaming is computable, so their length is logarithmic. -/
  words : PTime (ext e fun _ => ℕ) fun q => 2 ^ (T q.1).m q.2
  /-- The order in which a junta reads its bits. -/
  order : PTime (ext e fun a => Finset (T a).V) fun q => BiasedNoise.Shift.listing q.2
  /-- The wires of the two circuits. -/
  wires₀ : Unif.Listed e fun a => (T a).W₀
  wires₁ : Unif.Listed e fun a => (T a).W₁
  /-- The indices of the products of pads. -/
  J : Unif.Listed e fun a => (T a).J
  /-- The depth of the decryption circuits. -/
  E : PTime e fun a => (T a).E
  /-- The hidden bit to be guessed, and the numbers of all hidden bits. -/
  v₀ : PTime e fun a => (T a).v₀
  inp : PTime e fun a => (T a).inp

namespace USetting

variable (h : USetting e T) {i j k : α → ℕ} {f : ∀ a, Fam (T a).R} {c : ∀ a, (T a).Cl} {b : α → Bool}
  {o : ∀ a, Owner (T a).R (T a).Ty} {l : ∀ a, Lit (T a).Nd (T a).C}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USetting e' fun a => T (φ a) :=
  ⟨h.A.pull φ hφ, h.B.pull φ hφ, h.law.pull φ hφ, h.srcs.pull _ (hφ.ext_map _), h.codes.pull _ (hφ.ext_map _),
    h.renCodes.pull _ (hφ.ext_map _), h.shCodes.pull _ (hφ.ext_map _), h.stairs.pull _ (hφ.ext_map _),
    h.height.imp fun _ eq a => eq (φ a), h.bounds.imp fun _ eq a => eq (φ a),
    h.bounded.imp fun _ le a => le (φ a), h.chunks.pull φ hφ,
    h.words.pull _ (hφ.ext_map _), h.order.pull _ (hφ.ext_map _),
    h.wires₀.pull φ hφ, h.wires₁.pull φ hφ, h.J.pull φ hφ, h.E.pull φ hφ,
    h.v₀.pull φ hφ, h.inp.pull φ hφ⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : USetting (ext e ι) fun q => T q.1 := h.pull _ ptree_ext
theorem restrict {P : α → Prop} : USetting (sub e P) fun q => T q.1 := h.pull _ ptree_sub

attribute [ptime] A B law chunks wires₀ wires₁ J E v₀ inp

@[ptime] theorem world : UWorld e fun a => (T a).w := h.A.world
@[ptime] theorem consts : UConsts e fun a => (T a).p := h.world.consts
@[ptime] theorem palette : UPalette e fun a => (T a).L := h.world.palette
@[ptime] theorem sys : USystem e fun a => (T a).σ := h.world.sys

/-- The positions of the hidden bits can be listed. -/
@[ptime] theorem bits : Unif.Listed e fun a => (T a).V := h.inp.listed

/-- The coordinates can be listed. -/
@[ptime] theorem points : Unif.Listed e fun a => (T a).X := h.world.sys.points
@[ptime] theorem lits : Unif.Listed e fun a => Lit (T a).Nd (T a).C := h.world.sys.lit
@[ptime] theorem types : Unif.Listed e fun a => (T a).Ty := h.law.ty
@[ptime] theorem comps : Unif.Listed e fun a => (T a).Cmp := h.law.cmp
@[ptime] theorem src (hc : PTime e c) : PTime e fun a => (T a).src (c a) := h.srcs.subst (f := fun a => (T a).src) hc
@[ptime] theorem code (hc : PTime e c) : PTime e fun a => (T a).code (c a) :=
  h.codes.subst (f := fun a => (T a).code) hc
@[ptime] theorem renCode (hf : PTime e f) (hi : PTime e i) (hj : PTime e j) (hb : PTime e b) :
    PTime e fun a => (T a).renCode (f a) (i a) (j a) (b a) :=
  h.renCodes.pull (fun a => ⟨a, f a, i a, j a, b a⟩) (hf.pair (hi.pair (hj.pair hb))).ptree_ext

/-- The region code that names the bins at the inputs in pass `i`. -/
@[ptime] theorem shCode (hi : PTime e i) : PTime e fun a => (T a).shCode (i a) :=
  h.shCodes.subst (f := fun a => (T a).shCode) hi
@[ptime] theorem stair (hi : PTime e i) : UStair e fun a => (T a).stair (i a) :=
  h.stairs.pull (fun a => ⟨a, i a⟩) hi.ptree_ext

/-! ## Numbers -/

/-- The sheet of the first noise design. -/
@[ptime] theorem me : PTime e fun a => (T a).me := h.A.me
@[ptime] theorem R : PTime e fun a => (T a).R := h.world.consts.R
@[ptime] theorem ht : PTime e fun a => (T a).ht := h.height.elim fun k eq => (PTime.const k).congr eq

/-- The number of strings of full length in the renamings of pass `i` is computable, and hence polynomial. -/
theorem two_pow_m (hi : PTime e i) : PTime e fun a => 2 ^ (T a).m (i a) :=
  h.words.subst (f := fun a i => 2 ^ (T a).m i) hi
@[ptime] theorem m (hi : PTime e i) : PTime e fun a => (T a).m (i a) :=
  (PTime.log (.const 2) (h.two_pow_m hi)).congr fun _ => by simp
@[ptime] theorem d₀ : PTime e fun a => (T a).d₀ := h.world.consts.ptime_of_consts (·.R - 1)
@[ptime] theorem L₀ : PTime e fun a => (T a).L₀ := h.E.succ.addNat h.d₀
@[ptime] theorem depth : PTime e fun a => (T a).depth := h.world.consts.ptime_of_consts (2 * ·.R + 1)
@[ptime] theorem t : PTime e fun a => (T a).t := h.world.consts.ptime_of_consts fun p => 2 ^ (p.R + 3)

/-- A number that is bounded in terms of the constants of the setting is bounded by an absolute constant. -/
theorem low (g : Consts → ℕ) (le : ∀ a, i a ≤ g (T a).p) : UConst e i :=
  (h.world.consts.exists_le g).imp fun _ le' a => (le a).trans (le' a)

/-- A number that depends only on the constants, a track and a pass takes finitely many values. So it is computable and
bounded by a constant. -/
theorem graded {g : ∀ a, Fam (T a).R → ℕ → ℕ} (G : ∀ p : Consts, Fam p.R → ℕ → ℕ) (eq : ∀ a, g a = G (T a).p)
    (hf : PTime e f) (hi : PTime e i) (le : ∀ a, i a ≤ (T a).R + 1) :
    (PTime e fun a => g a (f a) (i a)) ∧ UConst e fun a => g a (f a) (i a) := by
  simp only [eq]
  have key {p : α → Consts} (hp : UConsts e p) {f : ∀ a, Fam (p a).R} (hf : PTime e f) (le : ∀ a, i a ≤ (p a).R + 1) :
      (PTime e fun a => G (p a) (f a) (i a)) ∧ UConst e fun a => G (p a) (f a) (i a) := by
    obtain ⟨p, rfl⟩ := hp
    let F (q : Fam p.R × Fin (p.R + 2)) := G p q.1 q.2
    exact ⟨.app (fun _ => F) (fun a => (f a, ⟨i a, Nat.lt_succ_of_le (le a)⟩)) (.const _) (hf.pair hi), univ.sup F,
      fun a => le_sup (f := F) (mem_univ (f a, ⟨i a, Nat.lt_succ_of_le (le a)⟩))⟩
  exact key h.world.consts hf le

/-- The bound on the number of open vertices in pass `i`. -/
theorem sN (hi : PTime e i) (le : ∀ a, i a ≤ (T a).R + 1) :
    (PTime e fun a => (T a).sN (i a)) ∧ UConst e fun a => (T a).sN (i a) :=
  let ⟨G, eq⟩ := h.bounds
  h.graded (g := fun a _ => (T a).sN) (fun p _ => (G p).1) (fun a => by rw [← eq a]) ptime_inp hi le

/-- The width of the terms β and μ in a header of pass `i`. -/
theorem wB (hi : PTime e i) (le : ∀ a, i a ≤ (T a).R + 1) :
    (PTime e fun a => (T a).wB (i a)) ∧ UConst e fun a => (T a).wB (i a) :=
  let ⟨G, eq⟩ := h.bounds
  h.graded (g := fun a _ => (T a).wB) (fun p _ => (G p).2.1) (fun a => by rw [← eq a]) ptime_inp hi le

/-- The term width of the carrier in a header. -/
theorem wD (hf : PTime e f) (hi : PTime e i) (le : ∀ a, i a ≤ (T a).R + 1) :
    (PTime e fun a => (T a).wD (f a) (i a)) ∧ UConst e fun a => (T a).wD (f a) (i a) :=
  let ⟨G, eq⟩ := h.bounds
  h.graded (fun p => (G p).2.2) (fun a => by rw [← eq a]) hf hi le

/-- The term width of the carrier of a bin. -/
theorem W (hf : PTime e f) (hi : PTime e i) (le : ∀ a, i a ≤ (T a).R + 1) :
    (PTime e fun a => (T a).p.W (f a) (i a)) ∧ UConst e fun a => (T a).p.W (f a) (i a) :=
  h.graded Consts.W (fun _ => rfl) hf hi le

/-- The largest number of open vertices in any pass. -/
@[ptime] theorem s : PTime e fun a => (T a).s := (h.sN h.R fun _ => Nat.le_succ _).1

/-! ## Index types -/

/-- The wires of the decryption circuit can be listed. -/
@[ptime] theorem slotWires : Unif.Listed e fun a => (T a).DecWire := SlotW.listed h.wires₀ h.wires₁ h.t

/-- The assignments to the bits of a junta can be listed. -/
@[ptime] theorem vecs : Unif.Listed e fun a => Fin (T a).t → F2 :=
  .words h.t (h.world.consts.ptime_of_consts fun p => 2 ^ 2 ^ (p.R + 3)).pbound

/-- The short terms that index the left components of a sharing can be listed. -/
@[ptime] theorem shorts : Unif.Listed e fun a => (T a).Short :=
  let ⟨k, le⟩ := h.world.consts.exists_le (·.nC)
  (((UFew.univ h.lits).finsets_const k).of_imp (by ptime) fun a _ hK => ⟨hK.trans (le a), fun _ _ => trivial⟩).listed

/-- The node pairs of the noise factors can be listed. -/
@[ptime] theorem cores : Unif.Listed e fun a => Lane.Cores (T a).w (T a).J := by
  have := h.world.sys.nodes
  have := h.world.sys.depth
  have := h.world.sys.mid
  ptime
@[ptime] theorem nodeSets : Unif.Listed e fun a => (T a).NodeSets := h.law.nodes

/-- The components of the left factors of a renaming can be listed. -/
@[ptime] theorem rComps : Unif.Listed e fun a => RComp (T a) := h.law.comp
@[ptime] theorem topProds (hi : PTime e i) : Unif.Listed e fun a => ((T a).stair (i a)).TopProd (T a).Short :=
  (h.stair hi).topProd h.shorts

/-- The symbols of pass `i` can be listed. -/
@[ptime] theorem idxs (hi : PTime e i) : Unif.Listed e fun a => (T a).SIdx (i a) :=
  (h.stair hi).idx h.height h.shorts h.nodeSets

/-- The shares of pass `i` can be listed. -/
@[ptime] theorem outs (hi : PTime e i) : Unif.Listed e fun a => (T a).PassShare (i a) :=
  (h.stair hi).out h.height h.shorts h.nodeSets

/-- The pieces of a share of pass `i` can be listed. -/
@[ptime] theorem cps (hi : PTime e i) : Unif.Listed e fun a => (T a).PassPiece (i a) := (h.stair hi).comps h.height

/-- The strings along which pass `i` renames vertices can be listed. -/
theorem fewWords (hi : PTime e i) : UFew e fun a (w : List Bool) => w.length ≤ (T a).m (i a) :=
  ((UFew.univ (.const Bool)).lists (h.m hi) ((((h.two_pow_m hi).powConst 2).pbound).of_le fun a => by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by simp) _)).congr (by simp)
@[ptime] theorem steps (hi : PTime e i) : Unif.Listed e fun a => Step ((T a).m (i a)) :=
  ((h.fewWords hi).of_imp (by ptime) fun _ _ => le_of_lt).listed.prod (.const _)

/-- The paths of bounded length in a tree can be listed. -/
theorem fewPaths (hi : PTime e i) (bd : UConst e i) : UFew e fun a (β : (T a).Path) => β.length ≤ i a :=
  let ⟨k, le⟩ := bd
  ((UFew.univ (by ptime)).lists_const k).of_imp (by ptime) fun a _ hβ => ⟨hβ.trans (le a), fun _ _ => trivial⟩

/-! ## Holders of codes -/

/-- The color of a holder. -/
@[ptime] theorem col (ho : PTime e o) : PTime e fun a => (T a).col (o a) := Owner.ptime_holderColor h.R h.s h.ht ho

/-- The pool of a holder is decidable. -/
@[ptime] theorem pdec_inPool (ho : PTime e o) (hl : PTime e l) : PDec e fun a => (T a).InPool (o a) (l a) := by
  unfold Setting.InPool
  ptimes

/-- It is decidable whether a literal shares a source with a holder. -/
@[ptime] theorem pdec_sharesSource (ho : PTime e o) (hl : PTime e l) :
    PDec e fun a => (T a).SharesSource (o a) (l a) := by
  unfold Setting.SharesSource
  ptime

/-- The root classes that occur can be listed, since they lie in a fixed finite set. -/
theorem fewRootClasses : UFew e fun a (r : RC (T a).R) => r.Valid (T a).s (T a).ht := by
  have key {p : α → Consts} (hp : UConsts e p) (N : ℕ) : UFew e fun a (r : RC (p a).R) => r.Valid N N := by
    obtain ⟨p, rfl⟩ := hp
    have : Finite {r : RC p.R // r.Valid N N} := RC.finite_valid p.R N N
    exact .const _
  obtain ⟨k, le⟩ := (h.sN h.R fun _ => Nat.le_succ _).2
  obtain ⟨k', eq⟩ := h.height
  refine (key h.world.consts (k + k')).of_imp (by ptime) fun a r hr => ?_
  have := le a
  have := eq a
  cases r <;> simp only [RC.Valid, Setting.s] at hr ⊢ <;> grind

/-- The colored classes can be listed, since their paths have bounded length. -/
theorem fewClasses : UFew e fun a (c : (T a).Cl) => (T a).col (.cls c) ≠ none := by
  obtain ⟨k, le⟩ := h.world.consts.exists_le (2 * ·.R)
  refine (h.fewRootClasses.prod ((UFew.univ (β := fun a => Role (T a).Ty) (by ptime)).lists_const k)).of_imp (by ptime)
    fun a c hc => ?_
  obtain ⟨valid, short⟩ : c.1.Valid _ _ ∧ c.2.length < c.1.run.length := by
    simpa [Owner.holderColor, classColor] using hc
  exact ⟨valid, (short.le.trans c.1.length_run_le).trans (le a), fun _ _ => trivial⟩

/-- The colored holders can be listed. -/
theorem fewOwners : UFew e fun a o => (T a).col o ≠ none := by
  refine .of_imp (Q := fun a o => (∃ c, (T a).col (.cls c) ≠ none ∧ o = .cls c) ∨ ∃ i, i ≤ (T a).R ∧ (o = .sh i ∨
    o = .stair i ∨ ∃ f, o = .pl f i ∨ ∃ p j, j < (T a).s ∧ o = .ren f i j p))
    (.or (h.fewClasses.image (by ptime)) (by ptime)) (by ptime) ?_
  rintro a (c | ⟨f, i, j, p⟩ | i | i | ⟨f, i⟩) v
  · exact .inl ⟨c, v, rfl⟩
  all_goals simp only [Owner.holderColor, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at v
  · exact .inr ⟨i, v.1, .inr (.inr ⟨f, .inr ⟨p, j, v.2, rfl⟩⟩)⟩
  all_goals simp [v]

/-- It is decidable whether a literal is late for a track, by going through all colored holders. -/
@[ptime] theorem late (hf : PTime e f) (hl : PTime e l) : PDec e fun a => (T a).Late (f a) (l a) :=
  h.fewOwners.bex (by ptime)

/-! ## Roots, wires and juntas -/

/-- The track and level to which induced terms go. -/
@[ptime] theorem below (hf : PTime e f) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => below (f a) (i a) (j a) := by
  unfold Shift.below
  ptimes

/-- It is decidable whether a track and a level form a track-level pair. -/
@[ptime] theorem isStage (hf : PTime e f) (hi : PTime e i) : PDec e fun a => IsStage (f a) (i a) := by
  unfold IsStage
  ptimes
@[ptime] theorem rootCls {r : ∀ a, Root (T a)} (hr : PTime e r) : PTime e fun a => (r a).cls := by
  have height {A : Type} (φ : A → α) := h.height.imp fun _ eq (a : A) => eq (φ a)
  unfold Root.cls
  ptimes [UStair.ptime_originSymbolRole]
  exact height _
@[ptime] theorem nodeCl {ν : ∀ a, Node (T a)} (hν : PTime e ν) : PTime e fun a => (ν a).cl := by
  unfold Node.cl
  ptime
omit h in
@[ptime] theorem itemRoot {x : ∀ a, Shift.Item (T a)} {s : α → F2} (hx : PTime e x) (hs : PTime e s) :
    PTime e fun a => (x a).root (s a) := by
  unfold Item.root
  ptime

/-- The junta that reads one hidden bit. -/
@[ptime] theorem selBit {v : ∀ a, (T a).V} (hv : PTime e v) :
    PTime e fun a => Sel.bit (v a) := by
  classical
  refine PTime.congr (f := fun a => Sel.ofOnes {v a} {fun x => if x = v a then 1 else 0}) (by ptime) fun a =>
    congrArg (Sel.mk _) (funext fun c => ?_)
  by_cases e : c (v a) = 1
  · rw [e, ite_eq_left (mem_singleton.2 (funext fun x => by by_cases hx : x = v a <;> simp [Obf.restrictTo, hx, e]))]
  · rw [F2.ne_one_iff.1 e,
      ite_eq_right fun e' => e (by simpa [Obf.restrictTo] using congrFun (mem_singleton.1 e') (v a))]

/-- The junta of a leaf. -/
@[ptime] theorem leafSel {x : ∀ a, Leaf (T a)} (hx : PTime e x) : PTime e fun a => (x a).sel := by
  unfold Leaf.sel
  ptimes
@[ptime] theorem leafPart {x : ∀ a, Leaf (T a)} (hx : PTime e x) : PTime e fun a => (x a).part := by
  unfold Leaf.part
  ptimes
@[ptime] theorem wireLevel {g : ∀ a, Wire (T a)} (hg : PTime e g) : PTime e fun a => (g a).level := by
  unfold Wire.level
  ptimes
@[ptime] theorem treeWire {x : ∀ a, Shift.Item (T a)} {β : ∀ a, (T a).Path} (hx : PTime e x) (hβ : PTime e β) :
    PTime e fun a => treeWire (x a) (β a) := by
  unfold Shift.treeWire
  ptime
omit h in
@[ptime] theorem wireTree {g : ∀ a, Wire (T a)} (hg : PTime e g) : PTime e fun a => (g a).tree := by
  unfold Wire.tree
  ptimes

/-- It is decidable whether `b` is an assignment to the support of a junta. -/
@[ptime] theorem selCube {s : ∀ a, Sel (T a)} {b : ∀ a, Fin (T a).t → F2} (hs : PTime e s) (hb : PTime e b) :
    PDec e fun a => (s a).Cube (b a) :=
  PDec.congr (p := fun a => ∀ i : Fin (T a).t, #(s a).S ≤ i.1 → b a i = 0) (by ptime) fun _ => by
    simp [Sel.Cube, places]

/-- The tails of an edge. -/
@[ptime] theorem kid {g : ∀ a, Wire (T a)} {d : ∀ a, Edge (T a)} (hg : PTime e g) (hd : PTime e d) (hb : PTime e b) :
    PTime e fun a => (g a).kid (d a) (b a) := by
  refine PTime.congr (f := fun a => match g a, d a with
    | .slot l x n _, .pair w w' => if n = 0 then none else (bif b a then w' else w).map (.slot l x (n - 1))
    | .slot .., _ => none
    | .node i β, d => (Wire.node i β).kid d (b a)
    | .leaf l, d => (Wire.leaf l).kid d (b a)) ?_ fun a => ?_
  · pcases hd <;> pcases <;> (try simp only [Wire.kid]) <;> ptime
  · obtain _ | _ | ⟨_, _, _ | _, _⟩ := g a <;> cases d a <;> rfl

/-- The juntas on at most `i` bits can be listed if `i` is bounded by a constant: go through all supports and all truth
tables. -/
theorem fewJuntas (hi : PTime e i) (bd : UConst e i) : UFew e fun a (s : Sel (T a)) => #s.S ≤ i a ∧ s.Local := by
  classical
  obtain ⟨k, le⟩ := bd
  refine .of_imp (Q := fun a s => ∃ S, (#S ≤ k ∧ ∀ v ∈ S, True) ∧ ∃ A, A ⊆ Obf.cube S ∧ s = .ofOnes S A)
    (((UFew.univ h.bits).finsets_const k).ex' (.image (.subsets_const (k := 2 ^ k)
      (.cube h.weaken.restrict.bits PTime.var.restrict fun q => q.2.1) fun q => ?_) (by ptime))) (by ptime)
    fun a s hs => ⟨s.S, ⟨hs.1.trans (le a), fun _ _ => trivial⟩, s.ones, fun _ hb => (mem_filter.1 hb).2.1 hs.2,
      hs.2.ofOnes_ones.symm⟩
  exact Obf.card_cube.trans_le (Nat.pow_le_pow_right Nat.two_pos q.2.1)

end USetting

end Pke.IndependentFactors.Time
