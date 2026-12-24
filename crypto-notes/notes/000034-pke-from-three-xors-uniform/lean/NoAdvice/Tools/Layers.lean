import NoAdvice.Method.FastTime
import NoAdvice.Tools.ShareTables
import NoAdvice.Tools.SinglePads

/-! # Building a sharing from layers

The proof for circuits compares what a sharing shows with an ideal distribution that nobody has to draw. An algorithm
can always draw it: it runs the sharing on the factors 0. With this remark, layers compose as they do for circuits.
This is Proposition 17.7. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

section Codes
variable {X Cl : Type} [DecidableEq X] [Fintype Cl] {P P' : Pairs X}
instance (σ : Share P') (N : Layer P P') (cls : P.O → Cl) [Coded Cl] [Coded σ.L] : Coded (σ.layer N cls).L :=
  inferInstanceAs (Coded (Cl ⊕ σ.L))
instance (σ : Share P') (N : Layer P P') (cls : P.O → Cl) [Coded N.J] [Coded σ.J] : Coded (σ.layer N cls).J :=
  inferInstanceAs (Coded (N.J ⊕ σ.J))
instance (σ : Share P) {J : Type} [Fintype J] (f : J ≃ σ.J) [Coded σ.L] : Coded (σ.reindex f).L := ‹Coded σ.L›
instance (σ : Share P) {J : Type} [Fintype J] (f : J ≃ σ.J) [Coded J] : Coded (σ.reindex f).J := ‹Coded J›
instance : Coded (Share.trivial P).L := inferInstanceAs (Coded Empty)
instance : Coded (Share.trivial P).J := inferInstanceAs (Coded Empty)
instance [h : P.IsCoded] (l : P.B → Finset X) (r : P.A → Finset X) : (P.flip.shrink l r).IsCoded :=
  { origin := h.origin, left := h.right, right := h.left }
instance [P.IsCoded] (T : PadTree X) [T.IsCoded] (S) : (P.reset T S).IsCoded where
  origin := inferInstanceAs (Coded (P.A × T.Node))
  left := inferInstanceAs (Coded (P.A × T.Node))
  right := inferInstanceAs (Coded {x : (P.A × T.Node) × P.B // P.orgA x.1.1 = P.orgB x.2})
instance (T : PadTree X) (S) : Coded (Layer.reset P T S).J := inferInstanceAs (Coded Empty)
end Codes

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X Cl : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)] {P P' : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded]
  [∀ a, (P' a).IsCoded] {Rel : ∀ a, (P a).Data → (P a).Data → Prop} {Rel' : ∀ a, (P' a).Data → (P' a).Data → Prop}
  {cls : ∀ a, (P a).O → Cl a}

/-- A parameter, together with a choice of sides and valid factors. -/
abbrev withSides (e : α → Unif.Tree) (P : ∀ a, Pairs (X a)) [∀ a, (P a).IsCoded] :=
  sub (ext e fun a => ((P a).O → F2) × (P a).Data) fun p => (P p.1).Valid p.2.2

/-- Any ideal distribution U that does not depend on the factors may be replaced by the products for the factors 0. -/
theorem ShareHides.of_ideal {σ : ∀ a, Share (P a)} [∀ a, Coded (σ a).L] [∀ a, Coded (σ a).J]
    {η : ∀ a, (σ a).Maps (Rel a) 0 1} {Ξ : ∀ a, ((P a).O → F2) → Type} [∀ a b, Finite (Ξ a b)]
    [∀ a b, Nonempty (Ξ a b)] (U : ∀ a b, Ξ a b → (σ a).J → Fin 2 → Table (X a))
    (hZ : Unif.Listed e fun a => X a → F2) (hP : UPairs e P) (hL : Unif.Listed e fun a => (σ a).L)
    (spaces : USpan (ext e fun a => (σ a).L) fun p => (σ p.1).space p.2)
    (h : Secure (withSides e P)
      (fun p => law fun ω => ((η p.1.1).pub ω p.1.2.2, (σ p.1.1).live p.1.2.1 ((η p.1.1).prod ω p.1.2.2)))
      fun p => law fun q : (∀ l, (σ p.1.1).space l) × Ξ p.1.1 p.1.2.1 =>
        (fun l => (q.1 l : Table (X p.1.1)), U p.1.1 p.1.2.1 q.2)) : ShareHides e η := by
  have zero := h.pull (e' := withSides e P)
    (fun p => ⟨⟨p.1.1, p.1.2.1, 0⟩, fun _ => zero_mem _, fun _ => zero_mem _⟩)
    ((ptree_ext.pull _ ptree_sub).node (PTime.pair (by ptime) (by ptime)))
  refine h.trans ((zero.symm.step (fun p (u : ∀ l, (σ p.1.1).space l) y => (fun l => (u l : Table (X p.1.1)), y.2))
    (by unfold withSides; ptime) (by unfold withSides; ptime)).congr (fun p => ?_) fun _ => rfl)
  exact (law_comp_snd (fun _ => law_snd (Ξ := ∀ l, (σ p.1.1).space l) fun ξ => ξ) _).symm

/-- The sharing that shows nothing is secure. -/
theorem secure_trivial : SecureShare e fun a => Share.trivial (P a) := by
  have none {α : Type} {e : α → Unif.Tree} {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, Empty → β a) : PTime e f :=
    .pi_const nofun
  refine ⟨fun a => trivialMaps (P a), fun _ => inferInstanceAs (Coded Unit),
    mk% ⟨Coins.const Unit, ⟨fun _ => [], PTime.nil, fun p => nomatch p.2⟩, none _, none _⟩, .of_eq fun p => ?_⟩
  have : IsEmpty (Share.trivial (P p.1.1)).L := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Share.trivial (P p.1.1)).J := inferInstanceAs (IsEmpty Empty)
  exact ((law_congr fun _ => Subsingleton.elim _ 0).trans (law_const _)).trans
    ((law_congr fun _ => Subsingleton.elim _ 0).trans (law_const _)).symm

section Operations
variable {σ : ∀ a, Share (P a)} {_ : ∀ a, Coded (σ a).L} {_ : ∀ a, Coded (σ a).J}
omit [∀ a, DecidableEq (X a)]

/-- Products that do not depend on the factors at all respect every relation between factors. -/
theorem SecureShare.any (h : SecureShare e σ) : SecureShare e σ Rel :=
  let ⟨η, coded, hη, hides⟩ := h
  ⟨fun a => { η a with prod_congr ω d d' _ := (η a).prod_congr ω d d' trivial }, coded,
    mk% ⟨hη.1, hη.2, hη.3, hη.4⟩, hides⟩

/-- The products may be numbered in another computed way. -/
theorem SecureShare.reindex {J : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] (h : SecureShare e σ Rel)
    (f : ∀ a, J a ≃ (σ a).J) (hf : PTime e fun a j => f a j) : SecureShare e (fun a => (σ a).reindex (f a)) Rel := by
  obtain ⟨η, coded, hη, hides⟩ := h
  have := hf.listed
  have := hf.unlam
  have prods : PTime (ext (ext e fun a => (η a).Ω) fun p => (P p.1).Data)
    fun q j => (η q.1.1).prod q.1.2 q.2 (f q.1.1 j) := by ptime
  exact ⟨fun a => reindexMaps (η a) (f a), coded, mk% ⟨hη.coins, hη.spaces, hη.pubs, prods⟩,
    Secure.map hides fun p y => (y.1, fun j => y.2 (f p.1.1 j))⟩

/-- The left and right factors may be exchanged, and their windows made smaller. -/
theorem SecureShare.turn {l : ∀ a, (P a).B → Finset (X a)} {r : ∀ a, (P a).A → Finset (X a)}
    {σ : ∀ a, Share ((P a).flip.shrink (l a) (r a))} {_ : ∀ a, Coded (σ a).L} {_ : ∀ a, Coded (σ a).J}
    (h : SecureShare e σ fun _ d d' => d.2 = d'.2) (hl : ∀ a j, l a j ⊆ (P a).β j) (hr : ∀ a i, r a i ⊆ (P a).α i) :
    SecureShare e (fun a => turn (σ a)) fun _ d d' => d.1 = d'.1 := by
  obtain ⟨η, coded, hη, hides⟩ := h
  have valid (a d) (hd : (P a).Valid d) : ((P a).flip.shrink (l a) (r a)).Valid d.swap :=
    ⟨fun j => Bl.mono (hd.2 j) (hl a j), fun i => Bl.mono (hd.1 i) (hr a i)⟩
  have swap : PTree (ext (ext e fun a => (η a).Ω) fun p => (P p.1).Data) fun q =>
      ext (ext e fun a => (η a).Ω) (fun p => ((P p.1).flip.shrink (l p.1) (r p.1)).Data) ⟨q.1, q.2.swap⟩ :=
    PTree.self.fst.node (PTree.self.snd.snd.node PTree.self.snd.fst)
  exact ⟨fun a => turnMaps (η a) (valid a), coded, mk% ⟨hη.coins, hη.spaces, hη.pubs.pull _ swap, hη.prods.pull _ swap⟩,
    Secure.pull (e' := withSides e P) hides (fun p => ⟨⟨p.1.1, p.1.2.1, p.1.2.2.swap⟩, valid _ _ p.2⟩)
      (PTree.self.fst.node (PTree.self.snd.fst.node (PTree.self.snd.snd.snd.node PTree.self.snd.snd.fst)))⟩

end Operations

/-- A layer whose tables are computed, and whose aggregates and chosen products look like uniform tables and something
that does not depend on the factors. -/
def SecureLayer (e : α → Unif.Tree) (N : ∀ a, Layer (P a) (P' a)) [∀ a, Coded (N a).J] (cls : ∀ a, (P a).O → Cl a)
    (Rel : ∀ a, (P a).Data → (P a).Data → Prop) (Rel' : ∀ a, (P' a).Data → (P' a).Data → Prop) : Prop :=
  ∃ (ε : α → ℝ) (M : ∀ a, (N a).Maps (cls a) (Rel a) (Rel' a) 0 (ε a)) (_ : ∀ a, Coded (M a).Ω),
    (Coins e fun a => (M a).Ω) ∧
    PTime (ext (ext e fun a => (M a).Ω) fun p => (P p.1).Data) (fun q => (M q.1.1).post q.1.2 q.2) ∧
    PTime (ext (ext e fun a => (M a).Ω) fun p => (P p.1).Data) (fun q => (M q.1.1).inner q.1.2 q.2) ∧
    PTime (ext (ext e fun a => (M a).Ω) fun p => (P p.1).Data) (fun q => (M q.1.1).prod q.1.2 q.2) ∧
    ∃ (Ξ : ∀ a, ((P a).O → F2) → Type) (_ : ∀ a b, Finite (Ξ a b)) (_ : ∀ a b, Nonempty (Ξ a b))
      (U : ∀ a b, Ξ a b → (N a).J → Fin 2 → Table (X a)), Secure (withSides e P)
      (fun p => law fun ω => ((P p.1.1).classSum (cls p.1.1) ((M p.1.1).post ω p.1.2.2),
        (N p.1.1).live p.1.2.1 ((M p.1.1).prod ω p.1.2.2)))
      fun p => law fun q : (∀ c, (P p.1.1).classSpace (cls p.1.1) c) × Ξ p.1.1 p.1.2.1 =>
        (fun c => (q.1 c : Table (X p.1.1)), U p.1.1 p.1.2.1 q.2)

/-- A secure layer and a secure sharing of its inner products give a secure sharing. -/
theorem SecureShare.layer {σ : ∀ a, Share (P' a)} {_ : ∀ a, Coded (σ a).L} {_ : ∀ a, Coded (σ a).J}
    {N : ∀ a, Layer (P a) (P' a)} [∀ a, Coded (N a).J] (h : SecureShare e σ Rel') (hN : SecureLayer e N cls Rel Rel')
    (hZ : Unif.Listed e fun a => X a → F2) (hP : UPairs e P) (hCl : Unif.Listed e Cl) (hcls : PTime e cls)
    (hP' : UPairs e P') (hL : Unif.Listed e fun a => (σ a).L) (org : PTime e fun a => (σ a).org)
    (side : PTime e fun a => (σ a).side) (parent : PTime e fun a => (N a).parent)
    (newOrg : PTime e fun a => (N a).org) (newSide : PTime e fun a => (N a).side) :
    SecureShare e (fun a => (σ a).layer (N a) (cls a)) Rel := by
  obtain ⟨I, _, hI, inner⟩ := h
  obtain ⟨_, M, _, coins, hpost, hinner, hprod, Ξ, _, _, U, outer⟩ := hN
  have := org.listed
  have := newOrg.listed
  have := hI.spaces
  have spaces : USpan (ext e fun a => Cl a ⊕ (σ a).L) fun p => ((σ p.1).layer (N p.1) (cls p.1)).space p.2 :=
    uSpan_sumElim (U := fun a => (P a).classSpace (cls a)) (U' := fun a => (σ a).space)
      (uSpan_fiber (f := fun (p : Σ a, Cl a) i => cls p.1 ((P p.1).orgA i)) (listed_coordinates (by ptime))
        (pbound_points (by ptime)) (by ptime) hP.left.weaken .var) hI.spaces
  refine ⟨fun a => layerMaps (M a) (I a), fun a => inferInstanceAs (Coded ((M a).Ω × (I a).Ω)),
    mk% ⟨coins.prod hI.coins, spaces, ?_, ?_⟩, ShareHides.of_ideal (Ξ := fun a b => Ξ a b × (I a).Ω)
      (fun a b ξ => Sum.elim (U a b ξ.1) ((σ a).live (fun o => b ((N a).parent o)) ((I a).prod ξ.2 0))) hZ hP
      (hCl.sum hL) spaces ?_⟩
  · show PTime (ext (ext e fun a => (M a).Ω × (I a).Ω) fun p => (P p.1).Data)
      fun q => Sum.elim ((P q.1.1).classSum (cls q.1.1) ((M q.1.1).post q.1.2.1 q.2))
        ((I q.1.1).pub q.1.2.2 ((M q.1.1).inner q.1.2.1 q.2))
    unfold Pairs.classSum
    ptime
  · show PTime (ext (ext e fun a => (M a).Ω × (I a).Ω) fun p => (P p.1).Data)
      fun q => Sum.elim ((M q.1.1).prod q.1.2.1 q.2) ((I q.1.1).prod q.1.2.2 ((M q.1.1).inner q.1.2.1 q.2))
    ptime
  unfold withSides at outer ⊢
  -- For fixed coins of the layer, the inner sharing hides the factors that it is handed. Then the layer is replaced.
  have handed := Secure.pull (e' := ext (sub (ext e fun a => ((P a).O → F2) × (P a).Data) fun p => (P p.1).Valid p.2.2)
    fun p => (M p.1.1).Ω) inner fun q =>
      ⟨⟨q.1.1.1, fun o => q.1.1.2.1 ((N q.1.1.1).parent o), (M q.1.1.1).inner q.2 q.1.1.2.2⟩,
        (M _).inner_valid _ _ q.1.2⟩
  have both := Secure.then_pair (e := sub (ext e fun a => ((P a).O → F2) × (P a).Data) fun p => (P p.1).Valid p.2.2)
    _ _ (fun p (ω : (M p.1.1).Ω) (ω' : (I p.1.1).Ω) => ((I p.1.1).pub ω' ((M p.1.1).inner ω p.1.2.2),
      (σ p.1.1).live (fun o => p.1.2.1 ((N p.1.1).parent o)) ((I p.1.1).prod ω' ((M p.1.1).inner ω p.1.2.2))))
    (fun p (q : (∀ l, (σ p.1.1).space l) × (I p.1.1).Ω) => (fun l => (q.1 l : Table (X p.1.1)),
      (σ p.1.1).live (fun o => p.1.2.1 ((N p.1.1).parent o)) ((I p.1.1).prod q.2 0))) outer handed
    (hf := by unfold Pairs.classSum Layer.live; ptime) (hg' := by unfold Share.live; ptime)
  refine (both.map fun _ y => (Sum.elim y.1.1 y.2.1, Sum.elim y.1.2 y.2.2)).congr
    (fun p => law_congr fun ω => Prod.ext rfl (Share.layer_live ..)) fun ⟨⟨a, b, _⟩, _⟩ => ?_
  let f : ((∀ l, ((σ a).layer (N a) (cls a)).space l) × Ξ a b × (I a).Ω) ≃
      ((∀ c, (P a).classSpace (cls a) c) × Ξ a b) × (∀ l, (σ a).space l) × (I a).Ω :=
    ((Equiv.sumPiEquivProdPi _).prodCongr (.refl _)).trans (Equiv.prodProdProdComm _ _ _ _)
  refine Eq.trans ?_ (congrArg (Law.map · _) (law_equiv f _))
  exact law_congr fun p => Prod.ext (funext fun l => by cases l <;> rfl) rfl

/-- The layer that posts each left component under a fresh pad is secure. -/
theorem secure_reset {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {idx : α → ℕ} (pads : PadsOn e T idx)
    (hP : UPairs e P) (hCl : Unif.Listed e Cl) (hcls : PTime e cls) (S : ∀ a, (P a).A → (T a).Node → Finset (X a))
    (hS : PTime (ext e fun a => (P a).A) fun p => S p.1 p.2) :
    SecureLayer e (fun a => Layer.reset (P a) (T a) (S a)) cls (fun _ _ _ => True) fun _ d d' => d.1 = d'.1 := by
  have ⟨hZ, hT, hlen, _, _⟩ := pads
  obtain ⟨Z, p, hp, hides⟩ := pads.single (fun a => (P a).α) S hP.left.unlam hS
  refine ⟨_, fun a => Layer.resetMaps (p a) (cls a),
    fun a => inferInstanceAs (Coded (∀ i, (T a).Key × (T a).mask ((P a).α i))), ?_, ?_, ?_,
    PTime.pi_const (I := Empty) nofun, fun _ _ => Unit, inferInstance, inferInstance, fun _ _ _ => 0, ?_⟩
  · show Coins e fun a => ∀ i, (T a).Key × (T a).mask ((P a).α i)
    ptime
  · show PTime (ext (ext e fun a => ∀ i, (T a).Key × (T a).mask ((P a).α i)) fun ω => (P ω.1).Data)
      fun q i => q.2.1 i + (((q.1.2 i).2 : Table (X q.1.1)) + (p q.1.1).diag i (q.1.2 i).1 () ())
    ptime
  · show PTime (ext (ext e fun a => ∀ i, (T a).Key × (T a).mask ((P a).α i)) fun ω => (P ω.1).Data)
      fun q => (fun x : (P q.1.1).A × (T q.1.1).Node => (p q.1.1).P x.1 (q.1.2 x.1).1 x.2 (),
        fun y : {x : ((P q.1.1).A × (T q.1.1).Node) × (P q.1.1).B // (P q.1.1).orgA x.1.1 = (P q.1.1).orgB x.2} =>
          (p q.1.1).Q y.1.1.1 (q.1.2 y.1.1.1).1 y.1.1.2 () * q.2.2 y.1.2)
    ptime
  have all := Secure.pi (e := e)
    (fun a i (k : (T a).Key × (T a).mask ((P a).α i)) => (k.2 : Table (X a)) + (p a).diag i k.1 () ())
    (fun a i (t : Bl ((P a).α i)) => (t : Table (X a))) hides
  refine ((all.pull (e' := withSides e P) (fun q => q.1.1) PTree.self.fst).map
    (fun q w => ((P q.1.1).classSum (cls q.1.1) fun i => q.1.2.2.1 i + w i, (0 : Empty → Fin 2 → Table (X q.1.1))))
    (by unfold withSides Pairs.classSum; ptime)).congr
    (fun _ => law_congr fun _ => Prod.ext rfl (funext nofun)) fun q => ?_
  exact (law_fst (Ξ := Unit) _).trans (law_comp_congr (Pairs.law_classSum q.2.1).symm fun u => (u, 0))

end NoAdvice
