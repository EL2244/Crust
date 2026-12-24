import NoAdvice.Method.FastTime
import NoAdvice.Tools.GlueTables
import NoAdvice.Tools.Layers

/-! # Several openings, or several sharings, side by side

The class is a part of the parameter, so one algorithm runs the tools of all the classes. This is Lemma 18.1(e). -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X S : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (S a)] [∀ a, Fintype (S a)]

/-- Secure openings of the classes of cells form a secure opening of all the cells. -/
theorem SecureOpen.glue {Cell Name Comp : α → Type} [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)] [∀ a, Coded (Name a)]
    [∀ a, Coded (Comp a)] [∀ a, Fintype (Comp a)] {cls : ∀ a, Cell a → S a}
    {ο : ∀ a s, Open (X a) {κ // cls a κ = s} (Name a)} [∀ a s κ, Coded ((ο a s).Post κ)] [∀ a s, Coded (ο a s).Comp]
    (h : SecureOpen (ext e S) fun s => ο s.1 s.2) (f : ∀ a s, Comp a ≃ (ο a s).Comp)
    (hcls : PTime (ext e Cell) fun κ => cls κ.1 κ.2) (hf : PTime (ext e S) fun s c => f s.1 s.2 c) :
    SecureOpen e fun a => Open.glue (cls a) (ο a) (f a) := by
  obtain ⟨ν, coded, hν, hides⟩ := h
  have one : PTree (ext e Cell) fun κ =>
    ext (ext e S) (fun s => {κ // cls s.1 κ = s.2}) ⟨⟨κ.1, cls κ.1 κ.2⟩, κ.2, rfl⟩ :=
    (ptree_ext.node hcls).node PTree.self.snd
  have two := one.ext_map fun κ => (ν κ.1).Key κ.2
  have pairs := hν.pairs.pull _ (two.ext_map fun k => Name k.1.1.1)
  have names := hf.pull _ (two.ext_map fun k => Name k.1.1.1).fst.fst.fst
  have each := Secure.pull hides _ one
  exact ⟨fun a => glueOpenMaps (f a) fun s => ν ⟨a, s⟩, fun a κ => coded ⟨a, cls a κ⟩ ⟨κ, rfl⟩,
    mk% ⟨hν.coins.pull _ one, hν.values.pull _ two, hν.posts.pull _ two,
      PTime.lam names.listed (pairs.weaken.app _ _ names.unlam)⟩, each⟩

variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {cls : ∀ a, (P a).O → S a}

omit [HasInput α] [∀ a, Fintype (X a)] [∀ a, Fintype (S a)] in
/-- The products of each class are computed. -/
theorem uPairs_class (hP : UPairs e P) (hcls : PTime e cls) :
    UPairs (ext e S) fun s => (P s.1).restrict (cls s.1) s.2 := by
  have lefts : Unif.Listed (ext e S) fun s => {i // cls s.1 ((P s.1).orgA i) = s.2} := by ptime
  have rights : Unif.Listed (ext e S) fun s => {j // cls s.1 ((P s.1).orgB j) = s.2} := by ptime
  have orgA : PTime (ext (ext e S) fun s => {i // cls s.1 ((P s.1).orgA i) = s.2}) fun i => (P i.1.1).orgA i.2 := by
    ptime
  have orgB : PTime (ext (ext e S) fun s => {j // cls s.1 ((P s.1).orgB j) = s.2}) fun j => (P j.1.1).orgB j.2 := by
    ptime
  exact ⟨show Unif.Listed (ext e S) fun s => {o // cls s.1 o = s.2} by ptime,
    PTime.lam lefts orgA, PTime.lam rights orgB,
    show PTime (ext e S) fun s (i : {i // cls s.1 ((P s.1).orgA i) = s.2}) => (P s.1).α i by ptime,
    show PTime (ext e S) fun s (j : {j // cls s.1 ((P s.1).orgB j) = s.2}) => (P s.1).β j by ptime⟩

/-- Secure sharings of the classes of products form a secure sharing of all the products. -/
theorem SecureShare.glue [∀ a, DecidableEq (X a)]
    {σ : ∀ a s, Share ((P a).restrict (cls a) s)} [∀ a s, Coded (σ a s).L] [∀ a s, Coded (σ a s).J]
    (h : SecureShare (ext e S) fun s => σ s.1 s.2) (hZ : Unif.Listed e fun a => X a → F2) (hP : UPairs e P)
    (hS : Unif.Listed e S) (hcls : PTime e cls) (hL : Unif.Listed (ext e S) fun s => (σ s.1 s.2).L)
    (org : PTime (ext e S) fun s => (σ s.1 s.2).org) (side : PTime (ext e S) fun s => (σ s.1 s.2).side) :
    SecureShare e fun a => Share.glue (cls a) (σ a) := by
  obtain ⟨M, _, hM, hides⟩ := h
  have := org.listed
  have := hM.spaces
  have classes := uPairs_class hP hcls
  have spaces : USpan (ext e fun a => Σ s, (σ a s).L) fun l => (σ l.1 l.2.1).space l.2.2 :=
    hM.spaces⟪fun l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩⟫
  -- Each class runs its sharing on its own part of the factors.
  let part (s : Σ a, S a) (d : (P s.1).Data) : ((P s.1).restrict (cls s.1) s.2).Data := (fun i => d.1 i, fun j => d.2 j)
  have hpart : PTime (ext (ext e S) fun s => (P s.1).Data) fun d => part d.1 d.2 := by
    unfold part
    ptime
  have both : PTime (ext (ext (ext e fun a => ∀ s, (M ⟨a, s⟩).Ω) fun ω => (P ω.1).Data) fun d => S d.1.1) fun s =>
      ((M ⟨_, s.2⟩).pub (s.1.1.2 s.2) (part _ s.1.2), (M ⟨_, s.2⟩).prod (s.1.1.2 s.2) (part _ s.1.2)) :=
    (hM.pubs.pair hM.prods)⟪fun s => ⟨⟨⟨s.1.1.1, s.2⟩, s.1.1.2 s.2⟩, part ⟨s.1.1.1, s.2⟩ s.1.2⟩⟫
  obtain ⟨B, hB, eq⟩ := exists_name both
  have pubs : PTime (ext (ext e fun a => ∀ s, (M ⟨a, s⟩).Ω) fun ω => (P ω.1).Data)
    fun d (l : Σ s, (σ d.1.1 s).L) => (B ⟨d, l.1⟩).1 l.2 := by ptime
  have prods : PTime (ext (ext e fun a => ∀ s, (M ⟨a, s⟩).Ω) fun ω => (P ω.1).Data)
    fun d (j : Σ s, (σ d.1.1 s).J) => (B ⟨d, j.1⟩).2 j.2 := by ptime
  subst eq
  refine ⟨fun a => glueShareMaps fun s => M ⟨a, s⟩, fun a => inferInstanceAs (Coded (∀ s, (M ⟨a, s⟩).Ω)),
    mk% ⟨Coins.pi (δ := fun a s => (M ⟨a, s⟩).Ω) hS hM.coins, spaces, pubs, prods⟩,
    ShareHides.of_ideal (Ξ := fun a _ => ∀ s, (M ⟨a, s⟩).Ω)
      (fun a b ω j => (σ a j.1).live (fun o => b o) ((M ⟨a, j.1⟩).prod (ω j.1) 0) j.2) hZ hP (hS.sigma hL) spaces ?_⟩
  unfold withSides
  -- The classes are replaced one at a time.
  have code : PTree (ext (sub (ext e fun a => ((P a).O → F2) × (P a).Data) fun p => (P p.1).Valid p.2.2)
    fun p => S p.1.1) fun s => ext e S ⟨s.1.1.1, s.2⟩ := by ptree
  have h₁ := hM.pull _ code
  have h₂ := org.pull _ code
  have h₃ := side.pull _ code
  have h₄ := hL.pull _ code
  have h₅ := hM.spaces.pull _ (code.ext_map fun s => (σ s.1 s.2).L)
  have h₆ := h₂.listed
  have h₇ := classes.pull _ code
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have each := Secure.pull (e' := ext (sub (ext e fun a => ((P a).O → F2) × (P a).Data) fun p => (P p.1).Valid p.2.2)
    fun p => S p.1.1) hides fun s => ⟨⟨⟨s.1.1.1, s.2⟩, fun o => s.1.1.2.1 o, part ⟨s.1.1.1, s.2⟩ s.1.1.2.2⟩,
      fun i => s.1.2.1 i, fun j => s.1.2.2 j⟩
  dsimp only at each
  refine ((each.family (hf := by unfold Share.live; ptime) (hg := by unfold Share.live; ptime)).map fun p w =>
    (fun l : Σ s, (σ p.1.1 s).L => (w l.1).1 l.2, fun j : Σ s, (σ p.1.1 s).J => (w j.1).2 j.2)).congr
    (fun _ => rfl) fun p => ?_
  exact (law_equiv ((Equiv.arrowProdEquivProdArrow _ _ fun s => (M ⟨p.1.1, s⟩).Ω).trans
    ((Equiv.piCurry fun s l => (σ p.1.1 s).space l).symm.prodCongr (.refl _))) _).symm

end NoAdvice
