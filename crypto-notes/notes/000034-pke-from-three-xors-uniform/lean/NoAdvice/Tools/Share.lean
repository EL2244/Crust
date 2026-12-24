import NoAdvice.Method.FastTime
import NoAdvice.Tools.SharingStep

/-! # The tool Share

A stage of the sharing posts the left factors under pads, exchanges the two factors, and takes one step. The number of
stages is a constant, so the running time stays polynomial. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {X Nd Cl : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)]
  {C : α → Codes} [∀ a, (C a).IsCoded] {σ : ∀ a, System (Nd a) (C a) (X a)} {F : ∀ a, Fall (σ a)} [∀ a, (F a).IsCoded]
  {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {cls : ∀ a, (P a).O → Cl a} {idx idx' : α → ℕ}

omit [∀ a, DecidableEq (X a)] in
/-- The windows of a sharing may be written in another way. -/
theorem SecureShare.of_win_eq {τ : ∀ a, Share (P a)} {_ : ∀ a, Coded (τ a).L} {_ : ∀ a, Coded (τ a).J}
    {Rel : ∀ a, (P a).Data → (P a).Data → Prop} (h : SecureShare e τ Rel) (win : ∀ a, (τ a).J → Fin 2 → Finset (X a))
    (eq : ∀ a j, win a j = (τ a).win j) : SecureShare e (fun a => { τ a with win := win a }) Rel := by
  obtain rfl := funext₂ eq
  exact h

/-- One stage turns a secure sharing τ of the products that it leaves over into a secure sharing of the given ones. -/
theorem secure_stage {b : ℕ} {nm : ∀ a, (F a).Name b (P a) → (C a).Area → (C a).Chunk}
    {τ : ∀ a, Share ((F a).next b (P a) (nm a))} [∀ a, Coded (τ a).L] [∀ a, Coded (τ a).J] (h : SecureShare e τ)
    (hF : UFall e F) (pads : PadsOn e (fun a => (F a).full) idx')
    (rows : TreeRows e (fun a => (F a).cut b) (fun a => (F a).V) (fun a => (F a).Jx) idx)
    (few : ∀ a, Fintype.card ((F a).Row b) + Fintype.card ((F a).Col b) + 1 ≤ 2 ^ idx a)
    (hP : UPairs e P) (hnm : PTime e nm) (hCl : Unif.Listed e Cl) (hcls : PTime e cls)
    (hL : Unif.Listed e fun a => (τ a).L) (org : PTime e fun a => (τ a).org) (side : PTime e fun a => (τ a).side) :
    let _ (a) : Coded ((F a).share b (P a) (nm a) (τ a) (cls a)).L := inferInstanceAs (Coded (Cl a ⊕ Unit ⊕ (τ a).L))
    let _ (a) : Coded ((F a).share b (P a) (nm a) (τ a) (cls a)).J :=
      inferInstanceAs (Coded (((F a).Keyed b (P a) ⊕ (F a).Opened b (P a)) ⊕ (τ a).J))
    SecureShare e fun a => (F a).share b (P a) (nm a) (τ a) (cls a) := by
  have hZ := pads.points
  have hb : PTime e fun _ => b := .const b
  let S (a) (i : (P a).A) (ν : (F a).full.Node) := (F a).named b (P a) (nm a) false 0 (.inl (i, ν))
  let coded (a) : ((F a).shrunk b (P a) (nm a)).IsCoded :=
    { origin := inferInstanceAs (Coded ((F a).Pad (P a))), left := inferInstanceAs (Coded ((F a).Comp (P a)))
      right := inferInstanceAs (Coded ((F a).Pad (P a))) }
  let tree (a) : ((F a).arrays b (P a) (nm a)).T.IsCoded := inferInstanceAs (F a).full.IsCoded
  -- The index sets, origins, sides and windows of the stage are computed.
  have products : Unif.Listed e fun a => (F a).Pad (P a) := by ptime
  have comps : Unif.Listed e fun a => (F a).Comp (P a) := by ptime
  have news : Unif.Listed e fun a => (F a).Keyed b (P a) ⊕ (F a).Opened b (P a) := listed_sum_right (hF.names hb hP)
  have same : PTime e fun a (x : (F a).Pad (P a)) => x := by ptime
  have first : PTime e fun a (c : (F a).Comp (P a)) => c.1.1 := by ptime
  have right : PTime e fun a x => (F a).right b (P a) (nm a) x := by ptime
  have shrunk : UPairs e fun a => (F a).shrunk b (P a) (nm a) := ⟨products, first, same,
    PTime.lam comps ((hF.pull _ ptree_ext).shrunk (.const b) (hP.pull _ ptree_ext) hnm.weaken .var), right⟩
  have padded : UPairs e fun a => (P a).reset (F a).full (S a) :=
    ⟨products, same, first, right, show PTime e fun a c => (F a).left b (P a) (nm a) c by ptime⟩
  have newOrg : PTime e fun a => Sum.elim (fun x : (F a).Keyed b (P a) => x.1.1.1.1)
    fun x : (F a).Opened b (P a) => x.1.1.1.1 := .lam news (by ptime)
  have newSide : PTime e fun a => Sum.elim (fun x : (F a).Keyed b (P a) => x.1.2 + if x.2.1 then 0 else 1)
    fun x : (F a).Opened b (P a) => x.1.2 + if x.2.1 then 0 else 1 := .lam news (by ptime)
  have parent := same.sumElimTable newOrg
  -- From the inside out: the step, the exchange of the factors, and the posting under pads.
  have layer := secure_step (ar := fun a => (F a).arrays b (P a) (nm a)) (cls := fun _ _ => ()) (fun _ => Fall.good)
    (fun s => rows (Extends.fst (ι := fun a => (F a).Comp (P a) × F2)) (fun g => (F g.1).base b (P g.1) (nm g.1) g.2.1)
      (fun g => (F g.1).room b (P g.1) (nm g.1) g.2.1 s ∩ (F g.1).sign b true)
      (fun g y => (F g.1).room b (P g.1) (nm g.1) g.2.1 s ∩ (F g.1).sign b false ∩
        (F g.1).named b (P g.1) (nm g.1) true ((F g.1).rowKind b y).succ (.inr (.inl (g.2, s, y))))
      (by ptime) (by ptime) (by ptime) fun g => (Fall.disjoint_base_room g.2.1 s).mono_right Finset.inter_subset_left)
    few pads shrunk (fun s => (hF.pull _ ptree_ext).arraysG (.const b) (hP.pull _ ptree_ext) hnm.weaken
      (PTime.var (ι := fun a => (F a).Comp (P a) × F2)) (.const s))
    (fun s => show PTime (ext (ext e fun a => (F a).Comp (P a) × F2) fun g => (F g.1).Col b) fun w ν =>
      (F w.1.1).named b (P w.1.1) (nm w.1.1) true 3 (.inr (.inr (w.1.2, s, w.2, ν))) by ptime)
    (by ptime) (by ptime) (.const _) (PTime.lam products (.const ())) (by ptime)
  have step := (SecureShare.layer (P' := fun a => ((F a).arrays b (P a) (nm a)).next) (σ := τ) h.any layer hZ shrunk
    (.const _) (PTime.lam products (.const ())) (hF.next hb hP hnm) hL org side parent newOrg newSide).of_win_eq
    (fun a => (Share.step (a := (F a).arrays b (P a) (nm a)) (τ a) fun _ => ()).win)
    (by rintro a ((j | j) | j) <;> rfl)
  have turned := SecureShare.turn (P := fun a => (P a).reset (F a).full (S a))
    (l := fun a => ((F a).shrunk b (P a) (nm a)).α) (r := fun a => (F a).right b (P a) (nm a)) step
    (fun _ _ => Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) fun _ _ => subset_rfl
  have orgs := newOrg.sumElimTable (PTime.lam org.listed (parent.weaken.app _ _ org.unlam)
    (f := fun a j => ((F a).arrays b (P a) (nm a)).parent ((τ a).org j)))
  have numbered : PTime e fun a (j : ((F a).Keyed b (P a) ⊕ (F a).Opened b (P a)) ⊕ (τ a).J) =>
    (.inr j : Empty ⊕ _) := PTime.lam orgs.listed (PTime.inr PTime.var)
  exact (turned.layer (secure_reset pads hP hCl hcls S (by unfold S; ptime)) hZ hP hCl hcls padded
    ((Unif.Listed.const Unit).sum hL) orgs (newSide.sumElimTable side)
    (show PTime e fun a (x : (F a).Pad (P a)) => (P a).orgA x.1 by ptime) (PTime.pi_const (I := Empty) nofun)
    (PTime.pi_const (I := Empty) nofun)).reindex
    (J := fun a => ((F a).Keyed b (P a) ⊕ (F a).Opened b (P a)) ⊕ (τ a).J) (fun _ => (Equiv.emptySum Empty _).symm)
    numbered

/-- **Share** (Proposition 17.11). Secure pads and rows realize the sharing with b stages: an algorithm can run it, and
on whichever sides an algorithm chooses to look, it learns nothing about the factors. -/
theorem secure_fall (b : ℕ) {l : α → ℕ} {N : ∀ a, (P a).Names (C a).Chunk (l a)} (hF : UFall e F)
    (pads : PadsOn e (fun a => (F a).full) idx')
    (rows : ∀ b' < b, TreeRows e (fun a => (F a).cut b') (fun a => (F a).V) (fun a => (F a).Jx) idx)
    (few : ∀ b' < b, ∀ a, Fintype.card ((F a).Row b') + Fintype.card ((F a).Col b') + 1 ≤ 2 ^ idx a)
    (hP : UPairs e P) (left : UNaming e fun a => (N a).left) (right : UNaming e fun a => (N a).right)
    (hCl : Unif.Listed e Cl) (hcls : PTime e cls) : SecureShare e fun a => ((F a).fall b (N a) (cls a)).toShare := by
  induction b generalizing P l Cl with
  | zero => exact secure_trivial
  | succ b ih =>
    have names := hF.names (.const b) hP
    have hnm : PTime e fun a => (F a).name b (N a) :=
      have := hF.area
      have := hF.tag
      .lam names (by unfold Fall.name; ptime)
    have next := hF.next (.const b) hP hnm
    have classes : PTime e fun a => (F a).nextClass b (P a) := .lam names (by unfold Fall.nextClass; ptime)
    let (a : α) := (F a).instIsCodedFall b ((F a).nextNames b (N a) ((F a).name b (N a))) ((F a).nextClass b (P a))
    have listed := hF.fall (b := fun _ => b) (N := fun a => (F a).nextNames b (N a) ((F a).name b (N a)))
      ⟨b, fun _ => rfl⟩ next (hF.nextLeft left right _) (hF.wordName left right) (.const _) classes
    exact secure_stage (ih (N := fun a => (F a).nextNames b (N a) ((F a).name b (N a)))
      (fun b' h => rows b' (by omega)) (fun b' h => few b' (by omega)) next (hF.nextLeft left right _)
      (hF.wordName left right) (.const _) classes) hF pads (rows b (by omega)) (few b (by omega)) hP hnm hCl hcls
      listed.letters listed.org listed.side

end NoAdvice
