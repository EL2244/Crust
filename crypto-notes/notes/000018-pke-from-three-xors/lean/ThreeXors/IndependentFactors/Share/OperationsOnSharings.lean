import ThreeXors.IndependentFactors.Share.SumsOverClasses

/-! # Simple operations on sharings

Lemma 20.3. The trivial sharing puts every product into the remainder. A sharing stays secure when the two factors are
exchanged or the shares are indexed differently, and a sharing for smaller windows serves for larger ones. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {X : Type} [DecidableEq X] {P : Pairs X}

/-- The trivial sharing has no aggregates and no shares. Each product is its own remainder. -/
def Share.trivial (P : Pairs X) : Share P where
  L := Empty
  J := Empty
  space := nofun
  org := nofun
  side := nofun
  win := nofun
  rest o := ⨆ (i) (_ : P.orgA i = o) (j) (_ : P.orgB j = o), Bl (P.α i ∩ P.β j)
  cof := nofun

/-- The same sharing, for the family with left and right exchanged. -/
def Share.flip (σ : Share P) : Share P.flip :=
  { L := σ.L, J := σ.J, space := σ.space, org := σ.org, side := σ.side, win := σ.win, rest := σ.rest, cof := σ.cof }

/-- The same family with the windows `α` and `β`, which will be smaller than the old ones. -/
def Pairs.shrink (P : Pairs X) (α : P.A → Finset X) (β : P.B → Finset X) : Pairs X := { P with α := α, β := β }

/-- A sharing for smaller windows, regarded as a sharing of `P`. -/
def Share.ofShrink {α : P.A → Finset X} {β : P.B → Finset X} (σ : Share (P.shrink α β)) : Share P :=
  { L := σ.L, J := σ.J, space := σ.space, org := σ.org, side := σ.side, win := σ.win, rest := σ.rest, cof := σ.cof }

/-- The same sharing, with its shares indexed by `J`. -/
def Share.reindex (σ : Share P) {J : Type} [Fintype J] (e : J ≃ σ.J) : Share P :=
  { σ with J := J, finJ := ‹_›, org j := σ.org (e j), side j := σ.side (e j), win j := σ.win (e j) }

variable [Fintype X] {σ : Share P} {Rel Rel' : P.Data → P.Data → Prop} {s s' : ℕ} {ε ε' : ℝ}

/-- **Lemma 20.3(a).** The trivial sharing shows nothing, so it hides the data perfectly. -/
theorem Share.holds_trivial (s : ℕ) : (Share.trivial P).Holds (fun _ _ => True) s 0 := by
  have : IsEmpty (Share.trivial P).L := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Share.trivial P).J := inferInstanceAs (IsEmpty Empty)
  refine ⟨{
    Ω := Unit, pub := 0, prod := 0, cof := 0, rest _ d o := P.left d o * P.right d o
    pub_deg _ := .const 0
    rest_deg _ := degLE_pi.2 fun o => (Pairs.isAffine_left o).degLE_mul (Pairs.isAffine_right o)
    cof_deg _ := .const 0
    prod_congr _ _ _ _ := rfl
    prod_mem _ _ _ := isEmptyElim
    rest_mem _ d hd o := ?_
    cof_mem _ _ _ _ := isEmptyElim
    identity _ _ _ _ := by simp
    hides b := ⟨Unit, inferInstance, inferInstance, 0, fun _ => isEmptyElim, fun d _ => .of_eq ?_⟩ }⟩
  · rw [Pairs.left, Pairs.right, Finset.sum_mul_sum]
    exact sum_mem fun i hi => sum_mem fun j hj => (le_iSup₂_of_le i (Finset.mem_filter.1 hi).2
      (le_iSup₂_of_le j (Finset.mem_filter.1 hj).2 le_rfl) : _ ≤ (Share.trivial P).rest o)
        (Bl.mul_inter (hd.1 i) (hd.2 j))
  · exact ((law_congr fun _ => Subsingleton.elim _ 0).trans (law_const _)).trans
      ((law_congr fun _ => Subsingleton.elim _ 0).trans (law_const _)).symm

omit [DecidableEq X] in
/-- **Lemma 20.3(b).** The size, the advantage and the limit on what the shares read can be weakened. -/
theorem Share.Holds.mono (h : σ.Holds Rel s ε) (hRel : ∀ d d', Rel' d d' → Rel d d') (hs : s' ≤ s) (hε : ε ≤ ε') :
    σ.Holds Rel' s' ε' := by
  obtain ⟨M⟩ := h
  refine ⟨{ M with prod_congr ω d d' h := M.prod_congr ω d d' (hRel d d' h), hides b := ?_ }⟩
  obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides b
  exact ⟨Ξ, ‹_›, ‹_›, U, hU, fun d hd => (H d hd).mono hs hε⟩

omit [DecidableEq X] in
/-- **Lemma 20.3(c).** A realization also serves with left and right exchanged, since the products are the same. -/
theorem Share.Holds.flip (h : σ.Holds Rel s ε) : σ.flip.Holds (fun d d' => Rel d.swap d'.swap) s ε := by
  obtain ⟨M⟩ := h
  have swap : IsAffine fun d : P.flip.Data => (d.swap : P.Data) := IsAffine.id.snd.prodMk IsAffine.id.fst
  refine ⟨{
    Ω := M.Ω, pub ω d := M.pub ω d.swap, prod ω d := M.prod ω d.swap, rest ω d := M.rest ω d.swap
    cof ω d := M.cof ω d.swap
    pub_deg ω := (M.pub_deg ω).comp_affine swap
    rest_deg ω := (M.rest_deg ω).comp_affine swap
    cof_deg ω := (M.cof_deg ω).comp_affine swap
    prod_congr ω _ _ := M.prod_congr ω _ _
    prod_mem ω _ hd := M.prod_mem ω _ hd.symm
    rest_mem ω _ hd := M.rest_mem ω _ hd.symm
    cof_mem ω _ hd := M.cof_mem ω _ hd.symm
    identity ω d hd o := (mul_comm _ _).trans (M.identity ω d.swap hd.symm o)
    hides b := ?_ }⟩
  obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides b
  exact ⟨Ξ, ‹_›, ‹_›, U, hU, fun d hd => H d.swap hd.symm⟩

omit [DecidableEq X] in
/-- **Lemma 20.3(d).** Data that are valid for `P` are valid for smaller windows, so the same realization serves. -/
theorem Share.Holds.ofShrink {α : P.A → Finset X} {β : P.B → Finset X} {σ : Share (P.shrink α β)}
    (h : σ.Holds Rel s ε) (hα : ∀ i, α i ⊆ P.α i) (hβ : ∀ j, β j ⊆ P.β j) : σ.ofShrink.Holds Rel s ε := by
  obtain ⟨M⟩ := h
  have valid {d} (hd : P.Valid d) : (P.shrink α β).Valid d :=
    ⟨fun i => Bl.mono (hd.1 i) (hα i), fun j => Bl.mono (hd.2 j) (hβ j)⟩
  refine ⟨{ M with
    prod_mem ω d hd := M.prod_mem ω d (valid hd)
    rest_mem ω d hd := M.rest_mem ω d (valid hd)
    cof_mem ω d hd := M.cof_mem ω d (valid hd)
    identity ω d hd := M.identity ω d (valid hd)
    hides b := ?_ }⟩
  obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides b
  exact ⟨Ξ, ‹_›, ‹_›, U, hU, fun d hd => H d (valid hd)⟩

omit [DecidableEq X] in
/-- Security does not depend on how the shares are indexed. -/
theorem Share.Holds.reindex (h : σ.Holds Rel s ε) {J : Type} [Fintype J] (e : J ≃ σ.J) :
    (σ.reindex e).Holds Rel s ε := by
  obtain ⟨M⟩ := h
  refine ⟨{ M with
    prod ω d j := M.prod ω d (e j)
    prod_congr ω d d' h := by rw [M.prod_congr ω d d' h]
    prod_mem ω d hd j := M.prod_mem ω d hd (e j)
    identity ω d hd o := ?_
    hides b := ?_ }⟩
  · rw [M.identity ω d hd o]
    congr 2
    exact (Finset.sum_equiv e (fun j => (Finset.mem_filter_univ _).trans (Finset.mem_filter_univ (e j)).symm)
      fun _ _ => rfl).symm
  · obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides b
    exact ⟨Ξ, ‹_›, ‹_›, fun ξ j => U ξ (e j), fun ξ j => hU ξ (e j), fun d hd =>
      (H d hd).map_proj (f := fun y => (y.1, fun j : J => y.2 (e j))) (by fun_prop)⟩

end Pke.IndependentFactors
