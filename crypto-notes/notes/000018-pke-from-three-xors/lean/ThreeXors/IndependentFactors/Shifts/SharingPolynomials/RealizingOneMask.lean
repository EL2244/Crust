import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.MonomialsOfRows
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.OneSideHidesCofactor

/-! # Realizing one step

The base and the step of the induction in Proposition 23.31, for abstract row schemes and submasks. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

variable {X Cl : Type} [Fintype X] [DecidableEq X]

/-- The split mask of height 0 is realized by its symbol, and its real and ideal views have the same distribution. -/
theorem Draw.holds_base (w be : Finset X) (c : Cl) (s : ℕ) : (Draw.base w be c).Holds s 0 := by
  have single : {{c}} ⊆ Distinct₁ {c} 1 := Set.singleton_subset_iff.2 (singleton_mem_distinct₁ (Set.mem_singleton c))
  refine ⟨{
    K := Unit, mask _ := MvPolynomial.X (), fst _ := nofun, snd _ := nofun, snd_mem _ := nofun
    mask_mem hv _ := ?_
    fst_mem _ _ _ _ _ _ := nofun
    rest_mem hv _ _ dis hb _ := ?_
    hides t := ⟨Unit, inferInstance, inferInstance, 0, fun _ => nofun, fun b _ => .of_eq ?_⟩ }⟩
  -- (Mask form)
  · rw [aeval_X]
    exact Submodule.mem_iSup_of_mem () (Symbols.Mon_mono subset_rfl subset_rfl
      (single.trans (Distinct₁.mono subset_rfl one_le_two)) (hv ()))
  -- (Mask identity): there are no shares, so the product is its own remainder
  · rw [aeval_X, Finset.sum_of_isEmpty, add_zero]
    refine Symbols.Mon_le_span (F := w ∩ be) (G := be) (fun t ht => ⟨⟨rfl, rfl⟩, ht⟩) (Symbols.Mon_mono subset_rfl ?_
      ((Set.add_subset_add_right single).trans
        ((distinct₁_add_subset dis).trans (Distinct₁.mono subset_rfl (by omega)))) (Symbols.mul_mem_Mon (hv ()) hb))
    grind
  -- (Mask hiding): the value of the symbol is uniform
  · have := law_comp_congr (law_sum_iSup fun _ : Unit => Bl w) fun u => (t • u, (0 : Empty → Fin 2 → Table X))
    refine .trans ?_ (((law_snd (Ξ := Unit) _).trans this).trans ((law_fst (Ξ := Unit) _).symm.trans ?_))
    · exact law_congr fun ω => Prod.ext (by simp [Symbols.value]) (Subsingleton.elim ..)
    · exact law_congr fun ω => Prod.ext rfl (Subsingleton.elim ..)

/-- If there are pads, both row schemes are secure and the submasks have realizations, then so has the step. The losses
add up: `η` for the rows, `ε` for each column and `δ` for each submask. -/
theorem Draw.Holds.step {T : PadTree X} {Name Col Mask Sy J Cp : Type} [Fintype Name] [Fintype Col] [Fintype Mask]
    [Fintype Sy] [Fintype J] [Inhabited Cp] {a : Twin T Name Col Mask} {κ : DrawRole → Cl} {A : Set Cl}
    {D : DrawChild Name Col Mask → Draw X Cl Sy J Cp} {idx idx' size s : ℕ} {ε η δ : ℝ} (good : a.Good)
    (fit : a.Fit D A) (inj : Function.Injective κ) (new : Disjoint A (.range κ)) (rows : ∀ e, (a.G e).Holds idx s η)
    (few : Fintype.card Name + Fintype.card Col + 1 ≤ 2 ^ idx) (pad : T.Holds idx' size s ε)
    (h : ∀ c, (D c).Holds s δ) :
    (Draw.step a κ A D).Holds s (η + Fintype.card Col * ε + Fintype.card (DrawChild Name Col Mask) * δ) := by
  -- take the common factors from keys, and realize the submasks
  obtain ⟨f, hf⟩ := good.keyed κ rows few pad
  let M c : (D c).Maps s δ := (h c).some
  have masks {N} {S : Symbols X N Cl} {v} (hv : S.Stands (Draw.step a κ A D).sym v) (k : Twin.Key f M) (c) :
      Twin.masks k v c ∈ ⨆ i, S.Mon ((D c).maskF i) ((D c).maskG i) (Distinct₁ A 2) :=
    iSup_mono (fun i => Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (fit.cls c) le_rfl))
      ((M c).mask_mem (fun ν => hv (.inr (c, ν))) (k.2 c))
  -- (Mask identity) applies to each submask with the cofactor of its row
  have apart {A'} (dis : Disjoint (A ∪ .range κ) A') (c) : Disjoint (D c).cls (Twin.cofCls κ A' c.1) := by
    refine .mono_left (fit.cls c) ?_
    rcases c with ⟨_ | ⟨e, y⟩, m⟩
    exacts [dis.mono_left Set.subset_union_left, new.mono_right (Set.singleton_subset_iff.2 (Set.mem_range_self _))]
  have below {A'} (c) : (D c).cls ∪ Twin.cofCls κ A' c.1 ⊆ A ∪ .range κ ∪ A' := by
    refine Set.union_subset ((fit.cls c).trans (Set.subset_union_left.trans Set.subset_union_left)) ?_
    rcases c with ⟨_ | ⟨e, y⟩, m⟩
    exacts [Set.subset_union_right, Set.singleton_subset_iff.2 (.inl (.inr ⟨_, rfl⟩))]
  have cof {N} {S : Symbols X N Cl} {v} (hv : S.Stands (Draw.step a κ A D).sym v) {A' b}
      (hb : b ∈ S.Mon a.cof ∅ (Distinct A' 1)) (k : Twin.Key f M) (c) :
      Twin.cofactor k.1 (fun o => v (.inl o)) b c.1 ∈ S.Mon (D c).cof ∅ (Distinct (Twin.cofCls κ A' c.1) 1) :=
    Symbols.Mon_mono (fit.cof c) (Finset.union_subset_union_left (fit.cof c)) subset_rfl
      (Twin.cofactor_mem k.1 (fun o => hv (.inl o)) hb c.1)
  refine ⟨{
    K := Twin.Key f M
    mask k := Twin.mask k MvPolynomial.X
    fst k := Twin.fst k (fun ν => MvPolynomial.X (some ν)) (MvPolynomial.X none)
    snd := Twin.snd
    snd_mem k j := j.casesOn (fun x => (f x.1).second_mem _ x.2) fun x => (M x.1).snd_mem _ x.2
    mask_mem hv k := ?_
    fst_mem hv A' b dis hb k j := ?_
    rest_mem := fun {N S v} hv A' b dis hb k => ?_
    hides t := ?_ }⟩
  -- (Mask form) is the form of the row ∗
  · simp only [Twin.map_mask, aeval_X]
    exact iSup_mono (fun c => Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (by
        rintro _ ((h | ⟨ρ, -, rfl⟩) | h)
        exacts [.inl h, .inr ⟨ρ, rfl⟩, h.elim]) le_rfl))
      (Twin.row_mem k.1 good inj (A' := ∅) (fun o => hv (.inl o)) id (zero_mem _) (masks hv k) none)
  -- the first factors: of the new shares, and of the shares of the submasks
  · simp only [Twin.map_fst, aeval_X, Option.elim'_some, Option.elim'_none]
    rcases j with x | ⟨c, j⟩
    · exact Twin.first_mem k.1 good inj (fun o => hv (.inl o)) dis hb (masks hv k) x
    · refine SetLike.le_def.1 (iSup_le fun i => le_iSup_of_le (.inr (none, i)) ?_)
        ((M c).fst_mem (fun ν => hv (.inr (c, ν))) (apart dis c) (cof hv hb k c) (k.2 c) j)
      exact Symbols.Mon_mono subset_rfl subset_rfl (Distinct₁.mono (below c) le_rfl)
  -- the remainder: rows times masks ζ, and the remainders of the submasks
  · simp only [Twin.map_mask, Twin.map_fst, aeval_X, Option.elim'_some, Option.elim'_none]
    refine (Twin.mask_mul k v b).symm ▸ (?_ : _ ∈ _)
    refine add_mem (sum_mem fun e _ => sum_mem fun w _ => ?_) (sum_mem fun c _ => ?_)
    · rw [Finset.mul_sum]
      refine sum_mem fun l _ => Symbols.span_le_span ?_
        (Twin.row_mul_mem k.1 good inj new (fun o => hv (.inl o)) dis hb (masks hv k) e w l)
      exact fun F G t ⟨⟨c, e₁⟩, ht⟩ => ⟨F, G, ⟨.inl ⟨e, w, l, c, e₁⟩, ht⟩, subset_rfl, subset_rfl⟩
    · refine Symbols.span_le_span ?_
        ((M c).rest_mem (fun ν => hv (.inr (c, ν))) (apart dis c) (cof hv hb k c) (k.2 c))
      exact fun F G t ⟨e, ht⟩ => ⟨F, G, ⟨.inr ⟨c, e⟩, Distinct₁.mono (below c) le_rfl ht⟩, subset_rfl, subset_rfl⟩
  -- (Mask hiding)
  · obtain ⟨Ξ, _, _, U, hU, H⟩ := Twin.hides good fit hf M t
    refine ⟨Ξ, ‹_›, ‹_›, U, hU, fun b hb => ((Indist.of_eq (law_congr fun ω => ?_)).trans (H b hb)).mono le_rfl
      (zero_add _).le⟩
    simp only [Symbols.value_eq_aeval, ← aeval_eq_eval, Twin.map_mask, Twin.map_fst, aeval_X, Option.elim'_some,
      Option.elim'_none]

end Pke.IndependentFactors
