import NoAdvice.Tools.Masks

/-! # The tables of a sharing

A sharing is built from layers. Each layer posts the left factors under masks, creates some products, and hands the
other products to an inner sharing. As for copies, the tables that Three XORs constructs inside its proofs are written
as definitions. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Classical

variable {X Cl : Type} [Fintype X] [DecidableEq X] [Fintype Cl] {P P' : Pairs X} {Rel : P.Data → P.Data → Prop}
  {Rel' : P'.Data → P'.Data → Prop}

/-- At the bottom, every product is a remainder. -/
def trivialMaps (P : Pairs X) : (Share.trivial P).Maps (fun _ _ => True) 0 1 := by
  have : IsEmpty (Share.trivial P).L := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Share.trivial P).J := inferInstanceAs (IsEmpty Empty)
  refine {
    Ω := Unit, pub := 0, prod := 0, cof := 0, rest _ d o := P.left d o * P.right d o
    pub_deg _ := .const 0
    rest_deg _ := degLE_pi.2 fun o => (Pairs.isAffine_left o).degLE_mul (Pairs.isAffine_right o)
    cof_deg _ := .const 0
    prod_congr _ _ _ _ := rfl
    prod_mem _ _ _ := isEmptyElim
    rest_mem _ d hd o := ?_
    cof_mem _ _ _ _ := isEmptyElim
    identity _ _ _ _ := by simp
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => zero_mem _, fun _ _ => indist_one⟩ }
  rw [Pairs.left, Pairs.right, Finset.sum_mul_sum]
  exact sum_mem fun i hi => sum_mem fun j hj => (le_iSup₂_of_le i (Finset.mem_filter.1 hi).2
      (le_iSup₂_of_le j (Finset.mem_filter.1 hj).2 le_rfl) : _ ≤ (Share.trivial P).rest o)
        (Bl.mul_inter (hd.1 i) (hd.2 j))

/-- A layer M, followed by an inner sharing I. -/
def layerMaps {σ : Share P'} {N : Layer P P'} {cls : P.O → Cl} {η : ℝ} (M : N.Maps cls Rel Rel' 0 η)
    (I : σ.Maps Rel' 0 1) : (σ.layer N cls).Maps Rel 0 1 := by
  have sum_deg {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] {f : ι → P.Data → Table X} {n : ℕ}
      (hf : ∀ i, DegLE (f i) n) : DegLE (fun d => ∑ i with p i, f i d) n := .sum _ fun i _ => hf i
  have post (ω) (p : P.A → Prop) [DecidablePred p] : DegLE (fun d => ∑ i with p i, M.post ω d i) 1 :=
    sum_deg _ fun i => ((IsAffine.apply i).comp (M.post_affine ω)).degLE_pi
  refine {
    Ω := M.Ω × I.Ω
    pub ω d := Sum.elim (P.classSum cls (M.post ω.1 d)) (I.pub ω.2 (M.inner ω.1 d))
    prod ω d := Sum.elim (M.prod ω.1 d) (I.prod ω.2 (M.inner ω.1 d))
    rest ω d o := P.others cls (M.post ω.1 d) o * P.right d o + M.rest ω.1 d o +
      ∑ o' with N.parent o' = o, I.rest ω.2 (M.inner ω.1 d) o'
    cof ω d o := Sum.elim (fun c => if c = cls o then P.right d o else 0)
      fun l => ∑ o' with N.parent o' = o, I.cof ω.2 (M.inner ω.1 d) o' l
    pub_deg ω := (degLE_pi (ι := (σ.layer N cls).L)).2 fun l => ?_
    rest_deg ω := degLE_pi.2 fun o => ?_
    cof_deg ω := (degLE_pi (M := (σ.layer N cls).L → Table X)).2 fun o => degLE_pi.2 fun l => ?_
    prod_congr ω d d' h := by rw [M.prod_congr _ _ _ h, I.prod_congr _ _ _ (M.inner_congr _ _ _ h)]
    prod_mem ω d hd j := j.casesOn (M.prod_mem _ _ hd) (I.prod_mem _ _ (M.inner_valid _ _ hd))
    rest_mem ω d hd o := ?_
    cof_mem ω d hd o l := ?_
    identity ω d hd o := ?_
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => zero_mem _, fun _ _ => indist_one⟩ }
  · exact l.casesOn (fun c => post _ _) (degLE_pi.1 ((I.pub_deg ω.2).comp_affine (M.inner_affine ω.1)))
  · exact ((DegLE.mul (d := 1) (e := 1) (post _ _) (Pairs.isAffine_right o).degLE_pi).add
      (degLE_pi.1 (M.rest_deg _) o)).add (sum_deg _ (degLE_pi.1 ((I.rest_deg ω.2).comp_affine (M.inner_affine ω.1))))
  · rcases l with c | l
    · simp only [Sum.elim_inl]
      split_ifs
      exacts [(Pairs.isAffine_right o).degLE_pi, .const _]
    · exact sum_deg _ fun o' => degLE_pi.1 (degLE_pi.1 ((I.cof_deg ω.2).comp_affine (M.inner_affine ω.1)) o') l
  · exact Submodule.add_mem_sup (Submodule.add_mem_sup (hd.others_mul_mem (M.post_mem _ _ hd) o) (M.rest_mem _ _ hd o))
      (sum_mem fun o' ho => Submodule.mem_iSup_of_mem o' (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ho).2
        (I.rest_mem _ _ (M.inner_valid _ _ hd) o')))
  · rcases l with c | l
    · simp only [Share.layer, Sum.elim_inl]
      split_ifs
      exacts [hd.right_mem o, zero_mem _]
    · exact sum_mem fun o' ho => Submodule.mem_iSup_of_mem o' (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ho).2
        (I.cof_mem _ _ (M.inner_valid _ _ hd) o' l))
  · rw [M.identity ω.1 d hd o, Finset.sum_congr rfl fun o' _ => I.identity ω.2 _ (M.inner_valid ω.1 d hd) o',
      Share.layer_sum_prod, Share.layer_sum_pub]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pairs.classSum_eq, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := σ.L))]
    linear_combination (exp := 1) -ZModModule.add_self (P.others cls (M.post ω.1 d) o * P.right d o)

/-- The layer in which two families of rows with a common secret matrix split each product. -/
def stepMaps {Name Col Mask : Type} [Fintype Name] [Fintype Col] [Fintype Mask] {a : Arrays P Name Col Mask}
    (good : a.Good) (F : ∀ g, a.Factors g) (cls : P.O → Cl) :
    a.layer.Maps cls (fun d d' => d.2 = d'.2) (fun d d' => d.2 = d'.2) 0 1 :=
  { Ω := Arrays.Coins F
    post := Arrays.post
    inner := Arrays.inner
    prod := Arrays.prod
    rest := Arrays.rest
    post_affine ω := Arrays.isAffine_post ω
    inner_affine ω := Arrays.isAffine_inner ω
    rest_deg ω := .mono (degLE_pi.2 fun o => ((IsAffine.apply o).comp (Arrays.isAffine_rest ω)).degLE_pi) one_le_two
    prod_congr ω d d' e := by
      unfold Arrays.prod Pairs.right
      rw [e]
    inner_congr ω d d' e := by simp only [Arrays.inner, e]
    post_mem ω d hd := Arrays.post_mem ω good hd
    inner_valid ω d hd := Arrays.inner_valid ω hd
    prod_mem ω d hd := Arrays.prod_mem ω good hd
    rest_mem ω d hd := Arrays.rest_mem ω good hd
    identity ω d _ := Arrays.identity ω d
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => zero_mem _, fun _ _ => indist_one⟩ }

/-- A sharing of the products with exchanged factors and smaller windows, as a sharing of the given products. -/
@[reducible] def turn {l : P.B → Finset X} {r : P.A → Finset X} (σ : Share (P.flip.shrink l r)) : Share P :=
  { L := σ.L, J := σ.J, space := σ.space, org := σ.org, side := σ.side, win := σ.win, rest := σ.rest, cof := σ.cof }

/-- The tables of that sharing. -/
def turnMaps {l : P.B → Finset X} {r : P.A → Finset X} {σ : Share (P.flip.shrink l r)}
    (M : σ.Maps (fun d d' => d.2 = d'.2) 0 1) (valid : ∀ d, P.Valid d → (P.flip.shrink l r).Valid d.swap) :
    (turn σ).Maps (fun d d' => d.1 = d'.1) 0 1 :=
  have swap : IsAffine fun d : P.Data => (d.swap : (P.flip.shrink l r).Data) := IsAffine.id.snd.prodMk IsAffine.id.fst
  { Ω := M.Ω, pub ω d := M.pub ω d.swap, prod ω d := M.prod ω d.swap, rest ω d := M.rest ω d.swap
    cof ω d := M.cof ω d.swap
    pub_deg ω := (M.pub_deg ω).comp_affine swap
    rest_deg ω := (M.rest_deg ω).comp_affine swap
    cof_deg ω := (M.cof_deg ω).comp_affine swap
    prod_congr ω _ _ h := M.prod_congr ω _ _ h
    prod_mem ω _ hd := M.prod_mem ω _ (valid _ hd)
    rest_mem ω _ hd := M.rest_mem ω _ (valid _ hd)
    cof_mem ω _ hd := M.cof_mem ω _ (valid _ hd)
    identity ω d hd o := (mul_comm _ _).trans (M.identity ω d.swap (valid _ hd) o)
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => zero_mem _, fun _ _ => indist_one⟩ }

/-- The same tables, with the products numbered in another way. -/
def reindexMaps {σ : Share P} (M : σ.Maps Rel 0 1) {J : Type} [Fintype J] (f : J ≃ σ.J) :
    (σ.reindex f).Maps Rel 0 1 :=
  { M with
    prod ω d j := M.prod ω d (f j)
    prod_congr ω d d' h := by rw [M.prod_congr ω d d' h]
    prod_mem ω d hd j := M.prod_mem ω d hd (f j)
    identity ω d hd o := by
      rw [M.identity ω d hd o]
      congr 2
      exact (Finset.sum_equiv f (fun j => (Finset.mem_filter_univ _).trans (Finset.mem_filter_univ (f j)).symm)
        fun _ _ => rfl).symm
    hides _ := ⟨Unit, inferInstance, inferInstance, 0, fun _ _ _ => zero_mem _, fun _ _ => indist_one⟩ }

end NoAdvice
