import ThreeXors.IndependentFactors.Share.SumsOverClasses

/-! # Layers

Definition 20.5 and Proposition 20.6. A layer does part of the work of a sharing: it posts the left components, produces
some shares, and leaves over an inner family of products. Together with a sharing of the inner family it gives a sharing
of the original one, and the advantages add (`Share.Holds.layer`). -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X : Type}

/-- **Definition 20.5,** a layer from `P` to the inner family `P'`. It has its own shares `J` and its own remainders,
and `parent` says which product of `P` each inner product is left over from. -/
structure Layer (P P' : Pairs X) : Type 1 where
  J : Type
  [finJ : Fintype J]
  parent : P'.O → P.O
  /-- The origins, sides and windows of the shares, and the spaces of the remainders, are as in `Share`. -/
  org : J → P.O
  side : J → F2
  win : J → Fin 2 → Finset X
  rest : P.O → Keys.Sub X

attribute [instance] Layer.finJ

variable {P P' : Pairs X} {Cl : Type} [Fintype Cl]

/-- The shares of the layer that lie on the chosen sides `b`. The others are set to zero. -/
def Layer.live (N : Layer P P') (b : P.O → F2) (U : N.J → Fin 2 → Table X) : N.J → Fin 2 → Table X :=
  fun j => if N.side j = b (N.org j) then U j else 0

/-- The composite of a layer and an inner sharing. It has one new aggregate for each class of origins, and its
remainders include the cross terms of these aggregates. -/
noncomputable def Share.layer [DecidableEq X] (σ : Share P') (N : Layer P P') (cls : P.O → Cl) : Share P where
  L := Cl ⊕ σ.L
  J := N.J ⊕ σ.J
  space := Sum.elim (P.classSpace cls) σ.space
  org := Sum.elim N.org fun j => N.parent (σ.org j)
  side := Sum.elim N.side σ.side
  win := Sum.elim N.win σ.win
  rest o := P.cross cls o ⊔ N.rest o ⊔ ⨆ (o') (_ : N.parent o' = o), σ.rest o'
  cof o := Sum.elim (fun c => if c = cls o then P.rightSpace o else ⊥)
    fun l => ⨆ (o') (_ : N.parent o' = o), σ.cof o' l

section Sums
variable [DecidableEq X] (σ : Share P') (N : Layer P P') (cls : P.O → Cl)

/-- Choosing a side of a product chooses the same side of the inner products that are left over from it. -/
theorem Share.layer_live (b : P.O → F2) (U : N.J → Fin 2 → Table X) (U' : σ.J → Fin 2 → Table X) :
    (σ.layer N cls).live b (Sum.elim U U') = Sum.elim (N.live b U) (σ.live (fun o' => b (N.parent o')) U') :=
  funext fun j => by cases j <;> rfl

/-- A sum over the aggregates of the composite splits into the classes and the inner aggregates. -/
theorem Share.layer_sum_pub (f : (σ.layer N cls).L → Table X) : ∑ l, f l = ∑ c, f (.inl c) + ∑ l, f (.inr l) :=
  Fintype.sum_sum_type f

/-- A sum over the shares of an origin splits into those of the layer and those of its inner products. -/
theorem Share.layer_sum_prod (f : (σ.layer N cls).J → Table X) (o : P.O) :
    ∑ j with (σ.layer N cls).org j = o, f j =
      ∑ j with N.org j = o, f (.inl j) + ∑ o' with N.parent o' = o, ∑ j with σ.org j = o', f (.inr j) := by
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp only [Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fintype.sum_sum_type _

end Sums

variable [Fintype X]

/-- A realization of a layer computes the posts, the inner data, the shares and the remainders from coins and the data.
Data related by `Rel` have the same shares, and their inner data are related by `Rel'`. -/
structure Layer.Maps (N : Layer P P') (cls : P.O → Cl) (Rel : P.Data → P.Data → Prop)
    (Rel' : P'.Data → P'.Data → Prop) (s : ℕ) (η : ℝ) : Type 1 where
  /-- The coins. -/
  Ω : Type
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  /-- The table that is posted for each left component. -/
  post : Ω → P.Data → P.A → Table X
  /-- The data of the products that are left over. -/
  inner : Ω → P.Data → P'.Data
  /-- The two factors of each share. -/
  prod : Ω → P.Data → N.J → Fin 2 → Table X
  /-- The remainders. -/
  rest : Ω → P.Data → P.O → Table X
  post_affine : ∀ ω, IsAffine (post ω)
  inner_affine : ∀ ω, IsAffine (inner ω)
  rest_deg : ∀ ω, DegLE (rest ω) 2
  prod_congr : ∀ ω d d', Rel d d' → prod ω d = prod ω d'
  inner_congr : ∀ ω d d', Rel d d' → Rel' (inner ω d) (inner ω d')
  post_mem : ∀ ω d, P.Valid d → ∀ i, post ω d i ∈ Bl (P.α i)
  inner_valid : ∀ ω d, P.Valid d → P'.Valid (inner ω d)
  prod_mem : ∀ ω d, P.Valid d → ∀ j a, prod ω d j a ∈ Bl (N.win j a)
  rest_mem : ∀ ω d, P.Valid d → ∀ o, rest ω d o ∈ N.rest o
  /-- (Layer-correct) Each product is its posts times its right factor, plus its shares, its remainder and the products
  left over from it. -/
  identity : ∀ ω d, P.Valid d → ∀ o, P.left d o * P.right d o =
    (∑ i with P.orgA i = o, post ω d i) * P.right d o + ∑ j with N.org j = o, prod ω d j 0 * prod ω d j 1 +
      rest ω d o + ∑ o' with N.parent o' = o, P'.left (inner ω d) o' * P'.right (inner ω d) o'
  /-- (Layer-private) The class sums of the posts look uniform, and the shares on the chosen sides can be simulated. -/
  hides : ∀ b : P.O → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → N.J → Fin 2 → Table X),
    (∀ ξ j a, U ξ j a ∈ Bl (N.win j a)) ∧ ∀ d, P.Valid d →
      (law fun ω => (P.classSum cls (post ω d), N.live b (prod ω d))) ≈[s, η]
        law fun p : (∀ c, P.classSpace cls c) × Ξ => (fun c => (p.1 c : Table X), N.live b (U p.2))

attribute [instance] Layer.Maps.finite Layer.Maps.nonempty

variable [DecidableEq X] {σ : Share P'} {N : Layer P P'} {cls : P.O → Cl} {Rel : P.Data → P.Data → Prop}
  {Rel' : P'.Data → P'.Data → Prop} {s : ℕ} {δ η : ℝ}

/-- **Proposition 20.6.** Run the inner sharing, with fresh coins, on what the layer leaves over. It hides the inner
data for every value of the layer's coins, so the two views can be replaced one after the other. -/
theorem Share.Holds.layer (h : σ.Holds Rel' s δ) (M : N.Maps cls Rel Rel' s η) :
    (σ.layer N cls).Holds Rel s (δ + η) := by
  obtain ⟨I⟩ := h
  -- Two bounds on degrees that are used repeatedly.
  have sum_deg {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] {f : ι → P.Data → Table X} {n : ℕ}
      (hf : ∀ i, DegLE (f i) n) : DegLE (fun d => ∑ i with p i, f i d) n := .sum _ fun i _ => hf i
  have post (ω) (p : P.A → Prop) [DecidablePred p] : DegLE (fun d => ∑ i with p i, M.post ω d i) 1 :=
    sum_deg _ fun i => ((IsAffine.apply i).comp (M.post_affine ω)).degLE_pi
  -- The tables of the composite. The foreign part of a class sum goes into the remainder.
  refine ⟨{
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
    hides b := ?_ }⟩
  -- The aggregates, remainders and cofactors keep their degrees, because the inner data are affine in the data.
  · exact l.casesOn (fun c => post _ _) (degLE_pi.1 ((I.pub_deg ω.2).comp_affine (M.inner_affine ω.1)))
  · exact ((DegLE.mul (d := 1) (e := 1) (post _ _) (Pairs.isAffine_right o).degLE_pi).add
      (degLE_pi.1 (M.rest_deg _) o)).add (sum_deg _ (degLE_pi.1 ((I.rest_deg ω.2).comp_affine (M.inner_affine ω.1))))
  · rcases l with c | l
    · simp only [Sum.elim_inl]
      split_ifs
      exacts [(Pairs.isAffine_right o).degLE_pi, .const _]
    · exact sum_deg _ fun o' => degLE_pi.1 (degLE_pi.1 ((I.cof_deg ω.2).comp_affine (M.inner_affine ω.1)) o') l
  -- The remainders and the cofactors lie in their spaces.
  · exact Submodule.add_mem_sup (Submodule.add_mem_sup (hd.others_mul_mem (M.post_mem _ _ hd) o) (M.rest_mem _ _ hd o))
      (sum_mem fun o' ho => Submodule.mem_iSup_of_mem o' (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ho).2
        (I.rest_mem _ _ (M.inner_valid _ _ hd) o')))
  · rcases l with c | l
    · simp only [Share.layer, Sum.elim_inl]
      split_ifs
      exacts [hd.right_mem o, zero_mem _]
    · exact sum_mem fun o' ho => Submodule.mem_iSup_of_mem o' (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ho).2
        (I.cof_mem _ _ (M.inner_valid _ _ hd) o' l))
  -- Insert the inner identities into that of the layer. The foreign part occurs twice and cancels.
  · rw [M.identity ω.1 d hd o, Finset.sum_congr rfl fun o' _ => I.identity ω.2 _ (M.inner_valid ω.1 d hd) o',
      Share.layer_sum_prod, Share.layer_sum_pub]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pairs.classSum_eq, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := σ.L))]
    linear_combination (exp := 1) -ZModModule.add_self (P.others cls (M.post ω.1 d) o * P.right d o)
  -- Simulate the shares of the layer and the inner shares independently.
  · obtain ⟨Ξ, _, _, U, hU, H⟩ := M.hides b
    obtain ⟨Ξ', _, _, U', hU', H'⟩ := I.hides fun o' => b (N.parent o')
    refine ⟨Ξ × Ξ', inferInstance, inferInstance, fun ξ => Sum.elim (U ξ.1) (U' ξ.2),
      fun ξ j => j.casesOn (hU _) (hU' _), fun d hd => ?_⟩
    -- The pair of the two views looks like the pair of the ideal views, and the composite view is a projection of it.
    have both := Indist.pair (unif M.Ω) (H d hd) fun ω => H' _ (M.inner_valid ω d hd)
    have joined := both.map_proj (β := ((σ.layer N cls).L → Table X) × ((σ.layer N cls).J → Fin 2 → Table X))
      (f := fun y => (Sum.elim y.1.1 y.2.1, Sum.elim y.1.2 y.2.2))
      (.prodMk (.sumElim (by fun_prop) (by fun_prop)) (.sumElim (by fun_prop) (by fun_prop)))
    refine (((Indist.of_eq ?_).trans joined).trans (.of_eq ?_)).mono le_rfl (by simp [add_comm])
    · rw [law_prod]
      refine Law.bind_congr _ fun ω => law_congr fun ω' => ?_
      exact Prod.ext rfl (σ.layer_live N cls ..)
    · let e : ((∀ l, (σ.layer N cls).space l) × Ξ × Ξ') ≃ ((∀ c, P.classSpace cls c) × Ξ) × (∀ l, σ.space l) × Ξ' :=
        ((Equiv.sumPiEquivProdPi _).prodCongr (.refl _)).trans (Equiv.prodProdProdComm _ _ _ _)
      rw [← law_pair, law_map, ← law_equiv e]
      exact law_congr fun p => Prod.ext (funext fun l => by cases l <;> rfl) (σ.layer_live N cls ..).symm

end Pke.IndependentFactors
