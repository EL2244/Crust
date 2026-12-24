import EKEX.Geometry.Containment

/-! # Minors of a random code

To shorten a code at some coordinates and reduce it at some pairs is to keep the codewords whose entries there lie in a
small self-orthogonal code `L`, and to delete these entries. A minor of a uniform code is uniform. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I J : Type} {h g H : ℕ} {L : Code p J} {Y : Code p (J ⊕ I)} {x : I → ZMod p}

/-- The codewords whose part on `J` lies in `L`, without that part. -/
def minor (L : Code p J) (Y : Code p (J ⊕ I)) : Code p I :=
  restrict (Y ⊓ L.comap (LinearMap.funLeft (ZMod p) (ZMod p) Sum.inl)) Sum.inr

theorem mem_minor : x ∈ minor L Y ↔ ∃ l ∈ L, Sum.elim l x ∈ Y :=
  mem_restrict.trans ⟨fun ⟨c, m, e⟩ => ⟨c ∘ Sum.inl, m.2, by rw [← e, Sum.elim_comp_inl_inr]; exact m.1⟩,
    fun ⟨_, a, b⟩ => ⟨_, ⟨b, a⟩, rfl⟩⟩

/-- The codewords that vanish on `J`, without that part. -/
def shortened (Y : Code p (J ⊕ I)) : Code p I := minor ⊥ Y

theorem mem_shortened : x ∈ shortened Y ↔ Sum.elim (0 : J → ZMod p) x ∈ Y := by simp [shortened, mem_minor]

theorem minor_restrict {K : Type} (e : K ≃ I) (L : Code p J) (Y : Code p (J ⊕ I)) :
    minor L (Y.restrict (Equiv.sumCongr (.refl J) e)) = (minor L Y).restrict e := by
  ext x; simp only [mem_minor, mem_restrict_equiv]
  exact exists_congr fun l => and_congr_right fun _ => iff_of_eq (congrArg (· ∈ Y) (by ext (j | i) <;> rfl))

/-- The code takes all values on the coordinates `J`. -/
def Projects (Y : Code p (J ⊕ I)) : Prop := ∀ a : J → ZMod p, ∃ x, Sum.elim a x ∈ Y

variable [Fintype I] [Fintype J]

/-- One isometry on each part of the coordinates. -/
def Isom.sum (a : Isom p J) (b : Isom p I) : Isom p (J ⊕ I) :=
  .of ((LinearEquiv.sumArrowLequivProdArrow J I (ZMod p) (ZMod p)).symm.conj (a.map.prodMap b.map)) fun y z =>
    (sumElim_dotProduct_sumElim (a.map (y ∘ .inl)) (a.map (z ∘ .inl)) (b.map (y ∘ .inr)) (b.map (z ∘ .inr))).trans <| by
      rw [a.dot, b.dot]; exact (Fintype.sum_sum_type fun i => y i * z i).symm

theorem Isom.sum_smul (a : Isom p J) (b : Isom p I) (l : J → ZMod p) (x : I → ZMod p) :
    a.sum b • Sum.elim l x = Sum.elim (a • l) (b • x) := rfl

theorem minor_smul (b : Isom p I) (L : Code p J) (Y : Code p (J ⊕ I)) :
    minor L ((1 : Isom p J).sum b • Y) = b • minor L Y := by
  ext x; rw [mem_smul, mem_minor, mem_minor]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [← smul_mem_smul (g := (1 : Isom p J).sum b) (X := Y), Isom.sum_smul, one_smul, smul_inv_smul]

theorem Projects.smul (onto : Projects Y) (b : Isom p I) : Projects ((1 : Isom p J).sum b • Y) := fun a =>
  let ⟨x, m⟩ := onto a; ⟨b • x, (smul_mem_smul (g := (1 : Isom p J).sum b)).2 m⟩

theorem Detects.projects (d : Detects Y (space p (univ.disjSum ∅))) : Projects Y := fun a => by
  classical
  obtain ⟨y, m, z, k, e⟩ := Submodule.mem_sup.1 (d.sup_dual.ge (Submodule.mem_top (x := Sum.elim a 0)))
  rw [dual_space, mem_space] at k
  refine ⟨y ∘ Sum.inr, ?_⟩
  convert m using 1
  ext (j | i)
  · simpa [k (.inl j) (by simp)] using (congrFun e (.inl j)).symm
  · rfl

theorem Projects.dim_minor (onto : Projects Y) (o : Y ≤ Y.dual) (L : Code p J) :
    (minor L Y).dim + Fintype.card J = Y.dim + L.dim := by
  let first := LinearMap.funLeft (ZMod p) (ZMod p) (Sum.inl : J → J ⊕ I)
  have kept (L : Code p J) : L.dim + dim (Y ⊓ LinearMap.ker first) = dim (Y ⊓ L.comap first) := by
    have := Submodule.finrank_map_add_finrank_inf_ker first (Y ⊓ L.comap first)
    rwa [show (Y ⊓ L.comap first).map first = L from le_antisymm (fun _ ⟨_, m, e⟩ => e ▸ m.2) fun l m =>
      let ⟨_, k⟩ := onto l; ⟨_, ⟨k, m⟩, rfl⟩, inf_assoc,
      inf_eq_right.2 (show LinearMap.ker first ≤ L.comap first from Submodule.comap_mono bot_le)] at this
  have deleted := dim_restrict_add_dim_vanishingOn (Y ⊓ L.comap first) Sum.inr
  rw [show vanishingOn (Y ⊓ L.comap first) (Set.range Sum.inr) = ⊥ from bot_unique fun y m => ?_, dim_bot] at deleted
  · have a := kept L; have b := kept ⊤
    rw [Submodule.comap_top, inf_top_eq, ← space_univ, dim_space, card_univ] at b
    change (minor L Y).dim + 0 = _ at deleted
    omega
  have e : y = Sum.elim (y ∘ Sum.inl) 0 := by ext (j | i); exacts [rfl, m.2 _ ⟨i, rfl⟩]
  have z : y ∘ Sum.inl = 0 := dotProduct_eq _ _ fun a => by
    obtain ⟨x, k⟩ := onto a
    have := o k y m.1.1
    rw [e, sumElim_dotProduct_sumElim] at this; simpa using this
  rw [Submodule.mem_bot, e, z]; simp

theorem orth_minor (o : Y ≤ Y.dual) (l : L ≤ L.dual) : minor L Y ≤ (minor L Y).dual := fun x m y k => by
  obtain ⟨a, ma, m⟩ := mem_minor.1 m; obtain ⟨b, mb, k⟩ := mem_minor.1 k
  have := o m _ k
  rwa [sumElim_dotProduct_sumElim, l ma b mb, zero_add] at this

theorem pr_not_projects (d : 2 * H ≤ Fintype.card J + Fintype.card I) (small : Fintype.card J + 65 ≤ H) :
    ((randomCode p (J ⊕ I) H).pr fun Y => ¬Projects Y) ≤ tiny :=
  (Law.pr_mono _ fun _ => mt Detects.projects).trans (pr_not_detects_le (by simpa using d) (by simpa [dim_space] using small))

theorem exists_projects (d : 2 * H ≤ Fintype.card J + Fintype.card I) (small : Fintype.card J + 65 ≤ H) :
    ∃ Y : Code p (J ⊕ I), SelfOrthogonal H Y ∧ Projects Y := by
  obtain ⟨Y, m, k⟩ := Law.exists_not_of_pr_lt_one _ (((pr_not_projects (p := p) d small).trans tiny_le).trans_lt (by norm_num))
  exact ⟨Y, (mem_support_randomCode (by simpa using d)).1 m, not_not.1 k⟩

theorem close_projects (d : 2 * H ≤ Fintype.card J + Fintype.card I) (small : Fintype.card J + 65 ≤ H) :
    Close tiny (randomCode p (J ⊕ I) H) (uniformOn fun Y => SelfOrthogonal H Y ∧ Projects Y) := by
  rw [← cond_uniformOn (exists_projects d small)]
  exact (close_cond _ _).mono (pr_not_projects d small)

/-- Among the codes that take all values on `J`, the minor is exactly uniform. -/
theorem map_minor (l : SelfOrthogonal g L) (size : H + g = h + Fintype.card J)
    (ex : ∃ Y : Code p (J ⊕ I), SelfOrthogonal H Y ∧ Projects Y) :
    (uniformOn fun Y : Code p (J ⊕ I) => SelfOrthogonal H Y ∧ Projects Y).map (minor L) = randomCode p I h := by
  refine eq_randomCode (fun X m => ?_) fun b => ?_
  · obtain ⟨Y, k, rfl⟩ := Law.mem_support_map.1 m
    obtain ⟨s, onto⟩ := (mem_support_uniformOn ex).1 k
    exact ⟨orth_minor s.1 l.1, by have := onto.dim_minor s.1 L; have := s.2; have := l.2; omega⟩
  · conv_rhs => rw [← map_uniformOn ex (R := fun Y => SelfOrthogonal H Y ∧ Projects Y) (f := fun Y => (1 : Isom p J).sum b • Y)
      (fun Y k => ⟨selfOrthogonal_smul.2 k.1, k.2.smul b⟩) (fun _ _ _ _ e => MulAction.injective _ e)
      fun Y k => ⟨_, ⟨selfOrthogonal_smul.2 k.1, k.2.smul b⁻¹⟩, by
        rw [← mul_smul, show (1 : Isom p J).sum b * (1 : Isom p J).sum b⁻¹ = 1 from Isom.ext fun y => by
          rw [← Sum.elim_comp_inl_inr y, mul_smul, Isom.sum_smul, Isom.sum_smul, smul_inv_smul]; rfl, one_smul]⟩]
    simp only [Law.map_map, minor_smul]

/-- **A minor of a uniform code is uniform.** -/
theorem close_minor (l : SelfOrthogonal g L) (size : H + g = h + Fintype.card J)
    (d : 2 * H ≤ Fintype.card J + Fintype.card I) (large : g + 65 ≤ h) :
    Close tiny ((randomCode p (J ⊕ I) H).map (minor L)) (randomCode p I h) :=
  map_minor l size (exists_projects d (by omega)) ▸ (close_projects d (by omega)).map (minor L)

theorem close_shortened (size : H = h + Fintype.card J) (d : 2 * h + Fintype.card J ≤ Fintype.card I) (large : 65 ≤ h) :
    Close tiny ((randomCode p (J ⊕ I) H).map shortened) (randomCode p I h) :=
  close_minor (g := 0) ⟨bot_le, dim_bot⟩ size (by omega) large

end EKEX.Geometry
