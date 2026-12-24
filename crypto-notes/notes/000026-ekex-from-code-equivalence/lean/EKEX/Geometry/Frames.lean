import EKEX.Geometry.Minors
import EKEX.Cost.Echelon
import EKEX.Definitions.Commitments

/-! # Lengthening a code by a frame

A self-orthogonal code that takes all values on some coordinates is the same thing as its shortening there together with a
frame. So a uniform frame lengthens a uniform code to a uniform code. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I J : Type} [Fintype J] {h e : ℕ} {C : Code p I} {x : I → ZMod p}

/-- The code `C` together with the vectors `b j`, each extended by a 1 in the new coordinate `j`. -/
def lengthen (C : Code p I) (b : J → I → ZMod p) : Code p (J ⊕ I) where
  carrier := {y | y ∘ Sum.inr - ∑ j, y (.inl j) • b j ∈ C}
  zero_mem' := by simp
  add_mem' {y z} m k := by
    show y ∘ Sum.inr + z ∘ Sum.inr - ∑ j, (y (.inl j) + z (.inl j)) • b j ∈ C
    simpa only [add_smul, sum_add_distrib, add_sub_add_comm] using C.add_mem m k
  smul_mem' c y m := by
    show c • (y ∘ Sum.inr) - ∑ j, (c * y (.inl j)) • b j ∈ C
    simpa only [smul_sub, smul_sum, mul_smul] using C.smul_mem c m

theorem mem_lengthen {b : J → I → ZMod p} {y : J ⊕ I → ZMod p} :
    y ∈ lengthen C b ↔ y ∘ Sum.inr - ∑ j, y (.inl j) • b j ∈ C := Iff.rfl

theorem elim_mem_lengthen {b : J → I → ZMod p} {a : J → ZMod p} : Sum.elim a x ∈ lengthen C b ↔ x - ∑ j, a j • b j ∈ C := Iff.rfl

theorem shortened_lengthen (C : Code p I) (b : J → I → ZMod p) : shortened (lengthen C b) = C := by
  ext x; simp [mem_shortened, elim_mem_lengthen]

theorem projects_lengthen (C : Code p I) (b : J → I → ZMod p) : Projects (lengthen C b) :=
  fun a => ⟨∑ j, a j • b j, by simp [elim_mem_lengthen]⟩

theorem single_mem_lengthen [DecidableEq J] {b : J → I → ZMod p} {j : J} :
    Sum.elim (Pi.single j 1) x ∈ lengthen C b ↔ x - b j ∈ C := by simp [elim_mem_lengthen, Pi.single_apply]

theorem lengthen_shortened [DecidableEq J] {Y : Code p (J ⊕ I)} {b : J → I → ZMod p} (m : ∀ j, Sum.elim (Pi.single j 1) (b j) ∈ Y) :
    lengthen (shortened Y) b = Y := by
  ext y
  rw [mem_lengthen, mem_shortened, ← Y.add_mem_iff_left (Y.sum_mem (t := univ) fun j _ => Y.smul_mem (y (.inl j)) (m j))]
  exact iff_of_eq (congrArg (· ∈ Y) (by ext (j | i) <;> simp [Pi.single_apply]))

variable [Coordinates I] {b b' : Fin e → I → ZMod p}

theorem _root_.EKEX.IsFrame.lengthen (f : IsFrame C b) (d : C.dim = h) : SelfOrthogonal (h + e) (lengthen C b) := by
  have o : Geometry.lengthen C b ≤ (Geometry.lengthen C b).dual := fun y m z k => by
    have inside (a : Fin e → ZMod p) : ∑ j, a j • b j ∈ C.dual := sum_mem fun j _ => Submodule.smul_mem _ _ (f.mem_dual j)
    rw [mem_lengthen] at m k
    rw [← Sum.elim_comp_inl_inr y, ← Sum.elim_comp_inl_inr z, sumElim_dotProduct_sumElim,
      ← sub_add_cancel (y ∘ Sum.inr) (∑ j, y (.inl j) • b j), ← sub_add_cancel (z ∘ Sum.inr) (∑ j, z (.inl j) • b j),
      add_dotProduct, dotProduct_add, dotProduct_add, f.selfOrthogonal m _ k, inside _ _ k, dual_dot (inside _) m]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, f.gram]
    simp [dotProduct, mul_comm]
  have := (projects_lengthen C b).dim_minor o ⊥
  rw [← shortened, shortened_lengthen, dim_bot, Fintype.card_fin] at this
  exact ⟨o, by omega⟩

theorem _root_.EKEX.IsFrame.eq_of_lengthen (f : IsFrame C b) (f' : IsFrame C b') (same : lengthen C b = lengthen C b') : b = b' :=
  funext fun j => (f.reduced j).symm.trans (representative_eq_iff.2
    ⟨single_mem_lengthen.1 (same ▸ single_mem_lengthen.2 (by simp)), (representative_eq_iff.1 (f'.reduced j)).2⟩)

theorem exists_frame_of_projects {Y : Code p (Fin e ⊕ I)} (o : Y ≤ Y.dual) (onto : Projects Y) :
    ∃ b : Fin e → I → ZMod p, IsFrame (shortened Y) b ∧ lengthen (shortened Y) b = Y := by
  have row (j : Fin e) : ∃ x, Sum.elim (Pi.single j 1) x ∈ Y ∧ representative (shortened Y) x = x := by
    obtain ⟨x, m⟩ := onto (Pi.single j 1)
    obtain ⟨near, reduced⟩ := representative_eq_iff.1 (rfl : representative (shortened Y) x = _)
    refine ⟨representative (shortened Y) x, ?_, representative_eq_iff.2 ⟨by simp, reduced⟩⟩
    convert add_mem (mem_shortened.1 near) m using 1
    ext (j | i) <;> simp
  choose b m reduced using row
  refine ⟨b, ⟨orth_minor o bot_le, fun j c k => ?_, fun i j => ?_, reduced⟩, lengthen_shortened m⟩
  · have := o (m j) _ (mem_shortened.1 k)
    rwa [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add] at this
  · have := o (m j) _ (m i)
    rw [sumElim_dotProduct_sumElim] at this
    rw [eq_neg_of_add_eq_zero_right this]
    by_cases k : i = j <;> simp [k, eq_comm]

/-- The lengthenings of `C` are the long codes that shorten to it. -/
theorem randomFrame_lengthen (d : C.dim = h) (ex : ∃ b : Fin e → I → ZMod p, IsFrame C b) :
    (randomFrame C e).map (lengthen C) = uniformOn fun Y => (SelfOrthogonal (h + e) Y ∧ Projects Y) ∧ shortened Y = C :=
  map_uniformOn ex (fun b f => ⟨⟨f.lengthen d, projects_lengthen C b⟩, shortened_lengthen C b⟩)
    (fun _ _ => IsFrame.eq_of_lengthen) fun _ k => k.2 ▸ exists_frame_of_projects k.1.1.1 k.1.2

theorem exists_frame (s : SelfOrthogonal h C) (fits : 2 * h + e ≤ Fintype.card I) (large : 65 ≤ h) :
    ∃ b : Fin e → I → ZMod p, IsFrame C b := by
  have ex := exists_projects (p := p) (I := I) (J := Fin e) (H := h + e) (by simp; omega) (by simp; omega)
  have m := (mem_support_randomCode s.two_mul_le).2 s
  rw [← map_minor (L := ⊥) (g := 0) (h := h) ⟨bot_le, dim_bot⟩ (by simp) ex] at m
  obtain ⟨Y, k, rfl⟩ := Law.mem_support_map.1 m
  obtain ⟨y, onto⟩ := (mem_support_uniformOn ex).1 k
  exact (exists_frame_of_projects y.1 onto).imp fun _ k => k.1

/-- **A uniform frame lengthens a uniform code to a uniform code.** -/
theorem close_lengthen (fits : 2 * h + e ≤ Fintype.card I) (large : 65 ≤ h) :
    Close tiny ((randomCode p I h).bind fun C => (randomFrame C e).map (lengthen C)) (randomCode p (Fin e ⊕ I) (h + e)) := by
  have ex := exists_projects (p := p) (I := I) (J := Fin e) (H := h + e) (by simp; omega) (by simp; omega)
  have c := (close_projects (p := p) (I := I) (J := Fin e) (H := h + e) (by simp; omega) (by simp; omega)).symm
  rw [← Law.map_bind_cond (uniformOn fun Y : Code p (Fin e ⊕ I) => SelfOrthogonal (h + e) Y ∧ Projects Y) (minor ⊥),
    map_minor (g := 0) (h := h) ⟨bot_le, dim_bot⟩ (by simp) ex] at c
  rwa [Law.bind_congr_support _ fun C m => ?_]
  have s := (mem_support_randomCode (by omega)).1 m
  obtain ⟨b, f⟩ := exists_frame s fits large
  rw [randomFrame_lengthen s.2 ⟨b, f⟩]
  exact Eq.symm (cond_uniformOn ⟨_, ⟨f.lengthen s.2, projects_lengthen C b⟩, shortened_lengthen C b⟩)

end EKEX.Geometry
