import AESIndependence.Rounds.Keyed

/-!
# Parts that are mixed side by side

The words of a column, and the columns of the state, get independent parts of each key. If the keys mix every part with
the factor `α`, then they mix all parts together with the same factor. The paper says this with tensor products. Here
the parts are added one at a time, and all that is used is that maps of different parts commute.
-/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)

/-! ## Operators made from commuting groups -/

section Commuting

variable {G E κ : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : OrthRep G E)
  {A B X Y : Subgroup G} {L L' : E →ₗ[ℝ] E}

/-- The transition operator with keys from the group `X`. -/
private def keyedBy (X : Subgroup G) : List G → E →ₗ[ℝ] E
  | [] => ρ.avg X
  | g :: gs => keyedBy X gs ∘ₗ ρ g ∘ₗ ρ.avg X

/-- `L` is made from the elements of `A`: it commutes with whatever commutes with them. -/
private def MadeFrom (A : Subgroup G) (L : E →ₗ[ℝ] E) : Prop :=
  ∀ K : E →ₗ[ℝ] E, (∀ g ∈ A, ∀ f, K (ρ g f) = ρ g (K f)) → ∀ f, K (L f) = L (K f)

private theorem madeFrom_avg (hX : X ≤ A) : MadeFrom ρ A (ρ.avg X) :=
  fun K hK => ρ.map_avg ρ K fun g hg => hK g (hX hg)

private theorem madeFrom_step (hX : X ≤ A) {g : G} (hg : g ∈ A) : MadeFrom ρ A (ρ g ∘ₗ ρ.avg X) :=
  fun K hK f => (hK g hg _).trans (congrArg (ρ g) (madeFrom_avg ρ hX K hK f))

private theorem madeFrom_keyedBy (hX : X ≤ A) {g : κ → G} (hg : ∀ k, g k ∈ A) :
    ∀ l : List κ, MadeFrom ρ A (keyedBy ρ X (l.map g))
  | [] => madeFrom_avg ρ hX
  | k :: l => fun K hK f => (madeFrom_keyedBy hX hg l K hK _).trans (congrArg _ (madeFrom_step ρ hX (hg k) K hK f))

omit [Finite G] in
variable {ρ} in
private theorem MadeFrom.comm (h : MadeFrom ρ A L) (h' : MadeFrom ρ (.centralizer A) L') (f : E) :
    L (L' f) = L' (L f) :=
  h' L (fun b hb f => (h (ρ b) (fun a ha f => by rw [← ρ.mul_apply, ← hb a ha, ρ.mul_apply]) f).symm) f

private theorem avg_sup_of_commuting (hX : X ≤ A) (hY : Y ≤ .centralizer A) : ρ.avg (X ⊔ Y) = ρ.avg X ∘ₗ ρ.avg Y :=
  LinearMap.ext <| ρ.avg_sup <| (hY.trans (Subgroup.centralizer_le hX)).trans (Subgroup.centralizer_le_normalizer _)

/-- Two ciphers in commuting groups may be run together or one after the other. -/
private theorem keyedBy_sup (hX : X ≤ A) (hY : Y ≤ .centralizer A) {g h : κ → G} (hg : ∀ k, g k ∈ A)
    (hh : ∀ k, h k ∈ Subgroup.centralizer (A : Set G)) (l : List κ) :
    keyedBy ρ (X ⊔ Y) (l.map fun k => g k * h k) = keyedBy ρ X (l.map g) ∘ₗ keyedBy ρ Y (l.map h) := by
  induction l with
  | nil => exact avg_sup_of_commuting ρ hX hY
  | cons k l ih =>
    refine LinearMap.ext fun f => ?_
    have past_step := (madeFrom_avg ρ hX).comm (L' := ρ (h k)) fun K hK => hK _ (hh k)
    have past_rest := (madeFrom_step ρ hX (hg k)).comm (madeFrom_keyedBy ρ hY hh l)
    simp only [LinearMap.comp_apply] at past_rest
    simp only [List.map_cons, keyedBy, ih, avg_sup_of_commuting ρ hX hY, LinearMap.comp_apply, ρ.mul_apply, past_rest,
      past_step]

end Commuting

/-! ## The parts of a state -/

variable {V W ι : Type} [DecidableEq ι] {t : ℕ}

/-- The layer `g`, on the parts in `s` only. -/
private def layerOn (s : Finset ι) (g : ι → Perm W) : Perm (ι → W) := layer fun i => if i ∈ s then g i else 1

private theorem layerOn_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    layerOn (W := W) (insert i s) = fun g => onPart i (g i) * layerOn s g := by
  ext g x j
  by_cases hj : j = i <;> simp [layerOn, onPart_apply, hj, hi]

private theorem layerOn_empty : layerOn (W := W) (∅ : Finset ι) = fun _ => 1 := by ext; simp [layerOn]

private theorem layerOn_univ [Fintype ι] : layerOn (W := W) (.univ : Finset ι) = layer := by ext; simp [layerOn]

private theorem layer_commutes {g : ι → Perm W} {i : ι} (h : g i = 1) :
    layer g ∈ Subgroup.centralizer ((onPart (W := W) i).range : Set _) := by
  rintro _ ⟨π, rfl⟩
  ext x j
  by_cases hj : j = i <;> simp [onPart_apply, hj, h]

theorem each_eq_iSup [Fintype ι] (U : Subgroup (Perm W)) : each ι U = ⨆ i, U.map (onPart i) := by
  refine le_antisymm (fun π hπ => ?_) (iSup_le fun i => by rintro _ ⟨g, hg, rfl⟩; exact onPart_mem_each hg i)
  obtain ⟨g, hg, rfl⟩ := mem_each.1 hπ
  rw [← layerOn_univ]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => rw [layerOn_empty]; exact one_mem _
  | insert i s hi ih =>
    rw [layerOn_insert hi]
    exact mul_mem (le_iSup (fun i => U.map (onPart i)) i ⟨_, hg i, rfl⟩) ih

omit [DecidableEq ι] in
theorem each_translations [AddCommGroup W] : each ι (translations W) = translations (ι → W) := by
  refine le_antisymm (fun π hπ => ?_)
    (by rintro _ ⟨u, rfl⟩; exact mem_each.2 ⟨_, fun i => addKey_mem (u i), by ext; rfl⟩)
  obtain ⟨g, hg, rfl⟩ := mem_each.1 hπ
  choose u hu using hg
  exact ⟨u, by ext; simp [← hu]⟩

omit [DecidableEq ι] in
/-- Any layer normalises the group of the even permutations of each part. -/
theorem layer_normalizes [Fintype W] [DecidableEq W] (g : ι → Perm W) :
    layer g ∈ normalizer (each ι (alternatingGroup W)) := by
  have conj (g : ι → Perm W) {π} (hπ : π ∈ each ι (alternatingGroup W)) :
      layer g * π * (layer g)⁻¹ ∈ each ι (alternatingGroup W) := by
    obtain ⟨h, hh, rfl⟩ := mem_each.1 hπ
    exact layer_mem_each (g := fun i => g i * h i * (g i)⁻¹) fun i => (normalizes_alternating (g i) _).1 (hh i)
  refine fun π => ⟨conj g, fun hπ => ?_⟩
  simpa [← layer_inv, mul_assoc] using conj (fun i => (g i)⁻¹) hπ

/-- Once the rest of the `t` states is fixed, a function on tuples of states is a function on tuples of one part. -/
theorem tuples_embedsIn [Fintype V] [Fintype W] {K : Type} [Fintype K] (φ : Perm W →* Perm V) (e : K × W ≃ V)
    (he : ∀ g k w, φ g (e (k, w)) = e (k, g w)) : ((tuples V t).comp φ).EmbedsIn (tuples W t) := by
  obtain ⟨slice, hslice⟩ : ∃ slice : (Fin t → K) → TupleSpace V t →ₗ[ℝ] TupleSpace W t,
      ∀ k f w, slice k f w = f fun j => e (k j, w j) :=
    ⟨fun k => ⟨⟨fun f => .toLp 2 fun w => f fun j => e (k j, w j), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  refine ⟨_, inferInstance, slice, fun k g f => PiLp.ext fun w => ?_, fun f => ?_⟩
  · simp only [hslice, OrthRep.comp_apply, tuples_apply, ← map_inv, he]
  · simp only [EuclideanSpace.real_norm_sq_eq, hslice]
    rw [← Fintype.sum_prod_type']
    exact (((arrowProdEquivProdArrow _ _ _).symm.trans (piCongrRight fun _ => e)).sum_comp fun x => f x ^ 2).symm

theorem tuples_onPart [Fintype ι] [Fintype W] (i : ι) : ((tuples (ι → W) t).comp (onPart i)).EmbedsIn (tuples W t) := by
  refine tuples_embedsIn _ ((prodComm _ _).trans (funSplitAt i W).symm) fun g k w => funext fun j => ?_
  by_cases hj : j = i <;> simp [onPart_apply, hj]

/-- If the keys mix every part with the factor `α`, they mix all parts together with the same factor. -/
theorem Mixes.layer [Fintype ι] [AddCommGroup W] [Fintype W] {U : Subgroup (Perm W)} {α : ℝ}
    (gs : List (ι → Perm W)) (h : ∀ i, Mixes (gs.map (· i)) t U α) (hα : α ^ 2 ≤ 1) :
    Mixes (gs.map layer) t (each ι U) α := by
  set ρ := tuples (ι → W) t
  have one (i : ι) : Damps (keyedBy ρ ((translations W).map (onPart i)) (gs.map fun g => onPart i (g i)))
      (ρ.avg (U.map (onPart i))) α := by
    have same (gs : List (ι → Perm W)) : keyedBy ρ ((translations W).map (onPart i)) (gs.map fun g => onPart i (g i)) =
        (ρ.comp (onPart i)).keyed (gs.map (· i)) := by
      induction gs with
      | nil => exact (ρ.avg_comp _ _).symm
      | cons g gs ih => simp only [List.map_cons, keyedBy, OrthRep.keyed, ih, OrthRep.avg_comp, OrthRep.comp_apply]
    rw [same, ← ρ.avg_comp]
    exact (h i).embedded (tuples_onPart i)
  have several (s : Finset ι) : Damps (keyedBy ρ (s.sup fun i => (translations W).map (onPart i)) (gs.map (layerOn s)))
      (ρ.avg (s.sup fun i => U.map (onPart i))) α := by
    induction s using Finset.induction with
    | empty =>
      have idle (gs : List (ι → Perm W)) (f) : keyedBy ρ ⊥ (gs.map fun _ => 1) f = f := by
        induction gs with
        | nil => exact ρ.avg_bot f
        | cons g gs ih =>
          simp only [List.map_cons, keyedBy, LinearMap.comp_apply, OrthRep.avg_bot, OrthRep.one_apply, ih]
      intro f
      simp only [Finset.sup_empty, layerOn_empty, idle, OrthRep.avg_bot]
      linarith
    | insert i s hi ih =>
      have here (X : Subgroup (Perm W)) : X.map (onPart i) ≤ (onPart i).range := X.map_le_range _
      have others (X : Subgroup (Perm W)) :
          (s.sup fun j => X.map (onPart j)) ≤ .centralizer (onPart (W := W) i).range :=
        Finset.sup_le fun j hj => by rintro _ ⟨g, -, rfl⟩; exact layer_commutes (ite_eq_right fun e : i = j => hi (e ▸ hj))
      rw [Finset.sup_insert, Finset.sup_insert, layerOn_insert hi, avg_sup_of_commuting ρ (here _) (others _),
        keyedBy_sup ρ (here _) (others _) (fun g => ⟨g i, rfl⟩) (h := layerOn s) fun g => layer_commutes (ite_eq_right hi)]
      exact (one i).comp ih hα (ρ.isProjection _) (ρ.isProjection _)
        ((madeFrom_avg ρ (here U)).comm (madeFrom_keyedBy ρ (others _) (fun g => layer_commutes (ite_eq_right hi)) gs))
        ((madeFrom_avg ρ (here U)).comm (madeFrom_avg ρ (others U)))
  have same (gs : List (Perm (ι → W))) : keyedBy ρ (translations _) gs = ρ.keyed gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [keyedBy, OrthRep.keyed, ih]
  have all := several .univ
  rwa [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup, ← each_eq_iSup, ← each_eq_iSup, each_translations,
    layerOn_univ, same] at all

end AESIndependence
