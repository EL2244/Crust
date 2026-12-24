import MappingClasses.Hardness.Tubes

/-!
# The tubes can be slid into any order

Two neighbouring holes are exchanged by sliding one around the other, and so are two neighbouring spheres. These
exchanges take multitwists to multitwists. Hence every symmetry of the graph is induced by a conjugator.
-/

noncomputable section

namespace MappingClasses.Hardness

open Function Sum

variable {V E : Type}

/-- Some homomorphism takes the loop `r` to `r'` and carries `f` over to `f'`. When `r = r'` is the loop around the
puncture, such a homomorphism is a mapping class, so we need not keep track of inverses. -/
def Similar (r : Loops E) (f : Loops E →* Loops E) (r' : Loops E) (f' : Loops E →* Loops E) : Prop :=
  ∃ ψ : Loops E →* Loops E, ψ r = r' ∧ ψ.comp f = f'.comp ψ

theorem Similar.trans {r r' r'' : Loops E} {f f' f'' : Loops E →* Loops E} (h : Similar r f r' f')
    (h' : Similar r' f' r'' f'') : Similar r f r'' f'' := by
  obtain ⟨ψ, rfl, conj⟩ := h
  obtain ⟨ψ', rfl, conj'⟩ := h'
  exact ⟨ψ'.comp ψ, rfl, by rw [MonoidHom.comp_assoc, conj, ← MonoidHom.comp_assoc, conj']; rfl⟩

/-- Any reordering of a list is made of exchanges of neighbours. -/
private theorem similar_of_exchange {κ : Type} (r : List κ → Loops E) (f : List κ → Loops E →* Loops E)
    (exchange : ∀ p a b q, (p ++ a :: b :: q).Nodup →
      Similar (r (p ++ a :: b :: q)) (f (p ++ a :: b :: q)) (r (p ++ b :: a :: q)) (f (p ++ b :: a :: q)))
    {l l' : List κ} (perm : l.Perm l') (nodup : l.Nodup) : Similar (r l) (f l) (r l') (f l') := by
  suffices ∀ p, (p ++ l).Nodup → Similar (r (p ++ l)) (f (p ++ l)) (r (p ++ l')) (f (p ++ l')) from this [] nodup
  clear nodup
  induction perm with
  | nil => exact fun _ _ => ⟨.id _, rfl, rfl⟩
  | cons a _ ih => exact fun p => by simpa only [List.append_assoc, List.singleton_append] using ih (p ++ [a])
  | swap b a q => exact fun p => exchange p a b q
  | trans perm _ ih ih' => exact fun p nodup => (ih p nodup).trans (ih' p ((perm.append_left p).nodup_iff.1 nodup))

/-- Conjugating a factor by the next one exchanges the two. -/
private theorem apply_prod_exchange {κ : Type} (ψ : Loops E →* Loops E) (g : κ → Loops E) {p q : List κ} {a b : κ}
    (nodup : (p ++ a :: b :: q).Nodup) (moved : ψ (g a) = g b * g a * (g b)⁻¹) (fixed : ∀ c, c ≠ a → ψ (g c) = g c) :
    ψ ((p ++ a :: b :: q).map g).prod = ((p ++ b :: a :: q).map g).prod := by
  have away (l : List κ) (h : a ∉ l) : ψ (l.map g).prod = (l.map g).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun c mem => fixed c fun eq => h (eq ▸ mem))
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul]
  rw [away p (by grind), away q (by grind), moved, fixed b (by grind)]
  simp [mul_assoc]

variable [DecidableEq V] (sphere : E ⊕ E → V) (d : V ⊕ E ⊕ E → ℕ)

/-- The order of the holes in the spheres does not matter. -/
theorem similar_of_perm_holes {holes holes' : List (E ⊕ E)} (perm : holes.Perm holes') (nodup : holes.Nodup)
    (spheres : List V) : Similar (rim sphere holes spheres) (multitwist sphere holes d)
      (rim sphere holes' spheres) (multitwist sphere holes' d) := by
  classical
  refine similar_of_exchange (rim sphere · spheres) (multitwist sphere · d) (fun p a b q nodup => ?_) perm nodup
  have necks (v : V) : slide (fun h => if h = a then holeIn sphere (sphere a) b else 1)
      (neck sphere (p ++ a :: b :: q) v) = neck sphere (p ++ b :: a :: q) v := by
    refine apply_prod_exchange _ _ nodup ?_ fun c ne => ?_
    · by_cases mem : sphere a = v
      · rw [holeIn.eq_def sphere v a, ite_eq_left mem, slide_hole, ite_eq_left rfl, mem]
      · simp [holeIn.eq_def sphere v a, mem]
    · by_cases mem : sphere c = v <;> simp [holeIn.eq_def sphere v c, mem, slide_hole, ne]
  refine ⟨slide fun h => if h = a then holeIn sphere (sphere a) b else 1, ?_, ?_⟩
  · simp only [rim, map_list_prod, List.map_map, comp_def, necks]
  · refine (slide_comp ..).trans (.trans (congrArg _ (funext fun h => ?_)) (slide_comp ..).symm)
    rw [map_mul, map_pow, map_pow, necks, slide_hole, conj_pow, ← multitwist, holeIn]
    split_ifs with eq mem
    · simp [multitwist_hole, eq, mem, mul_assoc]
    all_goals simp

/-- The order of the spheres around the hub does not matter. -/
theorem similar_of_perm_spheres (holes : List (E ⊕ E)) {spheres spheres' : List V} (perm : spheres.Perm spheres')
    (nodup : spheres.Nodup) : Similar (rim sphere holes spheres) (multitwist sphere holes d)
      (rim sphere holes spheres') (multitwist sphere holes d) := by
  refine similar_of_exchange (rim sphere holes) (fun _ => multitwist sphere holes d) (fun p a b q nodup => ?_)
    perm nodup
  have moved (v : V) := apply_neck sphere holes (slide fun h => if sphere h = a then neck sphere holes b else 1)
    (v := v) (u := if v = a then neck sphere holes b else 1) fun h mem => by rw [slide_hole, mem]
  refine ⟨_, apply_prod_exchange _ _ nodup (by simpa using moved a) fun c ne => by simpa [ne] using moved c, ?_⟩
  refine (slide_comp ..).trans (.trans (congrArg _ (funext fun h => ?_)) (slide_comp ..).symm)
  rw [map_mul, map_pow, map_pow, moved, slide_hole, conj_pow, conj_pow, ← multitwist]
  split_ifs <;> simp [multitwist_neck, mul_assoc]

/-- A symmetry of the graph conjugates each multitwist to the one with the permuted exponents. -/
theorem similar_of_symmetry {holes : List (E ⊕ E)} {spheres : List V} (nodup : holes.Nodup) (all : ∀ h, h ∈ holes)
    (nodup' : spheres.Nodup) (all' : ∀ v, v ∈ spheres) (σ : Equiv.Perm E) (τ : Equiv.Perm V) (d' : V ⊕ E ⊕ E → ℕ)
    (incidence : ∀ h, sphere (σ.sumCongr σ h) = τ (sphere h)) (onNecks : ∀ v, d' (inl (τ v)) = d (inl v))
    (onHoles : ∀ h, d' (inr (σ.sumCongr σ h)) = d (inr h)) :
    Similar (rim sphere holes spheres) (multitwist sphere holes d)
      (rim sphere holes spheres) (multitwist sphere holes d') := by
  have perm {κ : Type} {l : List κ} (nodup : l.Nodup) (all : ∀ k, k ∈ l) (π : Equiv.Perm κ) : (l.map π).Perm l :=
    (List.perm_ext_iff_of_nodup (nodup.map π.injective) nodup).2 fun k =>
      iff_of_true (List.mem_map.2 ⟨π.symm k, all _, π.apply_symm_apply k⟩) (all k)
  -- Rename the generators, and then restore the two orders.
  refine .trans (.trans ?_ (similar_of_perm_holes sphere d' (perm nodup all (σ.sumCongr σ))
    (nodup.map (Equiv.injective _)) _)) (similar_of_perm_spheres sphere d' holes (perm nodup' all' τ)
      (nodup'.map τ.injective))
  have ends (h : E ⊕ E) : FreeGroup.map (σ.sumCongr σ) (hole h) = hole (σ.sumCongr σ h) := by
    cases h <;> simp [hole, FreeGroup.map.of]
  have tube (h : E ⊕ E) : (σ.sumCongr σ h).elim inl inl = σ.sumCongr σ (h.elim inl inl) := by cases h <;> rfl
  generalize σ.sumCongr σ = π at *
  have necks (v : V) : FreeGroup.map π (neck sphere holes v) = neck sphere (holes.map π) (τ v) := by
    simp only [neck, map_list_prod, List.map_map, comp_def, holeIn, incidence, τ.injective.eq_iff,
      apply_ite (FreeGroup.map π), ends, map_one]
  refine ⟨FreeGroup.map π, ?_, ?_⟩
  · simp only [rim, map_list_prod, List.map_map, comp_def, necks]
  · refine FreeGroup.ext_hom _ _ fun h => ?_
    simp only [MonoidHom.comp_apply, multitwist, slide_of, map_mul, map_inv, map_pow, FreeGroup.map.of, necks, ends,
      tube, incidence, onNecks, onHoles]

end MappingClasses.Hardness
