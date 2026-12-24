import MappingClasses.Closed.Pieces.Existence
import MappingClasses.Closed.Pieces.Restrict
import MappingClasses.Gluing.Glue
import MappingClasses.Gluing.Screws

/-!
# Gluing classes of the pieces of closed surfaces

Classes between the pieces that agree on which ends are joined can be glued to a class of the closed surfaces, with any
prescribed twisting along the curves. The twisting is recorded by the *seams* of `Gluing/Seams`: at each curve, the
restrictions of one lift to the regions on its two sides.

We put the two punctures on corresponding curves, map the one pair of pants to the other, and glue the punctured
surfaces. Then we fill the punctures in.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T T' : Triangulation} {W : Set T.Circle} {W' : Set T'.Circle} {I I' E E' : Type}
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'}
  {σ : I → I'} {ψ : I → Perm Cusp} {G : E → Perm Cusp}

/-- To obtain given seams, it is enough to take one path `e x` across each curve to a path `e' x`, where `S` picks one
side of each curve. The choice of the paths is made up for by adding `n x` turns at the end `x`. -/
theorem Atlas.IsGluing.exists_turns_of_paths {π π' : Type} [Group π] [Group π'] {A : Atlas piece pieceOf cusp opp π}
    {A' : Atlas piece' pieceOf' cusp' opp' π'} {η : E → E'} (glue : A.IsGluing A' σ ψ η G) {S : E → Prop}
    (hS : ∀ x, S (opp x) ↔ ¬ S x) {e : E → π} {e' : E → π'}
    (he : ∀ x, S x → e x * A.side (opp x) * (e x)⁻¹ = (A.side x)⁻¹)
    (he' : ∀ x, S x → e' x * A'.side (opp' (η x)) * (e' x)⁻¹ = (A'.side (η x))⁻¹) :
    ∃ n : E → ℤ, ∀ (Φ : π →* π') (c : E → π'),
      (∀ x, A.Restricts A' Φ (pieceOf x) (pieceOf' (η x)) (A'.loop (η x) ^ n x * G x) (c x)) →
      (∀ x, S x → Φ (e x) * c (opp x) = c x * e' x) → A.HasSeams A' Φ η G := by
  classical
  choose ne k hk using fun x s => A.eq_zpow_mul_door (he x s)
  choose ne' k' hk' using fun x s => A'.eq_zpow_mul_door (he' x s)
  let n (x : E) : ℤ := if s : S x then k' x s - k x s else 0
  refine ⟨n, fun Φ c r across => ?_⟩
  replace r (x) : A.Restricts A' Φ (pieceOf x) (pieceOf' (η x)) (G x) (c x * A'.side (η x) ^ n x) := by
    simpa [Atlas.loop] using (r x).loop_mul (-n x)
  have door (x) (s : S x) :
      Φ (A.door x) * (c (opp x) * A'.side (η (opp x)) ^ n (opp x)) = c x * A'.side (η x) ^ n x * A'.door (η x) := by
    have eq := across x s
    rw [hk x s, hk' x s, map_mul, map_zpow, (r x).map_side (glue.map_cusp x), conj_zpow, mul_assoc] at eq
    rw [← mul_assoc, eq_inv_mul_of_mul_eq eq]
    simp only [n, dite_eq_left s, dite_eq_right (mt (hS x).1 (not_not.2 s))]
    group
  refine ⟨glue.map_opp, glue.map_cusp, _, r, fun x _ => ?_⟩
  by_cases s : S x
  · exact ⟨ne' x s, door x s⟩
  have back := door _ ((hS x).2 s)
  rw [A.opp_opp, A.door_opp, map_inv, inv_mul_eq_iff_eq_mul] at back
  exact ⟨by simpa only [glue.map_opp, A'.opp_opp] using (ne' _ ((hS x).2 s)).symm,
    by simp [back, glue.map_opp, A'.door_opp, mul_assoc]⟩

namespace ClosedCut

variable [T.IsClosed] [T'.IsClosed] (C : ClosedCut T W piece pieceOf cusp opp)
  (C' : ClosedCut T' W' piece' pieceOf' cusp' opp')

section

variable {C} {x₀ : E} {Y : Triangulation} {y : Option Bool → Cusp} {c : Cusp → Cusp}
  (h : T.CutsInto (T.curvesOver W C.arc) (fun i : Option I => i.elim Y piece)
    (Sum.elim (fun x => some (pieceOf x)) fun _ => none) (Sum.elim cusp y) (oppWithPants opp x₀) (·.elim c C.collapse))

open Classical in
/-- A path of the punctured surface across the end `x`. At `x₀` it continues through the pair of pants. -/
private def path (x : E) : T.deck :=
  if x = x₀ then h.atlas.door (.inl x) * h.atlas.door (.inr (some false)) else h.atlas.door (.inl x)

/-- On the closed surface, this path leads from the end `x` to its opposite. -/
private theorem path_conj (pants : Y.IsPants y) {x : E} (ne : x ≠ opp x₀) :
    T.fill (path h x) * C.atlas.side (opp x) * (T.fill (path h x))⁻¹ = (C.atlas.side x)⁻¹ := by
  have side (x) : C.atlas.side x = T.fill (h.atlas.side (.inl x)) :=
    Subtype.ext ((C.chart_val (loop_mem ..)).trans (congrArg T.push (h.side_eq_rim (.inl x)).symm))
  have door {x z} (eq : oppWithPants opp x₀ x = z) (ne : z ≠ x) :
      T.fill (h.atlas.door x) * T.fill (h.atlas.side z) * (T.fill (h.atlas.door x))⁻¹ =
        (T.fill (h.atlas.side x))⁻¹ := by
    subst eq
    simpa using congrArg T.fill (h.atlas.door_conj ne)
  rw [side, side, path]
  split_ifs with eq
  swap
  · exact door (by simp [oppWithPants, eq, ne]) (by simpa using C.opp_ne x)
  subst eq
  -- Once the puncture is filled in, the two other ends of the pair of pants are parallel.
  have parallel : T.fill (h.atlas.side (.inr (some true))) = (T.fill (h.atlas.side (.inr (some false))))⁻¹ := by
    obtain ⟨-, p, loop⟩ := (h.side_cases (.inr none)).resolve_right fun k => k.1 rfl
    have filled : T.fill (h.atlas.side (.inr none)) = 1 := Subtype.ext ((congrArg T.push loop).trans (push_loop p))
    have one := (congrArg (h.atlas.chart none) pants).trans (h.atlas.chart_one none)
    rw [h.atlas.chart_mul (i := none) (mul_mem (Y.loop_mem _) (Y.loop_mem _)) (Y.loop_mem _),
      h.atlas.chart_mul (i := none) (Y.loop_mem _) (Y.loop_mem _)] at one
    replace one :
      h.atlas.side (.inr none) * h.atlas.side (.inr (some true)) * h.atlas.side (.inr (some false)) = 1 := one
    exact eq_inv_of_mul_eq_one_left (by simpa [filled] using congrArg T.fill one)
  rw [← door (x := .inl x) (z := .inr (some true)) (by simp [oppWithPants]) (by simp), parallel,
    ← door (x := .inr (some false)) (z := .inl (opp x)) rfl (by simp), map_mul]
  group

end

/-- Gluing, if the punctures lie on corresponding curves. -/
private theorem exists_hasSeams_of_corresponding {η : E ≃ E'} (glue : C.atlas.IsGluing C'.atlas σ ψ η G) {x₀ : E}
    (here : (C.wallOf x₀).SameCurve (T.point C.arc)) (here' : (C'.wallOf (η x₀)).SameCurve (T'.point C'.arc)) :
    ∃ (φ : Perm Cusp) (hφ : IsLift T T' φ), C.atlas.HasSeams C'.atlas hφ.onPi η G := by
  -- Put the two pairs of pants back, and map the one to the other.
  obtain ⟨Y, y, c, pants, h⟩ := C.exists_cutsInto here
  obtain ⟨Y', y', c', pants', h'⟩ := C'.exists_cutsInto here'
  obtain ⟨g, hg, corners⟩ := exists_isLift_of_loops pants pants'
  -- Pick one side of each curve, with `x₀` among them, and see how many turns have to be added there.
  obtain ⟨S, hS, forward⟩ : ∃ S : E → Prop, (∀ x, S (opp x) ↔ ¬ S x) ∧ ∀ x, S x → x ≠ opp x₀ := by
    obtain ⟨S, hS⟩ := C.atlas.exists_orientation
    replace hS (x) := hS x (C.opp_ne x)
    exact ⟨fun x => S x ↔ S x₀, fun x => by simp only [hS]; tauto, by rintro _ s rfl; simp [hS] at s⟩
  obtain ⟨n, enough⟩ := glue.exists_turns_of_paths hS (fun x s => path_conj h pants (forward x s))
    fun x s => path_conj h' pants' (glue.map_opp x₀ ▸ η.injective.ne (forward x s))
  have turned := glue.loop_mul n
  -- Glue the punctured surfaces.
  obtain ⟨φ, hφ, -, -, b, r, door⟩ := h.exists_isLift_hasSeams h' (σ := Option.map σ) (ψ := (·.elim g ψ))
    (η := η.sumCongr (.refl _)) (G := Sum.elim (fun x => C'.atlas.loop (η x) ^ n x * G x) fun _ => g)
    { isLift := by rintro (_ | i); exacts [hg, glue.isLift i]
      map_opp := by
        have opps (x) : opp' (η x) = η (opp x) := (glue.map_opp x).symm
        rintro (x | _ | _ | _)
        · show Sum.map η id (oppWithPants opp x₀ (.inl x)) = oppWithPants opp' (η x₀) (.inl (η x))
          rw [oppWithPants, oppWithPants, opps, opps]
          grind [η.injective]
        exacts [rfl, congrArg Sum.inl (glue.map_opp x₀), rfl]
      map_piece := by rintro (x | k); exacts [congrArg some (glue.map_piece x), rfl]
      map_cusp := by rintro (x | _ | _ | _); exacts [turned.map_cusp x, corners.1, corners.2.2, corners.2.1]
      mem := by rintro (x | k); exacts [turned.mem x, (mul_inv_cancel g).symm ▸ one_mem Y'.deck] }
  -- Fill the punctures in. It remains to see that the class takes the path across each curve to the corresponding path.
  obtain ⟨k, equivariant, restricts⟩ := C.exists_restricts_of_induces C' hφ
  refine ⟨φ, hφ, enough hφ.onPi.toMonoidHom (fun x => k (b (.inl x)))
    (fun x => restricts _ _ _ _ ((h.restricts_iff h' hφ).1 (r (.inl x)))) fun x s => ?_⟩
  suffices hφ.deckEquiv (path h x) * b (.inl (opp x)) = b (.inl x) * path h' (η x) by
    have left := equivariant (path h x) (b (.inl (opp x))) 1
    have right := equivariant 1 (b (.inl x)) (path h' (η x))
    simp only [map_one, mul_one, one_mul] at left right
    exact left.symm.trans (this ▸ right)
  replace door {x z} (eq : oppWithPants opp x₀ x = z) (ne : z ≠ x) := eq ▸ (door x (eq ▸ ne)).2
  by_cases eq : x = x₀
  · rw [path, path, ite_eq_left eq, ite_eq_left (congrArg η eq)]
    have first := door (x := .inl x) (z := .inr (some true)) (by simp [oppWithPants, eq]) (by simp)
    rw [map_mul, mul_assoc, door (x := .inr (some false)) (z := .inl (opp x)) (by simp [oppWithPants, eq]) (by simp),
      (r (.inr (some true))).translate_eq (r (.inr (some false))), ← mul_assoc, first, mul_assoc]
    rfl
  · rw [path, path, ite_eq_right eq, ite_eq_right (η.injective.ne eq)]
    exact door (x := .inl x) (z := .inl (opp x)) (by simp [oppWithPants, eq, forward x s]) (by simpa using C.opp_ne x)

/-- **Gluing.** Classes between the pieces of two closed surfaces that fit together are the restrictions of a class,
whose seams can be prescribed. -/
theorem exists_isLift_hasSeams {η : E ≃ E'} (glue : C.atlas.IsGluing C'.atlas σ ψ η G) :
    ∃ (φ : Perm Cusp) (hφ : IsLift T T' φ), C.atlas.HasSeams C'.atlas hφ.onPi η G := by
  -- Cut the second surface again, with its puncture on the right curve, and compare the two lists of its pieces.
  obtain ⟨x₀, here, -⟩ := C.existsUnique _ C.point_mem
  obtain ⟨_, _, _, _, _, _, B, there⟩ := C'.system.exists_closedCut (C'.wall_mem (pieceOf' (η x₀)) (cusp' (η x₀)))
  have one := IsLift.one T'
  have still (p) : one.onPi p = p := Subtype.ext (by simp [IsLift.onPi_val])
  have image (x) : one.circle x ∈ W' ↔ x ∈ W' := by simp [IsLift.circle_eq_act]
  have forth := B.exists_restricts C' one image
  obtain ⟨ζ, side⟩ := Atlas.exists_equiv_ends forth (B.exists_restricts_symm C' one image)
  obtain ⟨K, change⟩ :=
    Atlas.exists_hasSeams (Φ := one.onPi.toMonoidHom) forth side (Atlas.map_opp_of_isConj _ side) ζ.injective
  choose τ u d back using C'.exists_restricts B one image
  have pieces (x) := ((back (pieceOf' x)).map_end (x' := ζ.symm x) (by simpa [still] using (side (ζ.symm x)).symm)).1
  -- Glue onto the new pieces, and change back to the old ones.
  obtain ⟨φ, hφ, seams⟩ := C.exists_hasSeams_of_corresponding B (σ := fun i => τ (σ i)) (ψ := fun i => u (σ i) * ψ i)
    (η := η.trans ζ.symm) (G := fun x => (K (ζ.symm (η x)))⁻¹ * G x)
    { isLift := fun i => (back _).isLift.mul (glue.isLift i)
      map_opp := fun x => ζ.injective (by simp [glue.map_opp, change.map_opp])
      map_piece := fun x => (pieces (η x)).trans (congrArg τ (glue.map_piece x))
      map_cusp := fun x => (K (ζ.symm (η x))).injective (by simp [glue.map_cusp, change.map_cusp])
      mem := fun x => by
        obtain ⟨_, r, -⟩ := change.restricts
        have mem := ((Atlas.Restricts.id B.atlas _).inner (Φ' := one.onPi ∘ one.onPi) (z := 1) (by simp [still])).unique
          ((back _).comp (Ψ := one.onPi.toMonoidHom) (r (ζ.symm (η x))))
        replace mem := inv_mem mem.2.1
        simp only [pieces, apply_symm_apply, glue.map_piece, inv_one, mul_one, mul_inv_rev] at mem
        simpa [mul_assoc] using mul_mem mem ((back _).isLift.conj_mem (glue.mem x)) } here (by
      rw [there, ← Circle.isConj_iff_sameCurve (B.chart_loop ..) (C'.chart_loop ..)]
      simpa [still, atlas] using (side (ζ.symm (η x₀))).symm)
  exact ⟨φ, hφ, ((change.comp seams).inner (z := 1) (by simp [still])).congr (by simp) (by simp)⟩

end ClosedCut

end MappingClasses
