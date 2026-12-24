import BeyondAlekhnovich.UniformNoise.Border

/-!
# Fewer members and wider arms

Noise that hides a secret still does so when members are omitted, and when independent noise is added to it.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {V W : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Bits V] [AddCommGroup W] [Module F2 W] [Finite W] [Bits W]
  {D : Law V} {K S : ℕ} {ε : ℝ}

theorem HidesSecret.project (h : HidesSecret D K S ε) (Λ : V →ₗ[F2] W) (onto : Function.Surjective Λ) (wires : IsProj Λ) :
    HidesSecret (D.map Λ) K S ε := by
  let each : (Fin K → V) →+ Fin K → W := .mk' (fun T i => Λ (T i)) fun _ _ => funext fun _ => map_add ..
  have each_onto : Function.Surjective each := onto.comp_left
  have uniform : (law fun x : (Fin K → V) × V => (each x.1, Λ.toAddMonoidHom x.2)) = unif _ := by
    rw [law_pair, law_of_surjective each each_onto, law_of_surjective Λ.toAddMonoidHom onto, unif_prod_unif]
  have := Indist.map_proj h (f := fun x : (Fin K → V) × V => (each x.1, Λ x.2))
    ((IsProj.pi fun i => wires.comp ((IsProj.apply i).comp IsProj.id.fst)).prodMk (wires.comp IsProj.id.snd))
  refine (((Indist.of_eq ?_).trans this).trans (.of_eq uniform)).mono le_rfl (by simp)
  rw [← law_of_surjective each each_onto]
  refine Law.bind_congr (unif (Fin K → V)) fun T => Law.bind_congr (unif (Str K)) fun s => Law.map_congr D fun E =>
    congrArg (Prod.mk _) ?_
  simp only [combine, map_add, map_sum, map_smul]
  rfl

theorem HidesSecret.add_noise [LinearBits V] (h : HidesSecret D K (S + 1) ε) (D' : Law V) : HidesSecret (D + D') K S ε := by
  have := Indist.bind D' fun E' => Indist.add_const h (0, E')
  simp only [unif_map, law_add_right, Law.bind_const] at this
  refine ((Indist.of_eq (Eq.trans ?_ (Law.bind_comm _ D' fun x E' => Law.pure (x + (0, E'))))).trans this).mono le_rfl
    (zero_add ε).le
  exact Law.ext' fun φ => by
    simp only [Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure, ex_add_law, Prod.mk_add_mk, add_zero, add_assoc]

theorem HidesSecret.widen {J J' N u v u' v' : ℕ} (h : HidesSecret (uniformBorder J N u v) K (S + 1) ε) (fewer : J' ≤ J)
    (hu : u ≤ u') (hv : v ≤ v') : HidesSecret (uniformBorder J' N u' v') K S ε := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hv
  have inj := Fin.castLE_injective fewer
  rw [← uniformBorder_add, ← uniformBorder_map_comp (hf := inj)]
  exact (h.project (LinearMap.funLeft F2 (Mat N) (Fin.castLE fewer)) inj.surjective_comp_right
    (IsProj.pi fun j => IsProj.apply (Fin.castLE fewer j))).add_noise _

end BeyondAlekhnovich
