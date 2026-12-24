import Foundations.Prob.Hiding
import Foundations.Extra

/-! # Replacing the matrix that is looked up (equation (2.3) and Lemma 9.5)

Let θ = V(ζ) + S look uniform, where the pattern ζ is public. Nothing is known about V, but it can be exchanged for an
independent matrix Ξ that looks uniform. For Ξ(ζ) + S is θ + (V + Ξ)(ζ), and there Ξ is a one-time pad for V. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Pke

variable {Pub Ω Ω' I J : Type} [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
  [Fintype I] [Finite J] {S S' t : ℕ} {ε δ : ℝ}

/-- **The one-time pad.** The matrix `lookup` may depend on the secret coins of θ in any way. -/
theorem replace_lookup {θ : Pub × Ω → I → F2} {Ξ : Ω' → J → F2} (ζ : Pub → I → J) (lookup : Pub × Ω → J → F2)
    (hθ : Pseudorandom S ε fun ω => (ω.1, θ ω)) (hΞ : Pseudorandom S' δ Ξ)
    (circuit : ∀ R : J → F2, HasCirc (fun p i => R (ζ p i)) t) (size : S' + t + Fintype.card I ≤ S) :
    Pseudorandom S' (δ + ε) fun (w : (Pub × Ω) × Ω') i => θ w.1 i + (lookup w.1 (ζ w.1.1 i) + Ξ w.2 (ζ w.1.1 i)) := by
  -- Ξ may be taken to be uniform,
  refine (Indist.shift_advice (X := Ξ) (Y := fun R => R) hΞ (Φ := fun (ω : Pub × Ω) R i => θ ω i + (lookup ω (ζ ω.1 i) + R (ζ ω.1 i)))
    fun ω => by fun_prop).trans ?_
  -- and then its sum R with `lookup` is uniform and independent of θ.
  have pad : (law fun (w : (Pub × Ω) × (J → F2)) i => θ w.1 i + (lookup w.1 (ζ w.1.1 i) + w.2 (ζ w.1.1 i))) =
      law fun (w : (Pub × Ω) × (J → F2)) i => θ w.1 i + w.2 (ζ w.1.1 i) :=
    law_comp_snd (e := fun ω R => lookup ω + R) (fun _ => law_add_left _) fun w i => θ w.1 i + w.2 (ζ w.1.1 i)
  rw [pad, law_prod', ← Law.bind_const (unif (J → F2)) (unif (I → F2))]
  -- Anybody can add R(ζ) to θ.
  refine Indist.bind _ fun R => ?_
  have uniform : (law fun (v : Pub × (I → F2)) => v.2 + fun i => R (ζ v.1 i)) = unif (I → F2) :=
    law_prod_const fun p => law_add_right (Ω := I → F2) fun i => R (ζ p i)
  rw [← uniform]
  have adder := (IsProj.hasCirc (s := 0) (f := fun v : Pub × (I → F2) => v.2) (by fun_prop)).add
    ((circuit R).comp_proj (f := Prod.fst) (by fun_prop))
  exact (hθ.coins_circ (s' := S') adder (by simp only [len_fun, len_F2]; omega) :)

end NearLinearGoldreich
