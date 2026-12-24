import TweakableRounds.Definitions
import Shared.Cryptography.Ideal.Distinguishing

/-! # One user, and no queries to the S-boxes -/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Equiv

variable {X Tw M K : Type} [Finite X] [Finite Tw] [Finite M] {r q p : ℕ}

/-- A cipher that is secure with public S-boxes looks like an ideal cipher when its S-boxes are secret and uniform. -/
theorem Secure.queryIndist {keys : Law K} {C : K → (Fin r → Perm X) → Tweakable Tw M} {bound : ℝ}
    (secure : Secure keys C q p bound) : QueryIndist q bound (withBlockCipher keys C (unif _)) (idealCipher Tw M) := by
  intro D hD
  rw [atMost_iff_costsAtMost] at hD
  let relay (z : Tw × Bool × M) : QueryAlg (Query 1 Tw M r X) (M ⊕ X) M :=
    ask (.inl ((0, z.1), z.2)) fun answer => ret (answer.elim id fun _ => z.2.2)
  have free (A : QueryAlg (Tw × Bool × M) M Bool) : A.CostsAtMost (fun _ => 0) p := by induction A <;> simp [*]
  have budget : Budget (D.subst relay) q p := ⟨hD.subst (by simp [relay]),
    fun _ => (free D).subst (by simp [relay])⟩
  have one_user : (law fun (E : Fin 1 × Tw → Perm M) t => E (0, t)) = unif (Tw → Perm M) := by
    rw [law, unif_fun, unif_fun]
    exact Law.pi_map_comp _ (e := fun t : Tw => ((0 : Fin 1), t)) fun _ _ e => (Prod.mk.inj e).2
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_) (secure 1 _ budget) <;> simp only [run_subst]
  · exact (Law.ex_pi_apply (fun _ : Fin 1 => keys) 0 _).symm.trans (by rw [realWorld, unif_fun]; rfl)
  · rw [idealCipher, law, ← one_user]
    exact Law.ex_congr (unif (Fin 1 × Tw → Perm M)) fun E => ((unif (Fin r → Perm X)).ex_const _).symm

end TweakableRounds
