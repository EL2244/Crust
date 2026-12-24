import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.OneWay.ManyBits
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# Hashing independent bits of which many look fresh

Each of many independent bits looks fresh on some event. After these bits are replaced by fresh ones, the list has high
min-entropy, and the leftover hash lemma applies. Nobody has to know which bits were replaced.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {I W V : Type} [Fintype I] {ℓ k s : ℕ} {ε δ : ℝ}

/-- A random matrix extracts `ℓ` bits from a string that is uniform at `ℓ + 2 k` positions and fixed at the others. -/
theorem close_hash_subcube (G : I → Prop) [DecidablePred G] (z : I → F2) (many : ℓ + 2 * k ≤ #{p | G p}) :
    Close (1 / 2 ^ k)
      ((unif (Fin ℓ → I → F2)).bind fun H => law fun u : I → F2 => (H, fun a => H a ⬝ᵥ fun p => if G p then u p else z p))
      ((unif (Fin ℓ → I → F2)).prod (unif (Str ℓ))) := by
  have light (v : I → F2) : (law fun (u : I → F2) p => if G p then u p else z p).mass v ≤ (1 / 2) ^ (ℓ + 2 * k) :=
    calc _ ≤ (unif (I → F2)).pr fun u => ∀ p ∈ ({p | G p} : Finset I), u p = v p :=
          (unif (I → F2)).pr_mono fun u h p hp => (ite_eq_left (mem_filter.1 hp).2).symm.trans (congrFun h p)
      _ = (1 / 2) ^ #{p | G p} := by
          rw [unif_fun, Law.pr_pi_forall_mem (fun _ => unif F2) _ fun p b => b = v p]
          simp [pr_unif_eq]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) many
  refine (leftover_hash (κ := unif (Fin ℓ → I → F2)) (h := fun H v a => H a ⬝ᵥ v)
    (isUniversalHash_mulVec (m := Fin ℓ) (n := I) (F := F2)) (Law.collision_le _ light)).mono ?_
  have square : (Fintype.card (Str ℓ) * (1 / 2) ^ (ℓ + 2 * k) : ℝ) = (1 / 2 ^ k) ^ 2 := by
    rw [show Fintype.card (Str ℓ) = 2 ^ ℓ by simp, one_div_pow, pow_add, pow_mul']
    push_cast
    field_simp
  rw [square, Real.sqrt_sq (by positivity)]
  exact half_le_self (by positivity)

/-- Bit number `p` looks fresh on the event `good p`, given `known p`. If usually many of these events happen, then the hash
of all the bits is pseudorandom. -/
theorem pseudorandomGiven_column [Finite W] [Nonempty W] [Bits V] {known : I → W → V} {b : I → W → F2}
    {good : I → W → Prop} [∀ p, DecidablePred (good p)]
    (fresh : ∀ p, (law fun w => (known p w, b p w)) ≈[s + ℓ * Fintype.card I, ε]
      (unif W).bind fun w => law fun u : F2 => (known p w, if good p w then u else b p w))
    (rare : ((unif (I → W)).pr fun w => #{p | good p (w p)} < ℓ + 2 * k) ≤ δ) :
    PseudorandomGiven ((unif (Fin ℓ → I → F2)).bind fun H => law fun w : I → W =>
      ((H, fun p => known p (w p)), fun a => H a ⬝ᵥ fun p => b p (w p))) s (Fintype.card I * ε + (1 / 2 ^ k + δ)) := by
  have replaced := Indist.pi fresh
  simp only [Law.pi_bind, ← law_pi_eq_pi, ← unif_pi, sum_const, card_univ, nsmul_eq_mul] at replaced
  have hashed := Indist.bind (unif (Fin ℓ → I → F2)) fun H => replaced.map (s' := s) (t := ℓ * Fintype.card I)
    (f := fun q => ((H, fun p => (q p).1), fun a => H a ⬝ᵥ fun p => (q p).2))
    ((HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (HasCirc.pi_const fun a => hasCirc_const_dotProduct (H a) (by fun_prop))).mono (by simp)) le_rfl
  have extracted := Close.bind_of_bad (unif (I → W)) (bad := fun w => #{p | good p (w p)} < ℓ + 2 * k)
    (ε := 1 / 2 ^ k) (by positivity) fun w many =>
      (close_hash_subcube (fun p => good p (w p)) (fun p => b p (w p)) (not_lt.1 many)).map
        fun q => ((q.1, fun p => known p (w p)), q.2)
  refine hashed.trans (Close.indist ?_)
  convert extracted.mono (add_le_add le_rfl rare) using 1
  all_goals
    simp only [Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind, unif_map]
    exact Law.bind_comm (unif (Fin ℓ → I → F2)) (unif (I → W)) _

end Cryptography
