import PermutablePRP.Quantum.Generator.Fooling
import Shared.Cryptography.OneWay.Staircase

/-!
# From bits that look fresh to a generator

`Hill.staircase` arranges independent copies of a list of bits like a staircase, and hashes each column. A column holds many
bits that look fresh. Once they are replaced by fresh ones, the leftover hash lemma makes the hash uniform.
-/

noncomputable section
namespace PermutablePRP.BlackBox
open Complexity Cryptography Finset Function Hill

variable {I V W X Y Z : Type} [Bits Y] {D : Y → ℝ} {L C r ℓ k s : ℕ} {ε δ : ℝ} (between : ∀ y, 0 ≤ D y ∧ D y ≤ 1)
include between

/-- Bit number `p` looks fresh on the event `good p`, given `known p`. If usually many of these events happen, then the hash
of all the bits looks uniform. -/
theorem foolsGiven_column [Fintype I] [Finite W] [Nonempty W] [Bits V] {known : I → W → V} {b : I → W → F2}
    {good : I → W → Prop} [∀ p, DecidablePred (good p)]
    (fresh : ∀ p, Fools D (s + ℓ * Fintype.card I) ε (law fun w => (known p w, b p w))
      ((unif W).bind fun w => law fun u : F2 => (known p w, if good p w then u else b p w)))
    (rare : ((unif (I → W)).pr fun w => #{p | good p (w p)} < ℓ + 2 * k) ≤ δ) :
    FoolsGiven D s (Fintype.card I * ε + (1 / 2 ^ k + δ)) ((unif (Fin ℓ → I → F2)).bind fun H => law fun w : I → W =>
      ((H, fun p => known p (w p)), fun a => H a ⬝ᵥ fun p => b p (w p))) := by
  have replaced := Fools.pi fresh
  simp only [Law.pi_bind, ← law_pi_eq_pi, ← unif_pi] at replaced
  have hashed := Fools.bind (unif (Fin ℓ → I → F2)) fun H => replaced.map (s' := s) (t := ℓ * Fintype.card I)
    (g := fun q => ((H, fun p => (q p).1), fun a => H a ⬝ᵥ fun p => (q p).2))
    ((HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (HasCirc.pi_const fun a => hasCirc_const_dotProduct (H a) (by fun_prop))).mono (by simp)) le_rfl
  have extracted := Close.bind_of_bad (unif (I → W)) (bad := fun w => #{p | good p (w p)} < ℓ + 2 * k)
    (ε := 1 / 2 ^ k) (by positivity) fun w many =>
      (close_hash_subcube (fun p => good p (w p)) (fun p => b p (w p)) (not_lt.1 many)).map
        fun q => ((q.1, fun p => known p (w p)), q.2)
  refine hashed.trans (.of_close between ?_)
  convert extracted.mono (add_le_add le_rfl rare) using 1
  all_goals
    simp only [Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind, unif_map]
    exact Law.bind_comm (unif (Fin ℓ → I → F2)) (unif (I → W)) _

variable [Bits Z] [Finite Z] [Nonempty Z] [Finite X] [Nonempty X] {g : Z × X → Str L} {good : Fin L → Z × X → Prop}
  [∀ i, DecidablePred (good i)]

/-- The output looks uniform, provided that a column rarely has too few fresh bits. -/
theorem fools_staircase
    (fresh : ∀ i : Fin L, Fools D (s + C * (ℓ * (2 * (L * r))) + ℓ * (L * r)) ε
      (law fun w => ((w.1, entriesBefore i (g w)), g w i))
      ((unif (Z × X)).bind fun w => law fun u : F2 => ((w.1, entriesBefore i (g w)), if good i w then u else g w i)))
    (rare : ((unif (Fin L × Fin r → Z × X)).pr fun w => #{p | good p.1 (w p)} < ℓ + 2 * k) ≤ δ) :
    Fools D s (C * (L * r * ε + (1 / 2 ^ k + δ))) (law (staircase g C r ℓ)) (unif _) := by
  have size : Fintype.card (Fin L × Fin r) = L * r := by simp
  have column := foolsGiven_column between (I := Fin L × Fin r) (known := fun p w => (w.1, entriesBefore p.1 (g w)))
    (b := fun p w => g w p.1) (good := fun p => good p.1) (s := s + C * (ℓ * (2 * (L * r))))
    (fun p => (fresh p.1).mono (by rw [size]) le_rfl) rare
  rw [size, Nat.cast_mul] at column
  have publicPart : (law fun ω => (staircase g C r ℓ ω).1) = unif _ :=
    law_pair_unif (Y := fun _ (w : Fin (C + L) × Fin r → Z × X) b => (w b).1) law_id fun _ =>
      (law_pi_eq_pi fun _ (w : Z × X) => w.1).trans (by rw [unif_fun]; exact congrArg _ (funext fun _ => law_fst id))
  conv_rhs => rw [← unif_prod_unif, ← publicPart]
  refine foolsGiven_of_blocks (μ := unif _) (x := fun ω => (staircase g C r ℓ ω).1) (z := fun ω => (staircase g C r ℓ ω).2)
    fun c => ?_
  -- The copies that miss the column `c` are fixed. A small circuit then computes the earlier output.
  have coins : unif (Hill.Hash L r ℓ × (Fin (C + L) × Fin r → Z × X)) = (unif (Fin (C + L) × Fin r → Z × X)).bind fun rest =>
      (unif (Hill.Hash L r ℓ)).bind fun H => law fun w => (H, extend (copyAt c) w rest) := by
    rw [Law.bind_comm, unif_prod]
    refine Law.bind_congr _ fun H => ?_
    conv_lhs => rw [← unif_bind_extend (W := Z × X) (copyAt_injective (L := L) (r := r) c)]
    rfl
  rw [coins]
  simp only [FoolsGiven, Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind]
  refine Fools.bind _ fun rest => ?_
  obtain ⟨F, small, earlier⟩ := exists_earlier_output (g := g) (ℓ := ℓ) c rest
  have := Fools.map column (g := fun q => (F q.1, q.2))
    ((small.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) (s' := s) le_rfl
  simp only [Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind, Law.map_map, earlier] at this
  have current (H w) : (staircase g C r ℓ (H, extend (copyAt c) w rest)).2 c = fun a => H a ⬝ᵥ fun p => g (w p) p.1 := by
    simp only [staircase, (copyAt_injective c).extend_apply]
  simpa only [current] using this

end PermutablePRP.BlackBox
