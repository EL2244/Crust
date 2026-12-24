import LossyFunctions.OneShot.Primitives
import Shared.Cryptography.OneWay.Staircase

/-!
# From unpredictable bits to a generator, against any test

The hybrid arguments of `Shared.Cryptography.OneWay.Staircase`, for the same construction.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Finset Function Shared.Quantum Hill

variable {Z : Type} [Bits Z] {D : Z → Law F2} {L s k ℓ : ℕ} {ε δ : ℝ}

/-- A list of blocks looks uniform if each block does, given the earlier ones. -/
theorem Fools.blocks {Ω Y B : Type} [Bits Y] [Bits B] [Finite B] [Zero B] {μ : Law Ω} {y : Ω → Y} {z : Ω → Fin L → B}
    (h : ∀ i : Fin L, Fools D s ε (μ.map fun ω => ((y ω, entriesBefore i (z ω)), z ω i))
      (μ.bind fun ω => law fun u : B => ((y ω, entriesBefore i (z ω)), u))) :
    Fools D s (L * ε) (μ.map fun ω => (y ω, z ω)) ((μ.map y).prod (unif _)) := by
  let H (t : ℕ) : Law (Y × (Fin L → B)) :=
    (unif (Fin L → B)).bind fun u => μ.map fun ω => (y ω, fun j => if j.val < t then z ω j else u j)
  have step (i : Fin L) : Fools D s ε (H (i + 1)) (H i) := by
    simp only [H]
    conv_rhs => rw [unif_fun, Law.iid, ← Law.pi_resample_one (fun _ : Fin L => unif B) i, Law.bind_bind]
    rw [unif_fun]
    refine Fools.bind _ fun u => ?_
    convert (h i).map_proj
      (f := fun p => (p.1.1, fun j : Fin L => if j.val < i then p.1.2 j else if j = i then p.2 else u j))
        (by fun_prop) using 1
    · refine μ.map_congr fun ω => Prod.ext rfl (funext fun j => ?_)
      simp only [entriesBefore]
      grind
    · rw [Law.map_bind]
      refine (Law.bind_comm _ _ _).trans (μ.bind_congr fun ω => Law.map_congr _ fun b =>
        congrArg (Prod.mk _) (funext fun j => ?_))
      simp only [entriesBefore, update_apply]
      grind
  have last : H L = μ.map fun ω => (y ω, z ω) := by simp [H]
  have first : H 0 = (μ.map y).prod (unif _) := by
    simp only [H, Nat.not_lt_zero, ite_false]
    exact Law.bind_comm _ μ fun u ω => Law.pure (y ω, u)
  rw [← last, ← first]
  exact (Fools.chain fun i hi => (step ⟨i, hi⟩).symm).symm

/-- Independent bits, of which many look fresh, have a hash that looks uniform. -/
theorem Fools.column {I W V : Type} [Fintype I] [Finite W] [Nonempty W] [Bits V] {known : I → W → V} {b : I → W → F2}
    {good : I → W → Prop} [∀ p, DecidablePred (good p)]
    (fresh : ∀ p, Fools D (s + ℓ * Fintype.card I) ε (law fun w => (known p w, b p w))
      ((unif W).bind fun w => law fun u : F2 => (known p w, if good p w then u else b p w)))
    (rare : ((unif (I → W)).pr fun w => #{p | good p (w p)} < ℓ + 2 * k) ≤ δ) :
    Fools D s (Fintype.card I * ε + (1 / 2 ^ k + δ))
      ((unif (Fin ℓ → I → F2)).bind fun H => law fun w : I → W =>
        ((H, fun p => known p (w p)), fun a => H a ⬝ᵥ fun p => b p (w p)))
      ((unif (Fin ℓ → I → F2)).bind fun H => (unif (I → W)).bind fun w => law fun u : Str ℓ =>
        ((H, fun p => known p (w p)), u)) := by
  have replaced := Fools.pi fresh
  simp only [Law.pi_bind, ← law_pi_eq_pi, ← unif_pi] at replaced
  have hashed := Fools.bind (unif (Fin ℓ → I → F2)) fun H => replaced.map (s' := s) (t := ℓ * Fintype.card I)
    (f := fun q => ((H, fun p => (q p).1), fun a => H a ⬝ᵥ fun p => (q p).2))
    ((HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (HasCirc.pi_const fun a => hasCirc_const_dotProduct (H a) (by fun_prop))).mono (by simp)) le_rfl
  have extracted := Close.bind_of_bad (unif (I → W)) (bad := fun w => #{p | good p (w p)} < ℓ + 2 * k)
    (ε := 1 / 2 ^ k) (by positivity) fun w many =>
      (close_hash_subcube (fun p => good p (w p)) (fun p => b p (w p)) (not_lt.1 many)).map
        fun q => ((q.1, fun p => known p (w p)), q.2)
  refine hashed.trans (.of_close ?_)
  convert extracted.mono (add_le_add le_rfl rare) using 1
  all_goals
    simp only [Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind, unif_map]
    exact Law.bind_comm (unif (Fin ℓ → I → F2)) (unif (I → W)) _

/-- The output of the staircase looks uniform, provided that a column rarely has too few fresh bits. -/
theorem Fools.staircase {V X : Type} [Bits V] [Finite V] [Nonempty V] [Finite X] [Nonempty X] {C r : ℕ}
    {g : V × X → Str L} {good : Fin L → V × X → Prop} [∀ i, DecidablePred (good i)]
    (fresh : ∀ i : Fin L, Fools D (s + C * (ℓ * (2 * (L * r))) + ℓ * (L * r)) ε
      (law fun w => ((w.1, entriesBefore i (g w)), g w i))
      ((unif (V × X)).bind fun w => law fun u : F2 => ((w.1, entriesBefore i (g w)), if good i w then u else g w i)))
    (rare : ((unif (Fin L × Fin r → V × X)).pr fun w => #{p | good p.1 (w p)} < ℓ + 2 * k) ≤ δ) :
    Fools D s (C * (L * r * ε + (1 / 2 ^ k + δ))) (law (Hill.staircase g C r ℓ)) (unif _) := by
  have size : Fintype.card (Fin L × Fin r) = L * r := by simp
  have column := Fools.column (I := Fin L × Fin r) (known := fun p w => (w.1, entriesBefore p.1 (g w)))
    (b := fun p w => g w p.1) (good := fun p => good p.1) (s := s + C * (ℓ * (2 * (L * r))))
    (fun p => (fresh p.1).mono (by rw [size]) le_rfl) rare
  rw [size, Nat.cast_mul] at column
  have coins (c : Fin C) :
      unif (Hash L r ℓ × (Fin (C + L) × Fin r → V × X)) = (unif (Fin (C + L) × Fin r → V × X)).bind fun rest =>
        (unif (Hash L r ℓ)).bind fun H => law fun w => (H, extend (copyAt c) w rest) := by
    rw [Law.bind_comm, unif_prod]
    refine Law.bind_congr _ fun H => ?_
    conv_lhs => rw [← unif_bind_extend (W := V × X) (copyAt_injective (L := L) (r := r) c)]
    rfl
  have public_part : (law fun ω => (Hill.staircase g C r ℓ ω).1) = unif _ :=
    law_pair_unif (Y := fun _ (w : Fin (C + L) × Fin r → V × X) b => (w b).1) law_id fun _ =>
      (law_pi_eq_pi fun _ (w : V × X) => w.1).trans (by rw [unif_fun]; exact congrArg _ (funext fun _ => law_fst id))
  rw [← unif_prod_unif, ← public_part]
  refine Fools.blocks (μ := unif _) (y := fun ω => (Hill.staircase g C r ℓ ω).1)
    (z := fun ω => (Hill.staircase g C r ℓ ω).2) fun c => ?_
  rw [coins c]
  simp only [Law.bind_map, Law.bind_bind, law_map, law_bind]
  refine Fools.bind _ fun rest => ?_
  obtain ⟨F, circuit, earlier⟩ := exists_earlier_output (g := g) (ℓ := ℓ) c rest
  have := column.map (f := fun q => (F q.1, q.2))
    ((circuit.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) (s' := s) le_rfl
  simp only [Law.bind_map, law_map, earlier] at this
  have current (H w) :
      (Hill.staircase g C r ℓ (H, extend (copyAt c) w rest)).2 c = fun a => H a ⬝ᵥ fun p => g (w p) p.1 := by
    simp only [Hill.staircase, (copyAt_injective c).extend_apply]
  simpa only [current] using this

end LossyFunctions
