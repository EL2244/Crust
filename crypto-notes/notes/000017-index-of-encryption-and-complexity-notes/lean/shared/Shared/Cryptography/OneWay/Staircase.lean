import Shared.Cryptography.OneWay.Column

/-!
# From unpredictable bits to a generator

This is the second half of the construction. `g` lists `L` bits, of which more than `n` look fresh on average, and it has a
public part. Independent copies of the list are arranged like a staircase: `r` of them start in each column. So a full
column holds exactly `r` independent copies of every position, and almost surely well over `r n` fresh bits. Each of `C`
full columns is hashed to `ℓ` bits.
-/

noncomputable section
namespace Cryptography
open Complexity Finset Function

/-- Some entries of a uniform table may be drawn afresh. -/
theorem unif_bind_extend {I J W : Type} [Finite I] [Finite J] [Finite W] [Nonempty W] {e : I → J} (he : Injective e) :
    ((unif (J → W)).bind fun rest => law fun w : I → W => extend e w rest) = unif (J → W) := by
  classical
  simp only [law, unif_fun]
  refine .trans (Law.bind_congr _ fun rest => ?_) (Law.pi_resample (fun _ : J => unif W) fun j => ∃ i, e i = j)
  refine (congrArg (·.map fun w => extend e w rest) (Law.pi_map_comp (fun _ : J => unif W) he).symm).trans ?_
  refine (Law.map_map ..).trans (Law.map_congr _ fun w => funext fun j => ?_)
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    exact he.extend_apply ..
  · exact extend_apply' _ _ _ h

namespace Hill
variable {Z X : Type} {L C r ℓ : ℕ}

/-- The copy that has its position `p.1` in the column `c`. There are `r` of these, numbered by `p.2`. -/
def copyAt (c : Fin C) (p : Fin L × Fin r) : Fin (C + L) × Fin r := (⟨c + L - p.1, by omega⟩, p.2)

theorem copyAt_injective (c : Fin C) : Injective (copyAt (L := L) (r := r) c) := fun p q h => by
  simp only [copyAt, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext (by omega) h.2

/-- The matrix that hashes every column. -/
abbrev Hash (L r ℓ : ℕ) : Type := Fin ℓ → Fin L × Fin r → F2

/-- The generator outputs the matrix, the public parts of all the copies, and the hashes of the columns. -/
def staircase (g : Z × X → Str L) (C r ℓ : ℕ) (ω : Hash L r ℓ × (Fin (C + L) × Fin r → Z × X)) :
    (Hash L r ℓ × (Fin (C + L) × Fin r → Z)) × (Fin C → Str ℓ) :=
  ((ω.1, fun b => (ω.2 b).1), fun c a => ω.1 a ⬝ᵥ fun p => g (ω.2 (copyAt c p)) p.1)

variable [Bits Z] {g : Z × X → Str L}

/-- When the copies that miss the column `c` are fixed, a small circuit computes the output before this column from the
earlier parts of the copies that meet it. -/
theorem exists_earlier_output (c : Fin C) (rest : Fin (C + L) × Fin r → Z × X) :
    ∃ F, HasCirc F (C * (ℓ * (2 * (L * r)))) ∧ ∀ (H : Hash L r ℓ) (w : Fin L × Fin r → Z × X),
      F (H, fun p => ((w p).1, entriesBefore p.1 (g (w p)))) =
        ((staircase g C r ℓ (H, extend (copyAt c) w rest)).1,
          entriesBefore c (staircase g C r ℓ (H, extend (copyAt c) w rest)).2) := by
  let all (K : Fin L × Fin r → Z × Str L) := extend (copyAt c) K fun b => ((rest b).1, g (rest b))
  have wires : IsProj all := IsProj.extend _ IsProj.id (IsProj.const _)
  refine ⟨fun q => ((q.1, fun b => (all q.2 b).1),
    entriesBefore c fun c' a => q.1 a ⬝ᵥ fun p => (all q.2 (copyAt c' p)).2 p.1), ?_, fun H w => ?_⟩
  · refine (HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (HasCirc.pi_const (s := ℓ * (2 * (L * r))) fun c' => ?_)).mono (by simp)
    unfold entriesBefore
    split_ifs
    · exact (HasCirc.pi_const fun a => hasCirc_dotProduct_of_isProj (by fun_prop) (by fun_prop)).mono (by simp)
    · exact (IsProj.const _).hasCirc
  have known (b : Fin (C + L) × Fin r) :
      (all (fun p => ((w p).1, entriesBefore p.1 (g (w p)))) b).1 = (extend (copyAt c) w rest b).1 ∧
      ∀ i : Fin L, b.1.val + i < c + L →
        (all (fun p => ((w p).1, entriesBefore p.1 (g (w p)))) b).2 i = g (extend (copyAt c) w rest b) i := by
    by_cases h : ∃ p, copyAt c p = b
    · obtain ⟨p, rfl⟩ := h
      simp only [all, (copyAt_injective c).extend_apply, true_and]
      exact fun i hi => ite_eq_left (by simp only [copyAt] at hi; omega)
    · simp [all, extend_apply' _ _ _ h]
  refine Prod.ext (Prod.ext rfl (funext fun b => (known b).1)) (funext fun c' => ite_congr rfl (fun lt => ?_) fun _ => rfl)
  exact funext fun a => congrArg (H a ⬝ᵥ ·) (funext fun p => (known _).2 p.1 (by simp only [copyAt]; omega))

variable [Finite Z] [Nonempty Z] [Finite X] [Nonempty X] {good : Fin L → Z × X → Prop} [∀ i, DecidablePred (good i)]
  {s k : ℕ} {ε δ : ℝ}

/-- The output is pseudorandom, provided that a column rarely has too few fresh bits. -/
theorem pseudorandom_staircase
    (fresh : ∀ i : Fin L, (law fun w => ((w.1, entriesBefore i (g w)), g w i))
      ≈[s + C * (ℓ * (2 * (L * r))) + ℓ * (L * r), ε]
        (unif (Z × X)).bind fun w => law fun u : F2 => ((w.1, entriesBefore i (g w)), if good i w then u else g w i))
    (rare : ((unif (Fin L × Fin r → Z × X)).pr fun w => #{p | good p.1 (w p)} < ℓ + 2 * k) ≤ δ) :
    Pseudorandom (law (staircase g C r ℓ)) s (C * (L * r * ε + (1 / 2 ^ k + δ))) := by
  have size : Fintype.card (Fin L × Fin r) = L * r := by simp
  have column := pseudorandomGiven_column (I := Fin L × Fin r) (known := fun p w => (w.1, entriesBefore p.1 (g w)))
    (b := fun p w => g w p.1) (good := fun p => good p.1) (s := s + C * (ℓ * (2 * (L * r))))
    (fun p => (fresh p.1).mono (by rw [size]) le_rfl) rare
  rw [size, Nat.cast_mul] at column
  have blocks := pseudorandomGiven_of_blocks (μ := unif _) (y := fun ω => (staircase g C r ℓ ω).1)
    (z := fun ω => (staircase g C r ℓ ω).2) (s := s) (ε := L * r * ε + (1 / 2 ^ k + δ)) fun c => by
      have coins : unif (Hash L r ℓ × (Fin (C + L) × Fin r → Z × X)) = (unif (Fin (C + L) × Fin r → Z × X)).bind fun rest =>
          (unif (Hash L r ℓ)).bind fun H => law fun w => (H, extend (copyAt c) w rest) := by
        rw [Law.bind_comm, unif_prod]
        refine Law.bind_congr _ fun H => ?_
        conv_lhs => rw [← unif_bind_extend (W := Z × X) (copyAt_injective (L := L) (r := r) c)]
        rfl
      rw [coins]
      simp only [PseudorandomGiven, Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind]
      refine Indist.bind _ fun rest => ?_
      obtain ⟨F, small, earlier⟩ := exists_earlier_output (g := g) (ℓ := ℓ) c rest
      have := Indist.map column (f := fun q => (F q.1, q.2))
        ((small.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) (s' := s) le_rfl
      simp only [Law.prod, Law.bind_map, Law.bind_bind, law_map, law_bind, Law.map_map, earlier] at this
      have current (H w) : (staircase g C r ℓ (H, extend (copyAt c) w rest)).2 c = fun a => H a ⬝ᵥ fun p => g (w p) p.1 := by
        simp only [staircase, (copyAt_injective c).extend_apply]
      simpa only [current] using this
  have public_part : (law fun ω => (staircase g C r ℓ ω).1) = unif _ :=
    law_pair_unif (Y := fun _ (w : Fin (C + L) × Fin r → Z × X) b => (w b).1) law_id fun _ =>
      (law_pi_eq_pi fun _ (w : Z × X) => w.1).trans (by rw [unif_fun]; exact congrArg _ (funext fun _ => law_fst id))
  rw [Pseudorandom, ← unif_prod_unif, ← public_part]
  exact blocks

end Hill
end Cryptography
