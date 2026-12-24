import Homomorphic.Security.Hiding
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# A fresh copy hides its bit (Lemma 9.4)

A light ciphertext is too short to determine the set of entries that the sender added. If their labels were uniform, the sum of
these labels would hide the bit statistically, by the leftover hash lemma. And the labels do look uniform.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Real Shared

variable {D : Shape}

/-- A table drawn from `ν`, and a copy of `x` that is made from it. -/
def withCopy (ν : Law (Table D (Fin D.L))) (x : F2) : Law (Table D (Fin D.L) × Light D) :=
  ν.bind fun T => (encrypt T x).map fun c => (T, c)

/-- Equation (8.6): there are far fewer light ciphertexts than sets of entries. -/
theorem card_light_le (D : Shape) : 2 * Fintype.card (Light D) * (2 ^ D.M) ^ 2 ≤ 2 ^ D.L := by
  have position : D.n + 1 ≤ 2 ^ (Nat.clog 2 D.n + 1) := by
    have := Nat.le_pow_clog one_lt_two D.n
    have := Nat.two_pow_pos (Nat.clog 2 D.n)
    omega
  calc _ = 2 * (((D.n + 1) ^ D.ℓ) ^ D.M * 2) * (2 ^ D.M) ^ 2 := by simp
    _ ≤ 2 * (((2 ^ (Nat.clog 2 D.n + 1)) ^ D.ℓ) ^ D.M * 2) * (2 ^ D.M) ^ 2 := by gcongr
    _ = _ := by unfold Shape.L; ring

/-- **Lemma 9.4.** With a uniform message in the table, copies of the two bits are statistically close. -/
theorem close_withCopy (s : Key D) (x x' : F2) :
    Close (1 / 2 ^ D.M) (withCopy ((unif (Str D.L)).bind (table s)) x) (withCopy ((unif (Str D.L)).bind (table s)) x') := by
  simp only [withCopy, table, Law.bind_bind, Law.map_bind]
  rw [Law.bind_comm (unif _), Law.bind_comm (unif _)]
  refine Close.bind _ fun samples => ?_
  let leak (u : Str D.L) : Light D := combine (assemble 0 samples) u 0
  let view (x : F2) (y : Str D.L × Light D × F2) := (assemble y.1 samples, ((y.2.1.1, y.2.1.2 + (x + y.2.2)) : Light D))
  have hash : Close (1 / 2 ^ D.M / 2) ((unif (Str D.L)).bind fun z => (unif (Str D.L)).map fun u => (z, leak u, z ⬝ᵥ u))
      ((unif (Str D.L)).prod (((unif (Str D.L)).map leak).prod (unif F2))) := by
    have universal : ((unif (Str D.L)).map fun z u : Str D.L => z ⬝ᵥ u).IsUniversalHash :=
      (isUniversalHash_dotProduct (F := F2) (n := Fin D.L) :)
    refine (leftover_hash_leak universal (unif (Str D.L)) (fun u => u) leak (p := 1 / 2 ^ D.L) fun u => by simp [pr_unif_eq]).mono
      (div_le_div_of_nonneg_right (sqrt_le_iff.2 ⟨by positivity, ?_⟩) zero_le_two)
    rw [ZMod.card, ← mul_assoc, mul_one_div, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast card_light_le D
  have real (x) : ((unif (Str D.L)).bind fun z => (encrypt (assemble z samples) x).map fun c => (assemble z samples, c)) =
      ((unif (Str D.L)).bind fun z => (unif (Str D.L)).map fun u => (z, leak u, z ⬝ᵥ u)).map (view x) := by
    simp only [encrypt, law, Law.bind_map, Law.map_map]
    refine Law.bind_congr _ fun z => Law.map_congr _ fun u => Prod.ext rfl (Prod.ext rfl ?_)
    simp only [view, leak, combine, assemble, dotProduct, Pi.zero_apply, zero_add, mul_add, Finset.sum_add_distrib, mul_comm (z _)]
    ring
  have ideal (x) : ((unif (Str D.L)).prod (((unif (Str D.L)).map leak).prod (unif F2))).map (view x) =
      (unif (Str D.L)).bind fun z => ((unif (Str D.L)).map leak).bind fun c => law fun y => (assemble z samples, c.1, c.2 + y) :=
    Law.bind_congr (unif (Str D.L)) fun z => Law.bind_congr ((unif (Str D.L)).map leak) fun c =>
      law_comp (law_add_left x) fun y => (assemble z samples, c.1, c.2 + y)
  have near (x) := real x ▸ ideal x ▸ hash.map (view x)
  exact ((near x).trans (near x').symm).mono (add_halves _).le

theorem exists_size_combine : ∃ p, PolyBounded p ∧ ∀ (D : Shape) (S : ℕ), codeLength D ≤ S → ∀ u x,
    HasCirc (fun T : Table D (Fin D.L) => combine T u x) (p S) := by
  obtain ⟨s, ⟨c, bound⟩, circ⟩ := PTime.hasCirc (e := enc)
    (f := fun (D : Shape) (y : Table D (Fin D.L) × Str D.L × F2) => combine y.1 y.2.1 y.2.2) (by ptime) (by ptime) (by ptime)
  refine ⟨fun S => (S + 1) ^ c, by fun_prop, fun D S small u x => ?_⟩
  rw [codeLength_eq_size] at small
  exact ((circ D).comp_proj (f := fun T => (T, u, x)) (by fun_prop)).mono ((bound D).trans (Nat.pow_le_pow_left (by omega) c))

/-- If tables hide their messages, then a copy hides its bit from someone who sees the sender's table of zeros. -/
theorem copy_hides {S S₀ : ℕ} {ε : ℝ} (hides : D.Hides (S + S₀) ε) (short : 2 * D.L ≤ D.m)
    (circ : ∀ u x, HasCirc (fun T : Table D (Fin D.L) => combine T u x) S₀) (x x' : F2) :
    withCopy (sealed D 0) x ≈[S, ε + 1 / 2 ^ D.M + ε] withCopy (sealed D 0) x' := by
  let random := (unif (Key D)).bind fun s => (unif (Str D.L)).bind (table s)
  have tables : sealed D (0 : Str D.L) ≈[S + S₀, ε] random := by
    have := Indist.bind (unif (Str D.L)) fun z => hides (Fin D.L) (by simpa using short) 0 z
    rwa [Law.bind_const, show (unif (Str D.L)).bind (sealed D) = random from Law.bind_comm _ _ _] at this
  have near (x) : withCopy (sealed D 0) x ≈[S, ε] withCopy random x :=
    Indist.bind_unif (f := fun T u => .pure (T, combine T u x)) (g := fun T u => .pure (T, combine T u x)) fun u =>
      tables.map ((IsProj.id.hasCirc (s := 0)).prodMk (circ u x)) (by omega)
  exact ((near x).trans (Close.bind (unif (Key D)) fun s => close_withCopy s x x').indist).trans (near x').symm

end Homomorphic
