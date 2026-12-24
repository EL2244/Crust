import MaxCutOneWay.Background.Bits
import MaxCutOneWay.Function.Parameters
import Shared.Complexity.Bits.Binary

/-!
# Drawing an index and a clique from bits

Each of the `m` coordinates is within `1 / (200 m)` of uniform.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography

section
variable {Z Z' X X' : Type} [Finite Z] [Nonempty Z] [Finite Z'] [Nonempty Z'] [Finite X] [Nonempty X]
  [Finite X'] [Nonempty X'] {ε ε' : ℝ} {g : Z → X} {g' : Z' → X'}

/-- On a uniform argument, the value of `g` is within `ε` of uniform. -/
def Draws (ε : ℝ) (g : Z → X) : Prop := Close ε (law g) (unif X)

theorem Draws.mono (h : Draws ε g) (le : ε ≤ ε') : Draws ε' g := Close.mono h le

theorem Draws.array (h : Draws ε g) (n : ℕ) : Draws (n * ε) fun (z : Fin n → Z) i => g (z i) := by
  rw [Draws, law_pi_eq_pi fun _ : Fin n => g, unif_fun]
  simpa only [Fintype.card_fin] using Close.iid h (Fin n)

theorem Draws.pair (h : Draws ε g) (h' : Draws ε' g') : Draws (ε + ε') fun z : Z × Z' => (g z.1, g' z.2) := by
  rw [Draws, law_pair, ← unif_prod_unif]
  exact Close.prod h h'

end

theorem draws_residue (q ℓ : ℕ) [NeZero q] : Draws (q / 2 ^ ℓ) fun s : Str ℓ => (integer s : ZMod q) := by
  have same : (law fun s : Str ℓ => (integer s : ZMod q)) = law fun v : Fin (2 ^ ℓ) => (v.val : ZMod q) :=
    (law_congr fun s => congrArg Nat.cast (integer_eq_sum s)).trans
      (law_equiv (Complexity.binEquiv ℓ).symm fun v => (v.val : ZMod q))
  rw [Draws, same]
  exact (close_unif_mod q (2 ^ ℓ)).mono (by simp)

theorem draws_vertex (b ℓ : ℕ) [NeZero b] : Draws (b / 2 ^ ℓ) fun s : Str ℓ => Fin.ofNat b (integer s) := by
  let vertex : ZMod b ≃ Fin b := number (J := ZMod b)
  have close := Close.map (draws_residue b ℓ) vertex
  rwa [law_map, unif_map, law_bijective vertex.bijective,
    law_congr (Y := fun s : Str ℓ => Fin.ofNat b (integer s))
      fun s => Fin.ext ((number_zmod _).trans (ZMod.val_natCast ..))] at close

namespace Parameters

set_option synthInstance.maxSize 512 in
theorem draws (P : Parameters) : Draws (1 / 100) P.draw := by
  have q : (1 : ℝ) ≤ P.q := Nat.one_le_cast.2 (NeZero.pos P.q)
  have b : (1 : ℝ) ≤ P.b := Nat.one_le_cast.2 (NeZero.pos P.b)
  have residue := (draws_residue P.q P.ℓ).mono (ε' := P.q * P.b / 2 ^ P.ℓ)
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) b) (by positivity))
  have vertex := (draws_vertex P.b P.ℓ).mono (ε' := P.q * P.b / 2 ^ P.ℓ)
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by linarith) q) (by positivity))
  have table := (((residue.array (P.D - 1 + (P.κ + 1))).array P.b).array P.b).array (P.k.choose 2)
  refine ((table.pair (table.array (P.D - 1))).pair (vertex.array P.k)).mono ?_
  calc _ = P.m * P.q * P.b / (2 : ℝ) ^ P.ℓ := by
        rw [P.vector_length, Nat.cast_sub P.one_le_D, m]
        push_cast
        ring
    _ ≤ _ := by
        have long : 200 * P.m * P.q * P.b ≤ (2 : ℝ) ^ P.ℓ := by exact_mod_cast P.le_two_pow_ℓ
        have pos : (0 : ℝ) < 2 ^ P.ℓ := by positivity
        rw [div_le_iff₀ pos]
        linarith

variable [Scale] [Model] (P : ℕ → Parameters) [Tame P]

theorem local_integer : Local fun N (s : Str (P N).ℓ) => integer s := by
  have bound : Poly fun N => (200 * (P N).m * (P N).q * (P N).b - 1) * 2 + 1 := Param.poly
  have fits : Poly fun N => 2 ^ (P N).ℓ := bound.of_le fun N => by
    rw [ℓ, clog_eq_log le_rfl]
    exact Nat.pow_log_le_add_one ..
  have power : Local fun N (p : Str (P N).ℓ × Fin (P N).ℓ) => 2 ^ p.2.val :=
    .pow fits fun _ p => Nat.pow_le_pow_right two_pos p.2.2.le
  simp only [integer_eq_sum]
  exact Local.sum (u := fun N (s : Str (P N).ℓ) i => (s i).val * 2 ^ i.val)
    (.table ((Local.id.fst.app Local.id.snd).zmod_val.mul power))

theorem local_draw : Local fun N => (P N).draw := by
  have := local_integer P
  unfold draw
  locality

end Parameters
end MaxCutOneWay
