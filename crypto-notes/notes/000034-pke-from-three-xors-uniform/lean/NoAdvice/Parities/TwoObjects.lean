import NoAdvice.Parities.Function
import NoAdvice.Parities.Pads

/-! # Pads and the weak function from a noisy local generator

A lookup is an inner product with a unit vector, so the table of lookups gives the weak pseudorandom function too. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Finset

/-- **A noisy local generator gives a weak pseudorandom function** (Proposition 11.2(a), the part on the function). -/
theorem generator_gives_function (k b E : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ x, ∀ j, ∃ D ≤ x * (j + 1), ∃ F z₀, 0 < F ∧
      ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {P : V k → F2} {r : ℕ} {z : α → ℕ},
        2 * r ≤ b → LogSize e z → (∀ a, z₀ ≤ z a) → Negligible e (fun a => 1 / 2 ^ 2 ^ (z a / F)) →
        NoisyGenerator e P r b d z (fun a => 1 / (z a : ℕ)) →
        HasFunction e (fun a => 2 ^ (E * j) * z a) (fun a => x * (j + 1) * z a) fun _ => D := by
  obtain ⟨x, -, lookups⟩ := exists_givesLookups k b hd
  refine ⟨2 * (2 * x * (E + 4) + E + 14), fun j => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = x * (E * j + 3 + 1) := ⟨_, rfl⟩
  have deep : 2 * (κ + (E * j + κ + 8) + 6) ≤ 2 * (2 * x * (E + 4) + E + 14) * (j + 1) := by
    have : 2 * (2 * x * (E + 4) + E + 14) * (j + 1) =
      2 * (2 * κ + E * j + 14 + (2 * x * (E + 4 * j) + E + 14 * j)) := by rw [hκ]; ring
    omega
  generalize 2 * (2 * x * (E + 4) + E + 14) * (j + 1) = W at *
  generalize E * j = I at *
  have pos := Nat.two_pow_pos κ
  refine ⟨κ + (I + κ + 8) + 6, by omega, 8 * 2 ^ κ, x + κ + 16 * 2 ^ κ + 2 * 2 ^ (I + κ + 8), by omega,
    fun {α _ e P r z} noise hz long small gen => ?_⟩
  have hζ := hz.div_const (8 * 2 ^ κ)
  have hn := hz.const_mul (2 ^ I)
  have hN := (hn.const_mul 4).add (.const 3)
  have more (a) : z a ≤ 2 ^ I * z a := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos I)
  have two (a) : 2 ≤ z a / (8 * 2 ^ κ) := (Nat.le_div_iff_mul_le (by omega)).2 (by have := long a; omega)
  have terms (a) : 2 * (2 ^ κ * (z a / (8 * 2 ^ κ) + 2 + z a / (8 * 2 ^ κ) + 1)) ≤ z a := by
    refine le_trans ?_ (Nat.mul_div_le (z a) (8 * 2 ^ κ))
    have := two a
    generalize z a / (8 * 2 ^ κ) = ζ at *
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (show _ ≤ 4 * ζ by omega))).trans_eq (by ring)
  obtain ⟨W, Y, R, ptr, T, S, hW, hY, hR, few, hptr, hT, hS, secure, rare⟩ :=
    lookups (l := I + 3) noise (congrArg (2 ^ ·) hκ) hN hz (hζ.add (.const 2)) hζ (fun a => by
      have := more a
      have := long a
      rw [show z a * 2 ^ (I + 3) = 8 * (2 ^ I * z a) by ring]
      omega) small (gen.mono (fun _ => le_rfl) fun a => one_div_le_one_div_of_le (by positivity)
        (Nat.cast_le.2 (terms a)))
  have : Nonempty (Fin (2 ^ κ)) := ⟨⟨0, pos⟩⟩
  have := hN.cube
  have := hz.cube
  have := hζ.two_pow
  refine LooksUniform.hasFunction (J := ⟨fun a => Fin (2 ^ (z a / (8 * 2 ^ κ))) × R.T a⟩) (K := Fin (2 ^ κ))
    (κ := κ) (l := I + κ + 8) (σ := fun a => z a * 2) (T := T) secure
    (fun a w i c => if ptr a w c.1.1 i c.2.1 = c.2.2 then 1 else 0) (fun a y c => S a y c.1.1 c.1.2 c.2.1 c.2.2)
    (fun a w i => by simpa [innerForm, Fintype.sum_prod_type] using rare a w i) hn hz hζ (by dsimp only; ptime) hW.coins
    hY.coins hT (by dsimp only; ptime) (by dsimp only; ptime) small (by simp) (ζ := fun a => z a / (8 * 2 ^ κ))
    (fun a => ?_) (fun a => ?_) le_rfl fun a => by rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ deep
  all_goals
    have := long a
    have := two a
    have := terms a
    have le := Nat.div_le_self (z a) (8 * 2 ^ κ)
  · have upper := Nat.mul_le_mul_left (2 ^ I) ((Nat.lt_mul_div_succ (z a) (show 0 < 8 * 2 ^ κ by omega)).le.trans
      (Nat.mul_le_mul_left _ (show _ ≤ 2 * (z a / (8 * 2 ^ κ)) by omega)))
    have := more a
    generalize z a / (8 * 2 ^ κ) = ζ at *
    rw [show ζ * 2 ^ (I + κ + 8) = 16 * (2 ^ I * (8 * 2 ^ κ * (2 * ζ))) by ring]
    omega
  · refine ⟨?_, by omega, by omega, by omega⟩
    rw [Fintype.card_prod, Fintype.card_fin]
    refine lt_of_le_of_lt (Nat.succ_le_of_lt (((Nat.mul_le_mul_left _ (few a)).trans (pow_add ..).ge).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))) (Nat.pow_lt_pow_right one_lt_two ?_)
    dsimp only
    omega

/-- **Proposition 11.2(a).** A noisy local generator with advantage 1/(F z) gives two of the three objects, the pads and
the weak pseudorandom function, at every large scale z. -/
theorem generator_gives_objects (k b : ℕ) {d E : ℕ} (hd : 0 < d) (hE : 0 < E) :
    ∃ x, ∀ j₀, ∃ j ≥ j₀, ∃ g, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧ ∃ D ≤ x * (j + 1), ∃ F z₀, 0 < F ∧
      ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {P : V k → F2} {r : ℕ} {z : α → ℕ},
        2 * r ≤ b → LogSize e z → (∀ a, z₀ ≤ z a) → Negligible e (fun a => 1 / 2 ^ 2 ^ (z a / F)) →
        NoisyGenerator e P r b d z (fun a => 1 / (F * z a : ℕ)) →
        HasSecurePads e (fun a => 2 ^ (E * j) * z a) (fun _ => g) (fun a => 2 ^ j * z a) ∧
          HasFunction e (fun a => 2 ^ (E * j) * z a) (fun a => x * (j + 1) * z a) fun _ => D := by
  obtain ⟨x, function⟩ := generator_gives_function k b E hd
  refine ⟨x, fun j₀ => ?_⟩
  obtain ⟨j, large, g, two, le, F, z₀, F_pos, pads⟩ := generator_gives_pads k b hd hE j₀
  obtain ⟨D, deep, F', z₁, F'_pos, function⟩ := function j
  refine ⟨j, large, g, two, le, D, deep, F + F', z₀ + z₁ + 1, by omega, fun {α _ e P r z} noise hz long small gen => ?_⟩
  have weaker {c : ℕ} (pos : 0 < c) (le : c ≤ F + F') : NoisyGenerator e P r b d z fun a => 1 / (c * z a : ℕ) :=
    gen.mono (fun _ => le_rfl) fun a => one_div_le_one_div_of_le
      (Nat.cast_pos.2 (Nat.mul_pos pos (by have := long a; omega))) (Nat.cast_le.2 (Nat.mul_le_mul_right _ le))
  have unit : NoisyGenerator e P r b d z fun a => 1 / (z a : ℕ) := by
    have := @weaker 1 one_pos (by omega)
    simp only [one_mul] at this
    exact @this
  have nodes : NodesHavePads e (fun a => 2 ^ (E * j) * z a) g fun a => 2 ^ j * z a :=
    @pads α _ e P r z noise hz (fun a => by have := long a; omega) (small.double_exponent fun _ => Nat.div_le_self ..)
      (@weaker F F_pos (by omega))
  exact ⟨NodesHavePads.hasSecurePads @nodes, @function α _ e P r z noise hz (fun a => by have := long a; omega)
    (small.double_exponent fun _ => Nat.div_le_div_left (by omega) F'_pos) @unit⟩

end NoAdvice
