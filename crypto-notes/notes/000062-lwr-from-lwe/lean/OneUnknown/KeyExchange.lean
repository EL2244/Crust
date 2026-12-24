import OneUnknown.ShortSecrets
import OneUnknown.KeyExchange.SecondRounding

/-!
# The key exchange looks uniform (Theorem 5.3)

Each row of Alice's message `C` is an LWR instance with a short secret, so a hybrid argument makes `C` uniform. Once it
is, each column of Bob's message and pad is such an instance too, and a second hybrid argument makes them uniform.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

variable {N l l' n m g q k p t : ℕ} [NeZero q] [NeZero k] [NeZero p] [NeZero t] {o o' : ℤ}

/-- LWR with a secret that is drawn like the rounding error: Theorem 5.2 with no added error. -/
theorem short_secret_LWR (ι : Type) [Fintype ι] (hq : q = k * p) (power : IsPrimePow q) (o : ℤ) (spare : 1 ≤ g)
    (enough : n + 2 * g + card ι ≤ m) :
    letI ξ := roundingError k p o
    Reduces (LWE n m q ξ) (decision ((modulo q ξ).iid (Fin (n + 1))) (rounded p o (.pure (0 : ι → ZMod q))))
      ⟨q, 40 * (n + g + card ι) ^ 3, 1, 1⟩ fun ε => (ε + nonUnit (modulo q ξ) ^ n) / (1 - 2⁻¹ ^ g) ^ 2 := by
  simpa only [convolution_zero, iid_modulo_zero] using short_secrets hq power o (.pure 0) spare enough

/-- What Bob is given: the public matrix `A` and Alice's message `C`. -/
abbrev Opening (N l q p : ℕ) := Matrix (Fin N) (Fin N) (ZMod q) × Matrix (Fin l) (Fin N) (ZMod p)

/-- One row of Alice's message, given the transpose of `A`. -/
def aliceRow (p : ℕ) (o : ℤ) (χ : Law (ZMod q)) (At : Matrix (Fin N) (Fin N) (ZMod q)) : Law (Fin N → ZMod p) :=
  (χ.iid (Fin N)).map fun x => roundTo p o ∘ (At *ᵥ x)

/-- Put `(A, C, B, K)` together from `(A, C)` and Bob's columns. -/
def assemble (x : Opening N l q p × (Fin l' → (Fin N → ZMod p) × (Fin l → ZMod t))) :=
  (x.1.1, x.1.2, of fun a j => (x.2 j).1 a, of fun i j => (x.2 j).2 i)

/-- The rest of the exchange, once Alice has spoken. -/
def respond (l' t : ℕ) (o o' : ℤ) (χ : Law (ZMod q)) (x : Opening N l q p) :=
  ((bobColumn t o o' (χ.iid (Fin N)) x).iid (Fin l')).map fun columns => assemble (x, columns)

omit [NeZero p] [NeZero t] in
/-- The exchange, row by row and column by column. -/
theorem exchange_eq (dvd : p ∣ q) (ξ : Law ℤ) : (exchange N l l' q p t o o' ξ).map Prod.snd =
    (withPublic fun At => (aliceRow p o (modulo q ξ) At).iid (Fin l)).bind fun x =>
      respond l' t o o' (modulo q ξ) (x.1ᵀ, of x.2) := by
  refine Law.ext' fun F => ?_
  simp only [exchange, randomMatrix, iid_transpose (ι := Fin N) (κ := Fin l'), withPublic, aliceRow, respond, bobColumn,
    iid_modulo, Law.map_map, Law.pi_map, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_pure]
  rw [← ex_transpose]
  refine Law.ex_congr _ fun At => Law.ex_congr _ fun X => Law.ex_congr _ fun S => congrArg F ?_
  have C : ((of X).map (Int.cast : ℤ → ZMod q) * Atᵀ).map (roundTo p o) =
      of fun i => roundTo p o ∘ (At *ᵥ fun a => (X i a : ZMod q)) :=
    Matrix.ext fun i a => congrArg (roundTo p o) (dotProduct_comm ..)
  simp only [C, Function.comp_def, ZMod.cast_intCast dvd]
  rfl

/-- Replacing Alice's message by a uniform one goes unnoticed. -/
theorem alice_looks_uniform (h : Compatible q k p t o o') (ξ : Law ℤ) :
    Reduces (decision ((modulo q ξ).iid (Fin N)) (rounded p o (.pure (0 : Fin N → ZMod q))))
      (distinguish ((exchange N l l' q p t o o' ξ).map Prod.snd)
        ((unif (Opening N l q p)).bind (respond l' t o o' (modulo q ξ))))
      ⟨q, (l + l') * (N + l) * (2 * N + 4), 1, l⟩ fun ε => l * ε := by
  have := fact_le_of_eq_mul h.width
  have := h.fact_le
  have oneRow : ((modulo q ξ).iid (Fin N)).bind (rounded p o (.pure 0)) = withPublic (aliceRow p o (modulo q ξ)) :=
    Law.ext' fun F => by simpa [rounded, samples, roundLabels, withPublic, aliceRow] using Law.ex_comm ..
  rw [decision, oneRow]
  refine ((hybrid_argument (c := N * (2 * N + 3)) _ l (by program; cost) (by program; cost)).trans'
    (.of_eq (c := l' * (N + l) * (2 * N + 4)) (fun x => respond l' t o o' (modulo q ξ) (x.1ᵀ, of x.2))
      (by program; cost)
      (exchange_eq (Dvd.intro_left k h.width.symm) ξ).symm (Law.ext' fun F => ?_))).mono (by cost) fun _ => le_rfl
  rw [Law.ex_bind, Law.ex_bind, ex_unif_pair, ex_unif_pair, ← ex_transpose]
  rfl

/-- If Alice's message is uniform, then Bob's message and pad look uniform too. -/
theorem bob_looks_uniform (h : Compatible q k p t o o') (χ : Law (ZMod q)) :
    Reduces (decision (χ.iid (Fin N)) (rounded p o (.pure (0 : Fin N ⊕ Fin l → ZMod q))))
      (versusUniform ((unif (Opening N l q p)).bind (respond l' t o o' χ)))
      ⟨q, (l' + 2) * (N + l) * (2 * N + 4), 1, l'⟩ fun ε => l' * ε := by
  have := fact_le_of_eq_mul h.width
  have := h.fact_le
  refine (((second_rounding h _).trans
    (hybrid_argument (c := (N + l) * (2 * N + 4)) _ l' (by program; cost) (by program; cost))).trans'
    (.of_eq (c := 0) (fun x => .pure (assemble x)) (by program; cost) rfl ?_)).mono (by cost) fun _ => le_rfl
  exact law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun (A, C, B, K) => ((A, C), fun j => ((B · j), (K · j))), fun _ => rfl, fun _ => rfl⟩)

/-- **Theorem 5.3.** -/
theorem rounded_both_sides : RoundedBothSides := by
  intro n m q k p t l l' g _ _ _ _ o o' hq power moduli offsets spare enough ξ
  have h : Compatible q k p t o o' := ⟨hq, moduli, offsets⟩
  have alice := (short_secret_LWR (n := n) (m := m) (Fin (n + 1)) hq power o spare (by simp; omega)).trans
    (alice_looks_uniform (l := l) (l' := l') h ξ)
  have bob := (short_secret_LWR (n := n) (m := m) (Fin (n + 1) ⊕ Fin l) hq power o spare (by simp; omega)).trans
    (bob_looks_uniform (l' := l') h (modulo q ξ))
  exact (Reduces.triangle (c := 100 * (2 * n + l + 1 + 2 * g + l') ^ 3) (alice.mono (by cost) fun _ => le_rfl)
    (bob.mono (by cost) fun _ => le_rfl)).mono (by gcongr) fun ε => le_of_eq (by ring)

end OneUnknown
