import NoisyXor.Circular.OneHardBit
import NoisyXor.Circular.SelfEncryption

/-! # Parity samples give instances with a pad (Lemma 10.2)

The parameter is an encryption of uniform labels and of a uniform pad, and the map of the hint problem decrypts it. Unless
decryption fails, we may as well draw both strings of every hidden bit first, and encrypt the selected ones. That
encryption looks uniform, so it says nothing about the pad. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography
open LpnObfuscation (planted)

/-- Planting uniform labels gives a uniform matrix. -/
theorem ex_planted_unif {V P : Type} [Finite V] [Finite P] [Nonempty P] (c : V → F2) (F : (V → P) → (V → F2 → P) → ℝ) :
    ((unif (V → P)).ex fun ℓ => (planted c ℓ).ex (F ℓ)) = (unif (V → F2 → P)).ex fun Y => F (fun v => Y v (c v)) Y := by
  let join : (V → P) × (V → P) ≃ (V → F2 → P) :=
    { toFun := fun p v b => if b = c v then p.1 v else p.2 v
      invFun := fun Y => (fun v => Y v (c v), fun v => Y v (c v + 1))
      left_inv := fun p => by simp
      right_inv := fun Y => funext₂ fun v b => by
        by_cases h : b = c v
        · simp [h]
        · simp [h, F2.add_one_eq_of_ne h] }
  rw [← ex_unif_equiv join, ex_unif_pair]
  simp [join, planted, ex_law]

variable {G : GateSet} {S : Type} [Fintype S] {s T : ℕ}

/-- Any cipher will do, if it decrypts with the hidden bits and hides the strings that they select. -/
theorem hasPad_of_cipher {K C V : Type} [Bits C] [Fintype V] (v₀ : V) {key : Law K} {hidden : K → V → F2}
    {enc : K → (V → S ⊕ S → F2) → Law C} {dec : C × (V → F2) → V → S ⊕ S → F2} {ideal : Law C} {δ ε : ℝ}
    (right : ∀ x ℓ, ((enc x ℓ).pr fun ct => dec (ct, hidden x) ≠ ℓ) ≤ δ)
    (hides : ∀ Y : V → F2 → S ⊕ S → F2, (key.bind fun x => enc x fun v => Y v (hidden x v)) ≈[G; s, ε] ideal)
    (hV : Fintype.card V ≤ T) (hC : len C ≤ T) (circuit : HasCirc dec T) : HasPad G S T s (δ + ε) := by
  let φ (p : C × (V → F2)) (v : V) (l : S) := dec p v (.inl l)
  let pad (p : C × (V → F2)) (l : S) := dec p v₀ (.inr l)
  let draw := (unif (S → F2)).bind fun y => key.bind fun x => (unif (V → S → F2)).bind fun ℓ =>
    (enc x fun v => Sum.elim (ℓ v) y).map fun ct => (ct, hidden x)
  let flawless := (unif (S → F2)).bind fun y => key.bind fun x => (unif (V → S → F2)).bind fun ℓ =>
    (enc x fun v => Sum.elim (ℓ v) y).bind fun ct => (planted (hidden x) ℓ).map fun Y => ((ct, Y), y)
  let stringsFirst (cipher : (S → F2) → (V → F2 → S → F2) → Law C) := (unif (S → F2)).bind fun y =>
    (unif (V → F2 → S → F2)).bind fun Y => (cipher y Y).map fun ct => ((ct, Y), y)
  have decrypts : Close δ (withPad φ pad draw) flawless := by
    simp only [withPad, draw, Law.bind_bind, Law.map_bind]
    refine .bind _ fun y => .bind _ fun x => .bind _ fun ℓ => (Close.of_bad _ fun ct good => ?_).mono (right x _)
    simp only [φ, pad, not_not.1 good]
    rfl
  have reordered : flawless = stringsFirst fun y Y => key.bind fun x => enc x fun v => Sum.elim (Y v (hidden x v)) y := by
    refine Law.bind_congr _ fun y => Law.ext' fun F => ?_
    simp only [Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm _ key]
    refine Law.ex_congr _ fun x => ?_
    rw [← ex_planted_unif (hidden x) fun ℓ Y => (enc x fun v => Sum.elim (ℓ v) y).ex fun ct => F ((ct, Y), y)]
    exact Law.ex_congr _ fun ℓ => Law.ex_comm ..
  have secure : flawless ≈[G; s, ε] stringsFirst fun _ _ => ideal :=
    reordered ▸ IndistWith.bind _ fun y => IndistWith.bind _ fun Y =>
      (hides fun v b => Sum.elim (Y v b) y).map_proj (by fun_prop)
  have independent : (stringsFirst fun _ _ => ideal) =
      ((unif (V → F2 → S → F2)).bind fun Y => ideal.map fun ct => (ct, Y)).prod (unif (S → F2)) :=
    Law.ext' fun F => by rw [Law.ex_prod']; rfl
  exact ⟨C, V, inferInstance, inferInstance, φ, pad, draw, _, hV, hC,
    IsProj.comp_circ (g := fun (y : V → S ⊕ S → F2) v l => y v (.inl l)) (by fun_prop) circuit,
    IsProj.comp_circ (g := fun (y : V → S ⊕ S → F2) l => y v₀ (.inr l)) (by fun_prop) circuit,
    independent ▸ decrypts.indistWith.trans secure⟩

/-- **Lemma 10.2.** There have to be enough samples for a ciphertext, and enough votes `c * q` to read all of it. -/
theorem hasPad_of_parities {κ u c q m M : ℕ} {μ : ℝ} (hκ : 0 < κ) (hu : 0 < u) (reliable : Reliable μ c)
    (hard : paritySamples (Fin κ) μ u m ≈[G; s + m * M ^ 4, 1 / 16] unif _)
    (samples : 8 * κ * u * c ^ 2 * q * Fintype.card S * 2 ^ u ≤ m) (votes : 64 * κ * u * Fintype.card S * 2 ^ u ≤ 2 ^ q)
    (fits : Fits (Fin κ) u M) (hm : m ≤ M) (hS : Fintype.card S ≤ M) (hR : c * q ≤ M) (hB : 2 ^ u * c ≤ M) :
    HasPad G S (M ^ 21) s (1 / 8) := by
  have few : Fintype.card (Slot (Fin κ) u (S ⊕ S) × Fin (c * q) × Fin (2 ^ u * c)) ≤ m := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card]
    exact le_of_eq_of_le (by ring) samples
  have edges : Fintype.card (Edge (Fin κ) u) = κ * (u * 2 ^ u) := by simp
  have rare : Fintype.card (Edge (Fin κ) u × (S ⊕ S) × F2) * (1 / 2 ^ q : ℝ) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, Fintype.card_prod, edges, Fintype.card_prod,
      Fintype.card_sum, ZMod.card]
    exact_mod_cast le_of_eq_of_le (a := κ * (u * 2 ^ u) * ((Fintype.card S + Fintype.card S) * 2) * 16) (by ring) votes
  have : κ ≤ M := Fintype.card_fin κ ▸ fits.blocks
  have := fits.address
  have := fits.positions
  rw [show (1 / 8 : ℝ) = 1 / 16 + 1 / 16 by norm_num]
  refine hasPad_of_cipher (V := Edge (Fin κ) u) (⟨0, hκ⟩, ⟨0, hu⟩, 0) (hidden := differences) (dec := decrypt)
    (fun x ℓ => (decrypt_is_right reliable x ℓ).trans rare) (hides_selected_labels fits few hard) ?_ ?_
    ((HasCirc.pi_const fun e => .pi_const (hasCirc_decrypt fits hR hB e)).mono ?_)
  · rw [edges]
    monomial_bound fits.two
  · rw [len_fun]
    exact (Nat.mul_le_mul (few.trans hm) fits.length).trans (by monomial_bound fits.two)
  · rw [edges, Fintype.card_sum]
    monomial_bound fits.two

end NoisyXor.Circular
