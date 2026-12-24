import LpnToLwe.Circuits.Monomial
import LpnToLwe.Reduction.Main

/-!
# From 128 shares to a uniform matrix

Proposition 15.6. A product of eight bits has 128 checks. So with only 128 shares, products of eight bits can read a
long LPN secret, whatever the modulus.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {R B : Type} [CommRing R] [DecidableEq B]

/-- A function of the bits in `s` is a combination of their monomials. -/
theorem mem_of_monomials {s : Finset B} {V : Submodule R ((B → F2) → R)}
    (h : ∀ u ⊆ s, (fun y => 𝟙[monomial u y]) ∈ V) (φ : (B → F2) → R) :
    (fun y => φ fun r => if r ∈ s then y r else 0) ∈ V := by
  induction s using Finset.induction_on generalizing V φ with
  | empty => simpa [monomial, Pi.smul_def] using V.smul_mem (φ fun _ => 0) (h ∅ subset_rfl)
  | insert r s _ ih =>
    have without := ih (fun u hu => h u (hu.trans (subset_insert r s))) fun a => φ (Function.update a r 0)
    have times := ih (V := V.comap (LinearMap.mulLeft R fun y => 𝟙[y r = 1]))
      (fun u hu => by simpa [monomial, ind_and, Pi.mul_def] using h _ (insert_subset_insert r hu))
      fun a => φ (Function.update a r 1) - φ (Function.update a r 0)
    convert add_mem without (Submodule.mem_comap.1 times) using 1
    ext y
    have next : (fun r' => if r' ∈ insert r s then y r' else 0) =
        Function.update (fun r => if r ∈ s then y r else 0) r (y r) := by
      ext r'; by_cases h : r' = r <;> simp [h]
    rw [next]
    rcases F2.eq_zero_or_one (y r) with h | h <;> simp [h]

variable (R B) in
/-- The parity reader whose maps are the projections onto seven coordinates. -/
theorem exists_projectionReader [Fintype B] [Nonempty B] :
    ∃ ρ : LinearReader R B (Str 7), ρ.toReader.Fits 128 1 ∧
      ρ.toReader.size ≤ Fintype.card B ^ 7 * (128 + Fintype.card B) := by
  let map (f : Fin 7 → B) (r : B) : Str 7 := fun i => if f i = r then 1 else 0
  have project (f y) : linearMap (map f) y = y ∘ f := funext fun i => by
    simp only [linearMap, map, Finset.sum_apply, Pi.smul_apply]
    simp
  have low (u : Finset B) (hu : #u ≤ 7) : (fun y => 𝟙[monomial u y]) ∈ linearForms R map := by
    obtain ⟨e⟩ : Nonempty (u ↪ Fin 7) := Function.Embedding.nonempty_of_card_le (by simpa using hu)
    simpa [project, monomial, e.injective.extend_apply] using
      (known_linearMap (R := R) map (Function.extend e (↑) fun _ => Classical.arbitrary B)).mem
        fun v => 𝟙[∀ r, v (e r) = 1]
  have product (f : Fin 7 → B) (r : B) : (Pricing.fitting 128 1).Builds (linearForms R map) 1 fun V =>
      ∀ u ⊆ insert r (univ.image f), (fun y => 𝟙[monomial u y]) ∈ V := by
    have few : #(insert r (univ.image f)) ≤ 8 := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
    generalize insert r (univ.image f) = s at few
    obtain less | eight := few.lt_or_eq
    · exact .done fun V le u hu => le (low u (by have := card_le_card hu; omega))
    have proper (u) (hu : u ⊂ s) := low u (by have := card_lt_card hu; omega)
    refine (Pricing.Builds.product (P := .fitting 128 1) (V := linearForms R map) (π := fun _ => True)
      (p := fun r y => y r = 1) (s := s)
      (fun g fits => ⟨rfl, by simpa [eight] using fits⟩) (card_pos.1 (by omega))
      (by simpa only [true_and, monomial] using proper)).imp fun V le top u hu => ?_
    obtain rfl | ne := eq_or_ne u s
    exacts [by simpa only [true_and, monomial] using top, le (proper u (Finset.ssubset_iff_subset_ne.2 ⟨hu, ne⟩))]
  obtain ⟨gs, _, few, circuit, ⟨rfl, fits⟩, goal⟩ := Pricing.Builds.all fun f => Pricing.Builds.all (product f)
  refine ⟨⟨_, map, gs, circuit, fun f r a => ?_⟩, fits, by simpa [Reader.size, mul_add] using few⟩
  simpa [project, Function.comp_def] using mem_of_monomials (goal _ le_rfl f r) fun y => 𝟙[(y ∘ f, y r) = a]

variable {Q : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {k d b L N : ℕ} {ε η η₁ ηpad : ℝ} {γ : ℕ∞}

/-- **Proposition 15.6.** The number `N` bounds all sizes. -/
theorem hasHardSystem (lpn : HardLPN (N ^ 6) ε k N η) (pad : HasPad Q ι (N ^ 6) ε d b ηpad)
    (shares : HasInstance Q ι (N ^ 6) ε 128 1 L η₁ γ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 16) (hk : 128 ≤ k)
    (hε : (1 / 2) ^ k ≤ ε) (hd : 1 ≤ d) (hb : b ≤ k) (hL : 1 ≤ L) (hγ : 1 ≤ γ) (hpad : 0 ≤ ηpad) (hη₁ : 0 ≤ η₁)
    (hι : Fintype.card ι ≤ N) (hQ : Q ≤ N) (hN : k ^ 104 * d * 2 ^ b * L ≤ N) :
    HasHardSystem Q ι N (N * ε) (k ^ 104 * d * 2 ^ b * L) (k ^ 104 * (d * η₁ + ηpad)) ((k ^ 104 * d : ℕ) * γ) := by
  obtain ⟨pad, padSecure, padNoise⟩ := pad
  obtain ⟨I, meets⟩ := shares
  have : NeZero k := ⟨by omega⟩
  obtain ⟨ρ, fits, size⟩ := exists_projectionReader (ZMod Q) (Fin (k ^ 6))
  replace size : ρ.toReader.size ≤ k ^ 49 := by
    have := Nat.le_self_pow (n := 6) (by simp) k
    have : 128 + k ^ 6 ≤ k * k ^ 6 := le_trans (by omega) (Nat.mul_le_mul_right _ hk)
    rw [Fintype.card_fin] at size
    exact size.trans ((Nat.mul_le_mul_left _ this).trans_eq (by ring))
  obtain ⟨R, -⟩ := reduction (K := k ^ 104) lpn h0 h1 (by omega) hε padSecure hd hb meets.secure meets.length hL
    meets.weight hγ ρ (fun g hg => (fits g hg).mono meets.shares le_rfl) (by omega) (by simp)
    (le_of_le_of_eq (b := (k ^ 49) ^ 2 * k ^ 6) (by gcongr) (by ring)) hι hQ hN
  -- This reader is not balanced, but a noise level is preserved by mixtures.
  have gates : NoiseLevel ((k ^ 104 * d : ℕ) * η₁) (R.fails.bind I.errors) := fun r ζ hζ =>
    R.fails.ex_le_const_support fun Fs hFs => ((I.noiseLevel_errors meets.noise Fs (R.few Fs hFs).2).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (R.few Fs hFs).1) hη₁)) r ζ hζ
  have maps : (Fintype.card ρ.Map : ℝ) ≤ k ^ 104 := by
    exact_mod_cast ρ.card_map_le.trans (size.trans (Nat.pow_le_pow_right (by omega) (by simp)))
  refine ⟨R.Col, _, R.law, R.short, R.hard, R.error ▸ ((padNoise.nsmul _).add gates).mono ?_, R.light⟩
  push_cast
  linarith [mul_le_mul_of_nonneg_right maps hpad]

end LpnToLwe
