import PlainMinRank.Uniform.Kinds
import PlainMinRank.Uniform.Inputs
import PlainMinRank.Stages

/-!
# Garbling with uniform public families (Definition 11.1 and Lemma 11.5)

Sections 11 and 12 alternate between two claims. `Hidden` says that some noise hides a uniform code. A design step turns this into
`HasInputs`, an input distribution with better noise, and garbling turns that back into `Hidden`.
-/

noncomputable section
namespace PlainMinRank.Uniform
open Complexity Noise Tests

section Finite
variable {𝒟 : Tests} {ε ε' : ℝ} {kind : Kind} {p m b K K' k k' a a' w w' M g G ag wg : ℕ}

/-- Some noise of this kind, with inner dimensions `(a, w)`, hides `K` uniform families of `b` matrices of size `p × m`. -/
def Unif (𝒟 : Tests) (ε : ℝ) (kind : Kind) (p m b K a w : ℕ) : Prop :=
  ∃ ν : Law (Fin b → Mat p m), kind.Holds a w ν ∧ 𝒟.HidesCode ε K ν

/-- There is an input distribution with at most `K` uniform public families and `k` others. Its noise is indistinguishable from
noise of this kind with inner dimensions at most `(a, w)`. -/
def Input (𝒟 : Tests) (ε : ℝ) (kind : Kind) (p m b K k a w : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ν ν' : Law (Fin b → Mat p m)), Fintype.card ι ≤ K ∧
    (∃ a' ≤ a, ∃ w' ≤ w, kind.Holds a' w' ν) ∧ 𝒟.Near ε ν ν' ∧ 𝒟.HasUniformInput ε ι k ν'

theorem Unif.mono (h : Unif 𝒟 ε kind p m b K a w) (hε : ε ≤ ε') (hK : K ≤ K') (ha : a ≤ a') (hw : w ≤ w') :
    Unif 𝒟 ε' kind p m b K' a' w' := by
  obtain ⟨ν, holds, hides⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hw
  exact ⟨_, holds.plus (kind.holds_twoSided d d'), (hides.plus _).mono hε hK⟩

theorem Input.of {ι : Type} [Fintype ι] {ν ν' : Law (Fin b → Mat p m)} (input : 𝒟.HasUniformInput ε ι k ν') (le : ε ≤ ε')
    (card : Fintype.card ι ≤ K) (holds : kind.Holds a w ν) (near : 𝒟.Near ε' ν ν') : Input 𝒟 ε' kind p m b K k a w := by
  obtain ⟨Ω, μ, Z, Z₀, E, ψ, h₁, h₂, h₃, pad⟩ := input
  exact ⟨ι, _, ν, ν', card, ⟨a, le_rfl, w, le_rfl, holds⟩, near, Ω, μ, Z, Z₀, E, ψ, h₁, h₂, h₃, pad.mono le⟩

theorem Input.mono (h : Input 𝒟 ε kind p m b K k a w) (hε : ε ≤ ε') (hK : K ≤ K') (ha : a ≤ a') :
    Input 𝒟 ε' kind p m b K' k a' w := by
  obtain ⟨ι, _, ν, ν', card, ⟨_, le, holds⟩, near, Ω, μ, Z, Z₀, E, ψ, h₁, h₂, h₃, pad⟩ := h
  exact ⟨ι, _, ν, ν', card.trans hK, ⟨_, le.trans ha, holds⟩, near.mono hε, Ω, μ, Z, Z₀, E, ψ, h₁, h₂, h₃, pad.mono hε⟩

/-- A compression family is bilinear in its support matrices and its coordinate matrices. -/
def multiplyOut (p m b a w : ℕ) : Mat p a × Mat w m →+ (Fin b → Mat a m) × (Fin b → Mat p w) →+ Fin b → Mat p m :=
  .mk' (fun α => .mk' (fun β j => α.1 * β.1 j + β.2 j * α.2) fun _ _ => funext fun j => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]; abel)
    fun α α' => AddMonoidHom.ext fun β => funext fun j =>
      (congrArg₂ (· + ·) (Matrix.add_mul α.1 α'.1 (β.1 j)) (Matrix.mul_add (β.2 j) α.2 α'.2)).trans (add_add_add_comm _ _ _ _)

theorem noisyRelation (h : 𝒟.FloodedRelation ε p m b K a w) :
    𝒟.NoisyRelation ε K {E | ∃ α β, E = multiplyOut p m b a w α β} := by
  obtain ⟨Ω, μ, Z, ψ, L, R, X, near, eq⟩ := h
  refine ⟨_, near, fun z hz => ?_⟩
  obtain ⟨ω, -, hz⟩ := Law.mem_support_bind.1 hz
  obtain ⟨Y, rfl⟩ := mem_support_law.1 hz
  exact ⟨_, ⟨(L ω, X ω), (R ω, Y), rfl⟩, ψ ω, by rw [eq]; exact (add_add_cancel_right _ _).symm⟩

/-- **Lemma 11.5.** Garbling, with noisy relations as the gates, turns an input distribution into noise of the same kind that
hides a uniform code. That noise is the sum of `M` input samples and of `G` uniform compression families. -/
theorem Input.garble (input : Input 𝒟 ε kind p m b K k a w) (hint : 𝒟.Hint ε M g k) (gates : g + 2 * M * k ≤ G)
    (gate : 𝒟.FloodedRelation ε p m b k' ag wg) :
    Unif 𝒟 ((7 * M + 6 * G + 2 : ℕ) * ε) kind p m b (K + (M + G + G * k')) (M * a + G * ag) (M * w + G * wg) := by
  obtain ⟨ι, _, ν, ν', card, ⟨a', ha, w', hw, holds⟩, near, input⟩ := input
  have fresh : (law fun f : _ × _ => multiplyOut p m b ag wg f.1 f.2) = twoSided ag wg := by
    unfold twoSided plus left right withLeft withRight
    same_law
    rfl
  have close : 𝒟.Near _ (garbledNoise M G ν (multiplyOut p m b ag wg)) (garbledNoise M G ν' (multiplyOut p m b ag wg)) :=
    (Near.pi fun _ : Fin M => near).process' (sumOf G (law fun f : _ × _ => multiplyOut p m b ag wg f.1 f.2))
      fun E E' => ∑ i, E i + E'
  have hides := (hides_unif_iff.1 (hint.hides gates input (noisyRelation gate))).of_near close
  rw [garbledNoise, fresh] at hides
  exact Unif.mono ⟨_, (holds.sumOf M).plus ((kind.holds_twoSided ag wg).sumOf G), hides⟩
    (le_of_eq (by push_cast [Fintype.card_fin]; ring)) (by omega) (by gcongr) (by gcongr)

end Finite

/-! ## With all sizes as exponents of `q` -/

/-- The claim `Unif`, with negligible advantage. -/
def Hidden (l : Filter Scale) (kind : Kind) (p m b K a w : ℕ) : Prop :=
  ∀ᶠ s in l, Unif s.tests s.ε kind (s.q ^ p) (s.q ^ m) (s.q ^ b) (s.q ^ K) (s.q ^ a) (s.q ^ w)

/-- The claim `Input`, with negligible advantage. -/
def HasInputs (l : Filter Scale) (kind : Kind) (p m b K k a w : ℕ) : Prop :=
  ∀ᶠ s in l, Input s.tests s.ε kind (s.q ^ p) (s.q ^ m) (s.q ^ b) (s.q ^ K) (s.q ^ k) (s.q ^ a) (s.q ^ w)

/-- What the standing assumptions give, for sizes up to `q ^ W`. -/
structure Standing (l : Filter Scale) (W o g k Θ : ℕ) : Prop where
  /-- There are short relations for the designs, with overhead `o` and gain `g`. -/
  short : HasRelations l W o g
  /-- There are hinting circuits for labels of `q ^ k` bits, and relations for their `q ^ n` gates with so much more gain that the
  noise of all gates together is small. The overhead of a garbling is at most `Θ`. -/
  gates : ∃ G n O γ, HasHints l G k ∧ HasRelations l W O γ ∧ G + k + 2 ≤ n ∧ n + g ≤ γ ∧ γ ≤ O ∧ 2 * n + O ≤ Θ

/-- A spare factor `q` pays for a constant. -/
theorem sixteen_mul_pow_le {q a b : ℕ} (hq : 16 ≤ q) (h : a < b) : 16 * q ^ a ≤ q ^ b :=
  (Nat.mul_le_mul_right _ hq).trans (pow_succ' q a ▸ Nat.pow_le_pow_right (by omega) h)

theorem sixteen_mul_le {q : ℕ} {ε : ℝ} (hq : 16 ≤ q) (hε : 0 < ε) : 16 * ε ≤ (q ^ 1 : ℕ) * ε :=
  mul_le_mul_of_nonneg_right (by rw [pow_one]; exact_mod_cast hq) hε.le

variable {l : Filter Scale} [Regime l] {kind : Kind} {W o g k Θ p m b K K' a a' w w' : ℕ}

/-- A random matrix with many more columns than rows has full rank, except with negligible probability. -/
theorem rarely (l : Filter Scale) [Regime l] :
    ∀ᶠ s in l, ∀ n c, 2 ≤ c → 2 * n ≤ s.q ^ c → (2 : ℝ) ^ n / 2 ^ s.q ^ c ≤ s.ε := by
  filter_upwards [Regime.small_of_le l, Regime.large (l := l) 16] with s small hq n c hc hn
  have := sixteen_mul_pow_le hq hc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n ≤ s.q ^ c by omega)
  refine le_of_eq_of_le ?_ (small d (by rw [pow_one] at this; omega))
  rw [hd, pow_add]
  field_simp

/-- Garbling costs a factor `q²` in the inner dimensions, and adds about `m / w` public families. -/
theorem Standing.garble (h : Standing l W o g k Θ) (input : HasInputs l kind p m b K k a w)
    (fits : p ≤ W ∧ m ≤ W ∧ b ≤ W ∧ Θ ≤ w ∧ w ≤ m ∧ Θ ≤ p ∧ b + Θ ≤ p + w ∧ p ≤ a + g := by omega)
    (cost : K < K' ∧ m - w + Θ < K' ∧ a + 2 ≤ a' ∧ w + 2 ≤ w' := by omega) : Hidden l kind p m b K' a' w' := by
  obtain ⟨G, n, O, γ, hints, relations, _⟩ := h.gates
  refine Regime.absorb (n + 1) ?_
  filter_upwards [input, hints, Regime.large (l := l) 16, Regime.pos l,
    relations p m b (w - n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    with s input ⟨M, hM, gates, hG, hint⟩ hq hε gate
  have spare (x y : ℕ) (h : x < y := by omega) := sixteen_mul_pow_le hq h
  have inputs (x : ℕ) : M * s.q ^ x ≤ s.q ^ (x + 1) := pow_succ' s.q x ▸ Nat.mul_le_mul_right _ hM
  have few : M < s.q ^ n := by have := spare 1 n; rw [pow_one] at this; omega
  refine (input.garble (G := s.q ^ n) hint ?_ gate).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hε.le) ?_ ?_ ?_
  · linarith [inputs k, spare G n, spare (k + 1) n, Nat.zero_le (s.q ^ n)]
  · have := spare n (n + 1)
    omega
  · rw [← pow_add]
    linarith [spare K K', spare n K', spare (n + (m - (w - n) + O)) K', Nat.zero_le (s.q ^ K')]
  · rw [← pow_add]
    linarith [inputs a, spare (a + 1) a', spare (n + (p - γ)) a', Nat.zero_le (s.q ^ a')]
  · rw [← pow_add]
    linarith [inputs w, spare (w + 1) w', spare (n + (w - n)) w', Nat.zero_le (s.q ^ w')]

end PlainMinRank.Uniform
