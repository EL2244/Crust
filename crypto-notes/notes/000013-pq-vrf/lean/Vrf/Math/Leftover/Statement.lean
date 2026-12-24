import Common.Tools.StatDist
import Common.Tools.Subgaussian
import Digest.Ring
/-! # Leftover hashing

The classical lemma and subset sums; the form of Lemma 8 of d-lattice (laws that are uniform along a subgroup); and the change of
modulus in step 6 of its Theorem 4. Bounds are on the mean square of a distance over the key, and `Forms` turns them into bounds on
the mean and on the share of bad keys. `excess` is the statistical distance in `ℝ≥0∞`. -/
noncomputable section
namespace Vrf.Leftover
open Classical Common Subgaussian Digest
open scoped ENNReal
variable {A X Y S G : Type}

/-- **Jensen and Markov.** -/
def Forms : Prop := ∀ (A : Type) (κ : PMF A) (D : A → ℝ≥0∞) (c : ℝ≥0∞), mean κ (fun a => D a ^ 2) ≤ c →
  mean κ D ≤ c ^ (1 / 2 : ℝ) ∧ (∀ t, t ^ 2 * κ.toOuterMeasure {a | t ≤ D a} ≤ c) ∧
  ∀ b : ℕ, c ≤ 2⁻¹ ^ (2 * b) → mean κ D ≤ 2⁻¹ ^ b

/-! ## The classical lemma -/
def Universal [Fintype Y] (κ : PMF A) (H : A → X → Y) : Prop :=
  ∀ x x', x ≠ x' → κ.toOuterMeasure {a | H a x = H a x'} ≤ (Fintype.card Y : ℝ≥0∞)⁻¹
/-- The chance that two independent draws agree. -/
def collision (p : PMF X) : ℝ≥0∞ := ∑' x, p x ^ 2
/-- The law of a key with a value drawn from `f` of it. -/
def keyed (κ : PMF A) (f : A → PMF Y) : PMF (A × Y) := κ.bind fun a => (f a).map (a, ·)
/-- **Leftover hash lemma,** for any source: in mean square, in mean, and with the key shown. -/
def Hash : Prop := ∀ (A X Y : Type) [Fintype Y] [Nonempty Y] (κ : PMF A) (H : A → X → Y) (p : PMF X), Universal κ H →
  let D a := excess (p.map (H a)) (unif Y); let ε := √(Fintype.card Y * (collision p).toReal) / 2
  mean κ (fun a => (2 * D a) ^ 2) ≤ Fintype.card Y * collision p ∧ mean κ D ≤ .ofReal ε ∧
  statDist (keyed κ fun a => p.map (H a)) (keyed κ fun _ => unif Y) ≤ ε
/-- **With a side value** `s x` that is shown too. If `ω` is the law of `s x`, the sum is at most the chance of guessing `x` from `s x`. -/
def HashSide : Prop := ∀ (A X Y S : Type) [Fintype Y] [Nonempty Y] (κ : PMF A) (H : A → X → Y) (p : PMF X) (s : X → S) (ω : PMF S),
  Universal κ H → mean κ (fun a => (2 * excess (p.map fun x => (s x, H a x)) (keyed (p.map s) fun _ => unif Y)) ^ 2) ≤
    Fintype.card Y * ∑' x, p x ^ 2 / ω (s x)
def subsetSum {M : ℕ} [AddCommMonoid G] (t : Fin M → G) (u : Fin M → Bool) : G := ∑ n, if u n then t n else 0
/-- **Subset sums** of uniform elements are a universal hash of the subset. At `b = 512` the distance is `2^-513`. -/
def Subsets : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G] (M : ℕ),
  let D (t : Fin M → G) := excess ((unif _).map (subsetSum t)) (unif G)
  Universal (unif (Fin M → G)) subsetSum ∧ mean (unif _) (fun t => (2 * D t) ^ 2) ≤ Fintype.card G / 2 ^ M ∧
  mean (unif _) D ≤ .ofReal (√(Fintype.card G / 2 ^ M) / 2) ∧
  ∀ b : ℕ, Fintype.card G * 2 ^ (2 * b) ≤ 2 ^ M → mean (unif _) D ≤ 2⁻¹ ^ (b + 1)

/-! ## Uniform along a subgroup -/
/-- The mass of `f y` when a state `y` is drawn from `p` and weighted by `r`. -/
def law (p : PMF Y) (r : Y → ℝ≥0∞) (f : Y → X) (x : X) : ℝ≥0∞ := mean p fun y => r y * ind (f y = x)
/-- The L1 distance of two weights, twice the statistical distance. -/
def l1 (P P' : X → ℝ≥0∞) : ℝ≥0∞ := ∑' x, (P x - P' x + (P' x - P x))
/-- The weight of related pairs of independent states. -/
def clash (p : PMF Y) (r : Y → ℝ≥0∞) (B : Y → Y → Prop) : ℝ≥0∞ := mean p fun y => mean p fun y' => r y * r y' * ind (B y y')
section
variable [AddCommGroup G] [Fintype G] (K : AddSubgroup G)
/-- The average of a weight over the translations of its second part by `K`. -/
def blur (P : S × G → ℝ≥0∞) (x : S × G) : ℝ≥0∞ := mean (unif K) fun k => P (x.1, x.2 + k)
/-- How far the law of `(s y, f y)` is from being invariant under `K`. -/
def lumps (p : PMF Y) (r : Y → ℝ≥0∞) (s : Y → S) (f : Y → G) : ℝ≥0∞ :=
  let P := law p r fun y => (s y, f y); l1 P (blur K P)
/-- The same with no side value. -/
abbrev lump (p : PMF Y) (r : Y → ℝ≥0∞) (f : Y → G) : ℝ≥0∞ := lumps K p r (fun _ => ()) f
/-- A difference is no more often 0 than if its law were invariant under `K`. -/
def Flat (μ : PMF G) : Prop := Fintype.card K * μ 0 ≤ μ.toOuterMeasure K
/-- Each character that is not trivial on `K` has mean zero. -/
def Unbiased (μ : PMF G) : Prop := ∀ χ : AddChar G ℂ, (∃ k ∈ K, χ k ≠ 1) → ∑ g, (μ g).toReal * χ g = 0
end
/-- Unbiased characters mean invariance, which gives `Flat`. -/
def Characters : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (μ : PMF G),
  (Unbiased K μ ↔ ∀ k ∈ K, μ.map (· + k) = μ) ∧ ((∀ k ∈ K, μ.map (· + k) = μ) → Flat K μ)
/-- **The general bound,** for any maps `f a`, finite weights, side value and law `ω` on side values. -/
def General : Prop := ∀ (A Y S G : Type) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (κ : PMF A) (f : A → Y → G) (p : PMF Y)
  (r : Y → ℝ≥0∞) (s : Y → S) (ω : PMF S) (B : Y → Y → Prop), (∀ y, r y ≤ 1) →
  (∀ y ∈ p.support, ∀ y' ∈ p.support, ¬ B y y' → Flat K (κ.map fun a => f a y - f a y')) →
  mean κ (fun a => lumps K p r s (f a) ^ 2) ≤ Fintype.card G * ∑' z, clash p r (fun y y' => s y = z ∧ s y' = z ∧ B y y') / ω z
/-- **Lemma 8.** The maps `L a` are additive, the offset depends on `a` alone, and `r` and `s` do not depend on `a`. With a side value, either
`ε` bounds the chance of a bad difference given its value on both draws, or it has finitely many values. -/
def Lemma8 : Prop := ∀ (A Y V G : Type) [AddCommGroup V] [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (κ : PMF A) (L : A → V →+ G)
  (o : A → G) (Bad : Set V) (p : PMF Y) (v : Y → V) (r : Y → ℝ≥0∞), (∀ y, r y ≤ 1) → (∀ x ∉ Bad, Flat K (κ.map (L · x))) →
  let f a y := L a (v y) + o a; let bad := clash p 1 fun y y' => v y - v y' ∈ Bad
  mean κ (fun a => lump K p r (f a) ^ 2) ≤ Fintype.card G * bad ∧
  mean κ (fun a => lump K p r (f a)) ≤ (Fintype.card G * bad) ^ (1 / 2 : ℝ) ∧
  (∀ (S : Type) (s : Y → S) ε, (∀ z, clash p 1 (fun y y' => s y = z ∧ s y' = z ∧ v y - v y' ∈ Bad) ≤ ε * p.map s z ^ 2) →
    mean κ (fun a => lumps K p r s (f a) ^ 2) ≤ Fintype.card G * ε) ∧
  ∀ (S : Type) [Fintype S] (s : Y → S), mean κ (fun a => lumps K p r s (f a) ^ 2) ≤ Fintype.card G * Fintype.card S * bad
/-- **How the distance is used.** A test into `[0, 1]` changes by at most `lumps` when a uniform element of `K` is added to the value. -/
def Tests : Prop := ∀ (Y S G : Type) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (p : PMF Y) (r : Y → ℝ≥0∞) (s : Y → S) (f : Y → G)
  (ψ : S → G → ℝ≥0∞), (∀ z g, ψ z g ≤ 1) →
  let x := mean p fun y => r y * ψ (s y) (f y); let x' := mean p fun y => r y * mean (unif K) fun k => ψ (s y) (f y + k)
  x ≤ x' + lumps K p r s f ∧ x' ≤ x + lumps K p r s f ∧
  lumps K p 1 s f = 2 * excess (p.map fun y => (s y, f y)) (p.bind fun y => (unif K).map fun k : K => (s y, f y + k))

/-! ## A change of modulus from `Q'` to `Q`, with `Q/Q' = g/q` -/
/-- `⌊(a g + j')/q⌋` for `j' = j - ⌊g/2⌋`: the coin `j'/g` stands for a uniform real in `[-1/2, 1/2)`. -/
def rescale (q Q : ℕ) {g Q' : ℕ} (j : Fin g) (a : ZMod Q') : ZMod Q := (((a.val * g + j.val - (g / 2 : ℕ) : ℤ) / q : ℤ) : ZMod Q)
abbrev Vec (n d : ℕ) (α : Type) := Fin n → Poly d α
abbrev Coin (n d m g : ℕ) := (Fin n → Fin d → Fin g) × (Fin m → Fin g)
variable {n d m g M Q' : ℕ}
def hash (q Q : ℕ) (c : Coin n d m g) (a : Vec n d (ZMod Q')) : Vec n d (ZMod Q) := fun l => .of fun u => rescale q Q (c.1 l u) (a l u)
def guess (q Q : ℕ) (c : Coin n d m g) (β : Fin m → ZMod Q') : Fin m → ZMod Q := fun i => rescale q Q (c.2 i) (β i)
/-- **Exact rescaling:** of one number, of a family, and of a pair. -/
def Exact : Prop := ∀ (q g Q Q' : ℕ) [NeZero g] [NeZero Q] [NeZero Q'], Q' * g = Q * q →
  (unif (Fin g × ZMod Q')).map (fun u => rescale q Q u.1 u.2) = unif (ZMod Q) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (unif ((ι → Fin g) × (ι → ZMod Q'))).map (fun u i => rescale q Q (u.1 i) (u.2 i)) = unif (ι → ZMod Q)) ∧
  ∀ (n d m : ℕ) [NeZero d], (unif (Coin n d m g × Vec n d (ZMod Q') × (Fin m → ZMod Q'))).map
    (fun u => (hash q Q u.1 u.2.1, guess q Q u.1 u.2.2)) = unif (Vec n d (ZMod Q) × (Fin m → ZMod Q))
/-- The coefficients `pos i` of `⟨b, k⟩`, for an integer key. -/
def scalars [NeZero d] {α : Type} [CommRing α] (pos : Fin m → Fin d) (k : Vec n d ℤ) (b : Vec n d α) : Fin m → α :=
  fun i => (∑ l, b l * Digest.Poly.map (Int.castRingHom α) (k l)) (pos i)
def Near {Q : ℕ} (B : ℝ) (w w' : Fin m → ZMod Q) : Prop := ∃ δ : Fin m → ℤ, (∀ i, |(δ i : ℝ)| ≤ B) ∧ w' = fun i => w i + δ i
/-- The sum of the noises over a uniform subset has the variance proxy `V`. -/
def Thin (ψ : PMF (Fin M → ℤ)) (V : ℝ) : Prop := Proxy1 (ψ.bind fun e => (unif _).map (subsetSum e)) (↑) V
def ternary : PMF ℤ := interval (-1) 2
def Proxies : Prop := Proxy1 ternary (↑) (2 / 3) ∧ ∀ M : ℕ, Thin (Subgaussian.pi fun _ : Fin M => ternary) (M / 3) ∧
  ∀ (ψ : PMF (Fin M → ℤ)) (v : ℝ), 0 ≤ v → Proxy ψ (fun e i => e i) v → Thin ψ (M * v)
/-- The chance allowed for `m` scalars. The floors and coins move each of the `N` terms and the guess by at most `ρ`. -/
def tail (m N : ℕ) (v V ρ E : ℝ) : ℝ := 2 * m * Real.exp (-(E - ρ) ^ 2 / (2 * (V + v * N * ρ ^ 2)))
/-- **The noise.** For all samples `a` and coins, over the key, the noises and the subset, the guess is within `E g/q` of the value. -/
def Noise : Prop := ∀ (q g Q Q' n d m M : ℕ) [NeZero g] [NeZero Q'] [NeZero d] (pos : Fin m → Fin d) (χ : PMF (Vec n d ℤ))
  (ψ : PMF (Fin M → Fin m → ℤ)) (v V ρ E : ℝ), Q' * g = Q * q → 1 / 2 + (q / g : ℝ) ≤ ρ → ρ ≤ E → 0 ≤ v → 0 < V →
  Proxy χ (fun k (i : Fin n × Fin d) => k i.1 i.2) v → (∀ i, Thin (ψ.map fun e j => e j i) V) →
  ∀ (a : Fin M → Vec n d (ZMod Q')) (c : Coin n d m g),
  (mean χ fun k => mean ψ fun e => mean (unif (Fin M → Bool)) fun u =>
    let p := subsetSum (fun j => (a j, fun i => scalars pos k (a j) i + e j i)) u
    ind (¬ Near (E * g / q) (scalars pos k (hash q Q c p.1)) (guess q Q c p.2))) ≤ .ofReal (tail m (n * d) v V ρ E)
end Vrf.Leftover
