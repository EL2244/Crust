import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.Definitions.SecretSBoxes
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Probability.UniformPairsAndRestrictions
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies

/-! Sample systems, functions of two sums, and the statements of the steps. In this folder a word has u bits, so an
S-box has N = 2^u entries. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)

def HittingStep : Prop := ∀ (W X I : Type) [Fintype W] [Finite X] [Nonempty X] [Fintype I] (P : W → X → Prop) (n D B : ℕ), 0 < n → Fintype.card W ≤ 2 ^ D →
  n * (D + B) ≤ Fintype.card I → (∀ w, (∃ x, P w x) → 1 / (n : ℝ) ≤ (unif X).pr (P w)) →
  ((unif (I → X)).pr fun xs => ∃ w, (∃ x, P w x) ∧ ∀ i, ¬P w (xs i)) ≤ 1 / 2 ^ B
def SelectionStep : Prop := ∀ (I O : Type) [Fintype I] [Bits O] [Nonempty O], ∃ pk : (I → F2) × (I → O) → O, HasCirc pk (Fintype.card I * (3 * len O + 3)) ∧
  ∀ t o, (∃ i, t i = 1) → ∃ i, t i = 1 ∧ pk (t, o) = o i
def LinearSystemStep : Prop := ∃ c, ∀ (α D R : Type) [Bits α] [Fintype D] [Fintype R] (Λ : α × (D → F2) → R → F2) (y : α → R → F2) (s τ : ℕ),
  Fintype.card D ≤ 2 ^ τ → Fintype.card R ≤ 2 ^ τ → (∀ a w w', Λ (a, w + w') = Λ (a, w) + Λ (a, w')) → HasCirc Λ s → HasCirc y s →
  ∃ S : α → D → F2, HasCirc S ((s + 1) * 2 ^ (c * τ + c)) ∧ ∀ a w, Λ (a, w) = y a → Λ (a, S a) = y a
/-- A function of a sum of lookups is a sum of products of lookups. -/
def SumOfProductsStep : Prop := ∀ (Ky I B H : Type) [Fintype I] [Nonempty I] [Fintype B] [Fintype H] (u κ h : ℕ) (G : Ky → H → (B → F2) → F2) (W : Ky → H → I → V u → B → F2),
  Fintype.card I ≤ 2 ^ κ → Fintype.card H ≤ 2 ^ h →
  IsSumOfProducts (fun k (p : I → V u) => ∑ η, G k η (∑ i, W k η i (p i))) (Fintype.card I) (h + Fintype.card B * (κ + 1) + u) 0
abbrev Rw (n u : ℕ) : Type := Fin n → V u
abbrev Bk (a n u : ℕ) : Type := Fin a → Rw n u
def mx {n u : ℕ} (M : LinearLayer n u) (x : Rw n u) : Rw n u := mix M x
def blk {n u : ℕ} (M : LinearLayer n u) (i j : Fin n) (v : V u) : V u := fun t => ∑ s, (show F2 from M i t j s) * v s
structure LinearLayerStep : Prop where
  sum : ∀ {n u : ℕ} (M : LinearLayer n u) (x : Rw n u) (i : Fin n), mx M x i = ∑ j, blk M i j (x j)
  blk_add : ∀ {n u : ℕ} (M : LinearLayer n u) (i j : Fin n) (v v' : V u), blk M i j (v + v') = blk M i j v + blk M i j v'
  add : ∀ {n u : ℕ} (M : LinearLayer n u) (x y : Rw n u), mx M (x + y) = mx M x + mx M y
  inj : ∀ {n u : ℕ} {M : LinearLayer n u}, EntrywiseInvertible M → ∀ i j, Function.Injective (blk M i j)
  inv : ∀ {n u : ℕ} {M : LinearLayer n u}, IsInvertible M → ∃ M' : LinearLayer n u, (∀ x, mx M' (mx M x) = x) ∧ (∀ x, mx M (mx M' x) = x) ∧ (EntrywiseInvertibleBothWays M → EntrywiseInvertible M')
  circ : ∀ {n u : ℕ} (M : LinearLayer n u), HasCirc (mx M) (2 * (n * u) ^ 2)
  card : ∀ n u : ℕ, Fintype.card (LinearLayer n u) = 2 ^ ((n * u) ^ 2)

/-! ## Search in the worst case over the key -/

section
variable {Ky X T Q O : Type} [Finite X] [Nonempty X] [Bits T] [Bits Q] [Bits O]
/-- For every circuit of size s there is a key for which it finds a good output from M samples with probability below θ. -/
def HardToFind (txt : Ky → X → T) (Good : Ky → O → Prop) (M s : ℕ) (θ : ℝ) : Prop :=
  ∀ A : (Fin M → T) → O, HasCirc A s → ∃ k, ((unif (Fin M → X)).pr fun x => Good k (A fun i => txt k (x i))) < θ
/-- The same for computing f on all inputs at once. -/
def HardToCompute (txt : Ky → X → T) (f : Ky → Q → O) (M s : ℕ) (θ : ℝ) : Prop :=
  ∀ A : (Fin M → T) × Q → O, HasCirc A s → ∃ k, ((unif (Fin M → X)).pr fun x => ∀ q, A (fun i => txt k (x i), q) = f k q) < θ
theorem HardToFind.mono {txt : Ky → X → T} {Good : Ky → O → Prop} {M M' s s' : ℕ} {θ : ℝ} (h : HardToFind txt Good M s θ) (hM : M' ≤ M) (hs : s' ≤ s) :
    HardToFind txt Good M' s' θ := fun A hA => by
  have pj : IsProj fun (t : Fin M → T) (i : Fin M') => t (Fin.castLE hM i) := by fun_prop
  obtain ⟨k, hk⟩ := h _ ((hA.mono hs).comp_proj pj)
  refine ⟨k, ?_⟩
  rw [← SampleTests.so_restrict (Ω := X) (Fin.castLE_injective hM), pr_law]
  exact hk
theorem HardToCompute.mono {txt : Ky → X → T} {f : Ky → Q → O} {M M' s s' : ℕ} {θ : ℝ} (h : HardToCompute txt f M s θ) (hM : M' ≤ M) (hs : s' ≤ s) :
    HardToCompute txt f M' s' θ := fun A hA => by
  have pj : IsProj fun t : (Fin M → T) × Q => ((fun i => t.1 (Fin.castLE hM i), t.2) : (Fin M' → T) × Q) := by fun_prop
  obtain ⟨k, hk⟩ := h _ ((hA.mono hs).comp_proj pj)
  refine ⟨k, ?_⟩
  rw [← SampleTests.so_restrict (Ω := X) (Fin.castLE_injective hM), pr_law]
  exact hk
end

/-! ## Sample systems -/

abbrev E2 (u : ℕ) : Type := V u × V u
abbrev Sw (J : Type) (u : ℕ) : Type := J × E2 u × E2 u
def pt {I : Type} {u : ℕ} (π : I × I) (e : E2 u) (p : I → V u) : I → V u := fun i => if i = π.1 then e.1 else if i = π.2 then e.2 else p i
/-- `txt k x` is a sample under the key k, with the coins x. For each type j, `cut` extracts from it a point, which is a
list of words, and the value of `ψ k j` at this point. Each type has two positions in the point. -/
structure SampleSystem (Ky X T J I : Type) (u w : ℕ) : Type where
  txt : Ky → X → T
  cut : T → J → (I → V u) × V w
  ψ : Ky → J → (I → V u) → V w
  pos : J → I × I
section
variable {Ky X T J I : Type} {u w : ℕ} (F : SampleSystem Ky X T J I u w)
def SampleSystem.at (k : Ky) (j : J) (e : E2 u) (p : I → V u) : V w := F.ψ k j (pt (F.pos j) e p)
/-- The hidden bits. For a type and two pairs of words, the bit is 0 if writing either pair at the two positions always
gives the same value. -/
def SampleSystem.c (k : Ky) (ι : Sw J u) : F2 := if ∀ p, F.at k ι.1 ι.2.1 p = F.at k ι.1 ι.2.2 p then 0 else 1
variable [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype J] [Fintype I]
def SampleSystem.Rec (m s : ℕ) (θ : ℝ) : Prop := ∃ R : ((Sw J u → F2) × (Fin m → T)) × (I → V u) → J → V w, HasCirc R s ∧
  ∀ k, θ ≤ (unif (Fin m → X)).pr fun x => ∀ p j, R ((F.c k, fun i => F.txt k (x i)), p) j = F.ψ k j p
/-- The conditions on a sample system. All sizes are at most 2^z. The points are uniform (`uni`). A hidden bit 1 shows on
a fraction 2^-z of the points (`gap`). The hidden bits and a few samples determine the functions ψ (`rcv`). The bits of
these functions are sums of products of K lookups (`form`). -/
structure SampleSystem.Valid (K z : ℕ) : Prop where
  cK : Fintype.card Ky ≤ 2 ^ 2 ^ z
  cJ : Fintype.card J ≤ 2 ^ z
  cI : Fintype.card I ≤ 2 ^ z
  cu : u ≤ z
  cw : w ≤ 2 ^ z
  cT : len T ≤ 2 ^ z
  ne : ∀ j, (F.pos j).1 ≠ (F.pos j).2
  circ : HasCirc F.cut (2 ^ z)
  uni : ∀ k j, (law fun x => (F.cut (F.txt k x) j).1) = unif _
  val : ∀ k j x, (F.cut (F.txt k x) j).2 = F.ψ k j (F.cut (F.txt k x) j).1
  gap : ∀ k ι, F.c k ι = 1 → 1 / ((2 ^ z : ℕ) : ℝ) ≤ (unif (I → V u)).pr fun p => F.at k ι.1 ι.2.1 p ≠ F.at k ι.1 ι.2.2 p
  rcv : ∃ m ≤ 2 ^ z, F.Rec m (2 ^ z) (15 / 16)
  form : ∀ j b, IsSumOfProducts (fun k p => F.ψ k j p b) K z (2 ^ z)
variable {Ω : Type} [Finite Ω] [Nonempty Ω] (κ : Ω → Ky)
/-- The key is drawn by κ. From M samples, circuits of size s find all hidden bits with probability at most 5/8. -/
def SampleSystem.BitsAreHidden (M s : ℕ) : Prop := ∀ A : (Fin M → T) → Sw J u → F2, HasCirc A s →
  ((unif (Ω × (Fin M → X))).pr fun ω => A (fun i => F.txt (κ ω.1) (ω.2 i)) = F.c (κ ω.1)) ≤ 5 / 8
/-- The same from G points with their values for each type and each pair of words, and m further samples. -/
def SampleSystem.BitsAreHiddenWhenSorted (G m s : ℕ) : Prop := ∀ A : ((J × E2 u × Fin G → I → V u) × (J × E2 u × Fin G → V w)) × (Fin m → T) → Sw J u → F2, HasCirc A s →
  ((unif (Ω × (J × E2 u × Fin G → I → V u) × (Fin m → X))).pr fun ω =>
    A ((ω.2.1, fun r => F.at (κ ω.1) r.1 r.2.1 (ω.2.1 r)), fun i => F.txt (κ ω.1) (ω.2.2 i)) = F.c (κ ω.1)) ≤ 21 / 32
end
/-- For some valid sample system, each circuit of size s has a key for which it finds the hidden bits from M samples with
probability below 9/16. -/
def HardSampleSystemAt (K z M s : ℕ) : Prop := ∃ (Ky X T J I : Type) (_ : Fintype Ky) (_ : Finite X) (_ : Nonempty X) (_ : Bits T) (_ : Finite T) (_ : Fintype J) (_ : Fintype I)
  (u w : ℕ) (F : SampleSystem Ky X T J I u w), F.Valid K z ∧ HardToFind F.txt (fun k o => o = F.c k) M s (9 / 16)
theorem HardSampleSystemAt.mono {K z M M' s s' : ℕ} (h : HardSampleSystemAt K z M s) (hM : M' ≤ M) (hs : s' ≤ s) : HardSampleSystemAt K z M' s' :=
  let ⟨Ky, X, T, J, I, i1, i2, i3, i4, i5, i6, i7, u, w, F, a, b⟩ := h
  ⟨Ky, X, T, J, I, i1, i2, i3, i4, i5, i6, i7, u, w, F, a, b.mono hM hs⟩

def HardKeysStep : Prop := ∃ c, ∀ (Ky X T J I : Type) [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype J] [Fintype I] (u w : ℕ) (F : SampleSystem Ky X T J I u w) (K z M s : ℕ),
  F.Valid K z → HardToFind F.txt (fun k o => o = F.c k) (M + (z + 11)) ((s + 1) * 2 ^ (c * z + c)) (9 / 16) →
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (κ : Ω → Ky), F.BitsAreHidden κ M s
def UnpredictableBitStep : Prop := ∃ c, ∀ (Ky X T J I Ω : Type) [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype J] [Fintype I] [Finite Ω] [Nonempty Ω] (u w : ℕ)
  (F : SampleSystem Ky X T J I u w) (κ : Ω → Ky) (K z M l s τ : ℕ), F.Valid K z → z ≤ τ → M ≤ 2 ^ τ → 2 ^ (c * z + c) ≤ l → F.BitsAreHidden κ M ((s + 1) * 2 ^ (c * τ + c)) →
  ∃ j b, HardToPredict (fun ω p => F.ψ (κ ω) j p b) M l s
def SortSamplesStep : Prop := ∃ c, ∀ (Ky X T J I Ω : Type) [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype J] [Fintype I] [Finite Ω] [Nonempty Ω] (u w : ℕ)
  (F : SampleSystem Ky X T J I u w) (κ : Ω → Ky) (K z M G m s τ : ℕ), F.Valid K z → z ≤ τ → G ≤ 2 ^ τ → m ≤ 2 ^ τ → 2 ^ (c * τ + c) ≤ M →
  F.BitsAreHidden κ M (s + 2 ^ (c * τ + c)) → F.BitsAreHiddenWhenSorted κ G m s
def HintInstanceStep : Prop := ∃ c, ∀ (Ky X T J I Ω H : Type) [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Finite T] [Fintype J] [Fintype I] [Finite Ω] [Nonempty Ω] [Fintype H]
  (u w : ℕ) (F : SampleSystem Ky X T J I u w) (κ : Ω → Ky) (K z s τ : ℕ), F.Valid K z → z ≤ τ → Fintype.card H ≤ 2 ^ τ →
  (∀ m ≤ 2 ^ z, F.BitsAreHiddenWhenSorted κ (2 ^ (c * τ + c)) m (s + 2 ^ (c * τ + c))) → ∃ n ≤ 2 ^ (5 * z), AnyPredicate.Lock n H (2 ^ (c * τ + c)) s
def KeyedGeneratorStep : Prop := ∃ c, ∀ (Ω A : Type) [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] (f : Ω → A → F2) (K M l ν τ y E L L' : ℕ),
  len A ≤ 2 ^ τ → IsSumOfProducts f K τ (2 ^ τ) → K ≤ 2 ^ τ → ν ≤ 2 ^ τ → τ ≤ y → 2 ^ y ≤ M → 0 < l → l * (E + y + 3) ≤ ν → L' + c * (E + y + 1) ≤ L →
  HardToPredict f M l (2 ^ L) → ∃ m ≤ 2 ^ (c * τ + c), KeyedGenerator m (2 ^ y) (2 ^ (y + (c * τ + c))) (2 ^ L') (1 / 2 ^ E)
def UnpredictableSumStep : Prop := ∃ c, 0 < c ∧ ∀ K z z' μ μ' L L', 0 < z → c * z ≤ z' → μ + c * z ≤ μ' → L + c * μ' ≤ L' →
  HardSampleSystemAt K z (2 ^ μ') (2 ^ L') → UnpredictableSumAt K z' (2 ^ μ) (2 ^ L) (2 ^ z)
def HardHintsStep : Prop := ∃ F, 0 < F ∧ ∀ K z y κ μ, 0 < z → K ≤ 2 ^ z → F * z ≤ y → y + 1 ≤ μ → F * (κ + μ) ≤ 2 ^ z →
  HardSampleSystemAt K z (2 ^ μ) (2 ^ (F * (κ + μ))) → ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ)

/-! ## Functions of two sums of lookups, with three permutations in each sum -/

abbrev I2 (n n' : ℕ) : Type := Fin (n + 3) ⊕ Fin (n' + 3)
/-- For each l, a sample gives a point and the value of `g` at two sums of lookups, in the tables W, of its words. -/
structure TwoSums (Ky X T Λ : Type) (n n' u w : ℕ) : Type where
  txt : Ky → X → T
  cut : T → Λ → (I2 n n' → V u) × V w
  W : Ky → Λ → I2 n n' → V u → V u
  g : Ky → Λ → V u → V u → V w
section
variable {Ky X T Λ : Type} {n n' u w : ℕ} (D : TwoSums Ky X T Λ n n' u w)
def TwoSums.a (k : Ky) (l : Λ) (p : I2 n n' → V u) : V u := ∑ i, D.W k l (.inl i) (p (.inl i))
def TwoSums.a' (k : Ky) (l : Λ) (p : I2 n n' → V u) : V u := ∑ i, D.W k l (.inr i) (p (.inr i))
def TwoSums.ψ (k : Ky) (p : I2 n n' → V u) (l : Λ) : V w := D.g k l (D.a k l p) (D.a' k l p)
def TwoSums.fam : SampleSystem Ky X T (Λ × (Fin (n + 2) ⊕ Fin (n' + 2))) (I2 n n') u w :=
  ⟨D.txt, fun t j => D.cut t j.1, fun k j p => D.ψ k p j.1, fun j => j.2.elim (fun i => (.inl 0, .inl i.succ)) fun i => (.inr 0, .inr i.succ)⟩
def TwoSums.Inj : Prop := ∀ k l (i : I2 n n'), i.elim Fin.val Fin.val < 3 → Function.Injective (D.W k l i)
/-- The change of the sum under a swap. -/
def TwoSums.δ (k : Ky) (l : Λ) (i₀ i : I2 n n') (e e' : E2 u) : V u := D.W k l i₀ e.1 + D.W k l i e.2 + (D.W k l i₀ e'.1 + D.W k l i e'.2)
structure TwoSums.Per : Prop where
  uni : ∀ k l, (law fun p => (D.a k l p, D.a' k l p)) = unif (E2 u)
  left : ∀ k l i e e', D.fam.c k ((l, .inl i), e, e') = 0 ↔ ∀ a a', D.g k l (a + D.δ k l (.inl 0) (.inl i.succ) e e') a' = D.g k l a a'
  right : ∀ k l i e e', D.fam.c k ((l, .inr i), e, e') = 0 ↔ ∀ a a', D.g k l a (a' + D.δ k l (.inr 0) (.inr i.succ) e e') = D.g k l a a'
  gap : ∀ k ι, D.fam.c k ι = 1 → 1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif (I2 n n' → V u)).pr fun p => D.fam.at k ι.1 ι.2.1 p ≠ D.fam.at k ι.1 ι.2.2 p
variable [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype Λ]
structure TwoSums.Valid (τ : ℕ) : Prop where
  cK : Fintype.card Ky ≤ 2 ^ 2 ^ τ
  cΛ : Fintype.card Λ ≤ 2 ^ τ
  cw : w ≤ 2 ^ τ
  cT : len T ≤ 2 ^ τ
  circ : HasCirc D.cut (2 ^ τ)
  uni : ∀ k l, (law fun x => (D.cut (D.txt k x) l).1) = unif _
  val : ∀ k l x, (D.cut (D.txt k x) l).2 = D.ψ k (D.cut (D.txt k x) l).1 l
  inj : D.Inj
end
def PeriodsStep : Prop := ∀ (Ky X T Λ : Type) (n n' u w : ℕ) (D : TwoSums Ky X T Λ n n' u w), D.Inj → D.Per
def ReconstructionStep : Prop := ∃ c, ∀ (Ky X T Λ : Type) [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Fintype Λ] (n n' u w : ℕ) (D : TwoSums Ky X T Λ n n' u w) (τ : ℕ),
  D.Valid τ → D.Per → u ≤ τ → n + n' + 6 ≤ 2 ^ τ → ∃ m ≤ 2 ^ (c * τ + c), D.fam.Rec m (2 ^ (c * τ + c)) (31 / 32)
def TwoSumsStep : Prop := ∃ c, ∀ (Ky X T Λ : Type) [Fintype Ky] [Finite X] [Nonempty X] [Bits T] [Finite T] [Fintype Λ] (n n' u w : ℕ) (D : TwoSums Ky X T Λ n n' u w) (κ τ z M s : ℕ),
  D.Valid τ → 0 < u → n + n' + 6 ≤ 2 ^ κ → (κ + 1) * u ≤ τ → c * τ ≤ z → 2 ^ z ≤ M → HardToCompute D.txt D.ψ M (s + 2 ^ z) (17 / 32) → HardSampleSystemAt (n + n' + 6) z M s

/-! ## The four constructions -/

/-- Hardness of codebook recovery from M pairs, for size s. -/
def CodebookHardAt {a n a' n' u : ℕ} (C : (Bk a n u → Bk a' n' u) → Prop) (M s : ℕ) : Prop :=
  HardToCompute (fun (E : {E // C E}) (x : Bk a n u) => (x, E.1 x)) (fun E => E.1) M s (1 / 2)
abbrev GK (n u : ℕ) : Type := Fin 5 → Fin 2 → Fin n → SBox u
def gf {n u : ℕ} (L : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u) (x : Bk 4 n u) : Bk 4 n u := fourBranchFeistel L S x
def GP {n u : ℕ} (S : GK n u) : Prop := ∀ r s i, Function.Injective (S r s i)
/-- Hardness of key recovery for the network with four branches from M pairs, for size s. -/
def FourBranchKeyHardAt (n u M s : ℕ) : Prop := ∃ L : Fin 5 → Fin 2 → LinearLayer n u, (∀ r s, IsInvertible (L r s)) ∧
  HardToFind (fun (S : {S : GK n u // GP S}) (x : Bk 4 n u) => (x, gf L S.1 x)) (fun S (T : GK n u) => GP T ∧ gf L T = gf L S.1) M s (1 / 2)
/-- The hidden bits for the network with four branches. A type is (side, end, l, j); end 0 is round 0, end 1 is round 4. -/
abbrev GJ (n : ℕ) : Type := Fin 2 × Fin 2 × Fin n × Fin n
def ge (b : Fin 2) : Fin 5 := if b = 0 then 0 else 4
def gc {n u : ℕ} (L : Fin 5 → Fin 2 → LinearLayer n u) (S : GK n u) (ι : Sw (GJ n) u) : F2 :=
  if ι.2.1.1 + blk (L (ge ι.1.2.1) ι.1.1) ι.1.2.2.1 ι.1.2.2.2 (S (ge ι.1.2.1) ι.1.1 ι.1.2.2.2 ι.2.1.2) =
    ι.2.2.1 + blk (L (ge ι.1.2.1) ι.1.1) ι.1.2.2.1 ι.1.2.2.2 (S (ge ι.1.2.1) ι.1.1 ι.1.2.2.2 ι.2.2.2) then 0 else 1
def FourBranchKeyStep : Prop := ∃ c, ∀ (n u τ : ℕ) (L : Fin 5 → Fin 2 → LinearLayer n u), u ≤ τ → n ≤ 2 ^ τ → (∀ r s, IsInvertible (L r s)) → ∃ m ≤ 2 ^ (c * τ + c),
  ∃ B : (Sw (GJ n) u → F2) × (Fin m → Bk 4 n u × Bk 4 n u) → GK n u, HasCirc B (2 ^ (c * τ + c)) ∧ ∀ S, GP S →
    15 / 16 ≤ (unif (Fin m → Bk 4 n u)).pr fun x => GP (B (gc L S, fun i => (x i, gf L S (x i)))) ∧ gf L (B (gc L S, fun i => (x i, gf L S (x i)))) = gf L S
/-- A relation between the inputs of one sum and its value holds always or fails on a fraction at least N⁻². -/
def RelationStep : Prop := ∀ (n u : ℕ) (W : Fin (n + 2) → SBox u) (t : V u → F2) (s : Fin (n + 2) → V u → F2), (∀ j, Function.Injective (W j)) →
  (∃ x : Rw (n + 2) u, t (∑ j, W j (x j)) ≠ ∑ j, s j (x j)) →
  1 / ((2 ^ (2 * u) : ℕ) : ℝ) ≤ (unif (Rw (n + 2) u)).pr fun x => t (∑ j, W j (x j)) ≠ ∑ j, s j (x j)
/-- The assumption P on K ≤ 2^κ words, with 2^(μ+1) pairs, gives a hard sample system with 2^μ samples, products of
`f K` lookups and sizes N^O(κ). The size of the adversary falls by a factor that is polynomial in N^K and 2^μ. -/
def GivesSampleSystems (P : ℕ → ℕ → ℕ → ℕ → Prop) (f : ℕ → ℕ) : Prop := ∃ c, ∀ K κ u μ L, 6 ≤ K → K ≤ 2 ^ κ → 0 < u → c * ((κ + 1) * u) ≤ μ →
  P K u (2 ^ (μ + 1)) (2 ^ (L + c * (K * u + μ))) → HardSampleSystemAt (f K) (c * ((κ + 1) * u)) (2 ^ μ) (2 ^ L)
def AesLikeStep : Prop := GivesSampleSystems (fun K u => CodebookHardAt (IsAesLike K u)) fun K => 2 * K - 1
def FeistelStep : Prop := GivesSampleSystems (fun K u => CodebookHardAt (IsFeistel K u)) fun K => 2 * K
def PmacStep : Prop := GivesSampleSystems (fun K u => CodebookHardAt (IsPmac K u)) fun K => K + 6
def FourBranchStep : Prop := GivesSampleSystems FourBranchKeyHardAt fun K => 4 * K

/-! ## At all large lengths

`L u j` says that size 2^j is allowed at word length u. -/

def AtAllLengths (P : ℕ → ℕ → ℕ → Prop) (ρ : ℕ) (L : ℕ → ℕ → Prop) : Prop := ∃ N, ∀ u ≥ N, ∀ j, L u j → P u (2 ^ (ρ * u)) (2 ^ j)
def CodebookAssumptionStep : Prop := ∀ (a n a' n' : ℕ) (C : (u : ℕ) → (Block a n u → Block a' n' u) → Prop) ρ L, CodebookRecoveryIsHard C ρ L → AtAllLengths (fun u => CodebookHardAt (C u)) ρ L

end BlockCiphers.SecretSBoxes
