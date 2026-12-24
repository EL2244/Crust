import BlockCiphers.SecretSBoxes.Notions

/-! The notions and the statements of the steps that lead from the codebook to a key. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox)

def Deg {W : Type} [Add W] : ℕ → (W → F2) → Prop
  | 0, f => ∀ a b, f a = f b
  | k + 1, f => ∀ a, Deg k fun w => f (w + a) + f w
structure LowDegreeStep : Prop where
  share : ∀ (W : Type) [AddCommGroup W] [Finite W] (k : ℕ) (f : W → F2), Deg k f → (∃ w, f w = 1) → 1 / ((2 ^ k : ℕ) : ℝ) ≤ (unif W).pr fun w => f w = 1
  comp : ∀ (W W' : Type) [AddCommGroup W] [AddCommGroup W'] (k : ℕ) (f : W → F2) (φ : W' → W), (∀ a b, φ (a + b) = φ a + φ b) → Deg k f → Deg k fun w => f (φ w)
  count : ∀ (W I : Type) [AddCommGroup W] [Fintype I] (u : ℕ) (ℓ : I → W → V u), (∀ i a b, ℓ i (a + b) = ℓ i a + ℓ i b) →
    Deg u fun w => ∑ i, if ℓ i w = 0 then (1 : F2) else 0
/-- A kernel vector that passes a test of low degree. -/
def KernelVectorStep : Prop := ∃ c, ∀ (α D R Ky : Type) [Bits α] [Fintype D] [Fintype R] [Fintype Ky] (Λ : α × (D → F2) → R → F2) (f : (D → F2) → F2) (κ : Ky → α) (k τ : ℕ),
  Fintype.card D ≤ 2 ^ τ → Fintype.card R ≤ 2 ^ τ → Fintype.card Ky ≤ 2 ^ 2 ^ τ → k ≤ τ → (∀ a w w', Λ (a, w + w') = Λ (a, w) + Λ (a, w')) →
  HasCirc Λ (2 ^ τ) → HasCirc f (2 ^ τ) → Deg k f → (∀ y, ∃ w, Λ (κ y, w) = 0 ∧ f w = 1) →
  ∃ B : α → D → F2, HasCirc B (2 ^ (c * τ + c)) ∧ ∀ y, Λ (κ y, B (κ y)) = 0 ∧ f (B (κ y)) = 1
def bx {n u : ℕ} (S : Fin n → SBox u) (x : Rw n u) : Rw n u := fun i => S i (x i)
def rel {n u : ℕ} (M : LinearLayer n u) (S : Fin n → SBox u) (q : Fin n × Rw n u × Rw n u) : F2 := if mx M (bx S q.2.1) q.1 = mx M (bx S q.2.2) q.1 then 0 else 1
/-- A layer of S-boxes, from the equalities among the words that the next linear layer outputs. -/
def OneLayerStep : Prop := ∃ c, ∀ (n u : ℕ) (M : LinearLayer n u), 2 ≤ n → 0 < u → EntrywiseInvertible M → ∃ B : (Fin n × Rw n u × Rw n u → F2) → Fin n → SBox u,
  HasCirc B (2 ^ (c * (n * u))) ∧ ∀ S : Fin n → SBox u, (∀ i, Function.Injective (S i)) → (∀ i, Function.Injective (B (rel M S) i)) ∧
    ∃ β : Fin n → SBox u, (∀ l, Function.Injective (β l)) ∧ ∀ x l, mx M (bx (B (rel M S)) x) l = β l (mx M (bx S x) l)
abbrev KK (r s n u : ℕ) : Type := Fin r → Fin s → Fin n → SBox u
def KP {r s n u : ℕ} (S : KK r s n u) : Prop := ∀ a b i, Function.Injective (S a b i)
def KeyFromCodebook {r s a n u : ℕ} (enc : KK r s n u → Bk a n u → Bk a n u) (t : ℕ) : Prop :=
  ∃ B : (Bk a n u → Bk a n u) → KK r s n u, HasCirc B t ∧ ∀ S, KP S → KP (B (enc S)) ∧ enc (B (enc S)) = enc S
def AesLikeKeyStep : Prop := ∃ c, ∀ (n u : ℕ) (M : Fin 2 → Fin n → LinearLayer n u), 2 ≤ n → 0 < u → (∀ r c, EntrywiseInvertibleBothWays (M r c)) →
  KeyFromCodebook (r := 3) (s := n) (a := n) (fun S => aesLike S M) (2 ^ (c * (n * n * u)))
def FeistelKeyStep : Prop := ∃ c, ∀ (n u : ℕ) (M : Fin 3 → LinearLayer n u), 2 ≤ n → 0 < u → (∀ r, EntrywiseInvertible (M r)) →
  KeyFromCodebook (r := 3) (s := 2) (a := 2) (fun S => feistel (fun r => S r 0) (fun r => S r 1) M) (2 ^ (c * (n * n * u)))

end BlockCiphers.SecretSBoxes
