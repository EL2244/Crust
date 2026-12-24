import Vrf.Transparency.Statement.Intruder
/-! # The ideal permutation against many pairs (proofs.md, list of assumptions)

The reductions take a pair for each hashed input, so the number of pairs can reach the number of calls. A call to `P` tests one key
for each point that differs from its argument by an image of a key, and few points do. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Fintype

section
variable {B K : Type} [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K]
/-- Among `N` uniform points, the mean number of sets of `L + 1` that lie in one class modulo `H`. -/
def crowd (H : AddSubgroup B) (N L : ℕ) : ℝ := N.choose (L + 1) * (Nat.card H / card B) ^ L
/-- The bound for `q` calls to `P` and `N` points under any number of keys, of which `D` are planted. A forward call tests about `L`
keys and an inverse call `L'`. Planted points are only pairwise independent, so they enter through pairs. -/
def loadBound (inn out : K →+ B) (q N D L L' : ℕ) : ℝ :=
  q * max (L / Nat.card inn.range : ℝ) (L' / Nat.card out.range) +
  q * (crowd inn.range N L / Nat.card inn.range + crowd out.range N L' / Nat.card out.range) +
  2 * N * (N + (D + 1) * q) / (card B - q)
/-- `ε` is below the bound at all loads, with the figures for both key lengths. -/
def Below (inn out : K →+ B) (q N D : ℕ) (ε : ℝ) : Prop :=
  (∀ L L', 1 ≤ L → 1 ≤ L' → q < card B → ε ≤ loadBound inn out q N D L L') ∧
  (Sized 128 inn out ∨ Sized 136 inn out → q ≤ 2 ^ 128 →
    (N ≤ 2 ^ 90 → D ≤ 2 ^ 90 → ε ≤ 1.001 * q / 2 ^ 128 + N ^ 2 / 2 ^ 318) ∧
    (N ≤ 2 ^ 126 → D ≤ 2 ^ 56 → ε ≤ 2.01 * q / 2 ^ 128 + N ^ 2 / 2 ^ 318) ∧
    (N ≤ 2 ^ 127 + 1 → D ≤ 2 ^ 56 → ε ≤ 2.05 * q / 2 ^ 128 + N ^ 2 / 2 ^ 318))
end

/-- **Pseudorandomness,** against `q` calls to `P` and `n` pairs. -/
def TightWeakPrf : Prop := ∀ (B K Q : Type) (A : Q → Type) [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K]
    (inn out : K →+ B) (E : Env Q A)
    (D : Prog ((Bool × B) ⊕ Q ⊕ Unit) (Two (fun _ => B) (Two A fun _ => B × B)) Prop) (q n : ℕ),
  Law.Calls Sum.isLeft D q → Law.Calls (· matches .inr (.inr _)) D n →
  Below inn out q n 0 |ideally fun P => weakPrf E (fun k => keyed inn out P k) (fixing P D)|

/-- **Many keys:** `n` keys with `r` pairs each. -/
def TightMany : Prop := ∀ (B K Q : Type) (A : Q → Type) (r : ℕ) [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K]
    (inn out : K →+ B) (E : Env Q A)
    (D : Prog ((Bool × B) ⊕ Q ⊕ Unit) (Two (fun _ => B) (Two A fun _ => Fin r → B × B)) Prop) (q n : ℕ),
  Law.Calls Sum.isLeft D q → Law.Calls (· matches .inr (.inr _)) D n →
  Below inn out q (r * n) 0 |ideally fun P => manyWeak E (fun k => keyed inn out P k) (fixing P D)|

/-- **Planted labels:** `R` generations, with `d` planted values and `m` pairs in each. -/
def TightPlanted : Prop := ∀ (F K Q : Type) (A : Q → Type) (d m : ℕ) [Field F] [AddCommGroup K] [Fintype F] [Fintype K]
    (inn out : K →+ F) (E : Env Q A)
    (D : Prog ((Bool × F) ⊕ Q ⊕ Plant F d) (Two (fun _ => F) (Two A (Plant.Reply m))) Prop) (q R : ℕ),
  Law.Calls Sum.isLeft D q → Law.Calls (· matches .inr (.inr _)) D R →
  Below inn out q ((d + m) * R) (d * R) |ideally fun P => planted E (keyed inn out P) (fixing P D)|

/-- **One generation** of the alternating VRF and of the anchored directory, against `q` calls to `P` and `m` inputs. -/
def TightGeneration : Prop := ∀ (X K S F C Sd Z Pf : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (inn out : K →+ F) (ν : (z : Z) → PMF (V z)) (j q m : ℕ),
  (∀ D : Prog _ (Two (fun _ : Bool × F => F) (Tell.Reply (Hashes (Alternating.KeyHash S F) X F V) F (Alternating.Pub S F))) Prop,
    Law.Calls Sum.isLeft D q → Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D m →
    Below inn out q (m + 1) 0
      |ideally fun P => (Alternating.labelling (keyed inn out P)).fresh (Alternating.world ν) j (fixing P D)|) ∧
  ∀ D : Prog _ (Two (fun _ : Bool × F => F) (Tell.Reply (Anchored.All.Ans X S F C Pf Sd V) F (Alternating.Pub S F))) Prop,
    Law.Calls Sum.isLeft D q → Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D m →
    Below inn out q (m + 1) 0 |ideally fun P => (Anchored.labelling (keyed inn out P)).fresh (Anchored.world ν) j (fixing P D)|

/-- **One generation with planted labels,** against `q` calls to `P`, `h` hashes of seeds and public keys, and `m` hashes or labels of
inputs, of which `d` name a planted value. The reduction plants the hashes made before the start too, but these are uniform
and do not count for `d`. The first part bounds the terms of `Alternating.Planting`. -/
def TightPlantedGeneration : Prop := ∀ (X K S F Z : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K]
    [Fintype S] [Nonempty S] (inn out : K →+ F) (ν : (z : Z) → PMF (V z)) (j q h m d : ℕ)
    (D : Prog _ (Two (fun _ : Bool × F => F)
      (Tell.Reply (Hashes (Alternating.KeyHash S F) (X ⊕ F) F V) F (Alternating.Pub S F))) Prop),
  Law.Calls Sum.isLeft D q → Law.Calls (fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false) D m →
  Law.Calls (· matches .inr (.pass (.inl (.inr (.inr _))))) D d →
  Below inn out q (2 * m + 1) d
    |ideally fun P => planted (Alternating.sown ν) (keyed inn out P) (Alternating.planter j m (fixing P D))| ∧
  ((∀ P, Early (fixing P D) []) → Law.Calls (· matches .inr (.pass (.inl (.inl _)))) D h → Below inn out q (2 * m + 1) d
    (|ideally fun P => (Alternating.labelling (keyed inn out P)).fresh (Alternating.sown ν) j (fixing P D)| -
      (h / card S + m ^ 2 / card F)))

/-- The distinguishers of Theorem 2 name a planted value only where the run does, or labels one. -/
def PlantedCount : Prop := ∀ (G X U Y Key Pub Z P K S : Type) (R : G → Type) (V : Z → Type) (N : ℕ) (L : Labelling R U Y Key Pub)
    (rel : S → Key × Key → Prop) (Γ : Nizk.System rel V P K) (read : K → Key × Key) (pubs : S → List Pub) (two test : Bool)
    (t g np nv ns d : ℕ) (F : Front R (X ⊕ U) U Y Key Pub V P S N Prop), Γ.Lawful g np nv ns →
  Law.Calls (fun | .pass (.inl (.inr (.inr _))) | .label _ _ (.inr _) => true | _ => false) F d →
  Law.Calls (· matches .pass (.inl (.inr (.inr _)))) (L.teller Γ read pubs two test t F) d
end Vrf.Transparency.Ideal
