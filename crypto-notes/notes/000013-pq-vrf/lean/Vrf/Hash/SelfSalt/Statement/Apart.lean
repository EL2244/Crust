import Vrf.Hash.SelfSalt.Statement.Broken
/-! # Bias on late inputs, where registration refuses a repeated salt -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core
variable {w m L : ℕ} {D : Type}

/-- Registration refuses a repeated salt. The owner hands in its m keys at once, and wins only if their salts differ. -/
def refusing (want : (Fin m → Key w) → Node → List (Shown m L D) → Prop) (k : Fin m → Key w) (β : Node) (l : List (Shown m L D)) :
    Prop := (Function.Injective fun i => (k i).salt) ∧ want k β l
/-- `Unbiased` with that rule: the term for a new history does not grow with the number m of keys. -/
def UnbiasedApart : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg D : Type) [Fintype D] (e : Point w Msg ↪ X) (m L s q q' : ℕ)
  (inp : Fin m → Node → D → Msg) want (ε : ℝ) (A : Owner X w m D), L < 2 ^ 32 →
  (∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d') → Allowed L (refusing want) ε →
  Calls A.first q → (∀ σ β, Calls (A.rest σ β) q') →
  steers e L inp (refusing want) s A ≤ ε + forkBound w q + q / 2 ^ 256 + (q' + s + 1) / 256 ^ w

/-! ## Controls and pins -/
/-- The owner `early`, with another salt in its second key. -/
def earlyApart {X Msg : Type} [Fact (w ≤ 32)] (e : Point w Msg ↪ X) (x : Msg) : Owner X w 2 Unit :=
  { early e x with first := (fun r => (![r.1 0, { r.1 1 with salt := 1 }], ())) <$> (early e x).first }
/-- The rule asks for distinct salts and a wanted list, and an ideal bound without it holds with it. One key in two accounts is
refused. Keys with distinct salts pass, and a message must still name the beacon. -/
def Refuses : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)],
  (∀ (m L : ℕ) (D : Type) want (k : Fin m → Key w) β (l : List (Shown m L D)),
    refusing want k β l ↔ (∀ i j, (k i).salt = (k j).salt → i = j) ∧ want k β l) ∧
  (∀ (m L : ℕ) (D : Type) [Fintype D] (want : (Fin m → Key w) → Node → List (Shown m L D) → Prop) ε,
    Allowed L want ε → Allowed L (refusing want) ε) ∧
  ∀ (X Msg : Type) (e : Point w Msg ↪ X), (∀ inp want s, steers e 1 inp (refusing want) s (twice e) = 0) ∧ ∀ x,
    Allowed 2 (refusing (foretold (w := w))) (31 / 256 ^ w) ∧ Calls (earlyApart e x).first 3 ∧
    (∀ σ β, Calls ((earlyApart e x).rest σ β) 0) ∧ steers e 2 (fun _ _ _ => x) (refusing foretold) 1 (earlyApart e x) = 1
/-- At 136 bits and up to 2^128 calls before the beacon, for any number of keys. -/
def Apart17 : Prop := ∀ (X Msg D : Type) [Fintype D] (e : Point 17 Msg ↪ X) (m L s q q' : ℕ)
  (inp : Fin m → Node → D → Msg) want (ε : ℝ) (A : Owner X 17 m D), L < 2 ^ 32 → q + 2 ≤ 2 ^ 128 →
  (∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d') → Allowed L want ε →
  Calls A.first q → (∀ σ β, Calls (A.rest σ β) q') →
  steers e L inp (fun k β l => (∀ i j, (k i).salt = (k j).salt → i = j) ∧ want k β l) s A ≤
    ε + (q + 2) / 2 ^ 128 + q / 2 ^ 256 + (q' + s + 1) / 2 ^ 136
end Vrf.Hash.SelfSalt
