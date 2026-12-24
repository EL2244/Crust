import Vrf.Ring.Quantum.Statement.Games
import Vrf.Ring.Statement.Maps
/-! # ε_tell and ε_twin for an ideal permutation, against quantum queries

The function is F(k, a) = P(H(a) + in(k)) + out(k), in the world of Statement/Ascon.lean, beside any side world of tables. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Qrom Fintype
open Quantum (Tabled)
open Vrf.Core (work)

/-- Requests for values at labels other than `a₀`. -/
def Tell.off {Q K A : Type} {U : ℕ} (a₀ : A) : Q ⊕ (Fin U × A ⊕ Fin U × K) → Bool | .inr (.inl p) => decide (p.2 ≠ a₀) | _ => false
/-- Marks the calls of `P` and its inverse. -/
def onPerm {W₀ : Ideal.World} {A B : Type} [Fintype A] [Fintype B] [AddCommGroup B] : (ideal W₀ A B).Z → Bool
  | .inl (.inr _) => true | _ => false
/-- A claim on each mode with one-to-one "in", in each side world of tables. -/
def EachMode (C : ∀ {W₀ : Ideal.World} {A B K G : Type} [Fintype A] [Fintype B] [AddCommGroup B] [Fintype K] [AddCommGroup K] {RG : G → Type},
    (i o : K →+ B) → Fn (ideal W₀ A B) K A B → Env G RG → Prop) : Prop :=
  ∀ (W₀ : Ideal.World) (A B K G : Type) [Fintype A] [Fintype B] [AddCommGroup B] [Fintype K] [AddCommGroup K] (RG : G → Type)
    (i o : K →+ B) (E : Env G RG), Injective i → Tabled E all → C i o (mode (W₀ := W₀) (A := A) i o) E
/-- The page's sizes. -/
def PageSizes {K B : Type} [Fintype K] [Fintype B] [AddCommGroup K] [AddCommGroup B] (o : K →+ B) : Prop :=
  card B = 2 ^ 320 ∧ card K = 2 ^ 160 ∧ Nat.card o.ker = 2 ^ 32

/-! ## Telling -/
/-- The queries against n + 1 batches of keyed calls, with layers and batches apart, and in work. -/
def splitCost (q d h n : ℕ) (ε : ℝ) : ℝ := 2 * √(2 * ε * q * d) + √(8 * ε * q * (n + 1)) + 2 * ε * h
def roundsCost (q d h n : ℕ) (ε : ℝ) : ℝ := √(8 * work q (max d (n + 1)) h * ε)
/-- Two of `Q` values differ by an "out", μ + 1 hashed labels differ by an "in", or two are equal. -/
def rareCost (nB nK nO : ℝ) (μ Q : ℕ) (W : ℝ) : ℝ := Q ^ 2 / 2 * (nO / nB) + W ^ (μ + 1) * (nK / nB) ^ μ + W ^ 2 / nB
/-- **ε_tell.** Calls of H, P and P⁻¹ and tests count together. The values at one label `a₀`, the public keys, are free, and `n` others are
asked for. No block carries a share above ε of the keys. Routines of j calls are unrolled. -/
def IdealTell : Prop := EachMode fun {_ A B K _} _ _ _ _ _ {RG} _ o F E => ∀ (U μ : ℕ) (ε : ℝ) (a₀ : A) (D : Teller _ RG U K A B Prop) j q d h v n,
  μ * U / card K ≤ ε → 1 / Nat.card o.range ≤ ε → D.Fits counted j q d h v → Law.Calls (Tell.off a₀) D n →
  let bound q d := min (splitCost q d h n ε) (roundsCost q d h n ε) + 3 * (n + U) * ε +
    rareCost (card B) (card K) (Nat.card o.range) μ (n + U) (work q d (h + n + 2))
  (j = 1 → tell F E D ≤ bound q d) ∧ tell F E D ≤ bound (2 * j * q) (2 * j * d)
/-- At the page's sizes, for up to 2^29 members and 2^65 values: ε = 2^-128 and μ = 8. -/
def IdealTellPage : Prop := EachMode fun {_ A B K _} _ _ _ _ _ {RG} _ o F E => PageSizes o →
  ∀ (U : ℕ) (a₀ : A) (D : Teller _ RG U K A B Prop) q d h v n, U ≤ 2 ^ 29 → n ≤ 2 ^ 65 → D.Fits counted 1 q d h v →
  Law.Calls (Tell.off a₀) D n →
  tell F E D ≤ √(8 * work q (max d (n + 1)) h / 2 ^ 128) + 1 / 2 ^ 60 ∧ tell F E D ≤ splitCost q d h n (1 / 2 ^ 128) + 1 / 2 ^ 60

/-! ## Twins -/
/-- **ε_twin,** at any labels. Calls of P and P⁻¹ count, with three for each listed pair, and H is free. The premise makes five keys
for one point and value rare. -/
def IdealTwin : Prop := EachMode fun {_ _ B K _} _ _ _ _ _ {_} _ _ F E => card K * card B ^ 2 * (card K).choose 5 ≤ (card B).descFactorial 5 →
  ∀ L j q d h n, Lists L onPerm j q d h n → twin F E L ≤ work (j * q) d (h + 3 * n) * ((card K - 1) / (card B - 1))
def IdealTwinPage : Prop := EachMode fun {_ _ _ _ _} _ _ _ _ _ {_} _ o F E => PageSizes o →
  ∀ L j q d h n, Lists L onPerm j q d h n → twin F E L ≤ work (j * q) d (h + 3 * n) / 2 ^ 160
/-- The budgets of Games.lean give those used here. -/
def IdealBudgets : Prop := ∀ (W₀ : Ideal.World) (A B K G α : Type) [Fintype A] [Fintype B] [AddCommGroup B] (RG : G → Type) U j q d h n,
  (∀ (D : Teller (ideal W₀ A B) RG U K A B α) o a₀, D.Fits o j q d h n → Law.Calls (Tell.off a₀) D n) ∧
  ∀ L : Prog _ (Two (ideal W₀ A B).R RG) (List (A × B)), Lists L counted j q d h n → Lists L onPerm j q d h n
/-- The maps of the Ascon mode meet the premises. -/
def MapsSized : Prop := Injective inMap ∧ PageSizes outMap

/-! ## Twins and the classical games -/
section
variable {W : Ideal.World} {K A V G : Type} {RG : G → Type}
/-- From a collision: evaluate and list the pair. -/
def collToTwin (F : Fn W K A V) (B : Prog W.Z W.R (Option (A × K × K))) : Prog (W.Z ⊕ G) (Two W.R RG) (List (A × V)) := up do
  match ← B with
  | none => pure []
  | some (a, k, _) => (fun v => [(a, v)]) <$> (F k a).prog
/-- From the committing game: list the pairs and drop the keys. -/
def comToTwin (B : ComAdv W K A V) : Prog (W.Z ⊕ G) (Two W.R RG) (List (A × V)) :=
  List.map Prod.fst <$> B.via fun | .inl z => call (R := Two W.R RG) (.inl z) | .inr _ => pure ()
/-- To the committing game: present each pair, and list it with all keys. -/
def twinToCom [Fintype K] (B : Prog W.Z W.R (List (A × V))) : ComAdv W K A V := show Prog _ _ _ from do
  let l ← up B
  l.foldr (fun c w => call (R := Two W.R fun _ => Unit) (.inr c) >>= fun _ => w) (pure (l ×ˢ Finset.univ.toList))
end
/-- Twins cover collisions and the committing game with the labeller that reads no calls, in any world, such as Ascon's own
permutation. The converse lists all keys, so it saves calls and not time. -/
def TwinCovers : Prop := ∀ (W : Ideal.World) (K A V G : Type) (RG : G → Type) (F : Fn W K A V) (E : Env G RG),
  (∀ B, coll F B ≤ twin F E (collToTwin F B)) ∧ (∀ B, com (anyLabeller F) B ≤ twin F E (comToTwin B)) ∧
  (∀ [Fintype K] (L : Labeller F) B, twin F E (up B) ≤ com L (twinToCom B)) ∧ ∀ o j q d h,
  (∀ B f, Counted all o j q d h B → (∀ k a, Law.Calls o (F k a).prog f) → Lists (collToTwin (RG := RG) F B) o j q d (h + f) 1) ∧
  ∀ (B : ComAdv W K A V) n, Counted first (Sum.elim o fun _ => false) j q d h B → Leaves (·.length ≤ n) B →
    Lists (comToTwin (RG := RG) B) o j q d h n

end Vrf.Ring
