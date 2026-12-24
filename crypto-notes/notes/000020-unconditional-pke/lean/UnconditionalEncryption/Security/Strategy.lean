import UnconditionalEncryption.ToParity.Behavior
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Fourier.Cube

/-!
# What an adversary does

Boolean and quantum adversaries differ in how they compute, but the game sees only the probabilities of their outputs. We call
these a strategy. A strategy against the circuits of a scheme is also one against the construction that they implement.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset
set_option synthInstance.maxSize 2048

variable {ℓ : ℕ} {S : Scheme ℓ} {D : Design ℓ}

/-- `prob pk m c b` is the probability of choosing the messages `m` on `pk` and, when then given `c`, of guessing `b`. The
ciphertext may depend on the messages. -/
structure Strategy (S : Scheme ℓ) : Type where
  prob : Str S.pkLength → (F2 → Str ℓ) → Str S.ctLength → F2 → ℝ
  nonneg : ∀ pk m c b, 0 ≤ prob pk m c b
  total : ∀ pk (challenge : (F2 → Str ℓ) → Str S.ctLength), ∑ b, ∑ m, prob pk m (challenge m) b = 1

/-- Every bit of the ciphertext `challenge m` depends on one bit of the messages. -/
def ReadsOneBit {n : ℕ} (challenge : (F2 → Str ℓ) → Str n) : Prop :=
  ∀ i, ∃ (β : F2) (j : Fin ℓ) (op : F2 → F2), ∀ m, challenge m i = op (m β j)

namespace Strategy
variable (A : Strategy S)

def advantage : ℝ := (S.game.ex fun (β, x, y) => ∑ m, A.prob (S.publicKey x) m (S.encrypt (S.publicKey x) (m β) y) β) - 1 / 2

/-- The distribution of the guess, when the public key is `pk` and the messages `m` are answered by `challenge m`. -/
def answer (pk : Str S.pkLength) (challenge : (F2 → Str ℓ) → Str S.ctLength) : Law F2 :=
  .ofMass (fun b => ∑ m, A.prob pk m (challenge m) b) (fun _ => sum_nonneg fun _ _ => A.nonneg ..) (A.total pk challenge)

theorem ex_answer (pk : Str S.pkLength) (challenge : (F2 → Str ℓ) → Str S.ctLength) (φ : F2 → ℝ) :
    (A.answer pk challenge).ex φ = ∑ m, ∑ b, A.prob pk m (challenge m) b * φ b := by
  rw [answer, Law.ex_ofMass, sum_comm]
  exact sum_congr rfl fun _ _ => sum_mul ..

/-- The strategy, played against the construction that the circuits implement. -/
def behavior (I : Implementation D S) : Behavior D where
  weight pk m c := ∑ b, A.prob (listBits I.pk pk) m (listBits I.ct c) b * bitSign b
  bounded pk c := by
    rw [← A.ex_answer _ fun m => listBits I.ct (c m)]
    exact Law.abs_ex_le_const _ fun b => (abs_bitSign b).le

theorem guess_behavior (I : Implementation D S) (β r pk z) : (A.behavior I).guess β r pk z =
    (A.answer (listBits I.pk pk) fun m => listBits I.ct (z, r + m β)).ex bitSign :=
  (A.ex_answer _ _ _).symm

private theorem ex_bitSign_mul (μ : Law F2) (β : F2) : μ.ex bitSign * bitSign β = 2 * μ.mass β - 1 := by
  have sign (b : F2) : bitSign b * bitSign β = if b = β then 1 else -1 := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one β with rfl | rfl <;> simp
  rw [← Law.ex_mul_const, Law.ex_congr _ sign, Law.ex_ite, Law.mass_def]
  ring

/-- The correlation of the guess with the secret bit is twice the advantage. -/
theorem correlation_behavior (I : Implementation D S) : (A.behavior I).correlation = 2 * A.advantage := by
  let coins : F2 × D.GenCoins × D.EncCoins ≃ F2 × Str S.genCoins × Str S.encCoins :=
    (Equiv.refl F2).prodCongr ((listBitsEquiv I.genCoins).prodCongr (listBitsEquiv I.encCoins))
  rw [advantage, Scheme.game, ← ex_unif_equiv coins, ← Law.ex_const (unif (F2 × D.GenCoins × D.EncCoins)) (1 / 2),
    ← Law.ex_sub, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun ⟨β, x, γ⟩ => ?_
  let μ := A.answer (listBits I.pk (D.publicKey x)) fun m => listBits I.ct (D.encrypt (D.publicKey x) (m β) γ)
  have wins : μ.mass β = ∑ m, A.prob (S.publicKey (listBits I.genCoins x)) m
      (S.encrypt (S.publicKey (listBits I.genCoins x)) (m β) (listBits I.encCoins γ)) β := by
    simp only [μ, answer, Law.mass_ofMass, I.publicKey_eq, I.encrypt_eq]
  calc _ = μ.ex bitSign * bitSign β := congrArg (· * bitSign β) (A.ex_answer _ _ _).symm
    _ = 2 * (μ.mass β - 1 / 2) := by rw [ex_bitSign_mul]; ring
    _ = _ := congrArg (fun p => 2 * (p - 1 / 2)) wins

end Strategy

namespace Implementation
variable (I : Implementation D S)

/-- A ciphertext that consists of fixed messages of Bob and a fixed pad is cheap to make. -/
theorem readsOneBit (pos : 0 < ℓ) (z : Fin D.k → D.protocol.BobMessage) (r : Str ℓ) (β : F2) :
    ReadsOneBit fun m => listBits I.ct (z, r + m β) := by
  intro i
  simp only [listBits]
  rcases I.ct i with b | ⟨j, _⟩
  · exact ⟨β, ⟨0, pos⟩, fun _ => bit b z, fun _ => rfl⟩
  · exact ⟨β, j, (r j + ·), fun _ => rfl⟩

/-- So is a public key in which only the description of the tables varies. -/
theorem hasCirc_key {X : Type} [Bits X] {φ : X → D.Description} (circuit : HasCirc φ (len D.Description)) (o : D.Cells → F2)
    (y : Fin D.k → D.protocol.AliceMessage) : HasCirc (fun z => listBits I.pk (φ z, o, y)) S.pkLength := by
  have wiring : IsProj fun x : D.Description => listBits I.pk (x, o, y) :=
    .pi fun i => IsProj.bit (I.pk i) (IsProj.id.prodMk (.const (o, y)))
  have length : S.pkLength = len D.PublicKey := by rw [len, ← Nat.card_congr I.pk]; simp
  exact (wiring.comp_circ circuit).mono (length ▸ (Nat.le_add_right _ _).trans len_prod.ge)

end Implementation
end UnconditionalEncryption
