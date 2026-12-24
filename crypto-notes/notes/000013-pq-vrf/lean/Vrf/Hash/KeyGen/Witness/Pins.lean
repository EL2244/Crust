import Vrf.Hash.KeyGen.Witness.Table
/-! # Pins: the class, the game and the claims, written out -/
noncomputable section
namespace Vrf.Hash.KeyGen.Witness
open Classical Common Vrf.Core Vrf.Bounds Function
/-- The class asks for these clauses and no more. An input may open earlier ones. -/
def Class : Prop := ∀ (P D : Type) (Y : P → Type) (S : Scheme P Y) x a ν shows C (dig : (x : P) → Y x → D) (β : ℝ) (Q K E v σ : ℕ),
  InClass S x a ν shows C dig β Q K E v σ ↔
    (∀ H pk k₀ i k b, i < Q → (pk, k₀) ∈ (fixed H S.keygen).support → k ∈ (fixed H (replay S x a pk k₀ i)).support →
      b ∈ (fixed H (S.fails true pk (k₀, k) (x i) a)).support → ¬ b) ∧
    (∀ H pk k z π π' y y' V V', (pk, k) ∈ (fixed H S.keygen).support → (some y, V) ∈ (fixed H (noted (S.verify pk z π))).support →
      (some y', V') ∈ (fixed H (noted (S.verify pk z π'))).support → y ≠ y' →
      ∃ u u' w w', u ≠ u' ∧ V.union V' u = some w ∧ V.union V' u' = some w' ∧ dig u w = dig u' w') ∧
    ((∀ H c, c ∈ (fixed H (noted S.keygen)).support → c ∈ C) ∧ C.card ≤ 2 ^ σ) ∧
    (S.keygen.Calls (fun _ => true) K ∧ (∀ pk k z, (S.eval pk k z).Calls (fun _ => true) E) ∧
      (∀ pk k z, (S.prove pk k z a).Calls (fun _ => true) E) ∧ ∀ pk z π, (S.verify pk z π).Calls (fun _ => true) v) ∧
    (∀ j i, j < i → i < Q → x j ≠ x i ∧ ¬ shows (x j) (x i)) ∧
    (∀ z z' y', z ≠ z' → mass (ν z) {y | dig z y = dig z' y'} ≤ β) ∧ 0 ≤ β
/-- The owner proves the inputs in turn, a table holds just the calls made, and a win is one right guess at an entry that is
fresh under shows, against one owner who is never corrupted. -/
def Game : Prop := ∀ (P : Type) (Y : P → Type) (S : Scheme P Y) x a,
  (∀ pk k i, replay S x a pk k 0 = pure k ∧
    replay S x a pk k (i + 1) = replay S x a pk k i >>= fun k' => (·.2) <$> S.prove pk k' (x i) a) ∧
  (∀ (H : Oracle P Y) z, fixed H (noted (call z)) = .pure (H z, update (fun _ => none) z (some (H z)))) ∧
  ∀ ν (M : ℕ) [NeZero M] shows C hC (Q : ℕ) [NeZero Q], let U := S.system ⟨1, shows, false, false, fun _ => .univ⟩
    success S x a ν M shows C hC Q = U.chance (.random ν) (U.predicts 1) (attacker S x a ν M shows C hC Q)
/-- The bound and the counts for each member of the class. -/
def Bounds : Prop := ∀ (P D : Type) (Y : P → Type) (S : Scheme P Y) x a ν shows C hC (dig : (x : P) → Y x → D) (β : ℝ)
  (Q K E v σ M : ℕ) [NeZero Q] [NeZero M], InClass S x a ν shows C dig β Q K E v σ →
  let W : ℝ := K + (Q + 1) * ((M + 2) * E + v); let A := attacker S x a ν M shows C hC Q
  1 - σ * Real.log 2 / Q - (K + Q * E) / M - 3 * W ^ 2 * β ≤ success S x a ν M shows C hC Q ∧
  (Q = 2 * σ → M = 10 * (K + Q * E) → 0.55 - 3 * W ^ 2 * β ≤ success S x a ν M shows C hC Q) ∧
  ∀ pk, (A pk).Calls Sum.isLeft (Q * (M * E + v)) ∧ (A pk).Calls Sum.isRight (Q - 1)
/-- The attacker wins against a table of 2^20 slots, on 2^31 messages at one slot, when each message counts as a new input. -/
def Wins : Prop := let S := Table.scheme (.refl (Point Table.Key Half ℕ)) 20; let M := 10 * (2 ^ 22 + 2 ^ 31 * 2 ^ 22)
  ∃ C hC, 0.55 ≤ success S (fun i => (0, i)) () (fun _ => unif Node) M (fun _ _ => False) C hC (2 ^ 31) ∧ ∀ pk,
    (attacker S (fun i => (0, i)) () (fun _ => unif Node) M (fun _ _ => False) C hC (2 ^ 31) pk).Calls Sum.isLeft (2 ^ 110) ∧
    (attacker S (fun i => (0, i)) () (fun _ => unif Node) M (fun _ _ => False) C hC (2 ^ 31) pk).Calls Sum.isRight (2 ^ 31 - 1)

theorem bounds : Bounds := fun P D Y S x a ν shows C hC dig β Q K E v σ M _ _ h => by
  refine ⟨by simpa only [total, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    Main.general S x a ν M shows C hC dig β Q K E v σ h, ?_, Main.cost S x a ν M shows C hC Q K E v h.counts⟩
  rintro rfl rfl
  simpa only [total, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using Main.claim S x a ν shows C hC dig β K E v σ h
theorem pins : Class ∧ Game ∧ Bounds ∧ Wins :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
     fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩,
   fun _ _ _ _ _ => ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, bounds,
   Merkle.figures.imp fun C h => ⟨h.1, Main.figures _ _ _ _ _ C h.1 _ h.2⟩⟩
end Vrf.Hash.KeyGen.Witness
