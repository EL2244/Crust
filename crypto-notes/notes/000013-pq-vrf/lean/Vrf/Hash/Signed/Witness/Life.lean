import Vrf.Hash.Signed.Witness.MetTogether
import Vrf.Hash.Signed.Witness.Wired
/-! # The total of an owner's hashes: pins, a control and the bounds written out -/
noncomputable section
namespace Vrf.Hash.Signed.Witness
open Classical Common Quantum Quantum.Textbook Clock Lottery
/-- The idle program has the total 0, and a program that hashes on each request has none. The page's price covers the owners'. -/
def Totals : Prop := (∀ I X, (idle I X).Lasts 0 0) ∧ (∀ (X : Type) [Nonempty X] a l, ¬ (relay X).Lasts a l) ∧
  life (eights 13) = 2 ^ 20 * 17 + 8200 * 20480 ∧ makes (eights 13) + oneBeacon.makes + life (eights 13) ≤ 2 ^ 28
/-- Beside each program with a total, at all terms and shapes, the bounds do not read the number r of requests. -/
def Anywhere : Prop := ∀ (X Msg Pk : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (a l : ℕ)
  (S : Side Unit X) [∀ x, Nonempty (S.Reply x)] (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk, S.Lasts a l →
  Unbiased T f E pk S (a + l) 0 ∧ ∀ k A (q d h r : ℕ), Side.Plays (fun _ => true) q d h r A →
    forks T f E pk S k A ≤ 30 * ((q : ℝ) + h + a + l + k * T.checks) ^ 3 / 2 ^ 256
/-- The same at 514 B on byte strings, with 2^36 owners. An attacker with one hash and one request is counted. -/
def Lifelong : Prop := let T := oneBeacon; let s := eights 13
  ∀ (E : Half → Clock.Point s Labelled ↪ Bytes) (ρ : Fin (2 ^ 36) → Half) (f : Hash.Point Node Node Draw ↪ Bytes),
  let pk (y : Node × s.Roots) : Str 32 × Str 16 := (y.1, y.2 ⟨0, by decide⟩); let S := showing E ρ f
  let N (q : ℝ) (k : ℕ) : ℝ := q + 2 ^ 64 + k * T.checks
  S.Lasts (2 ^ 36 * (makes s + T.makes)) (2 ^ 36 * life s) ∧
  (∀ k A (h r : ℕ), Side.Counts (fun _ => true) h r A → forks T f E pk S k A ≤ 3 * N h k ^ 2 / 2 ^ 256) ∧
  (∀ k A (q d h r : ℕ), Side.Plays (fun _ => true) q d h r A → forks T f E pk S k A ≤ 30 * N (q + h) k ^ 3 / 2 ^ 256) ∧
  (∀ (a k : ℕ) (χ : Entry s a Unit → PMF Beacons) W (μ : ℝ), 0 ≤ μ → (∀ z y, pr (χ z) (· 0 = y) ≤ μ) →
    ∀ A (q d h r : ℕ), Side.Plays Sum.isLeft q d h r A → √(steers T f E pk S χ W k A) ≤
      √(allowed T S χ W A + a * T.slots * T.slip) + √(10 * (N (q + h) k + a) ^ 3 * (3 / 2 ^ 256)) + 2 * √((N (q + h) k + a) * μ)) ∧
  (∀ A (d r : ℕ), Side.Plays (fun _ => true) (2 ^ 64) d 0 r A → forks T f E pk S 2 A ≤ 1 / 2 ^ 56) ∧
  Side.Plays (fun _ => true) 0 0 1 (2 ^ 64) (forker E ρ f) ∧ forks T f E pk S 2 (forker E ρ f) ≤ 1 / 2 ^ 56
theorem totals : Totals := by
  refine ⟨fun _ _ => ⟨fun _ _ => True, fun _ => ⟨trivial, trivial⟩, nofun⟩, fun X _ a l h => ?_, lifePrice,
    by rw [prices.1, lifePrice]; decide⟩
  obtain ⟨left, u, v⟩ := h
  have w : left () l := (u ()).2
  clear u
  show False
  induction l with
  | zero => exact absurd (v (Classical.arbitrary X) () 0 w).1 Nat.one_pos.not_ge
  | succ l ih => exact ih ((v (Classical.arbitrary X) () _ w).2 0)
theorem anywhere : Anywhere := fun X Msg Pk s T f a l S _ E pk hc =>
  let ⟨u, v⟩ := lifelong.2.1 X Msg Pk s T f a l S E pk hc
  ⟨v, fun k A q d h r p => by simpa [add_assoc] using (u k).2 A q d h r p⟩
theorem lasting : Totals ∧ Anywhere ∧ Lifelong := ⟨totals, anywhere, fun E ρ f => by
  intro pk S N
  obtain ⟨a, b, c⟩ := lifelong.2.2 _ _ _ f E pk (2 ^ 36) ρ
  have e (q : ℝ) (r k : ℕ) : N q k = q + (2 ^ 36 * 2 ^ 28 : ℕ) + (0 : ℕ) * r + k * oneBeacon.checks := by
    simp only [N]; norm_num
  have p : Side.Plays (fun _ => true) 0 0 1 (2 ^ 64) (forker E ρ f) := ⟨(Delay.playsAll ..).1 _ _ fun i => ((forkingAndPassing E ρ f).1 i).1,
    fun i => Law.calls_mono ((forkingAndPassing E ρ f).1 i).2 (by norm_num)⟩
  refine ⟨lifelong.1 _ _ _ _ _ _ _ _ _ _ _ fun _ _ x _ => ?_, fun k A h r u => ?_, fun k A q d h r u => ?_,
    fun a k χ W μ h0 hμ A q d h r u => ?_, fun A d r u => c A _ d 0 r le_rfl le_rfl u, p, c _ 0 0 1 _ le_rfl (by norm_num) p⟩
  · exact calls_seq (p := ChainTree.key ..) (b := 0) (oneBeacon.plain_key f x).calls fun _ => trivial
  · rw [e _ r]; exact (a k).1 A h r u
  · rw [e _ r]; exact (a k).2 A q d h r u
  · rw [e _ r]
    exact (b Unit a k χ W μ h0 fun z j hj y => by obtain rfl : j = 0 := Nat.lt_one_iff.1 hj; exact hμ z y).2 A q d h r u⟩
end Vrf.Hash.Signed.Witness
