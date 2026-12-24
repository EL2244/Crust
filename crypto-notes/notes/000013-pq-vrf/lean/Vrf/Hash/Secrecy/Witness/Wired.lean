import Vrf.Hash.Secrecy.Witness.Controls
/-! # Pins: what the predicates on secrecy say -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Vrf.Core
/-- A system that loses to q calls meets none of the three predicates at small errors, whatever the simulator. -/
def Bites : Prop := ∀ (X : Type) (S : System X fun _ => Node) [Fintype S.Out] [Nonempty S.Out] (q : ℕ), Loses S q →
  ∀ (M : S.Sim) (δ ε : ℝ), let gap : ℝ := (1 - 1 / 2 ^ 256) / 2
    (Secret M δ ε → gap ≤ q * δ + ε) ∧ (SecretOn M (fun _ => True) δ ε → gap ≤ q * δ + ε) ∧ (Figures M ε → gap ≤ q / 2 ^ 128 + ε)
/-- The three predicates, clause by clause. -/
def Spelled : Prop := ∀ (X : Type) (S : System X fun _ => Node) [Fintype S.Out] [Nonempty S.Out] (M : S.Sim) (C : S.Pub → Prop) (δ ε : ℝ),
  let μ := fun _ : S.Entry => unif S.Out
  (SecretOn M C δ ε ↔ M.Still μ 1 ∧
    (∀ A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A → Delay.Ideal M (only C A) (2 * √(q * d * δ)) (h * δ + ε) ∧
      M.delta (rom X) μ (only C A) ≤ 2 * √(q * d * δ) + h * δ + ε) ∧
    ∀ (A : S.Tester) (q d h : ℕ), Delay.Plays Sum.isLeft q d h A →
      |S.pseudorandom (rom X) μ (only C A)| ≤ 2 * (2 * √(q * d * δ) + h * δ + ε)) ∧
  (Secret M δ ε ↔ M.Still μ 1 ∧
    (∀ A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A → Delay.Ideal M A (2 * √(q * d * δ)) (h * δ + ε) ∧
      M.delta (rom X) μ A ≤ 2 * √(q * d * δ) + h * δ + ε) ∧
    ∀ (A : S.Tester) (q d h : ℕ), Delay.Plays Sum.isLeft q d h A →
      |S.pseudorandom (rom X) μ A| ≤ 2 * (2 * √(q * d * δ) + h * δ + ε)) ∧
  (Figures M ε C ↔ M.Still μ 1 ∧
    (∀ A (q : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) q) → M.delta (rom X) μ (only C A) ≤ q / 2 ^ 128 + ε) ∧
    ∀ (A : Attacker S.Pub _ (Two (fun _ => Node) S.Reply) Prop) (q h : ℕ), A.Caps Sum.isLeft 1 q q h →
      M.delta (rom X) μ (only C A.shadow) ≤ 2 * (q + h) / 2 ^ 64 + ε)

theorem bites : Bites := fun X S _ _ q l M δ ε => by
  obtain ⟨A, p, a⟩ := l.2.2 M
  refine ⟨fun h => by simpa using a.trans (h.ideal A 0 0 q p).2,
    fun h => a.trans (by simpa [only_true] using (h.ideal A 0 0 q p).2), fun h => ?_⟩
  obtain ⟨T, c, t⟩ := l.2.1
  have D := Core.Proof.deltaHides _ _ S fun _ => unif S.Out
  have i : (Sum.isLeft ∘ Laws.asked S : X ⊕ S.Ask ⊕ S.Entry → Bool) = Sum.isLeft :=
      funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  have b (b) := h.2.1 _ (q + 0) ((D.2 b).2.1 Sum.isLeft T q (fun _ _ => rfl) (i ▸ c))
  simp only [only_true, Nat.add_zero] at b
  linarith [(le_abs_self _).trans (D.1 M (rom X) T), b true, b false]
theorem wired : Bites ∧ Spelled := ⟨bites, fun _ _ _ _ _ _ _ _ =>
  ⟨⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩, ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩, .rfl⟩⟩
end Vrf.Hash.Secrecy.Witness
