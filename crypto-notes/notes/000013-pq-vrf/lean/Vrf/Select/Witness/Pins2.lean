import Vrf.Select.Statement.Grind
/-! # Pins: the premises and figures of the selection, chain and expansion lemmas, written out -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Quantum Function Vrf.Qrom

/-- A passed test is a win, the player has all three counts, and the points of a tuple differ. -/
def Premises : Prop := ∀ (Z G Y α : Type) (V : Z → Type) (RG : G → Type) (p : Prog (Z ⊕ G) (Two V RG) α),
  (∀ ν E test win, Implies ν E p test win ↔ ∀ g, Fits ν g → ∀ y ∈ (E.law (given g p)).support, test y → win g y) ∧
  (∀ a o q d h, Player a o q d h p ↔ Counted (Sum.elim all a) (Sum.elim o fun _ => false) 1 q d h p) ∧
  ∀ t (P : Places V Y t) S g z, P.Hit S g z ↔ Injective z ∧ (∀ i, P.fits i (z i)) ∧ (fun i => P.read i (z i) (g (z i))) ∈ S
/-- One context, or one key and counter, above the share is enough. -/
def Shares : Prop :=
  (∀ (C D Y : Type) [Fintype D] (L : C → D → Set Y) r str,
    ¬ Crowded L r str ↔ ∀ c, ((Finset.univ.filter fun s => str s ∈ L c s).card : ℝ) ≤ r * Fintype.card D) ∧
  ∀ (H I R : Type) [Fintype R] (T : H → I → Set (I × R)) r π',
    ¬ Dense T r π' ↔ ∀ h i, ((Finset.univ.filter fun f => π' h (i, f) ∈ T h i).card : ℝ) ≤ r * Fintype.card R
theorem pins : Premises ∧ Shares :=
  ⟨fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ => .rfl, fun _ _ _ _ _ => .rfl, fun _ _ _ _ _ => .rfl⟩,
    fun _ _ _ _ _ _ _ => by simp only [Crowded, not_exists, not_lt], fun _ _ _ _ _ _ _ => by simp only [Dense, not_exists, not_lt]⟩
/-- The selection lemma costs one factor of work for each point, and the figures for expansion and grinding are these. -/
def Figures : Prop :=
  (Tuples → ∀ (Z G Y α : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a o t (P : Places V Y t) S
    (p : Prog (Z ⊕ G) (Two V RG) α) test (points : α → Fin t → Z) (q d h : ℕ) (ε : ℝ), P.Ok ν o → Tabled E a → Player a o q d h p →
    Implies ν E p test (fun g y => P.Hit S g (points y)) → P.density S ≤ .ofReal ε →
    passes ν E p test ≤ .ofReal (Core.work q d (h + 1) ^ t * ε)) ∧
  (ExpandAt → ∀ (C D Y : Type) [Fintype C] [Fintype D] [Fintype Y] [Nonempty Y] (L : C → D → Set Y) (ε : ℝ),
    Fintype.card D = 2 ^ 256 → 1 / 2 ^ 150 ≤ ε → Thin L ε →
    Core.mass (unif (D → Y)) {H | Crowded L ((1 + 1 / 2 ^ 19) * ε) H} ≤ Fintype.card C * Real.exp (-2 ^ 64)) ∧
  (GrindAt → ∀ (H I R : Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I] [Fintype R] (T : H → I → Set (I × R)),
    Fintype.card H = 2 ^ 256 → Fintype.card I = 2 ^ 32 → Fintype.card R = 2 ^ 96 → (∀ h i, Core.mass (unif _) (T h i) ≤ 1 / 2 ^ 32) →
    Core.mass (unif _) {π' | Dense T ((1 + 1 / 2 ^ 20) * (1 / 2 ^ 32)) π'} ≤ Real.exp (-2 ^ 22))
theorem figures : Figures :=
  ⟨fun c Z G Y α V RG _ ν E a o t P S p test points q d h ε a₁ a₂ a₃ a₄ a₅ => by
    simpa only [mean_pure] using c Unit Z G Y α V RG ν (.pure ()) (fun _ => E) a o t P (fun _ => S) (fun _ => p) (fun _ => test)
      points q d h ε a₁ (fun _ => ⟨a₂, a₃, a₄⟩) (by simpa only [mean_pure] using a₅),
    fun c C D Y _ _ _ _ L ε a₁ a₂ => (c C D ε a₁ a₂).2.1 Y L, fun c H I R _ _ _ _ _ T a₁ a₂ a₃ => c H I R T 32 a₁ a₂ a₃ le_rfl⟩
end Vrf.Select.Witness
