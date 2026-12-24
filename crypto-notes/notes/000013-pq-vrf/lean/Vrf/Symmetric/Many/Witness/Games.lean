import Vrf.Symmetric.Many.Proof.Ascon
import Vrf.Symmetric.Secret.Witness.Games
/-! # Equal keys lose the game, and a guess counts only for its owner -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Function
open Common hiding right
open scoped ENNReal
variable {G Z W P K Y : Type} {RG : G → Type} {V : Z → Type}

/-- Asks owner 1 for the output at x, challenges owner 0 at x, and compares. -/
def twin (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (x : F.In) : (users F 2 Γ Y).Tester :=
  fun _ => .ask (.inr (.inl (.output (1, x)))) fun a => .ask (.inr (.inr (0, x))) fun b : Option Y => .ret (b = a)
/-- If all owners get one key, this tester wins, and the keys count as flawed. -/
def Twins : Prop := Each fun F _ Γ E => ∀ (Y : Type) (μ : PMF Y) (ε : ℝ≥0∞) x y good, F.keygen = pure y → (∀ b, μ b ≤ ε) → ε ≠ ⊤ →
  1 - ε.toReal ≤ (users F 2 Γ Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) (twin F Γ x) ∧ F.keyed.flawed 2 good E = 1
theorem twins : Twins := fun G Z W P K RG V F rel Γ E hE Y μ ε x y good hy hμ hε => by
  have kg : (keys F 2).keygen = pure (fun _ => y.1, fun _ => y.2) := by
    simp only [hy]
    refine congrArg Prog.ret (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;> rfl
  refine ⟨?_, by unfold Keyed.flawed; rw [kg, map_pure, Math.pr_pure, if_pos (.inr fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide))]⟩
  have kf (g) (φ) : mean (fixed g (keys F 2).keygen) φ = φ (fun _ => y.1, fun _ => y.2) := by rw [kg]; exact mean_pure ..
  have pt (g) : pt F g (fun _ : Fin 2 => y.1) (fun _ => y.2) (1, x) = pt F g (fun _ : Fin 2 => y.1) (fun _ => y.2) (0, x) := rfl
  rw [System.pseudorandom, Qrom.Normal.beside_pr, Qrom.Normal.beside_pr]
  refine sub_le_sub (hE.pr_le (p := pure True) (fun g => ?_) |>.trans' (by rw [Math.pr_pure, if_pos trivial])) (hE.one fun g => ?_)
  · rw [test_eq, kf]
    simp only [twin, lawWith, mean_bind]
    erw [test_output]
    simp only [pt, Frame.look, mean_pure]
    refine le_trans (by simp) (one_le_mean fun b _ => ?_)
    erw [test_true]
    simp only [Frame.look, update_self, Option.elim_some, mean_pure]
    refine (ind_pos ⟨trivial, ?_⟩).ge
    rintro e (rfl | ⟨⟨⟩⟩)
    refine ⟨fun ⟨l, a, o⟩ => ?_, by simp⟩
    obtain rfl := List.suffix_nil.1 a; simp at o
  · rw [Math.fixed_pr, test_eq, kf]
    refine ENNReal.toReal_mono hε ?_
    simp only [twin, lawWith, mean_bind]
    erw [test_output]
    simp only [pt, Frame.look, Option.elim_none, mean_pure]
    refine mean_le _ fun b _ => ?_
    erw [test_false]
    simp only [Frame.look, update_self, Option.elim_some, Option.elim_none, mean_pure]
    exact (mean_mono _ fun a _ => ind_mono fun h => Option.some.inj h.1).trans ((mean_ind_eq μ b).trans_le (hμ b))
/-- A guess counts before the proof, and not if it names another owner. A public key with no owner gets no guess. -/
def Pins : Prop := EachFrame fun F _ Γ => ∀ x y π,
  Early F 2 Γ [] [⟨.act (.inl (0, x)), (y, π)⟩, ⟨.act (.inr ((0, x), y)), ()⟩] ∧
  ¬ Early F 2 Γ [] [⟨.act (.inl (0, x)), (y, π)⟩, ⟨.act (.inr ((1, x), y)), ()⟩] ∧
  ∀ (pk : Fin 2 → F.PK) p, (∀ i, pk i ≠ p) → holder pk p = none
theorem pins : Pins := fun _ _ _ _ _ _ _ F _ Γ x y π => by
  refine ⟨⟨_, y, [], List.suffix_cons .., by simp, .inr ⟨π, List.mem_cons_self⟩⟩, fun ⟨e, _, l, a, _, c⟩ => ?_,
    fun pk p h => dif_neg fun ⟨i, e⟩ => h i e⟩
  rcases List.suffix_cons_iff.1 a with h | h
  · cases h
  · rcases List.suffix_cons_iff.1 h with h | h
    · cases h; simp at c
    · simp at h
/-- A tester that asks two owners for a proof meets the counts, at a set of the crate. -/
def Meets : Prop := ∃ u : AsconVrf.Setting, u.Crate ∧ u.Wired ∧ Finite u.Lane ∧
  ∃ A : ((AsconVrf.crate Unit u).system ((AsconVrf.crate Unit u).lasting 2 false true)).Tester, AsconVrf.Spends A 0 2 ∧
    ¬ ∀ k, Law.Calls onRequest (A k) 1
theorem meets : Meets := by
  obtain ⟨u, -, a, b, c⟩ := AsconVrf.secretPremises.1 (9, 112, 136) (by simp)
  exact ⟨u, a, b, c, fun _ => .ask (.inr (.inl (.act (.prove 0 () ())))) fun _ => .ask (.inr (.inl (.act (.prove 1 () ())))) fun _ => .ret True,
    ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun h => absurd ((h fun _ => (0, 0, 0)).2 (none, ())).1 (Nat.not_succ_le_zero 0)⟩
end Vrf.Symmetric.Many
