import Vrf.Qrom.Proof.Damp.WitSlow
/-! # A game whose state moves -/
noncomputable section
namespace Vrf.Qrom.Damp.Witness
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture
open Textbook (M pr pr_nonneg)
open Puncture.Witness (late early)
open scoped ENNReal

theorem masked_eq {β : Type} (B : Over (masked false) β) (V : β → Prop) (c : ℝ≥0∞)
    (at' : ∀ g e, (⟨B.shadow (), Textbook.ind V⟩ : Term _ (masked false).V).at .closed g e = c) :
    chance (masked false) .closed () B V = c.toReal := by
  have le := lift Env.closed (masked false).ν (∅ : Finset Unit) ⟨B.shadow (), Textbook.ind V⟩ (fun _ => ⟨.ret (), 0⟩) 0 0 c
    fun g e => by simp [at']
  have ge := lift Env.closed (masked false).ν ({()} : Finset Unit) ⟨.ret (), 0⟩ (fun _ => ⟨B.shadow (), Textbook.ind V⟩) 1 c 0
    fun g e => by rw [Finset.sum_singleton, at']; simp [Term.at]
  simp only [Finset.sum_empty, Finset.sum_singleton, add_zero, zero_add, Pi.one_apply, one_mul] at le ge
  rw [← le_antisymm le (le_add_self.trans ge), val_pr, ENNReal.toReal_ofReal (pr_nonneg _ _)]; rfl
theorem moving : Moving := by
  unfold Moving
  intro L h
  have one : mass (Wit.first 1) = 1 := Wit.mass_first (by norm_num)
  have pw (b : Bool) : Law.Pointwise Option.isSome (Sum.elim (fun _ : Empty => true) fun _ => true) 1 (masked b).host := fun
    | some x, s, _ => ⟨.ask (.inr x) fun v => .ret (xor v ((b || s.2) && decide (x = s.1))), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  have tw : Twin L h Option.isSome (fun _ => true) 1 := ⟨pw true, fun | none, _, _ => rfl | some _, _, u => (u rfl).elim⟩
  have ind : (Textbook.ind (· ≠ none) : Option (Bool × Option (Fin 8) × L.σ) → _) = finds fun _ => 1 :=
    funext fun r => by cases r <;> simp [finds, Textbook.ind]
  have law (g) (b : Bool) (x) (s : Fin 8 × Bool) (e) : lawWith (tab .closed g) (hosts L h b (some x) s) e =
      .pure ((xor (g x) ((b || s.2) && decide (x = s.1)), s), e) := by
    cases b <;> exact PMF.pure_bind _ _
  have df (g x) (s : Fin 8 × Bool) (e) : differ (tab .closed g) (hosts L h) (some x) s e ↔ s.2 = false ∧ s.1 = x := by
    refine (not_congr (Eq.congr (law g false x s e) (law g true x s e))).trans ?_
    refine (not_congr ⟨fun u => congrArg (·.1.1) (pure_inj u), fun u => congrArg (fun v => PMF.pure ((v, s), e)) u⟩).trans ?_
    refine (not_congr Bool.xor_right_inj).trans ?_
    by_cases u : x = s.1 <;> cases s.2 <;> simp [u, eq_comm]
  have d0 (g) (s : Fin 8 × Bool) (e) : ¬ differ (tab .closed g) (hosts L h) none s e := fun u => u rfl
  have go (A) (F : Sits L .closed A Option.isSome Option.isSome (fun _ => true) 1 0 0 1) (φ : Fin 8 → ℝ≥0∞)
      (H : ∀ g w u e, run (tab .closed g) (sure .closed g) (hosts L h) L.last w stopped (A.tree ()) (u, false) A.start e = φ u ∧
        wt (tab .closed g) (sure .closed g) (hosts L h) w (A.tree ()) (u, false) A.start e = 0) :
      chance L .closed () (finder L A h Option.isSome 0 0) (· ≠ none) = (avg (unif (Fin 8)) φ).toReal :=
    masked_eq _ _ _ fun g e => by
      refine (congrArg (fun φ => Term.at _ ⟨_, φ⟩ _ _) ind).trans ((at_finder F tw 0 0 _ g e).trans ?_)
      refine (tsum_bind_mul' _ _ _).trans (tsum_congr fun u => congrArg _ ((tsum_pure_mul' _ _).trans ?_))
      simp only [H, mul_zero, add_zero, one_mul, ← Finset.sum_mul, sum_grid]
  have s1 : Sits L .closed late Option.isSome Option.isSome (fun _ => true) 1 0 0 1 :=
    ⟨⟨one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, pw false, fun x => x.elim⟩
  have s2 : Sits L .closed early Option.isSome Option.isSome (fun _ => true) 1 0 0 1 :=
    ⟨⟨one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, pw false, fun x => x.elim⟩
  refine ⟨tw, fun A hA => ?_⟩
  rcases List.mem_pair.1 hA with rfl | rfl
  · refine ⟨s1.fits, (go _ s1 0 fun g w u e => ?_).trans (by simp [avg])⟩
    have l0 : lawWith (tab .closed g) (hosts L h false none (u, false)) e = .pure ((u, u, true), e) := rfl
    simp [late, run, wt, d0, l0, stopped]
    rintro a b c d ⟨⟩ _
    cases ((df g _ _ c).1 d).1
  · refine ⟨s2.fits, (go _ s2 (Textbook.ind (· = 0)) fun g w u e => ?_).trans
      ((Textbook.pr_eq _ _).symm.trans ((Textbook.Witness.pr_point (0 : Fin 8)).trans (by norm_num)))⟩
    by_cases z : u = 0 <;> simp [early, run, wt, df, stopped, M, one, Textbook.ind, z]
theorem witnesses : Claim := ⟨met, classical, needsXor, slow, moving⟩
end Vrf.Qrom.Damp.Witness
