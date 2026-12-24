import Vrf.Math.TableClash
/-! # Both terms of the birthday bound are needed -/
noncomputable section
namespace Vrf.TableClash
open Classical Common

/-- Reads two points. It names them if their values agree, and two other points if not. -/
def tries : Prog (Fin 4 ⊕ Empty) (Two (fun _ => Bool) fun _ => Unit) (Fin 4 × Fin 4) :=
  .ask (.inl 0) fun a => .ask (.inl 1) fun b => .ret (if a = b then (0, 1) else (2, 3))
/-- With no call two points clash with chance 1/|Y|, the bound. Two calls lift the chance from 1/2 to 3/4. Calls of the table
are answered from it, and other calls are passed on and are free. -/
def Needed : Prop := (∀ (T Y : Type) [Fintype T] [Fintype Y] [Nonempty Y] (a b : T), a ≠ b →
    ∑ G : T → Y, Env.closed.Pr ((fun o => o.1 ≠ o.2 ∧ G o.1 = G o.2) <$> reading G (.ret (a, b))) / Fintype.card (T → Y) = 1 / Fintype.card Y) ∧
  (tries.Calls (· matches .inl _) 2 ∧
    ∑ G : Fin 4 → Bool, Env.closed.Pr ((fun o => o.1 ≠ o.2 ∧ G o.1 = G o.2) <$> reading G tries) / Fintype.card (Fin 4 → Bool) = 3 / 4) ∧
  (∀ (T Y Z : Type) (V : Z → Type) (G : T → Y) t z, reading (V := V) G (call (.inl t)) = pure (G t) ∧ reading (V := V) G (call (.inr z)) = call z) ∧
  ∀ (T Y Z : Type) [Fintype T] [Fintype Y] [Nonempty Y] (V : Z → Type) (E : Env Z V) z (f : V z → T × T),
    ∑ G : T → Y, E.Pr ((fun o => o.1 ≠ o.2 ∧ G o.1 = G o.2) <$> reading G (.ask (.inr z) fun v => .ret (f v))) / Fintype.card (T → Y) ≤
      1 / Fintype.card Y
theorem needed : Needed := by
  have one (E : Prop) : Env.closed.Pr (.ret E) = (ind E).toReal := by
    rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true, fixed, mean_pure]
  have sum {T Y : Type} [Fintype T] [Fintype Y] [Nonempty Y] [Fintype (T → Y)] (E : (T → Y) → Prop) :
      ∑ G, (ind (E G)).toReal / Fintype.card (T → Y) = (mean (unif (T → Y)) fun G => ind (E G)).toReal := by
    rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ind_ne_top _, Finset.sum_div]; simp
  refine ⟨fun T Y _ _ _ a b n => ?_, ⟨⟨by simp, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩,
    fun T Y Z _ _ _ V E z f => by simpa using clash (Y := Y) E (.ask (.inr z) fun v => .ret (f v)) 0 ⟨le_rfl, fun _ => trivial⟩⟩
  · refine (Finset.sum_congr rfl fun G _ => congrArg (· / _) (one _)).trans ((sum _).trans ?_)
    rw [unif_update a, mean_comm]; simp [n, n.symm, unif_eq]
  · refine (Finset.sum_congr rfl fun G _ => congrArg (· / _) ((one _).trans
      (?_ : _ = if G 0 = G 1 ∨ G 2 = G 3 then (1 : ℝ) else 0))).trans ?_
    · by_cases a : G 0 = G 1 <;> by_cases b : G 2 = G 3 <;> simp [a, b]
    · rw [← Finset.sum_div, Finset.sum_boole, show Finset.card _ = 12 by decide]; norm_num
end Vrf.TableClash
