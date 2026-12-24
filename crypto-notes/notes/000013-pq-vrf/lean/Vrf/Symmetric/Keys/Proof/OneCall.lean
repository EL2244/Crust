import Vrf.Symmetric.Keys.Statement.OneCall
import Vrf.Symmetric.Keys.Proof.Steps
import Vrf.Vole.Proof.Val
/-! # One call is not enough -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Finset
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

theorem fixed_patch (g : Table V) (T : (z : Z) → Option (V z)) (p : Prog Z V α) :
    fixed g (p.via fun z => (T z).elim (call z) pure) = fixed (fun z => (T z).getD (g z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rw [Prog.via, fixed]; cases T z <;> exact ih _
theorem calls_patch (T : (z : Z) → Option (V z)) (p : Prog Z V α) {e : ℕ} (h : Law.Calls all p e) :
    Law.Calls all (p.via fun z => (T z).elim (call z) pure) e := by
  induction p generalizing e with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih =>
    rw [Prog.via]
    cases T z with
    | none => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | some v => exact Vole.lawCalls_mono (ih v (h.2 v)) (Nat.sub_le _ _)
theorem mean_each_all (χ : PMF α) (P : α → Prop) (n : ℕ) :
    mean (each n fun _ => χ) (fun xs => ind (∀ i, P (xs i))) = mean χ (fun x => ind (P x)) ^ n := by
  induction n with
  | zero => simp [each]
  | succ n ih =>
    have : (each (n + 1) fun _ => χ) = χ.bind fun a => (each n fun _ => χ).bind fun w => PMF.pure (Fin.cons a w) := rfl
    rw [this]
    simp only [mean_bind, mean_pure, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mean_mul, mean_mul_const, ih, pow_succ']
theorem twoCalls : TwoCalls := fun Z V S done n => by
  refine ⟨fun e he p seen x => calls_patch _ _ (he _ _), fun g σ x y r k ⟨_, v, hv, c⟩ => by rw [OneCall.Valid, k _ _ hv]; exact c,
    fun g σ y χ ε ρ h0 h1 spread => ?_⟩
  have ρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg.trans (spread χ.support_nonempty.some)
  let err (s : S.Sec) (x : S.In) : Prop := ∃ r, S.Other s x (y x) r
  let bad (xs : Fin n → S.In) : Prop := ∃ s ∈ univ.filter fun s => .ofReal ε < mean χ fun x => ind (err s x), ∀ i, ¬ err s (xs i)
  let pick (xs : Fin n → S.In) := epsilon fun s => S.pk s = S.pk σ ∧ ∀ i r, ¬ S.Other s (xs i) (y (xs i)) r
  let win (xs : Fin n → S.In) (x) (r : S.Out × S.Wit) : Prop :=
    (r.1 = y x ∧ ∀ i, xs i ≠ x) ∨ (r.1 ≠ y x ∧ S.Valid g (S.pk σ) x r) ∨ ∃ i, err σ (xs i)
  let run (xs : Fin n → S.In) (x) := fixed g (S.attack (S.pk σ) (fun i => (xs i, y (xs i))) x)
  have lose (xs) : mean χ (fun x => mean (run xs x) fun r => ind (¬ win xs x r)) ≤ ind (bad xs) + .ofReal ε + n * .ofReal ρ := by
    by_cases own : ∃ i, err σ (xs i)
    · simp [win, own]
    have ⟨same, fits⟩ : S.pk (pick xs) = S.pk σ ∧ ∀ i r, ¬ S.Other (pick xs) (xs i) (y (xs i)) r :=
      epsilon_spec (p := fun s => S.pk s = S.pk σ ∧ ∀ i r, ¬ S.Other s (xs i) (y (xs i)) r) ⟨σ, rfl, fun i r h => own ⟨i, r, h⟩⟩
    calc _ ≤ mean χ fun x => ind (err (pick xs) x) + ind (∃ i ∈ univ, x = xs i) := by
          refine mean_mono _ fun x _ => mean_le _ fun r hr => (ind_mono fun lost => ?_).trans (ind_or_le _ _)
          simp only [run, OneCall.attack, fixed_patch] at hr
          have ok : S.check (S.pk (pick xs)) x r ((S.held (pick xs) (S.pt (S.pk (pick xs)) x r)).getD (g _)) :=
            done _ (pick xs) x (fun z v e => by simp only [pick] at e; simp only [e, Option.getD_some]) r hr
          by_cases e : r.1 = y x
          · by_contra c; exact lost (.inl ⟨e, fun i h => c (.inr ⟨i, mem_univ _, h.symm⟩)⟩)
          rcases hv : S.held (pick xs) (S.pt (S.pk (pick xs)) x r) with _ | v
          · refine (lost (.inr (.inl ⟨e, ?_⟩))).elim
            rw [hv] at ok; exact same ▸ ok
          · exact .inl ⟨r, e, v, hv, by rwa [hv] at ok⟩
      _ ≤ _ := by
          rw [mean_add]
          refine add_le_add ?_ ((mean_union χ univ (fun i x => x = xs i) (c := .ofReal ρ) fun i _ => ?_).trans_eq (by simp))
          · by_cases big : .ofReal ε < mean χ fun x => ind (err (pick xs) x)
            · rw [ind_pos (p := bad xs) ⟨_, mem_filter.2 ⟨mem_univ _, big⟩, fun i ⟨r, h⟩ => fits i r h⟩]
              exact le_add_right (mean_ind_le_one _ _)
            · exact le_add_left (not_lt.1 big)
          · rw [mean_ind_eq]; exact (ENNReal.le_ofReal_iff_toReal_le (χ.apply_ne_top _) ρ0).2 (spread _)
  have rare : mean (each n fun _ => χ) (fun xs => ind (bad xs)) ≤ Fintype.card S.Sec * .ofReal (1 - ε) ^ n := by
    refine (mean_union _ _ _ fun s hs => ?_).trans (mul_le_mul_left (Nat.cast_le.2 (card_le_univ _)) _)
    rw [mean_each_all χ fun x => ¬ err s x]
    refine pow_le_pow_left' ?_ n
    rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, ← mean_ind_add_not χ (err s)]
    exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (add_le_add (mem_filter.1 hs).2.le le_rfl)
  have all := (mean_mono _ fun xs _ => lose xs).trans ((by simp only [mean_add_const]; rfl : _ ≤ _).trans
    (add_le_add (add_le_add rare le_rfl) le_rfl))
  have law : S.breaks g σ y χ n = (mean (each n fun _ => χ) fun xs => mean χ fun x => mean (run xs x) fun r => ind (win xs x r)).toReal := by
    rw [OneCall.breaks, Env.Pr, ← mean_ind_true, Threshold.Witness.Env.law_fixed]
    simp only [Threshold.Witness.fixed_bind, sample, fixed, mean_bind, mean_pure, PMF.bind_pure]
    exact congrArg _ (mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_pure _ _)
  have sum : (mean (each n fun _ => χ) fun xs => mean χ fun x => mean (run xs x) fun r => ind (win xs x r)) +
      (mean (each n fun _ => χ) fun xs => mean χ fun x => mean (run xs x) fun r => ind (¬ win xs x r)) = 1 := by
    simp only [← mean_add, ind_add_ind_not, mean_const]
  have := congrArg ENNReal.toReal sum
  have fin := ENNReal.add_ne_top.1 (sum ▸ ENNReal.one_ne_top)
  rw [ENNReal.toReal_add fin.1 fin.2, ← law, ENNReal.toReal_one] at this
  have le := ENNReal.toReal_mono (by finiteness) all
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal ρ0,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1)] at le
  linarith
end Vrf.Symmetric.Keys
