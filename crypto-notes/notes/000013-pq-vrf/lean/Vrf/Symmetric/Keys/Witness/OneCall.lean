import Vrf.Symmetric.Keys.Witness.Stages
/-! # Pins for the bound on calls: each way to win, and what does not count -/
noncomputable section
namespace Vrf.Symmetric.Keys.Witness
open Classical Common Vrf.Core Qrom

/-- The public key is the answer that key generation got, and the value is `f` of it and the input. -/
def shownHash (I Y O : Type) [Fintype Y] [Nonempty Y] (f : Y → I → O) : OneCall fun _ : Unit => Y :=
  { Sec := Y, PK := Y, In := I, Out := O, Wit := Unit, pk σ := σ, held σ _ := some σ,
    eval σ x := pure (f σ x, ()), pt _ _ _ := (), check _ x r v := r.1 = f v x }
/-- A secret's own value is no other value. -/
def OwnValue : Prop := ∀ (K I Y O : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (f : Y → I → O) σ x r,
  ¬ (keptHash K I Y O f True).Other σ x (f σ.2 x) r
/-- That scheme is complete and has one value at each input. The attack wins by prediction alone, so exactly when the last input
is new: for sure before any evaluation, and never if the one input was evaluated. -/
def PredictsOnly : Prop := ∀ (I Y O : Type) [Fintype Y] [Nonempty Y] (f : Y → I → O), let S := shownHash I Y O f
  S.Complete ∧ ∀ g σ, (∀ χ n, S.breaks g σ (f σ) χ n = (Env.fixed g).Pr do
      let xs ← sample (each n fun _ => χ); let x ← sample χ; pure (∀ i, xs i ≠ x)) ∧
    ∀ x, S.breaks g σ (f σ) (.pure x) 0 = 1 ∧ ∀ n, S.breaks g σ (f σ) (.pure x) (n + 1) = 0
def OneCallClaim : Prop := OwnValue ∧ PredictsOnly

theorem oneCallClaim : OneCallClaim := by
  refine ⟨fun K I Y O _ _ _ _ f σ x r ⟨ne, v, hv, _, c⟩ => ne ?_, fun I Y O _ _ f => ⟨fun g σ x k r hr => ?_, fun g σ => ?_⟩⟩
  · have : σ.2 = v := by simp only [keptHash] at hv; split at hv <;> simp_all
    exact this ▸ c
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact congrArg (f · x) (k () σ rfl).symm
  have never (x r) : ¬ (shownHash I Y O f).Other σ x (f σ x) r := fun ⟨ne, v, hv, c⟩ => ne (Option.some.inj hv ▸ c)
  have main (χ n) : (shownHash I Y O f).breaks g σ (f σ) χ n = (Env.fixed g).Pr (do
      let xs ← sample (each n fun _ => χ); let x ← sample χ; pure (∀ i, xs i ≠ x)) := by
    unfold OneCall.breaks
    congr 2; funext xs; congr 1; funext x
    have := (epsilon_spec (p := fun s : Y => s = σ ∧ ∀ i r, ¬ (shownHash I Y O f).Other s (xs i) (f σ (xs i)) r)
      ⟨σ, rfl, fun _ _ => never _ _⟩).1
    refine congrArg Prog.ret (propext ⟨?_, fun h => .inl ⟨congrArg (f · x) this, h⟩⟩)
    rintro (h | h | ⟨_, _, h⟩)
    exacts [h.2, (h.1 (congrArg (f · x) this)).elim, (never _ _ h).elim]
  refine ⟨main, fun x => ⟨?_, fun n => ?_⟩⟩ <;> rw [main, Threshold.Witness.Env.Pr_fixed, ← mean_ind_true]
  · rw [(mean_congr _ fun a ha => ind_pos ?_).trans (mean_const _ 1), ENNReal.toReal_one]
    simp only [Vole.mem_fixed_bind] at ha
    obtain ⟨xs, -, y, -, ha⟩ := ha
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    exact nofun
  · rw [ENNReal.toReal_eq_zero_iff]
    refine .inl ((mean_ind_eq_zero _ id).2 fun a ha => ?_)
    simp only [Vole.mem_fixed_bind] at ha
    obtain ⟨xs, hx, y, hy, ha⟩ := ha
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
    replace hx := (PMF.bind_pure _).subst (motive := fun p => xs ∈ PMF.support p) hx
    replace hy := (PMF.bind_pure _).subst (motive := fun p => y ∈ PMF.support p) hy
    obtain ⟨a, hb, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨v, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    exact fun h => h 0 (((PMF.mem_support_pure_iff ..).1 hb).trans ((PMF.mem_support_pure_iff ..).1 hy).symm)
end Vrf.Symmetric.Keys.Witness
