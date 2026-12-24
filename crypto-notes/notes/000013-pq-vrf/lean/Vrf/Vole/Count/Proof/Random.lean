import Vrf.Qrom.Plant
import Vrf.Vole.Proof.Val
/-! # From fresh tables to random oracles on any domain, beside a side world -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Qrom Function
open scoped ENNReal
variable {Z I α β : Type} {V : Z → Type} {RI : I → Type} (ν : (z : Z) → PMF (V z))

theorem fresh_drawOn {m : Z → Bool} {l : List Z} (h : ∀ z, m z → z ∈ l) : Fresh (drawOn ν l) id update ν m where
  writes _ _ _ _ := rfl
  back w z v _ := by simp
  law w z hz := by
    have one (g : Table V) : mean (ν z) (fun v => ind (update g z v = w)) = ν z (w z) * ∑' v, ind (g = update w z v) := by
      by_cases e : update g z (w z) = w
      · rw [tsum_eq_single (g z) fun v hv => ind_neg fun k => hv (by simp [k]), ind_pos (by rw [← e]; simp), mul_one,
          ← mean_ind_eq]
        exact congrArg _ (funext fun v => ind_congr ⟨fun k => by simp [← k], fun k => k ▸ e⟩)
      · rw [(mean_ind_eq_zero ..).2 fun v _ k => e (by simp [← k]),
          ENNReal.tsum_eq_zero.2 fun v => ind_neg fun k => e (by simp [k]), mul_zero]
    rw [← mean_ind_eq, redraw ν (h z hz)]
    rw [funext one, mean_mul, funext fun v => (mean_ind_eq (drawOn ν l) (update w z v)).symm]
    simp only [mean, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm
/-- A bound on all tables that are fresh at finitely many points holds on random oracles. -/
theorem random_wins {m : Z → Bool} (fin : {z | m z}.Finite) {p : Prog Z V α} {win : Table V → α → Prop} {check : α → Prog Z V Prop}
    (hc : ∀ g y, True ∈ (fixed g (check y)).support → win g y) {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ τ, Fresh τ id update ν m → wins τ id p win ≤ c) : (Env.random ν).Pr (p >>= check) ≤ c := by
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  rw [← mean_ind_true]
  refine random_le ν _ _ (fun _ => fin.toFinset.toList) fun l => ?_
  by_cases e : ∀ z ∈ fin.toFinset.toList, z ∈ l
  · have := h _ (fresh_drawOn ν fun z hz => e z (by simpa using hz))
    rw [wins, ← ENNReal.ofReal_le_ofReal_iff h0, ENNReal.ofReal_toReal (mean_ne_top _ fun _ => mean_ind_le_one ..)] at this
    refine le_trans (mean_mono _ fun g _ => ?_) this
    rw [fixed_bind, mean_bind]
    refine mean_mono _ fun y _ => mean_le _ fun b hb => ?_
    rw [← ind_and]
    exact ind_mono fun k => hc g y (eq_true k.1 ▸ hb)
  · simp only [ind_neg e, mul_zero, mean_const, zero_le]
/-- The side world, run inside the program. -/
def absorb (E : Env I RI) : Nizk.World RI V α → E.σ → Prog Z V α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => absorb E (k b) s
  | .ask (.inl x) k, s => .draw (E.answer x s) fun r => absorb E (k r.1) r.2
  | .ask (.inr z) k, s => .ask z fun v => absorb E (k v) s
variable (E : Env I RI)
theorem absorb_own (p : Prog Z V α) (s) : absorb E (Nizk.own p) s = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem absorb_bind (p : Nizk.World RI V α) (f : α → Prog Z V β) (s) :
    absorb E (p >>= fun y => Nizk.own (f y)) s = absorb E p s >>= f := by
  induction p generalizing s with
  | ret a => exact absorb_own E _ s
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => cases x; exacts [congrArg _ (funext fun r => ih _ _), congrArg _ (funext fun r => ih _ _)]
theorem absorb_calls {o : Z → Bool} {p : Nizk.World RI V α} {h} (c : Law.Calls (Sum.elim (fun _ => false) o) p h) (s) :
    Law.Calls o (absorb E p s) h := by
  induction p generalizing s h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) s
  | ask x k ih => cases x; exacts [fun r _ => ih _ (c.2 _) _, ⟨c.1, fun v => ih v (c.2 v) s⟩]
theorem rom_law (p : Nizk.World RI V α) : (Nizk.rom E ν).law p = (Env.random ν).law (.draw E.start (absorb E p)) := by
  have one (s T) : (lawWith (Nizk.rom E ν).answer p (s, T)).map Prod.fst =
      (lawWith (Env.random ν).answer (absorb E p s) T).map Prod.fst := by
    induction p generalizing s T with
    | ret a => simp only [lawWith, absorb, PMF.pure_map]
    | draw p k ih => simp only [lawWith, absorb, PMF.map_bind, ih]
    | ask x k ih =>
      cases x <;> simp only [lawWith, absorb, Nizk.rom, PMF.map_bind, PMF.bind_map] <;>
        exact congrArg _ (funext fun r => ih r.1 _ _)
  simp only [Env.law, lawWith]
  refine (PMF.bind_map ..).trans ((congrArg _ (funext fun s => one s _)).trans (Eq.symm ?_))
  exact (PMF.pure_bind (α := (Env.random ν).σ) (fun _ => none) _).trans (PMF.map_bind ..)
/-- The classical form, from a bound for counted programs. -/
theorem rom_wins {o : Z → Bool} {check : α → Prog Z V Prop} {c : ℝ} {h : ℕ}
    (H : ∀ p, Counted Qrom.all o 0 0 0 h p → (Env.random ν).Pr (p >>= check) ≤ c) {p : Nizk.World RI V α}
    (cp : Law.Calls (Sum.elim (fun _ => false) o) p h) : (Nizk.rom E ν).Pr (p >>= fun y => Nizk.own (check y)) ≤ c := by
  have := H (.draw E.start (absorb E p)) ((closed _ _ _ _ _ _).1 h fun s _ => absorb_calls E cp s)
  rw [Env.Pr, rom_law, funext (absorb_bind E p check)]
  exact this
end Vrf.Vole.Count
