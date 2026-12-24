import Vrf.Qrom.Statement.Plant
import Common.Tools.Product
import Common.Tools.Law
/-! # Random oracles on finitely many points are one drawn table -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum Function Common.Subgaussian
open scoped ENNReal
variable {Ω Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

/-- The laws of update, at the classical test of equality that tables use. -/
theorem upd_ne {y z : Z} (h : y ≠ z) (v : V z) (g : Table V) : update g z v y = g y := update_of_ne h ..
theorem upd_self (z : Z) (v : V z) (g : Table V) : update g z v z = v := update_self ..
theorem lawWith_table (tab : Ω → Table V) (p : Prog Z V α) (w : Ω) :
    lawWith (fun x w => .pure (tab w x, w)) p w = (fixed (tab w) p).map (·, w) := by
  induction p with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
theorem law_table (τ : PMF Ω) (tab : Ω → Table V) (p : Prog Z V α) :
    (Core.table τ tab).law p = τ.bind fun w => fixed (tab w) p :=
  congrArg τ.bind (funext fun w => by
    exact (congrArg (PMF.map _) (lawWith_table tab p w)).trans ((PMF.map_comp ..).trans (PMF.map_id _)))
theorem fixed_fixSide (g : Table V) (g' : Table V') (p : Prog (Z ⊕ Z') (Two V V') α) :
    fixed g (fixSide g' p) = fixed (fun | .inl z => g z | .inr z => g' z) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => rcases x with x | x <;> exact ih _
theorem lawWith_beside {E : Env Z V} (τ : PMF Ω) (tab : Ω → Table V') (p : Prog (Z ⊕ Z') (Two V V') α) (s : E.σ) (w : Ω) :
    lawWith (Core.beside E (Core.table τ tab)).answer p (s, w) =
      (lawWith E.answer (fixSide (tab w) p) s).map fun r => (r.1, r.2, w) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, fixSide, PMF.pure_map]; rfl
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | x
    · refine (PMF.bind_map ..).trans (.trans ?_ (PMF.map_bind ..).symm)
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · refine (PMF.bind_map ..).trans ((PMF.pure_bind ..).trans ?_)
      exact ih _ s
/-- Beside a drawn table, the draw may come first. -/
theorem law_beside (E : Env Z V) (τ : PMF Ω) (tab : Ω → Table V') (p : Prog (Z ⊕ Z') (Two V V') α) :
    (Core.beside E (Core.table τ tab)).law p = τ.bind fun w => E.law (fixSide (tab w) p) := by
  refine .trans ?_ (PMF.bind_comm E.start τ fun s w => (lawWith E.answer (fixSide (tab w) p) s).map Prod.fst)
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun s => (PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_))))
  exact (congrArg (PMF.map _) (lawWith_beside τ tab p s w)).trans (PMF.map_comp ..)

variable [Fintype Z]
theorem pi_at (P : (z : Z) → PMF (V z)) (g : Table V) (z : Z) :
    pi P g = P z (g z) * ∏ k ∈ Finset.univ.erase z, P k (g k) :=
  (Finset.mul_prod_erase _ (fun k => P k (g k)) (Finset.mem_univ z)).symm
theorem pi_draw (P : (z : Z) → PMF (V z)) (z : Z) : pi P = (P z).bind fun v => pi (update P z (.pure v)) := by
  ext g
  rw [PMF.bind_apply, tsum_eq_single (g z) fun v hv => by rw [pi_at _ g z]; simp [PMF.pure_apply, hv.symm], pi_at _ g z,
    pi_at _ g z, update_self, PMF.pure_apply_self, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)])
theorem pi_sure {P : (z : Z) → PMF (V z)} {z v} (e : P z = .pure v) {g} (hg : g ∈ (pi P).support) : g z = v := by
  by_contra n
  exact hg (by rw [pi_at _ g z, e, PMF.pure_apply_of_ne _ _ n, zero_mul])
theorem pi_fresh (ν : (z : Z) → PMF (V z)) (g : Table V) (z : Z) : pi ν g = ν z (g z) * ∑' v, pi ν (update g z v) := by
  have e (v) : pi ν (update g z v) = ν z v * ∏ k ∈ Finset.univ.erase z, ν k (g k) := by
    rw [pi_at _ _ z, update_self]
    exact congrArg _ (Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)])
  simp only [e]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, pi_at]
theorem lazy_pi (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    lazy ν p T = (pi fun z => (T z).elim (ν z) .pure).bind fun g => fixed g p := by
  induction p generalizing T with
  | ret a => exact (PMF.bind_const ..).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b T)).trans (PMF.bind_comm ..)
  | ask z k ih =>
    have known (T : Tab V) (v) (e : T z = some v) :
        lazy ν (k v) T = (pi fun z => (T z).elim (ν z) .pure).bind fun g => fixed g (.ask z k) :=
      (ih v T).trans (bind_congr_support _ fun g hg => by rw [fixed, pi_sure (z := z) (v := v) (by rw [e]; rfl) hg])
    rw [lazy]
    rcases e : T z with _ | v
    · rw [pi_draw _ z, PMF.bind_bind, e]
      refine congrArg (ν z).bind (funext fun v => (known (update T z (some v)) v (update_self ..)).trans ?_)
      congr 2; funext y
      by_cases h : y = z
      · subst h; simp
      · simp [update_of_ne h]
    · exact known T v e
theorem law_random_pi (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) : (Env.random ν).law p = (pi ν).bind fun g => fixed g p :=
  (Env.law_random ν p).trans (lazy_pi ν p _)
theorem randomTable : RandomTable := by
  intro Z _ V ν
  refine ⟨pi ν, fun _ => rfl, ⟨fun _ _ _ _ => rfl, fun w z v _ => by simp, fun w z _ => pi_fresh ν w z⟩,
    fun α p => (law_random_pi ν p).trans (law_table _ id p).symm, fun Ω Z' V' τ' tab ν' hν => ?_⟩
  intro τ₂ both
  refine ⟨⟨?_, ?_, ?_⟩, fun α p => ?_⟩
  · rintro ⟨g, w⟩ (z | z) v hz
    · funext y
      rcases y with y | y
      · by_cases h : y = z
        · subst h; simp [both]
        · rw [upd_ne fun e => h (Sum.inl_injective e)]; exact update_of_ne h ..
      · rw [upd_ne Sum.inr_ne_inl]
    · exact absurd hz (by simp)
  · rintro ⟨g, w⟩ (z | z) v hz
    · exact Prod.ext (by simp [both]) rfl
    · rfl
  · have e (g w) : τ₂ (g, w) = pi ν g * τ' w := by
      rw [PMF.bind_apply, tsum_eq_single g fun g' h => by simp [PMF.map_apply, h.symm], PMF.map_apply,
        tsum_eq_single w fun w' h => by simp [h.symm], if_pos rfl]
    rintro ⟨g, w⟩ (z | z) hz
    · show τ₂ (g, w) = ν' (.inl z) (g z) * ∑' v : V z, τ₂ (update g z v, w)
      simp only [e]
      rw [hν, ENNReal.tsum_mul_right, ← mul_assoc, ← pi_fresh]
    · exact absurd hz (by simp)
  · rw [law_beside, law_table]
    simp only [law_random_pi, fixed_fixSide, τ₂, PMF.bind_bind, PMF.bind_map]
    exact PMF.bind_comm ..
end Vrf.Qrom
