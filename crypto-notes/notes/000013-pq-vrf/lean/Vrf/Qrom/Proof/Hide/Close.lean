import Vrf.Qrom.Proof.Hide.Unread
import Vrf.Qrom.Proof.Counted.Budgets
import Common.Tools.StatDist
import Vrf.Qrom.Proof.Plant.Tables
/-! # Close samples, from hiding

Each point gets two cells below: a common sample, and an extra value that is absent with chance 1 - ε. The first game
answers by the extra value if there is one, and the second never reads it. -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}
namespace Close

abbrev Low (V : Z → Type) : Z ⊕ Z → Type := Two V fun z => Option (V z)
def low (μ : (z : Z) → PMF (V z)) (ρ : (z : Z) → PMF (Option (V z))) : (y : Z ⊕ Z) → PMF (Low V y)
  | .inl z => μ z
  | .inr z => ρ z
/-- The answer at z, which reads the extra cell where b says so. -/
def read (b : Z → Bool) (z : Z) : Prog (Z ⊕ Z) (Low V) (V z) :=
  .ask (.inl z) fun c => if b z then .ask (.inr z) fun e => .ret (Option.getD e c) else .ret c
def Rel (b : Z → Bool) (U : Tab (Low V)) (T : Tab V) : Prop := ∀ z, (T z = none ∧ U (.inl z) = none ∧ U (.inr z) = none) ∨
  ∃ c, U (.inl z) = some c ∧ if b z then ∃ e, U (.inr z) = some e ∧ T z = some (Option.getD e c) else T z = some c
theorem lazy_some {ν : (z : Z) → PMF (V z)} {T : Tab V} {z v} (e : T z = some v) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) T = lazy ν (k v) T := by rw [lazy, e]
theorem lazy_none {ν : (z : Z) → PMF (V z)} {T : Tab V} {z} (e : T z = none) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by rw [lazy, e]
theorem merge {ν μ : (z : Z) → PMF (V z)} {ρ : (z : Z) → PMF (Option (V z))} {b : Z → Bool}
    (law : ∀ z, ν z = if b z then (μ z).bind fun c => (ρ z).map (·.getD c) else μ z) (p : Prog Z V α) {U T} (r : Rel b U T) :
    lazy (low μ ρ) (p.via (read b)) U = lazy ν p T := by
  induction p generalizing U T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun c => ih c r)
  | ask z k ih =>
    have hl := law z
    cases hb : b z
    · have e : (Prog.ask z k).via (read b) = .ask (.inl z) fun c => (k c).via (read b) := by
        simp only [Prog.via, read, hb]; rfl
      rw [e]
      rcases r z with ⟨h, h1, h2⟩ | ⟨c, h1, h⟩
      · rw [lazy_none h, lazy_none h1, hl, if_neg (by simp [hb])]
        refine congrArg (μ z).bind (funext fun c => ih c fun y => ?_)
        by_cases hy : y = z
        · subst hy; exact .inr ⟨c, upd_self .., by simp [hb]⟩
        · simpa [upd_ne, hy] using r y
      · rw [lazy_some ((if_neg (by simp [hb])).mp h), lazy_some h1]
        exact ih c r
    · have e : (Prog.ask z k).via (read b) = .ask (.inl z) fun c => .ask (.inr z) fun e => (k (Option.getD e c)).via (read b) := by
        simp only [Prog.via, read, hb]; rfl
      rw [e]
      rcases r z with ⟨h, h1, h2⟩ | ⟨c, h1, h⟩
      · rw [lazy_none h, lazy_none h1, hl, if_pos hb, PMF.bind_bind]
        refine congrArg (μ z).bind (funext fun c => ?_)
        rw [lazy_none ((upd_ne Sum.inr_ne_inl ..).trans h2), PMF.bind_map]
        refine congrArg (ρ z).bind (funext fun e => ih _ fun y => ?_)
        by_cases hy : y = z
        · subst hy
          exact .inr ⟨c, (upd_ne Sum.inl_ne_inr ..).trans (upd_self ..), (if_pos hb).mpr ⟨e, upd_self .., upd_self ..⟩⟩
        · simpa [upd_ne, hy] using r y
      · obtain ⟨e, h2, h⟩ := (if_pos hb).mp h
        rw [lazy_some h, lazy_some h1, lazy_some h2]
        exact ih _ r

/-- What is left of ν over the share t of μ. -/
def extra {β : Type} (ν μ : PMF β) (t : ℝ≥0∞) (h : ∀ v, t * μ v ≤ ν v) : PMF (Option β) :=
  ⟨fun e => e.elim t fun v => ν v - t * μ v, ENNReal.summable.hasSum_iff.2 (by
    have s : ∑' v, t * μ v = t := by rw [ENNReal.tsum_mul_left, μ.tsum_coe, mul_one]
    rw [← (Equiv.optionEquivSumPUnit.{0} β).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, Option.elim, tsum_fintype,
      Fintype.sum_unique]
    rw [← ν.tsum_coe, ← tsum_congr fun v => tsub_add_cancel_of_le (h v), ENNReal.tsum_add, s])⟩
theorem extra_law {β : Type} (ν μ : PMF β) (t : ℝ≥0∞) (h : ∀ v, t * μ v ≤ ν v) :
    (μ.bind fun c => (extra ν μ t h).map (·.getD c)) = ν := by
  ext v
  have e (c) : (extra ν μ t h).map (·.getD c) v = (ν v - t * μ v) + if c = v then t else 0 := by
    rw [PMF.map_apply, ← (Equiv.optionEquivSumPUnit.{0} β).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable,
      tsum_eq_single v fun w hw => by simp [hw.symm]]
    simp [eq_comm]; rfl
  simp only [PMF.bind_apply, e, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [tsum_eq_single v fun w hw => by simp [hw], if_pos rfl, mul_comm (μ v) t, tsub_add_cancel_of_le (h v)]

def games (V : Z → Type) (o : Z → Bool) : Games V (Low V) :=
  ⟨Unit, pure (), fun b z s => (·, s) <$> read (fun z => b && o z) z, fun _ z => .ask (.inr z) fun e => .ret (e ≠ none)⟩
theorem ok (o : Z → Bool) : (games V o).Ok all o := by
  refine ⟨fun b z s _ => ⟨_, fun c => ?_, rfl⟩, fun _ _ _ => trivial, fun g z s u => ?_⟩
  · beta_reduce; split
    · exact fun _ => trivial
    · trivial
  · cases hz : o z
    · simp only [games, read, hz, Bool.and_false]
    · have e : g (.inr z) = none := by
        by_contra n
        have : PMF.pure (g (.inr z) ≠ none) = PMF.pure False := u.resolve_left (by simp [hz])
        have m : (g (.inr z) ≠ none) ∈ (PMF.pure False).support := this ▸ (PMF.mem_support_pure_iff _ _).2 rfl
        exact cast ((PMF.mem_support_pure_iff _ _).1 m) n
      simp only [games, read, hz, Bool.and_true, if_true]
      exact congrArg (fun e => PMF.pure (Option.getD e (g (.inl z)), s)) e
theorem chance (E) (o : Z → Bool) (b) (p : Prog Z V Prop) :
    (games V o).chance E b p (fun r _ => pure r) = E.Pr (p.via (read fun z => b && o z)) := by
  refine congrArg E.Pr ((congrArg (Prog.bind · fun r : Prop × Unit => .ret r.1) (serve_still (read fun z => b && o z) p ())).trans ?_)
  exact (Law.map_bind ..).trans (bind_ret _)
end Close

/-- With no message there is no event. -/
theorem event_all {Q : Type} {R : Q → Type} (G : Games R V) (E) (p : Prog Q R α) : G.event E all p = 0 := by
  have never (s) : Leaves (fun r => ¬ r.2.2) (p.serve (G.watch all) (s, False)) := by
    induction p generalizing s with
    | ret a => exact id
    | draw q k ih => exact fun b => ih b s
    | ask x k ih =>
      have e : G.watch all x (s, False) = (G.host false x s).bind fun r => .ret (r.1, r.2, False ∨ False) := rfl
      rw [Prog.serve, e]
      refine Live.bind_iff.2 (Live.bind_iff.2 (Live.all _ fun r => ?_))
      have := ih r.1 r.2
      rwa [← or_self False] at this
  have : Leaves Not (G.start.bind fun s => (p.serve (G.watch all) (s, False)).bind fun r => .ret r.2.2) :=
    Live.bind_iff.2 (Live.all _ fun s => Live.bind_iff.2 (never s))
  refine le_antisymm (Env.pr_le_ofReal _ le_rfl ((Env.law_true _ _).trans_le (mean_le _ fun s _ => mean_le _ fun r hr => ?_)))
    (Env.pr_nonneg _ _)
  exact (ind_neg (lawWith_leaves this s r hr)).trans_le zero_le

theorem close_share (hide : Hide) (cells : Cells) {ν μ : (z : Z) → PMF (V z)} {p : Prog Z V Prop} {o j q d h} {ε : ℝ}
    (hε : 0 ≤ ε) (c : Counted all o j q d h p) (off : ∀ z, ¬ o z → ν z = μ z) (u : ∀ z v, .ofReal (1 - ε) * μ z v ≤ ν z v) :
    |(Env.random ν).Pr p - (Env.random μ).Pr p| ≤ h * ε + 2 * √(j * q * d * ε) ∧
      |(Env.random ν).Pr p - (Env.random μ).Pr p| ≤ √(Core.work (j * q) d h * ε) := by
  let ρ z := Close.extra (ν z) (μ z) _ (u z)
  have hid : (Close.games V o).Hidden (.random (Close.low μ ρ)) all o ε := by
    refine cells _ _ _ _ _ _ .inr (fun _ _ => False) all o ε hε (fun _ _ _ => trivial) (fun x m => nomatch m)
      (fun y s c x m => by simp at m) (fun _ _ _ _ _ => False.elim) fun g s x _ _ => ?_
    have : mean (ρ x) (fun v => ind (v = none)) + mean (ρ x) (fun v => ind (¬ v = none)) = 1 := mean_ind_add_not ..
    rw [mean_ind_eq] at this
    refine le_trans (le_of_eq (congrArg (mean (ρ x)) (funext fun v => ?_))) (le_trans
      (le_of_eq (ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm ..).trans this))) ?_)
    · rw [← mean_ind_true]
      exact (mean_pure ..).trans (by rw [upd_self])
    · show 1 - ENNReal.ofReal (1 - ε) ≤ _
      rw [tsub_le_iff_right, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  have := (hide _ _ _ _ _ _ _ p (fun r _ => pure r) all o j q d h ε hε (Lifting.tabled_random _ _) (Close.ok o) hid c).imp_left (·.1)
  have none : Close.Rel (V := V) (fun z => true && o z) (fun _ => none) (fun _ => none) ∧
    Close.Rel (V := V) (fun z => false && o z) (fun _ => none) fun _ => none :=
    ⟨fun _ => .inl ⟨rfl, rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
  rw [event_all, add_zero, add_zero, add_comm (2 * _), Close.chance, Close.chance, Env.Pr, Env.Pr, Env.law_random, Env.law_random,
    Close.merge (ν := ν) (fun z => ?_) p none.1, Close.merge (ν := μ) (fun z => by simp) p none.2] at this
  · simpa only [Env.Pr, Env.law_random] using this
  · cases hz : o z
    · simpa using off z (by simp [hz])
    · simpa using (Close.extra_law ..).symm
/-- Laws within distance ε both hold the share 1 - ε of one law. -/
theorem common_part {β : Type} (ν ν' : PMF β) {ε : ℝ} (h : statDist ν ν' ≤ ε) :
    ∃ μ : PMF β, ∀ v, .ofReal (1 - ε) * μ v ≤ ν v ∧ .ofReal (1 - ε) * μ v ≤ ν' v := by
  have s := excess_add_min ν ν'
  have m : ENNReal.ofReal (1 - ε) ≤ ∑' v, min (ν v) (ν' v) := by
    rw [ENNReal.ofReal_sub _ ((statDist_nonneg ..).trans h), ENNReal.ofReal_one, tsub_le_iff_left, ← s]
    exact add_le_add (excess_le_ofReal h) le_rfl
  by_cases z : ∑' v, min (ν v) (ν' v) = 0
  · exact ⟨ν, fun v => by simp [le_zero_iff.1 (m.trans_eq z)]⟩
  have t : ∑' v, min (ν v) (ν' v) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (s ▸ le_add_self)
  refine ⟨.normalize _ z t, fun v => le_min_iff.1 ?_⟩
  rw [PMF.normalize_apply, mul_left_comm]
  exact mul_le_of_le_one_right' ((mul_le_mul_left m _).trans (ENNReal.mul_inv_le_one _))
theorem closeSamples_of (hide : Hide) (cells : Cells) : CloseSamples := by
  intro Z V ν ν' p o j q d h ε hε c off gap
  refine ⟨close_share hide cells hε c off, fun u => ?_⟩
  have pick (z : Z) : ∃ μ : PMF (V z), (∀ v, .ofReal (1 - ε) * μ v ≤ ν z v ∧ .ofReal (1 - ε) * μ v ≤ ν' z v) ∧ (¬ o z → ν z = μ) := by
    by_cases hz : o z
    · exact let ⟨μ, m⟩ := common_part _ _ (u z); ⟨μ, m, fun n => (n hz).elim⟩
    · have (v : V z) : .ofReal (1 - ε) * ν z v ≤ ν z v := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))
      exact ⟨ν z, fun v => ⟨this v, off z hz ▸ this v⟩, fun _ => rfl⟩
  choose μ m e using pick
  have a := close_share hide cells hε c e fun z v => (m z v).1
  have b := close_share hide cells hε c (fun z n => (off z n).symm.trans (e z n)) fun z v => (m z v).2
  have := abs_sub_le ((Env.random ν).Pr p) ((Env.random μ).Pr p) ((Env.random ν').Pr p)
  rw [abs_sub_comm] at b
  simp only [gap]; exact ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
end Vrf.Qrom
