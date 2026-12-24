import Vrf.Math.Late.Proof.Until
import Vrf.Qrom.Hide
import Vrf.Math.Tables
/-! # The engine -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_map fixed_call fixed_sample fixed_leaves)
variable {Q K α σ Ω : Type} {R : Q → Type} {C : K → Type}

theorem fixed_serve (c : Table C) (k : (x : Q) → σ → Prog K C (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed c (p.serve k s) = lawWith (fun x t => fixed c (k x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d f ih => exact congrArg d.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_seq c _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))

/-- Oracle calls are answered by a function of the state, and messages by a kernel. -/
def host (a : Q → Bool) (ans : (x : Q) → σ → R x) (step : (x : Q) → σ → PMF (R x × σ)) (x : Q) (t : σ) : PMF (R x × σ) :=
  if a x then .pure (ans x t, t) else step x t

/-- The hiding lemma for a draw ω at the start, on which answers, kernels and the event depend. -/
theorem coreBoth (μ : PMF Ω) (s : σ) (early late : Ω → (x : Q) → σ → R x) (step : Ω → (x : Q) → σ → PMF (R x × σ))
    {a o : Q → Bool} (p : Prog Q R α) (out : Ω → α → σ → Prop) {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (free : ∀ ω x t, a x → ¬ o x → early ω x t = late ω x t)
    (rare : ∀ P : Prog Q R Q, mean μ (fun ω => mean (lawWith (host a (late ω) (step ω)) P s) fun r =>
      ind (a r.1 ∧ o r.1 ∧ early ω r.1 r.2 ≠ late ω r.1 r.2)) ≤ .ofReal ε) (cnt : Counted a o j q d h p) :
    let P := (mean μ fun ω => mean (lawWith (host a (early ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal
    let P' := (mean μ fun ω => mean (lawWith (host a (late ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal
    Quantum.Textbook.Close P P' (2 * √(j * q * d * ε)) (h * ε) ∧ |P - P'| ≤ √(Core.work (j * q) d h * ε) := by
  let G : Games R (fun _ : Empty => Unit) := ⟨Ω × σ, .draw μ fun ω => .ret (ω, s), fun b x u =>
    if a x then .ret ((cond b early late) u.1 x u.2, u) else .draw (step u.1 x u.2) fun r => .ret (r.1, u.1, r.2),
    fun u x => .ret (a x ∧ early u.1 x u.2 ≠ late u.1 x u.2)⟩
  have run (b ω) {β : Type} (P : Prog Q R β) (φ : β × Ω × σ → ℝ≥0∞) : mean (fixed (fun _ => ()) (P.serve (G.host b) (ω, s))) φ =
      mean (lawWith (host a ((cond b early late) ω) (step ω)) P s) fun r => φ (r.1, ω, r.2) := by
    rw [fixed_serve]
    refine (through (ω, ·) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x t _ ψ => ?_) P φ s trivial).symm
    by_cases hx : a x <;> simp [G, host, hx, fixed]
  have pr (f : Ω × σ → Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr (G.start >>= f) =
      (mean μ fun ω => mean (fixed (fun _ => ()) (f (ω, s))) ind).toReal := by
    rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    exact congrArg _ (mean_bind ..)
  have ok : G.Ok a o := by
    refine ⟨fun b x u hx => ⟨.ret ((cond b early late) u.1 x u.2), trivial, if_pos hx⟩, fun _ _ => trivial, fun g x u e => ?_⟩
    by_cases hx : a x
    · have : early u.1 x u.2 = late u.1 x u.2 := e.elim (fun e => free _ _ _ hx e.2) fun e => by
        have e' : (a x ∧ early u.1 x u.2 ≠ late u.1 x u.2) = False :=
          (PMF.mem_support_pure_iff ..).1 (show _ ∈ (PMF.pure False).support from e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
        simpa [hx] using e'
      simp only [G, if_pos hx, cond, this]
    · simp only [G, if_neg hx]
  have hid : G.Hidden .closed a o ε := fun P => by
    refine (pr _).trans_le (ENNReal.toReal_le_of_le_ofReal hε (le_trans (mean_mono _ fun ω _ => ?_) (rare P)))
    refine (mean_fixed_bind ..).trans_le ?_
    refine le_trans (mean_mono _ fun r _ => ?_) ((mean_watch G a _ P ((ω, s), False)
      fun r => ind (a r.1 ∧ o r.1 ∧ early r.2.1 r.1 r.2.2 ≠ late r.2.1 r.1 r.2.2)).trans (run false ω P _)).le
    exact (mean_pure ..).trans_le (ind_mono fun e => ⟨e.1, e.2.1, e.2.2.2.2⟩)
  have ev : G.event .closed a p = 0 := by
    refine (pr _).trans ?_
    rw [mean_congr (g' := fun _ => 0) _ fun ω _ => ?_, mean_const, ENNReal.toReal_zero]
    refine (mean_fixed_bind ..).trans (nonpos_iff_eq_zero.1 (mean_le _ fun r hr => ?_))
    rw [fixed_serve] at hr
    refine (mean_pure ..).trans_le (ind_neg (lawWith_inv (Inv := fun u => ¬ u.2) (fun x u i r hr => ?_) p id r hr)).le
    by_cases hx : a x
    · simp [Games.watch, G, hx] at hr; simp [hr, i]
    · simp [Games.watch, G, hx] at hr; obtain ⟨_, _, -, rfl⟩ := hr; simpa using i
  have ch (b) : G.chance .closed b p (fun y u => .ret (out u.1 y u.2)) =
      (mean μ fun ω => mean (lawWith (host a ((cond b early late) ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal := by
    refine (pr _).trans (congrArg _ (congrArg _ (funext fun ω => (mean_fixed_bind ..).trans ?_)))
    simp only [mean_fixed_ret, run]
  have := hide Q Empty α R _ G .closed p (fun y u => .ret (out u.1 y u.2)) a o j q d h ε hε
    (stillTabled _ _ _ _ fun x => x.elim) ok hid cnt
  rwa [ch, ch, ev, add_zero, add_zero] at this
/-- The smaller of the two forms. -/
def cost (j q d h : ℕ) (ε : ℝ) : ℝ := min √(Core.work (j * q) d h * ε) (h * ε + 2 * √(j * q * d * ε))
theorem cost_le {j q d h : ℕ} {ε : ℝ} : cost j q d h ε ≤ √(Core.work (j * q) d h * ε) := min_le_left ..
theorem cost_nonneg {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ cost j q d h ε := le_min (Real.sqrt_nonneg _) (by positivity)
theorem coreCost (μ : PMF Ω) (s : σ) (early late : Ω → (x : Q) → σ → R x) (step : Ω → (x : Q) → σ → PMF (R x × σ))
    {a o : Q → Bool} (p : Prog Q R α) (out : Ω → α → σ → Prop) {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (free : ∀ ω x t, a x → ¬ o x → early ω x t = late ω x t)
    (rare : ∀ P : Prog Q R Q, mean μ (fun ω => mean (lawWith (host a (late ω) (step ω)) P s) fun r =>
      ind (a r.1 ∧ o r.1 ∧ early ω r.1 r.2 ≠ late ω r.1 r.2)) ≤ .ofReal ε) (cnt : Counted a o j q d h p) :
    |(mean μ fun ω => mean (lawWith (host a (early ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal -
      (mean μ fun ω => mean (lawWith (host a (late ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal| ≤ cost j q d h ε :=
  let c := coreBoth μ s early late step p out hε free rare cnt; le_min c.2 (c.1.1.trans_eq (add_comm ..))
theorem core' (μ : PMF Ω) (s : σ) (early late : Ω → (x : Q) → σ → R x) (step : Ω → (x : Q) → σ → PMF (R x × σ))
    {a o : Q → Bool} (p : Prog Q R α) (out : Ω → α → σ → Prop) {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (free : ∀ ω x t, a x → ¬ o x → early ω x t = late ω x t)
    (rare : ∀ P : Prog Q R Q, mean μ (fun ω => mean (lawWith (host a (late ω) (step ω)) P s) fun r =>
      ind (a r.1 ∧ o r.1 ∧ early ω r.1 r.2 ≠ late ω r.1 r.2)) ≤ .ofReal ε) (cnt : Counted a o j q d h p) :
    |(mean μ fun ω => mean (lawWith (host a (early ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal -
      (mean μ fun ω => mean (lawWith (host a (late ω) (step ω)) p s) fun r => ind (out ω r.1 r.2)).toReal| ≤
      √(Core.work (j * q) d h * ε) :=
  (coreBoth μ s early late step p out hε free rare cnt).2

theorem core (μ : PMF Ω) (s : σ) (early late : Ω → (x : Q) → σ → R x) (step : Ω → (x : Q) → σ → PMF (R x × σ))
    {a o : Q → Bool} (p : Prog Q R α) (out : α → σ → Prop) {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (free : ∀ ω x t, a x → ¬ o x → early ω x t = late ω x t)
    (rare : ∀ P : Prog Q R Q, mean μ (fun ω => mean (lawWith (host a (late ω) (step ω)) P s) fun r =>
      ind (a r.1 ∧ o r.1 ∧ early ω r.1 r.2 ≠ late ω r.1 r.2)) ≤ .ofReal ε) (cnt : Counted a o j q d h p) :
    |(mean μ fun ω => mean (lawWith (host a (early ω) (step ω)) p s) fun r => ind (out r.1 r.2)).toReal -
      (mean μ fun ω => mean (lawWith (host a (late ω) (step ω)) p s) fun r => ind (out r.1 r.2)).toReal| ≤
      √(Core.work (j * q) d h * ε) :=
  core' μ s early late step p (fun _ => out) hε free rare cnt

variable (ν : (k : K) → PMF (C k))
/-- The host of random oracles, with its state as a table of the open cells. -/
def rand (k : K) (T : Over C) : PMF (C k × Over C) := (Env.random ν).answer k T
variable [Fintype K]
/-- Cells drawn at the start, or at the first call with the rest drawn at the end. -/
theorem eager_lazy (p : Prog K C α) (T : Over C) (φ : α → Table C → ℝ≥0∞) :
    mean (pi ν) (fun c => mean (fixed (fill T c) p) fun y => φ y (fill T c)) =
      mean (lawWith (rand ν) p T) fun r => mean (pi ν) fun c => φ r.1 (fill r.2 c) := by
  induction p generalizing T with
  | ret a => simp [fixed, lawWith_ret]
  | draw d k ih => simp only [fixed, lawWith_draw, mean_bind, ← ih]; exact mean_comm _ _ _
  | ask z k ih =>
    cases hT : T z with
    | some v => simp only [fixed, lawWith_ask, rand, Env.random, hT, PMF.pure_bind, fill, Option.getD_some]; exact ih v T
    | none =>
      simp only [fixed, lawWith_ask, rand, Env.random, hT, mean_bind, mean_map]
      rw [Tape.pi_update ν z]
      refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun g => ?_)) (ih v _))
      have e : fill T (update g z v) = fill (update T z (some v)) g := by
        funext y
        by_cases e : y = z
        · subst e; simp [fill, hT]
        · simp [fill, update_of_ne e]
      rw [e, show fill (update T z (some v)) g z = v by simp [fill]]

/-- A host that reads cells, with the cells drawn at the start or when they are read. -/
theorem eager_host (k : (x : Q) → σ → Prog K C (R x × σ)) (p : Prog Q R α) (s : σ) (φ : α × σ → Table C → ℝ≥0∞) :
    mean (pi ν) (fun c => mean (lawWith (fun x t => fixed c (k x t)) p s) fun y => φ y c) =
      mean (lawWith (under (rand ν) k) p (s, fun _ => none)) fun r =>
        mean (pi ν) fun c => φ (r.1, r.2.1) (fill r.2.2 c) := by
  have := eager_lazy ν (p.serve k s) (fun _ => none) φ
  rw [mean_lawWith_serve] at this
  simpa only [fixed_serve, show ∀ c : Table C, fill (fun _ => none) c = c from fun _ => rfl] using this

variable (Γ : Game R C) (a : Q → Bool)
theorem Game.late_eq (p : Prog Q R α) (φ : α × Γ.τ → Table C → ℝ≥0∞) :
    mean (pi ν) (fun c => mean (lawWith (host a Γ.late fun x t => fixed c (Γ.step x t)) p Γ.start) fun y => φ y c) =
      mean (Γ.second a ν p) fun r => mean (pi ν) fun c => φ (r.1, r.2.1) (fill r.2.2 c) := by
  have := eager_host ν (fun x t => if a x then pure (Γ.late x t, t) else Γ.step x t) p Γ.start φ
  have e (c : Table C) : (fun x t => fixed c (if a x then pure (Γ.late x t, t) else Γ.step x t)) =
      host a Γ.late fun x t => fixed c (Γ.step x t) := by
    funext x t; unfold host; split_ifs <;> rfl
  have e' : lawWith (under (rand ν) fun x t => if a x then pure (Γ.late x t, t) else Γ.step x t) p (Γ.start, fun _ => none) =
      Γ.second a ν p := by
    unfold Game.second; congr 1; funext x u; simp only [under]; split_ifs
    · exact PMF.pure_map ..
    · rfl
  simpa only [e, e'] using this
theorem Game.second_inv {o ε} (ok : Γ.Ok a o ν ε) (p : Prog Q R α) : ∀ r ∈ (Γ.second a ν p).support, Γ.Inv r.2.1 r.2.2 :=
  lawWith_inv (Inv := fun u : Γ.τ × Over C => Γ.Inv u.1 u.2) (fun x u i r hr => by
    split_ifs at hr with hx
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact i
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ok.keeps x _ _ hx i y hy) p ok.start

theorem engineCost {o : Q → Bool} (p : Prog Q R α) (out : α → Γ.τ → Prop) {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ok : Γ.Ok a o ν ε)
    (cnt : Counted a o j q d h p) : |(mean (Γ.first a ν p) fun r => ind (out r.1 r.2 ∧ ¬ Γ.bad r.2)).toReal -
      (mean (Γ.second a ν p) fun r => ind (out r.1 r.2.1 ∧ ¬ Γ.bad r.2.1)).toReal| ≤ cost j q d h ε := by
  have := coreCost (pi ν) Γ.start (fun c x t => if Γ.bad t then Γ.late x t else Γ.early x t c) (fun _ => Γ.late)
    (fun c x t => fixed c (Γ.step x t)) p (fun _ y t => out y t ∧ ¬ Γ.bad t) hε
    (fun c x t hx ho => by rw [ok.free x t c hx ho, ite_self]) (fun P => ?_) cnt
  · convert this using 3
    · rw [Game.first, mean_bind]
      refine congrArg _ (congrArg _ (funext fun c => ?_))
      have one (e e' : (x : Q) → Γ.τ → R x) (same : ∀ x t, ¬ Γ.bad t → e x t = e' x t) :
          mean (lawWith (host a e fun x t => fixed c (Γ.step x t)) p Γ.start) (fun r => ind (out r.1 r.2 ∧ ¬ Γ.bad r.2)) ≤
          mean (lawWith (host a e' fun x t => fixed c (Γ.step x t)) p Γ.start) fun r => ind (out r.1 r.2 ∧ ¬ Γ.bad r.2) := by
        refine le_trans (mean_mono _ fun r _ => ?_) (below id (Inv := fun _ => True) (bad := Γ.bad)
          (fun x t _ r hr => ⟨trivial, fun b => ?_⟩) (fun x t _ b ψ => ?_) p _ _ trivial)
        · rw [← ind_and]; exact ind_mono fun e => ⟨e, e.2⟩
        · unfold host at hr; split_ifs at hr with hx
          · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact b
          · exact fixed_leaves c (ok.stays x t hx b) r hr
        · unfold host; rw [same x t b]
          exact mean_mono _ fun r _ => mul_le_of_le_one_right' (ind_le_one _)
      exact le_antisymm (one _ _ fun x t b => (if_neg b).symm) (one _ _ fun x t b => if_neg b)
    · rw [Γ.late_eq ν a p fun r _ => ind (out r.1 r.2 ∧ ¬ Γ.bad r.2)]; simp only [mean_const]
  · rw [Γ.late_eq ν a P fun r c => ind (a r.1 ∧ o r.1 ∧ (if Γ.bad r.2 then Γ.late r.1 r.2 else Γ.early r.1 r.2 c) ≠ Γ.late r.1 r.2)]
    refine mean_le _ fun r hr => ?_
    by_cases e : a r.1 ∧ o r.1 ∧ ¬ Γ.bad r.2.1
    · refine le_trans (mean_ind_mono _ fun c _ e' => ?_) (ok.rare _ _ _ e.1 e.2.1 (Γ.second_inv ν a ok P r hr) e.2.2)
      simpa only [if_neg e.2.2] using e'.2.2
    · exact (mean_le _ fun c _ => (ind_neg fun e' => e ⟨e'.1, e'.2.1, fun b => e'.2.2 (if_pos b)⟩).le).trans zero_le
theorem Proof.engine : Engine := fun _ _ _ _ _ _ Γ a _ ν p out _ _ _ _ _ hε ok cnt => (engineCost ν Γ a p out hε ok cnt).trans cost_le
end Vrf.Late
