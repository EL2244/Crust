import Vrf.Qrom.Plant
import Vrf.Math.SteadyLaws
import Vrf.Core.Statement.Scheme
/-! # The search bound for a game that a shorter check decides -/
noncomputable section
namespace Vrf.Lattice.UniqueProof
open Classical Common Common.Hop Qrom
variable {Z α β : Type} {V : Z → Type}

theorem fixed_logged (g : Table V) {p : Prog Z V α} (h : NoDraw p) :
    fixed g (logged p) = .pure (eval g p, (asked g p).reverse) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih => rw [logged, fixed, Math.fx_map, ih _ (h _), PMF.pure_map]; simp [asked]
theorem leaves_fixed (g : Table V) {p : Prog Z V α} {Q : α → Prop} (h : Leaves Q p) : ∀ a ∈ (fixed g p).support, Q a := by
  induction p with
  | ret a => intro b hb; obtain rfl : b = a := by simpa [fixed] using hb
             exact h
  | draw p k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
theorem noDraw_anyOf {l : List α} {f : α → Prog Z V Prop} (h : ∀ a, NoDraw (f a)) : NoDraw (Core.anyOf l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem eval_anyOf (g : Table V) (l : List α) (f : α → Prog Z V Prop) : eval g (Core.anyOf l f) ↔ ∃ a ∈ l, eval g (f a) := by
  induction l with
  | nil => simp [Core.anyOf]
  | cons a l ih => simp only [Core.anyOf, List.foldr_cons, eval_bind, eval_pure] at ih ⊢; rw [ih]; simp
theorem asked_anyOf (g : Table V) {l : List α} {f : α → Prog Z V Prop} {a z} (ha : a ∈ l) (hz : z ∈ asked g (f a)) :
    z ∈ asked g (Core.anyOf l f) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [Core.anyOf, List.foldr_cons, asked_bind, asked_pure, List.nil_append, List.mem_append] at ih ⊢
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [.inr hz, .inl (ih ha)]
theorem calls_anyOf {o} {l : List α} {f : α → Prog Z V Prop} {n} (h : ∀ a, (f a).Calls o n) :
    (Core.anyOf l f).Calls o (n * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact (h a).bind_le (fun _ => ih.bind fun _ => .pure _ 0) (by simp [mul_add, add_comm])
/-- Fewer calls may count. -/
theorem counted_mark {p : Prog Z V α} {j q d h} (c : Counted all all j q d h p) (o : Z → Bool) : Counted all o j q d h p := by
  have := ((closed _ _ _ p _ _).2 j q d h c).2.2.2 Z V call all o 1 fun x => ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩
  rwa [via_self, mul_one, one_mul] at this

/-- The game is won only if the check of one of `l` items passes, and a check passes only if it calls a lucky point. -/
theorem search [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} {lucky o} {ε : ℝ} (h0 : 0 ≤ ε) (rare : Rare ν o lucky ε)
    {p : Prog Z V α} {j q d h n l} (cp : Counted all o j q d h p) (game : α → Prog Z V Prop) (items : α → List β)
    (check : β → Prog Z V Prop) (plain : ∀ c, NoDraw (check c)) (calls : ∀ c, (check c).Calls o n)
    (found : ∀ g c, eval g (check c) → ∃ z ∈ asked g (check c), lucky g z)
    (wins : ∀ g, ∀ y ∈ (fixed g p).support, True ∈ (fixed g (game y)).support →
      ∃ c ∈ (items y).take l, eval g (check c)) :
    (Env.random ν).Pr (p >>= game) ≤ Core.work (j * q) d (h + n * l) * ε := by
  have := Qrom.lucky Z α V ν lucky p (fun y => Core.anyOf ((items y).take l) check) o j q d h (n * l) ε h0 rare cp
    (fun y => ((calls_anyOf calls).mono (Nat.mul_le_mul_left _ (List.length_take_le ..))).law) fun g _ y _ r hr h1 => by
      rw [fixed_logged g (noDraw_anyOf plain), PMF.support_pure] at hr
      subst hr
      obtain ⟨c, hc, e⟩ := (eval_anyOf ..).1 h1
      obtain ⟨z, hz, lz⟩ := found g c e
      exact ⟨z, List.mem_reverse.2 (asked_anyOf g hc hz), lz⟩
  rw [Nat.cast_mul] at this
  refine le_trans ?_ this
  refine ((Math.steady_random ν).le (a := 1) (c := 0) fun g => ?_).trans_eq (by rw [zero_add, one_mul])
  rw [zero_add, one_mul, Math.pr_fixed, Math.pr_fixed, Math.fx_bind, Math.fx_bind, mean_bind, mean_bind]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ ind_le_one) (mean_mono _ fun y hy => ?_)
  by_cases e : True ∈ (fixed g (game y)).support
  · rw [fixed_eval g (noDraw_anyOf plain), mean_pure, ind_pos ((eval_anyOf ..).2 (wins g y hy e))]
    exact mean_le_one _ ind_le_one
  · rw [mean_ind_true, (PMF.apply_eq_zero_iff _ _).2 e]; exact zero_le
end Vrf.Lattice.UniqueProof
