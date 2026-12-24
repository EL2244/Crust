import Vrf.Hash.Bias.Proof.Trees
import Common.Tools.Calls
/-! An owner who tries 1,024 secrets finds an output whose first byte is zero. -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Y A K B ι α Show : Type} [Fintype Y] [Nonempty Y]

theorem pr_point [Fintype A] {_ : DecidableEq A} (a : A) (E : Y → Prop) : pr (unif (A → Y)) (fun f => E (f a)) = pr (unif Y) E := by
  rw [pr_mean, pr_mean, ← mean_unif_congr (Equiv.funUnique Unit Y), ← mean_comp (s := fun _ : Unit => a) fun _ _ _ => rfl]
  rfl
theorem pr_comp [Fintype A] [Fintype B] [DecidableEq A] {_ : DecidableEq B} {s : A → B} (hs : Function.Injective s) (E : (A → Y) → Prop) :
    pr (unif (B → Y)) (fun f => E (f ∘ s)) = pr (unif (A → Y)) E := by rw [pr_mean, pr_mean, mean_comp hs fun f => Common.ind (E f)]
theorem pr_all (t : ℕ) (E : Y → Prop) : pr (unif (Fin t → Y)) (fun f => ∀ i, E (f i)) = pr (unif Y) E ^ t := by
  rw [pr_mean, pr_mean, ← ENNReal.toReal_pow, unif_pi]
  congr 1
  induction t with
  | zero => simp [each_zero]
  | succ t ih =>
    simp only [each_succ, mean_bind', mean_pure', Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, Common.mean_mul, ih,
      mean_mul_const, pow_succ']
theorem pr_not (p : PMF α) (E : α → Prop) : pr p (fun a => ¬ E a) = 1 - pr p E := by
  rw [eq_sub_iff_add_eq', pr_mean, pr_mean, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind_add_not]; rfl
theorem pr_zero : pr (unif Node) (fun y => y 0 = 0) = 1 / 256 := by
  rw [pr_point (Y := Fin 256) 0 (· = 0), pr_eq_value]; simp
theorem seldom : pr (unif (Fin 1024 → Node)) (fun f => ¬ ∃ i, f i 0 = 0) ≤ 1 / 16 := by
  simp only [not_exists]
  rw [pr_all 1024 fun y : Node => ¬ y 0 = 0, pr_not, pr_zero, show 1024 = 128 * 8 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (by norm_num) (show _ ≤ (2 / 3 : ℝ) by norm_num) 8).trans (by norm_num)
theorem misses : pr (unif (Fin 1024 → Node)) (fun f => ¬ ∃ i, f i 0 = 0) ≤ 1 / 4 := seldom.trans (by norm_num)
/-- If good values at some points make a win sure, the win is as likely as good values. -/
theorem random_ge [Fintype ι] [DecidableEq ι] {pt : ι → X} (inj : Function.Injective pt) {good : (ι → Y) → Prop}
    {p : Program X Y α} {E : α → Prop} (h : ∀ H, good (H ∘ pt) → ∃ a, fixed H p = .pure a ∧ E a) :
    pr (unif (ι → Y)) good ≤ pr (random p) E := by
  let spot (_ : Unit × Unit) (x : X) : Option ι := if h : ∃ i, pt i = x then some h.choose else none
  have hs i : spot default (pt i) = some i := by
    have k : ∃ j, pt j = pt i := ⟨i, rfl⟩
    exact (dif_pos k).trans (congrArg some (inj k.choose_spec))
  have nm : Names (spot default) := fun x x' i a b => by
    have e {z} (c : spot default z = some i) : pt i = z := by
      simp only [spot] at c; split at c
      · cases c; exact Exists.choose_spec ‹∃ _, _›
      · cases c
    exact (e a).symm.trans (e b)
  refine pr_le_of ?_
  rw [random, ← fill_all nm p fun _ _ _ => rfl, Common.mean_bind]
  refine Common.mean_mono _ fun ω _ => ?_
  by_cases g : good ω
  · rw [ind_pos g, ← lazy_reads, show reads (fun x => (spot default x).map ω) = _ from (direct_reading spot (some (default, ω))).symm]
    refine le_of_eq_of_le (b := Common.mean (random (pure () : Program X Y Unit)) fun _ => 1) (by simp) (random_le fun H => ?_)
    obtain ⟨a, e, k⟩ := h ((reading spot (some (default, ω))).hash H) (by
      convert g; funext i; simp [Reading.hash, reading, stored, hs])
    rw [fixed_direct, e]; simp [ind_pos k]
  · rw [ind_neg g]; exact zero_le
omit [Fintype Y] [Nonempty Y] in
theorem fixed_each (H : X → Y) {t : ℕ} (pt : Fin t → X) : fixed H (each t fun i => (call (pt i) : Program X Y Y)) = .pure (H ∘ pt) := by
  induction t with
  | zero => exact congrArg PMF.pure (funext (·.elim0))
  | succ t ih =>
    rw [each_succ, fixed_seq, show fixed H (call (pt 0) : Program X Y Y) = .pure (H (pt 0)) from rfl, PMF.pure_bind, fixed_seq, ih,
      PMF.pure_bind]
    exact congrArg _ (funext fun i => by cases i using Fin.cases <;> rfl)
def pick (v : Fin 1024 → Node) : Fin 1024 := if h : ∃ i, v i 0 = 0 then h.choose else 0
theorem pick_spec {v : Fin 1024 → Node} (h : ∃ i, v i 0 = 0) : v (pick v) 0 = 0 := by rw [pick, dif_pos h]; exact h.choose_spec
def grind (pt : Fin 1024 → X) : Program X Node (Fin 1024) := pick <$> each 1024 fun i => call (pt i)
theorem fixed_grind (H : X → Node) (pt) : fixed H (grind pt) = .pure (pick (H ∘ pt)) := by
  rw [grind, fixed_map, fixed_each, PMF.pure_map]
theorem calls_grind (o) (pt : Fin 1024 → X) : (grind pt).Calls o 1024 :=
  ((Prog.Calls.each (n := 1024) (a := 1) fun i => .call_one (pt i)).mono (by norm_num)).map
def secrets : Fin 1024 ↪ Half := (Function.Embedding.nonempty_of_card_le (by simp)).some
attribute [irreducible] grind pick secrets
theorem late_first (β : K → PMF B) (last : K × B → Show → Program X Y Prop) (k : K) (f : B → Program X Y Show) :
    late β last (.ask (.inr k) fun b => left (f b)) = pr ((β k).bind fun b => random (f b >>= last (k, b))) id := by
  have e b : (left (f b) : Owner X Y K B Show).via (settled (k, b)) = f b := by rw [left, via_via]; exact via_self _
  show pr ((β k).bind fun b => random ((left (f b)).serve (register β) (some (k, b)) >>= _)) id = _
  simp only [real_some, e, bind_map_left, Option.elim]
theorem le_pr_bind {p : PMF A} {f : A → PMF α} {E : α → Prop} {c : ℝ} (h : ∀ a, c ≤ pr (f a) E) : c ≤ pr (p.bind f) E := by
  refine (ENNReal.ofReal_le_ofReal_iff (pr_pos ..)).1 ?_
  rw [ofReal_pr, Common.mean_bind]
  exact le_mean _ fun a _ => (ENNReal.ofReal_le_ofReal (h a)).trans (ofReal_pr ..).le
theorem pr_bind_le {p : PMF A} {f : A → PMF α} {E : α → Prop} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, pr (f a) E ≤ c) :
    pr (p.bind f) E ≤ c := by
  rw [pr_le_iff hc, Common.mean_bind]; exact mean_le _ fun a _ => (pr_le_iff hc).1 (h a)
theorem pr_prod_le {_ : Fintype A} {_ : Fintype B} [Nonempty A] [Nonempty B] {E : A × B → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, pr (unif B) (fun b => E (a, b)) ≤ c) : pr (unif (A × B)) E ≤ c := by
  rw [Common.unif_prod]; exact pr_bind_le hc fun a => (pr_map ..).trans_le (h a)
omit [Fintype Y] [Nonempty Y] in
theorem leaves_bind {p : Program X Y A} {f : A → Program X Y α} {P} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem calls_left {o} {R' : K → Type} {p : Program X Y α} {n} (h : p.Calls (fun _ => true) n) :
    (left (R' := R') p).Calls o n := by simpa [left] using Prog.Calls.via (k := 1) (fun x => by simpa using .call_one _) h
end Vrf.Hash.Bias.Witness
