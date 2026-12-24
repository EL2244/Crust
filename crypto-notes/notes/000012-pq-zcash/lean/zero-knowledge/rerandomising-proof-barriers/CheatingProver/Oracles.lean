import Mathlib
/-! Oracle algorithms, tables and the resampling lemma (Section A and Lemma 2 of the page). -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section

/-- A classical randomized algorithm that reaches an oracle X → Y only by queries. -/
inductive Alg (X Y α : Type) : Type 1
  | ret : α → Alg X Y α
  | ask : X → (Y → Alg X Y α) → Alg X Y α
  | samp {C : Type} : PMF C → (C → Alg X Y α) → Alg X Y α

variable {X Y α β γ : Type}

def Alg.bind : Alg X Y α → (α → Alg X Y β) → Alg X Y β
  | .ret a, f => f a
  | .ask x k, f => .ask x fun y => (k y).bind f
  | .samp p k, f => .samp p fun c => (k c).bind f

/-- The output under the oracle H, with the set of points queried. -/
def Alg.run (H : X → Y) : Alg X Y α → PMF (α × Finset X)
  | .ret a => PMF.pure (a, ∅)
  | .ask x k => ((k (H x)).run H).map fun r => (r.1, insert x r.2)
  | .samp p k => p.bind fun c => (k c).run H

/-- The output under H. -/
def Alg.val (H : X → Y) (A : Alg X Y α) : PMF α := (A.run H).map Prod.fst
/-- The points queried under H. -/
def Alg.pts (H : X → Y) (A : Alg X Y α) : PMF (Finset X) := (A.run H).map Prod.snd

/-- At most q queries, repeats included, whatever the answers. -/
def Alg.Asks : Alg X Y α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ _, 0 => False
  | .ask _ k, q + 1 => ∀ y, (k y).Asks q
  | .samp p k, q => ∀ c ∈ p.support, (k c).Asks q

/-- A table is a partial function. -/
abbrev Tab (X Y : Type) := X → Option Y
/-- t ▷ G. -/
def atop (t : Tab X Y) (G : X → Y) : X → Y := fun x => (t x).getD (G x)
/-- The table of H on S. -/
def res (H : X → Y) (S : Finset X) : Tab X Y := fun x => if x ∈ S then some (H x) else none
def join (t k : Tab X Y) : Tab X Y := fun x => (t x).or (k x)
def dom [Fintype X] (t : Tab X Y) : Finset X := Finset.univ.filter fun x => (t x).isSome

/-- Run A, answering from t where t is defined and from the oracle elsewhere. -/
def Alg.patch (t : Tab X Y) : Alg X Y α → Alg X Y α
  | .ret a => .ret a
  | .ask x k => (t x).elim (.ask x fun y => (k y).patch t) fun y => (k y).patch t
  | .samp p k => .samp p fun c => (k c).patch t

/-- Run A and keep the table of its queries. -/
def Alg.trace : Alg X Y α → Alg X Y (α × Tab X Y)
  | .ret a => .ret (a, fun _ => none)
  | .ask x k => .ask x fun y => (k y).trace.bind fun r => .ret (r.1, Function.update r.2 x (some y))
  | .samp p k => .samp p fun c => (k c).trace

/-- Query the oracle on a list of points. -/
def lookup : List X → Alg X Y (Tab X Y)
  | [] => .ret fun _ => none
  | x :: l => .ask x fun y => (lookup l).bind fun t => .ret (Function.update t x (some y))

/-- The mean of f under p. -/
def Ex (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
/-- The uniform distribution. -/
def U (α : Type) [Fintype α] [Nonempty α] : PMF α := PMF.uniformOfFintype α

section means
variable (p : PMF α) (f g : α → ℝ≥0∞)
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; split_ifs with a b <;> simp_all
theorem ind_true {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem Ex_mono_on {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases e : p a = 0
    · simp [e]
    · gcongr; exact h a e
theorem Ex_mono {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g := Ex_mono_on fun a _ => h a
theorem Ex_congr {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a = g a) : Ex p f = Ex p g := by rw [funext h]
theorem Ex_add : Ex p (fun a => f a + g a) = Ex p f + Ex p g := by simp [Ex, mul_add, ENNReal.tsum_add]
theorem Ex_mul (c : ℝ≥0∞) : Ex p (fun a => c * f a) = c * Ex p f := by
  simp only [Ex, ← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring
@[simp] theorem Ex_const (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by simp [Ex, ENNReal.tsum_mul_right, p.tsum_coe]
theorem Ex_le {p : PMF α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, f a ≤ c) : Ex p f ≤ c := (Ex_mono h).trans (Ex_const _ _).le
theorem le_Ex {p : PMF α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, c ≤ f a) : c ≤ Ex p f := (Ex_const _ _).ge.trans (Ex_mono h)
theorem Ex_comm (q : PMF β) (h : α → β → ℝ≥0∞) :
    Ex p (fun a => Ex q (h a)) = Ex q fun b => Ex p fun a => h a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring
@[simp] theorem Ex_bind (q : α → PMF β) (h : β → ℝ≥0∞) : Ex (p.bind q) h = Ex p fun a => Ex (q a) h := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]; rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring
@[simp] theorem Ex_pure (a : α) : Ex (PMF.pure a) f = f a := by simp [Ex, PMF.pure_apply]
@[simp] theorem Ex_map (m : α → β) (h : β → ℝ≥0∞) : Ex (p.map m) h = Ex p fun a => h (m a) := by
  rw [PMF.map, Ex_bind]; simp
theorem Ex_sum {ι : Type} (s : Finset ι) (h : ι → α → ℝ≥0∞) : Ex p (fun a => ∑ i ∈ s, h i a) = ∑ i ∈ s, Ex p (h i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Ex_add, ih]
theorem Ex_U [Fintype α] [Nonempty α] : Ex (U α) f = (∑ a, f a) / Fintype.card α := by
  simp [Ex, U, PMF.uniformOfFintype_apply, Finset.sum_mul, div_eq_mul_inv, mul_comm]
theorem Ex_point (a : α) : Ex p (fun b => ind (b = a)) = p a := by
  simp [Ex, ind]
end means

section runs
variable (H : X → Y)
@[simp] theorem run_ret (a : α) (f) : Ex ((Alg.ret a : Alg X Y α).run H) f = f (a, ∅) := by simp [Alg.run]
@[simp] theorem run_ask (x : X) (k : Y → Alg X Y α) (f) :
    Ex ((Alg.ask x k).run H) f = Ex ((k (H x)).run H) fun r => f (r.1, insert x r.2) := by simp [Alg.run]
@[simp] theorem run_samp {C : Type} (p : PMF C) (k : C → Alg X Y α) (f) :
    Ex ((Alg.samp p k).run H) f = Ex p fun c => Ex ((k c).run H) f := by simp [Alg.run]
@[simp] theorem run_bind (A : Alg X Y α) (k : α → Alg X Y β) (f) :
    Ex ((A.bind k).run H) f = Ex (A.run H) fun r => Ex ((k r.1).run H) fun s => f (s.1, r.2 ∪ s.2) := by
  induction A generalizing f with
  | ret a => simp [Alg.bind]
  | ask x c ih => simp [Alg.bind, ih, Finset.insert_union]
  | samp p c ih => simp [Alg.bind, ih]
theorem val_run (A : Alg X Y α) (f) : Ex (A.val H) f = Ex (A.run H) fun r => f r.1 := by simp [Alg.val]
theorem pts_run (A : Alg X Y α) (f) : Ex (A.pts H) f = Ex (A.run H) fun r => f r.2 := by simp [Alg.pts]
@[simp] theorem val_ret (a : α) (f) : Ex ((Alg.ret a : Alg X Y α).val H) f = f a := by simp [val_run]
@[simp] theorem val_ask (x : X) (k : Y → Alg X Y α) (f) : Ex ((Alg.ask x k).val H) f = Ex ((k (H x)).val H) f := by simp [val_run]
@[simp] theorem val_samp {C : Type} (p : PMF C) (k : C → Alg X Y α) (f) :
    Ex ((Alg.samp p k).val H) f = Ex p fun c => Ex ((k c).val H) f := by simp [val_run]
@[simp] theorem val_bind (A : Alg X Y α) (k : α → Alg X Y β) (f) :
    Ex ((A.bind k).val H) f = Ex (A.val H) fun a => Ex ((k a).val H) f := by simp [val_run]
theorem val_patch (t : Tab X Y) (A : Alg X Y α) (f) : Ex ((A.patch t).val H) f = Ex (A.val (atop t H)) f := by
  induction A with
  | ret a => simp [Alg.patch]
  | ask x k ih => cases e : t x <;> simp [Alg.patch, e, ih, atop]
  | samp p k ih => simp [Alg.patch, ih]
theorem res_insert (x : X) (S : Finset X) : Function.update (res H S) x (some (H x)) = res H (insert x S) := by
  funext z; by_cases e : z = x <;> simp [res, e, Function.update]
theorem res_empty : res H ∅ = fun _ => none := by funext z; simp [res]
theorem run_trace (A : Alg X Y α) (f) : Ex (A.trace.run H) f = Ex (A.run H) fun r => f ((r.1, res H r.2), r.2) := by
  induction A generalizing f with
  | ret a => simp [Alg.trace, res_empty]
  | ask x k ih => simp [Alg.trace, ih, res_insert]
  | samp p k ih => simp [Alg.trace, ih]
theorem val_trace (A : Alg X Y α) (f) : Ex (A.trace.val H) f = Ex (A.run H) fun r => f (r.1, res H r.2) := by
  rw [val_run, run_trace]
theorem val_lookup (l : List X) (f) : Ex ((lookup l : Alg X Y _).val H) f = f (res H l.toFinset) := by
  induction l generalizing f with
  | nil => simp [lookup, res_empty]
  | cons x l ih => simp [lookup, ih, res_insert]
@[simp] theorem dom_res [Fintype X] (S : Finset X) : dom (res H S) = S := by
  ext x; by_cases e : x ∈ S <;> simp [dom, res, e]
theorem join_res (S K : Finset X) : join (res H S) (res H K) = res H (K ∪ S) := by
  funext x; by_cases a : x ∈ S <;> by_cases b : x ∈ K <;> simp [join, res, a, b]
/-- G on K and F elsewhere. -/
def pw (K : Finset X) (G F : X → Y) : X → Y := fun x => if x ∈ K then G x else F x
@[simp] theorem atop_res (K : Finset X) (F : X → Y) : atop (res H K) F = pw K H F := by
  funext x; by_cases b : x ∈ K <;> simp [atop, res, pw, b]
end runs

section budgets
theorem Asks.mono {A : Alg X Y α} {p q : ℕ} (h : A.Asks p) (l : p ≤ q) : A.Asks q := by
  induction A generalizing p q with
  | ret a => trivial
  | ask x k ih =>
    cases p with
    | zero => exact h.elim
    | succ p => obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
                exact fun y => ih y (h y) (by omega)
  | samp d k ih => exact fun c hc => ih c (h c hc) l
theorem Asks.bind {A : Alg X Y α} {k : α → Alg X Y β} {p q : ℕ} (h : A.Asks p) (g : ∀ a, (k a).Asks q) :
    (A.bind k).Asks (p + q) := by
  induction A generalizing p with
  | ret a => exact Asks.mono (g a) (by omega)
  | ask x c ih =>
    cases p with
    | zero => exact h.elim
    | succ p => rw [Nat.add_right_comm]; exact fun y => ih y (h y)
  | samp d c ih => exact fun z hz => ih z (h z hz)
theorem Asks.patch {A : Alg X Y α} {q : ℕ} (t : Tab X Y) (h : A.Asks q) : (A.patch t).Asks q := by
  induction A generalizing q with
  | ret a => trivial
  | ask x c ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      cases e : t x with
      | none => simp only [Alg.patch, e, Option.elim]; exact fun y => ih y (h y)
      | some y => simp only [Alg.patch, e, Option.elim]; exact Asks.mono (ih y (h y)) (by omega)
  | samp d c ih => exact fun z hz => ih z (h z hz)
theorem Asks.trace {A : Alg X Y α} {q : ℕ} (h : A.Asks q) : A.trace.Asks q := by
  induction A generalizing q with
  | ret a => trivial
  | ask x c ih =>
    cases q with
    | zero => exact h.elim
    | succ q => exact fun y => Asks.bind (q := 0) (ih y (h y)) fun _ => trivial
  | samp d c ih => exact fun z hz => ih z (h z hz)
theorem asks_lookup (l : List X) : (lookup l : Alg X Y _).Asks l.length := by
  induction l with
  | nil => trivial
  | cons x l ih => exact fun y => Asks.bind (q := 0) ih fun _ => trivial
theorem Asks.card {A : Alg X Y α} {q : ℕ} (h : A.Asks q) (H : X → Y) : ∀ r ∈ (A.run H).support, r.2.card ≤ q := by
  induction A generalizing q with
  | ret a => simp [Alg.run]
  | ask x c ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      intro r hr
      simp only [Alg.run, PMF.support_map, Set.mem_image] at hr
      obtain ⟨s, hs, rfl⟩ := hr
      exact (Finset.card_insert_le _ _).trans (by have := ih _ (h _) s hs; omega)
  | samp d c ih =>
    intro r hr
    simp only [Alg.run, PMF.support_bind, Set.mem_iUnion] at hr
    obtain ⟨z, hz, hr⟩ := hr
    exact ih z (h z hz) r hr
/-- A query is charged: one query does not fit a budget of zero. -/
theorem not_asks_zero (x : X) (k : Y → Alg X Y α) : ¬ (Alg.ask x k).Asks 0 := id
end budgets

section resampling
/-- The kernel κ reads the oracle only on the set s of its output. -/
def Loc (κ : (X → Y) → PMF α) (s : α → Finset X) : Prop :=
  ∀ O O' f, (∀ a, f a ≠ 0 → ∀ x ∈ s a, O x = O' x) → Ex (κ O) f = Ex (κ O') f
theorem loc_run (A : Alg X Y α) : Loc (fun O => A.run O) Prod.snd := by
  intro O O' f h
  induction A generalizing f with
  | ret a => simp
  | ask x k ih =>
    simp only [run_ask]
    by_cases e : O x = O' x
    · rw [← e]; exact ih _ _ fun a ha z hz => h _ ha z (Finset.mem_insert_of_mem hz)
    · have : ∀ r : α × Finset X, f (r.1, insert x r.2) = 0 := fun r => by
        by_contra c; exact e (h _ c x (Finset.mem_insert_self _ _))
      simp [this]
  | samp p k ih => simp only [run_samp]; exact Ex_congr fun c => ih c f h
theorem Loc.bind {κ : (X → Y) → PMF α} {s} {μ : α → (X → Y) → PMF β} {t : α → β → Finset X} (h : Loc κ s) (g : ∀ a, Loc (μ a) (t a)) :
    Loc (fun O => (κ O).bind fun a => (μ a O).map fun b => (a, b)) fun z => s z.1 ∪ t z.1 z.2 := by
  intro O O' f c
  simp only [Ex_bind, Ex_map]
  rw [Ex_congr fun a => g a O O' _ fun b hb x hx => c _ hb x (Finset.mem_union_right _ hx)]
  refine h O O' _ fun a ha x hx => ?_
  by_contra n
  exact ha (by rw [Ex_congr (g := fun _ => 0) fun b => by
    by_contra d; exact n (c _ d x (Finset.mem_union_left _ hx))]; simp)
/-- Runs under two oracles coincide unless a point where they differ is queried. -/
theorem upto (A : Alg X Y α) (W W' : X → Y) (f : α × Finset X → ℝ≥0∞) (h : ∀ r, f r ≤ 1) :
    Ex (A.run W) f ≤ Ex (A.run W') f + Ex (A.run W) fun r => ind (¬ ∀ x ∈ r.2, W x = W' x) := by
  have e := loc_run A W W' (fun r => if ∀ x ∈ r.2, W x = W' x then f r else 0) fun r hr => by
    by_contra n; exact hr (if_neg n)
  refine le_trans ?_ (add_le_add (e.le.trans (Ex_mono fun r => by split_ifs <;> simp)) le_rfl)
  rw [← Ex_add]; refine Ex_mono fun r => ?_
  split_ifs with c
  · exact le_self_add
  · rw [ind_true c, zero_add]; exact h r
variable [Fintype X] [Fintype Y] [Nonempty Y]
/-- Lemma 2: what a run has not asked may be drawn afresh. -/
theorem resample {κ : (X → Y) → PMF α} {s} (h : Loc κ s) (f : α → (X → Y) → ℝ≥0∞) :
    Ex (U (X → Y)) (fun O => Ex (κ O) fun a => f a O) =
    Ex (U (X → Y)) fun O => Ex (κ O) fun a => Ex (U (X → Y)) fun F => f a (pw (s a) O F) := by
  have pt : ∀ a O F, κ (pw (s a) O F) a = κ O a := fun a O F => by
    rw [← Ex_point, ← Ex_point]
    refine h _ _ _ fun b hb x hx => ?_
    have : b = a := by by_contra n; exact hb (ind_false n)
    subst this; simp [pw, hx]
  have key : ∀ a, (Ex (U (X → Y)) fun O => κ O a * f a O) =
      Ex (U (X → Y)) fun O => Ex (U (X → Y)) fun F => κ O a * f a (pw (s a) O F) := fun a => by
    let e : (X → Y) × (X → Y) ≃ (X → Y) × (X → Y) := Function.Involutive.toPerm
      (fun z => (pw (s a) z.1 z.2, pw (s a) z.2 z.1)) fun z => by
        ext x <;> by_cases b : x ∈ s a <;> simp [pw, b]
    rw [Ex_congr (g := fun O => Ex (U (X → Y)) fun _ => κ O a * f a O) fun O => by simp]
    have two : ∀ g : (X → Y) → (X → Y) → ℝ≥0∞, (Ex (U (X → Y)) fun O => Ex (U (X → Y)) (g O)) =
        (∑ z : (X → Y) × (X → Y), g z.1 z.2) / Fintype.card (X → Y) / Fintype.card (X → Y) := fun g => by
      simp only [Ex_U, div_eq_mul_inv, Fintype.sum_prod_type, Finset.sum_mul]
    rw [two, two, ← e.sum_comp]
    congr 2
    exact Finset.sum_congr rfl fun z _ => congrArg (· * _) (pt a z.1 z.2)
  calc _ = ∑' a, Ex (U (X → Y)) fun O => κ O a * f a O := by
        simp only [Ex, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]
    _ = _ := by
        simp only [key, Ex_mul]
        simp only [Ex, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]
theorem mix (B : Finset X) (f : (X → Y) → ℝ≥0∞) :
    (Ex (U (X → Y)) fun G => Ex (U (X → Y)) fun F => f (pw B G F)) = Ex (U (X → Y)) f := by
  have := resample (κ := fun _ : X → Y => PMF.pure ()) (s := fun _ => B) (fun _ _ _ _ => rfl) fun _ O => f O
  simpa using this.symm
end resampling
end
end RerandBarriers
