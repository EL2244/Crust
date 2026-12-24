import Vrf.Hash.KeyGen.Statement
import Common.Tools.Mean
import Common.Tools.Calls
import Common.Tools.Prog
import Common.Laws
/-! # Means over a lazily sampled oracle, with its table

`ex` is the mean of a function of the result and the last table. Two programs may be run in either order. -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Bounds Function
open scoped ENNReal
variable {P α β D : Type} {Y : P → Type} (ν : (x : P) → PMF (Y x))

def ex : Prog P Y α → Table P Y → (α → Table P Y → ℝ≥0∞) → ℝ≥0∞
  | .ret a, T, F => F a T
  | .draw μ k, T, F => mean μ fun b => ex (k b) T F
  | .ask x k, T, F => match T x with
    | some v => ex (k v) T F
    | none => mean (ν x) fun v => ex (k v) (update T x (some v)) F
/-- The program can end with the result a and the table T'. -/
def Reach : Prog P Y α → Table P Y → α → Table P Y → Prop
  | .ret a, T, a', T' => a' = a ∧ T' = T
  | .draw μ k, T, a', T' => ∃ b ∈ μ.support, Reach (k b) T a' T'
  | .ask x k, T, a', T' => ∃ v, (T x = none ∨ T x = some v) ∧ Reach (k v) (update T x (some v)) a' T'
def Le (T T' : Table P Y) : Prop := ∀ x y, T x = some y → T' x = some y
def dom (T : Table P Y) : Set P := {x | T x ≠ none}
variable {ν} {T T' T'' U : Table P Y} {p : Prog P Y α} {F G : α → Table P Y → ℝ≥0∞} {x : P}

theorem Le.refl (T : Table P Y) : Le T T := fun _ _ h => h
theorem Le.trans (h : Le T T') (k : Le T' T'') : Le T T'' := fun _ _ e => k _ _ (h _ _ e)
theorem Le.dom (h : Le T T') : dom T ⊆ dom T' := fun x hx => by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 hx; simp [KeyGen.dom, h x y e]
theorem Le.fits (h : Le T T') {H : Oracle P Y} (k : T'.Fits H) : T.Fits H := fun _ _ e => k _ _ (h _ _ e)
theorem le_update {v : Y x} (h : T x = none ∨ T x = some v) : Le T (update T x (some v)) := fun z y e => by
  by_cases c : z = x
  · subst c; rcases h with h | h <;> simp_all
  · simpa [c] using e
theorem Le.update (h : Le T T') (x v) : Le (update T x (some v)) (update T' x (some v)) := fun z y e => by
  by_cases c : z = x
  · subst c; simpa using e
  · simp only [update_of_ne c] at e ⊢; exact h _ _ e
theorem Le.union (h : Le T U) (k : Le T' U) : Le (T.union T') U := fun x y e => by
  unfold Table.union at e
  cases c : T x with
  | none => exact k _ _ (by simpa [c] using e)
  | some v => exact h _ _ (by simpa [c] using e)
theorem le_union_left (T T' : Table P Y) : Le T (T.union T') := fun x y e => by simp [Table.union, e]
theorem dom_union (T T' : Table P Y) : dom (T.union T') = dom T ∪ dom T' := by
  ext x; cases c : T x <;> simp [dom, Table.union, c]
theorem dom_update (T : Table P Y) (x v) : dom (update T x (some v)) = insert x (dom T) := by
  ext z; by_cases c : z = x
  · subst c; simp [dom]
  · simp [dom, c]
theorem dom_none : dom (fun _ => none : Table P Y) = ∅ := by simp [dom]
theorem Collides.mono {dig : (x : P) → Y x → D} (h : Le T T') : Collides dig T → Collides dig T'
  | ⟨x, x', y, y', n, a, b, e⟩ => ⟨x, x', y, y', n, h _ _ a, h _ _ b, e⟩
theorem update_same {v : Y x} (h : T x = some v) : update T x (some v) = T := by rw [← h]; exact update_eq_self ..

theorem ex_some {v : Y x} {k : Y x → Prog P Y α} (h : T x = some v) : ex ν (.ask x k) T F = ex ν (k v) T F := by
  simp [ex, h]
theorem ex_none {k : Y x → Prog P Y α} (h : T x = none) :
    ex ν (.ask x k) T F = mean (ν x) fun v => ex ν (k v) (update T x (some v)) F := by simp [ex, h]
theorem ex_mono (h : ∀ a T', Reach p T a T' → F a T' ≤ G a T') : ex ν p T F ≤ ex ν p T G := by
  induction p generalizing T with
  | ret a => exact h _ _ ⟨rfl, rfl⟩
  | draw μ k ih => exact mean_mono _ fun b hb => ih b fun a T' r => h _ _ ⟨b, hb, r⟩
  | ask x k ih =>
    cases c : T x with
    | none => rw [ex_none c, ex_none c]; exact mean_mono _ fun v _ => ih v fun a T' r => h _ _ ⟨v, .inl c, r⟩
    | some v => rw [ex_some c, ex_some c]; exact ih v fun a T' r => h _ _ ⟨v, .inr c, by rwa [update_same c]⟩
theorem ex_congr (h : ∀ a T', Reach p T a T' → F a T' = G a T') : ex ν p T F = ex ν p T G :=
  le_antisymm (ex_mono fun a T' r => (h a T' r).le) (ex_mono fun a T' r => (h a T' r).ge)
theorem ex_mean (μ : PMF β) (F : β → α → Table P Y → ℝ≥0∞) :
    ex ν p T (fun a T' => mean μ fun b => F b a T') = mean μ fun b => ex ν p T (F b) := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [ex, ih]; exact mean_comm ..
  | ask x k ih =>
    cases c : T x with
    | none => simp only [ex_none c, ih]; exact mean_comm ..
    | some v => simp only [ex_some c, ih]
theorem ex_add : ex ν p T (fun a T' => F a T' + G a T') = ex ν p T F + ex ν p T G := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [ex, ih, mean_add]
  | ask x k ih =>
    cases c : T x with
    | none => simp only [ex_none c, ih, mean_add]
    | some v => simp only [ex_some c, ih]
@[simp] theorem ex_const (c : ℝ≥0∞) : ex ν p T (fun _ _ => c) = c := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [ex, ih, mean_const]
  | ask x k ih =>
    cases e : T x with
    | none => simp only [ex_none e, ih, mean_const]
    | some v => simp only [ex_some e, ih]
theorem ex_le {c : ℝ≥0∞} (h : ∀ a T', Reach p T a T' → F a T' ≤ c) : ex ν p T F ≤ c := (ex_mono h).trans (ex_const c).le
theorem ex_add_const (c : ℝ≥0∞) : ex ν p T (fun a T' => F a T' + c) = ex ν p T F + c := by rw [ex_add, ex_const]
@[simp] theorem ex_pure (a : α) : ex ν (pure a) T F = F a T := rfl
@[simp] theorem ex_bind {f : α → Prog P Y β} {F : β → Table P Y → ℝ≥0∞} :
    ex ν (p >>= f) T F = ex ν p T fun a T' => ex ν (f a) T' F := by
  show ex ν (p.bind f) T F = _
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [Prog.bind, ex, ih]
  | ask x k ih =>
    cases e : T x with
    | none => simp only [Prog.bind, ex_none e, ih]
    | some v => simp only [Prog.bind, ex_some e, ih]
@[simp] theorem ex_map {f : α → β} {F : β → Table P Y → ℝ≥0∞} : ex ν (f <$> p) T F = ex ν p T fun a T' => F (f a) T' := by
  rw [← bind_pure_comp, ex_bind]; rfl
@[simp] theorem ex_sample (μ : PMF α) : ex ν (sample μ) T F = mean μ fun a => F a T := rfl
theorem ex_lazy (f : α → ℝ≥0∞) : mean (lazy ν p T) f = ex ν p T fun a _ => f a := by
  induction p generalizing T with
  | ret a => simp [lazy, ex]
  | draw μ k ih => simp only [lazy, ex, mean_bind, ih]
  | ask x k ih =>
    cases e : T x with
    | none => simp only [lazy, e, ex_none e, mean_bind, ih]
    | some v => simp only [lazy, e, ex_some e, ih]
def answer (ν : (x : P) → PMF (Y x)) (x : P) (T : Table P Y) : PMF (Y x × Table P Y) := match T x with
  | some v => .pure (v, T)
  | none => (ν x).map fun v => (v, update T x (some v))
theorem ex_lawWith (f : α × Table P Y → ℝ≥0∞) : mean (lawWith (answer ν) p T) f = ex ν p T fun a T' => f (a, T') := by
  induction p generalizing T with
  | ret a => simp [lawWith, ex]
  | draw μ k ih => simp only [lawWith, ex, mean_bind, ih]
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih]
    cases e : T x with
    | none => simp only [answer, e, ex_none e, mean_map]
    | some v => simp only [answer, e, ex_some e, mean_pure]
theorem pr_random (p : Prog P Y Prop) : (Env.random ν).Pr p = (ex ν p (fun _ => none) fun a _ => ind a).toReal := by
  rw [Env.Pr, ← mean_ind_true, ← ex_lawWith fun r => ind r.1]
  show (mean ((PMF.pure fun _ => none).bind fun s => (lawWith (answer ν) p s).map Prod.fst) ind).toReal = _
  simp only [PMF.pure_bind, mean_map]

@[simp] theorem reach_pure {a b : α} : Reach (pure a : Prog P Y α) T b T' ↔ b = a ∧ T' = T := .rfl
@[simp] theorem reach_sample {μ : PMF α} {b : α} : Reach (sample μ : Prog P Y α) T b T' ↔ b ∈ μ.support ∧ T' = T :=
  ⟨fun ⟨_, h, e, e'⟩ => ⟨e ▸ h, e'⟩, fun h => ⟨b, h.1, rfl, h.2⟩⟩
theorem reach_bind {f : α → Prog P Y β} {b : β} (h : Reach (p >>= f) T b T'') : ∃ a T', Reach p T a T' ∧ Reach (f a) T' b T'' := by
  change Reach (p.bind f) T b T'' at h
  induction p generalizing T with
  | ret a => exact ⟨a, T, ⟨rfl, rfl⟩, h⟩
  | draw μ k ih => obtain ⟨c, hc, h⟩ := h; obtain ⟨a, T', r, r'⟩ := ih c h; exact ⟨a, T', ⟨c, hc, r⟩, r'⟩
  | ask x k ih => obtain ⟨c, hc, h⟩ := h; obtain ⟨a, T', r, r'⟩ := ih c h; exact ⟨a, T', ⟨c, hc, r⟩, r'⟩
theorem reach_map {f : α → β} {b : β} (h : Reach (f <$> p) T b T') : ∃ a, Reach p T a T' ∧ b = f a := by
  rw [← bind_pure_comp] at h; obtain ⟨a, U, r, e, rfl⟩ := reach_bind h; exact ⟨a, r, e⟩
theorem Reach.le {a : α} (h : Reach p T a T') : Le T T' := by
  induction p generalizing T with
  | ret a => rw [h.2]; exact .refl _
  | draw μ k ih => obtain ⟨c, -, h⟩ := h; exact ih c h
  | ask x k ih => obtain ⟨c, hc, h⟩ := h; exact (le_update hc).trans (ih c h)
/-- A run with n calls adds at most n points to any part of the table. -/
theorem Reach.size {a : α} {n : ℕ} (h : Reach p T a T') (c : Asks p n) (Z : Set P) :
    (dom T' \ Z).encard ≤ (dom T \ Z).encard + n := by
  induction p generalizing T n with
  | ret a => rw [h.2]; exact le_self_add
  | draw μ k ih => obtain ⟨b, -, h⟩ := h; exact ih b h (c b)
  | ask x k ih =>
    obtain ⟨v, -, h⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.1; simp at this; omega⟩
    refine (ih v h (c.2 v)).trans ?_
    rw [dom_update]
    have : (insert x (dom T) \ Z).encard ≤ (dom T \ Z).encard + 1 :=
      (Set.encard_le_encard (by intro z; simp; tauto)).trans (Set.encard_insert_le _ x)
    simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc _ ≤ (dom T \ Z).encard + 1 + m := by gcongr
      _ = _ := by ring
theorem Reach.can {a : α} (h : Reach p T a T') {H : Oracle P Y} (f : T'.Fits H) : Can H p a := by
  induction p generalizing T with
  | ret a => simp [Can, fixed, h.1]
  | draw μ k ih => obtain ⟨b, hb, h⟩ := h; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b h⟩
  | ask x k ih =>
    obtain ⟨v, -, h⟩ := h
    have : H x = v := f x v (h.le x v (by simp))
    subst this; exact ih _ h

/-! ## Order -/
/-- An unknown point may be drawn early. -/
def Early (ν : (x : P) → PMF (Y x)) (g : Table P Y → ℝ≥0∞) : Prop :=
  ∀ T x, T x = none → g T = mean (ν x) fun v => g (update T x (some v))
theorem early_ex (h : ∀ a, Early ν (F a)) : Early ν fun T => ex ν p T F := by
  induction p with
  | ret a => exact h a
  | draw μ k ih => intro T x c; simp only [ex]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T x c)
  | ask z k ih =>
    intro T x c
    by_cases e : z = x
    · subst e; simp only [ex_none c]; exact congrArg _ (funext fun v => (ex_some (by simp)).symm)
    · cases d : T z with
      | none =>
        have : ∀ v, update T x (some v) z = none := fun v => by simp [e, d]
        simp only [ex_none d, ex_none (this _)]; rw [mean_comm]
        refine congrArg _ (funext fun u => ?_)
        have := ih u (update T z (some u)) x (by simp [Ne.symm e, c])
        simp only at this; rw [this]
        exact congrArg _ (funext fun v => by rw [update_comm e])
      | some u =>
        have : ∀ v, update T x (some v) z = some u := fun v => by simp [e, d]
        simp only [ex_some d, ex_some (this _)]; exact ih u T x c
theorem ex_swap (q : Prog P Y β) (f : α → β → ℝ≥0∞) :
    (ex ν p T fun a U => ex ν q U fun b _ => f a b) = ex ν q T fun b U => ex ν p U fun a _ => f a b := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ k ih => simp only [ex, ih]; exact (ex_mean ..).symm
  | ask x k ih =>
    have known : ∀ (T : Table P Y) v, T x = some v → (ex ν (k v) T fun a U => ex ν q U fun b _ => f a b) =
        ex ν q T fun b U => ex ν (.ask x k) U fun a _ => f a b := fun T v c => by
      rw [ih]; exact ex_congr fun b U r => (ex_some (r.le _ _ c)).symm
    cases c : T x with
    | some v => rw [ex_some c, known T v c]
    | none =>
      rw [ex_none c]
      have := early_ex (ν := ν) (p := q) (F := fun b U => ex ν (.ask x k) U fun a _ => f a b)
        (fun b => early_ex fun a T x _ => (mean_const ..).symm) T x c
      simp only at this; rw [this]
      exact congrArg _ (funext fun v => known _ v (by simp))
/-- A program whose result is not used may be left out. -/
theorem ex_drop (q : Prog P Y β) (f : β → ℝ≥0∞) : (ex ν p T fun _ U => ex ν q U fun b _ => f b) = ex ν q T fun b _ => f b := by
  rw [ex_swap (f := fun _ b => f b)]; simp only [ex_const]

/-! ## Collisions -/
variable {dig : (x : P) → Y x → D} {ε : ℝ≥0∞}
def Far (ν : (x : P) → PMF (Y x)) (dig : (x : P) → Y x → D) (ε : ℝ≥0∞) : Prop :=
  ∀ z z' y', z ≠ z' → mean (ν z) (fun y => ind (dig z y = dig z' y')) ≤ ε
theorem coll_step (hε : Far ν dig ε) {W : ℕ} (c : T x = none)
    (s : (dom T).encard ≤ W) : mean (ν x) (fun v => ind (Collides dig (update T x (some v)))) ≤ ind (Collides dig T) + W * ε := by
  by_cases n : Collides dig T
  · exact (mean_ind_le_one ..).trans (by rw [ind_pos n]; exact le_self_add)
  have f : (dom T).Finite := Set.finite_of_encard_le_coe s
  have hc : f.toFinset.card ≤ W := by rw [f.encard_eq_coe_toFinset_card] at s; exact_mod_cast s
  refine le_add_left ((mean_ind_mono _ (E' := fun v => ∃ z ∈ f.toFinset, ∃ y, T z = some y ∧ dig x v = dig z y)
    fun v _ h => ?_).trans ((mean_ind_exists_le ..).trans ?_))
  · obtain ⟨a, b, y, y', ne, ha, hb, e⟩ := h
    by_cases ea : a = x
    · subst ea
      rw [update_of_ne ne.symm] at hb; simp only [update_self, Option.some.injEq] at ha; subst ha
      exact ⟨b, by simp [dom, hb], y', hb, e⟩
    · rw [update_of_ne ea] at ha
      by_cases eb : b = x
      · subst eb; simp only [update_self, Option.some.injEq] at hb; subst hb
        exact ⟨a, by simp [dom, ha], y, ha, e.symm⟩
      · rw [update_of_ne eb] at hb; exact absurd ⟨a, b, y, y', ne, ha, hb, e⟩ n
  · refine (Finset.sum_le_sum (g := fun _ => ε) fun z hz => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_left (by exact_mod_cast hc) _)
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (f.mem_toFinset.1 hz)
    simpa [e] using hε x z y fun k => by subst k; simp [c] at e
theorem ex_coll (hε : Far ν dig ε) {W n : ℕ} (c : Asks p n)
    (s : (dom T).encard + n ≤ W) : ex ν p T (fun _ U => ind (Collides dig U)) ≤ ind (Collides dig T) + n * (W * ε) := by
  induction p generalizing T n with
  | ret a => exact le_self_add
  | draw μ k ih => exact mean_le _ fun b _ => ih b (c b) s
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := c.1; simp at this; omega⟩
    have s' : (dom T).encard + 1 + m ≤ W := by rw [add_assoc, add_comm 1]; exact_mod_cast s
    cases e : T x with
    | some v =>
      rw [ex_some e]
      exact (ih v (n := m) (c.2 v) (le_trans (by gcongr; exact le_self_add) s')).trans (by gcongr; omega)
    | none =>
      rw [ex_none e]
      refine (mean_mono _ fun v _ => ih v (n := m) (c.2 v) (le_trans ?_ s')).trans ?_
      · rw [dom_update]; gcongr; exact Set.encard_insert_le ..
      · rw [mean_add_const]
        refine (add_le_add_left (coll_step hε e (le_self_add.trans s)) _).trans (le_of_eq ?_)
        push_cast; ring
end Vrf.Hash.KeyGen
