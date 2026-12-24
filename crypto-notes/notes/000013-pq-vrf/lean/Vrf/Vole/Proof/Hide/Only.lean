import Vrf.Vole.Proof.Hide.Defs
/-! # Programs that call some points only -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function
variable {Z α β ι : Type} {V : Z → Type} {A B : Z → Prop}

theorem only_pure (a : α) : Only A (pure a : Prog Z V α) := trivial
theorem only_call {z : Z} (h : A z) : Only A (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem only_sample (p : PMF α) : Only A (sample p : Prog Z V α) := fun _ => trivial
theorem only_true (p : Prog Z V α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem Only.mono {p : Prog Z V α} (h : Only A p) (i : ∀ z, A z → B z) : Only B p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨i z h.1, fun v => ih v (h.2 v)⟩
theorem only_bind_leaves {P : α → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Only A p) (l : Leaves P p)
    (hf : ∀ a, P a → Only A (f a)) : Only A (p >>= f) := by
  induction p with
  | ret a => exact hf a l
  | draw p k ih => exact fun b => ih b (hp b) (l b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v) (l v)⟩
theorem only_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Only A p) (hf : ∀ a, Only A (f a)) : Only A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem only_map {p : Prog Z V α} (f : α → β) (hp : Only A p) : Only A (f <$> p) := only_bind hp fun _ => trivial
theorem only_ite {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : c → Only A p) (h' : ¬ c → Only A p') :
    Only A (if c then p else p') := by split <;> simp_all
theorem only_dite {c : Prop} [Decidable c] {p : c → Prog Z V α} {p' : ¬ c → Prog Z V α} (h : ∀ e, Only A (p e))
    (h' : ∀ e, Only A (p' e)) : Only A (if e : c then p e else p' e) := by split <;> simp_all
theorem only_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Only A (f i)) : Only A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_all [Fintype ι] {f : ι → Prog Z V α} (h : ∀ i, Only A (f i)) : Only A (all f) :=
  only_map _ (only_each fun _ => h _)
theorem only_allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} (h : ∀ i, Only A (f i)) : Only A (allD f) := by
  refine only_map _ ?_
  induction (univ : Finset ι).toList with
  | nil => trivial
  | cons a l ih => exact only_bind (h a) fun _ => only_bind ih fun _ => trivial

section Ending
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (ζ : Ending X) {D : Pt R X → Prop}
theorem Ending.only_chi {h} (e : D (.chi h)) : Only D ((ζ.chain R).chi h) := by cases ζ <;> first | exact only_call e | trivial
theorem Ending.only_third {h a b} (e : D (.third h a b)) : Only D ((ζ.chain R).third h a b) := by
  cases ζ <;> first | exact only_call e | trivial
theorem Ending.only_rounds (ha : ∀ k h, D (.ask k h)) (hn : ∀ k h m, D (.next k h m)) (k a h l) :
    Only D ((ζ.chain R).rounds k a h l) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact only_bind (only_call (ha ..)) fun _ => only_bind (only_call (hn ..)) fun _ => ih ..
end Ending

/-- Tables that agree on A give one value, and one law. -/
theorem Only.val_eq {p : Prog Z V α} (h : Only A p) {g g' : (z : Z) → V z} (e : ∀ z, A z → g z = g' z) : val g p = val g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _ (h _)
  | ask z k ih => rw [val_ask, val_ask, e z h.1]; exact ih _ (h.2 _)
theorem Only.fixed_eq {p : Prog Z V α} (h : Only A p) {g g' : (z : Z) → V z} (e : ∀ z, A z → g z = g' z) :
    fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b (h b))
  | ask z k ih => rw [fixed, fixed, e z h.1]; exact ih _ (h.2 _)
variable (ν : (z : Z) → PMF (V z))
/-- A lazy run leaves the table alone off A. -/
theorem Only.keeps {p : Prog Z V α} (h : Only A p) {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support)
    {z : Z} (hz : ¬ A z) : r.2 z = T z := by
  induction p generalizing T with
  | ret a => obtain rfl : r = (a, T) := by simpa [lawWith] using hr
             rfl
  | draw p k ih =>
    obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b) m
  | ask y k ih =>
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih _ (h.2 _) m, (mem_ro ν hb).1, update_of_ne fun e : z = y => hz (e ▸ h.1)]
/-- A lazy run keeps each entry. -/
theorem ro_grows {p : Prog Z V α} {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support) {z : Z} {v : V z}
    (hz : T z = some v) : r.2 z = some v :=
  lawWith_inv (Inv := fun T => T z = some v) (fun y T e r hr => by
    obtain ⟨h, h'⟩ := mem_ro ν hr
    by_cases c : z = y
    · subst c; rw [h, update_self, h' v e]
    · rw [h, update_of_ne c, e]) p hz r hr

/-! ## Entries written over a table -/
variable {T H : Tab V} {z : Z}
theorem atop_some {v : V z} (h : H z = some v) : atop T H z = some v := by simp [atop, h]
theorem atop_none (h : H z = none) : atop T H z = T z := by simp [atop, h]
@[simp] theorem atop_empty (T : Tab V) : atop T (fun _ => none) = T := funext fun _ => atop_none rfl
@[simp] theorem empty_atop (H : Tab V) : atop (fun _ => none) H = H := funext fun z => by simp [atop]
theorem atop_assoc (T H H' : Tab V) : atop (atop T H) H' = atop T (atop H H') := funext fun z => by simp [atop, Option.or_assoc]
theorem atop_update (v : V z) : atop T (update H z (some v)) = update (atop T H) z (some v) := by
  funext y; by_cases c : y = z
  · subst c; simp [atop]
  · simp [atop, update_of_ne c]
theorem update_atop (h : H z = none) (v : V z) : atop (update T z (some v)) H = update (atop T H) z (some v) := by
  funext y; by_cases c : y = z
  · subst c; simp [atop, h]
  · simp [atop, update_of_ne c]
theorem atop_eq_none : atop T H z = none ↔ T z = none ∧ H z = none := by simp [atop, and_comm]
/-- On a table with no point of A, a run is the run from the empty table, written over it. -/
theorem Only.anew {p : Prog Z V α} (h : Only A p) (hT : ∀ z, A z → T z = none) (H : Tab V) :
    lawWith (ro ν) p (atop T H) = (lawWith (ro ν) p H).map fun r => (r.1, atop T r.2) := by
  induction p generalizing H with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw p k ih => simp only [lawWith, PMF.map_bind]; exact congrArg p.bind (funext fun b => ih b (h b) H)
  | ask y k ih =>
    simp only [lawWith, PMF.map_bind]
    rcases e : H y with _ | v
    · rw [ro_none ν e, ro_none ν (atop_eq_none.2 ⟨hT y h.1, e⟩), PMF.bind_map, PMF.bind_map]
      refine congrArg (ν y).bind (funext fun v => ?_)
      simp only [comp, ← atop_update, ih _ (h.2 _)]
    · rw [ro_some ν e, ro_some ν (atop_some e), PMF.pure_bind, PMF.pure_bind, ih _ (h.2 _)]
end Vrf.Vole
