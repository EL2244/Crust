import Vrf.Core.Witness.Whole
import Vrf.Core.Statement.Table
/-! # The table: honest runs, uniqueness and grades -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop
open scoped ENNReal
section
variable {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type} {g : (z : Z) → V z}
/-- Each result on the fixed functions `g` meets `P`. -/
def Holds (g : (z : Z) → V z) (P : α → Prop) (p : Prog Z V α) : Prop := ∀ a ∈ (fixed g p).support, P a
theorem Holds.any (p : Prog Z V α) : Holds g (fun _ => True) p := fun _ _ => trivial
theorem Holds.bind {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Holds g P p)
    (h' : ∀ a, P a → Holds g P' (f a)) : Holds g P' (p >>= f) := by
  induction p with
  | ret a => exact h' a (h a (by simp [fixed]))
  | draw l k ih =>
    intro b hb; obtain ⟨c, hc, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    exact ih c (fun a ha => h a ((PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, ha⟩)) b hb
  | ask x k ih => exact ih _ h
theorem Holds.plain {P : α → Prop} {p : Prog Z V α} (h : NoDraw p) (e : P (eval g p)) : Holds g P p := fun a ha => by
  rw [fixed_eval g h] at ha; rwa [(PMF.mem_support_pure_iff _ _).1 ha]
theorem Holds.pure {P : α → Prop} {a : α} (e : P a) : Holds g P (pure a) := .plain trivial e
theorem Holds.map {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → β} (h : Holds g P p) (h' : ∀ a, P a → P' (f a)) :
    Holds g P' (f <$> p) := h.bind fun a u => .pure (h' a u)
theorem Holds.each {n : ℕ} {P : α → Prop} {f : Fin n → Prog Z V α} (h : ∀ i, Holds g P (f i)) :
    Holds g (fun v => ∀ i, P (v i)) (each n f) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a u => (ih fun i => h i.succ).bind fun v w => .pure (Fin.cases u w)
theorem Holds.anyOf {l : List α} {f : α → Prog Z V Prop} (h : ∀ a, Holds g Not (f a)) : Holds g Not (anyOf l f) := by
  induction l with
  | nil => exact .pure id
  | cons a l ih => exact (h a).bind fun u hu => ih.bind fun w hw => .pure (not_or.2 ⟨hu, hw⟩)
theorem Holds.serve {I : σ → Prop} {host : (x : Q) → σ → Prog Z V (R x × σ)} (h : ∀ x s, I s → Holds g (I ·.2) (host x s))
    (p : Prog Q R α) {s} (hs : I s) : Holds g (I ·.2) (p.serve host s) := by
  induction p generalizing s with
  | ret a => exact .pure hs
  | draw l k ih => exact (Holds.any (sample l)).bind fun b _ => ih b hs
  | ask x k ih => exact (h x s hs).bind fun r u => ih r.1 u
theorem Holds.zero {p : Prog Z V Prop} (h : Holds g Not p) : fixed g p True = 0 :=
  (PMF.apply_eq_zero_iff _ _).2 fun u => h _ u trivial
end

variable {N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
abbrev Outs (N : ℕ) (K C Y : Type) := ((Fin N → C) × Fin N) × K → Y
theorem coins_redraw : Redraw (coins N K C Y) ((unif (Fin N × K → C)).bind fun g => (unif (Outs N K C Y)).map (join g)) :=
  redraw_join (fun _ => rfl) fun _ => rfl
theorem rom_whole (p : Prog (Point N K C) (Answer N K C Y) Prop) : (rom N K C Y).law p True =
    mean (unif (Fin N × K → C)) fun h => mean (unif (Outs N K C Y)) fun h' => fixed (join h h') p True := by
  exact (random_whole coins_redraw p).trans (by simp only [mean_bind, mean_map])
/-- No two seeds of one input have one hash. -/
def Apart (h : Fin N × K → C) : Prop := ∀ x k k', h (x, k) = h (x, k') → k = k'
theorem clash_mean : mean (unif (Fin N × K → C)) (fun h => ind (¬ Apart h)) ≤ .ofReal (clash N K C) := by
  have one (u : Fin N × K × K) : mean (unif (Fin N × K → C)) (fun h => ind (h (u.1, u.2.1) = h (u.1, u.2.2) ∧ u.2.1 ≠ u.2.2)) ≤
      (Fintype.card C : ℝ≥0∞)⁻¹ := by
    by_cases e : u.2.1 = u.2.2
    · simp [e]
    · rw [redraw (u.1, u.2.1), mean_comm]
      refine mean_le _ fun h _ => ?_
      have w : (u.1, u.2.2) ≠ (u.1, u.2.1) := fun w => e (Prod.mk.inj w).2.symm
      refine (mean_ind_mono _ fun a _ i => ?_).trans ((mean_ind_eq _ (h (u.1, u.2.2))).trans (unif_apply _)).le
      simpa [update_apply, w] using i.1
  refine (mean_ind_mono _ (E' := fun h => ∃ u ∈ (Finset.univ : Finset (Fin N × K × K)), _) fun h _ a => ?_).trans
    ((mean_ind_exists_le _ _ _).trans ((Finset.sum_le_sum fun u _ => one u).trans (le_of_eq ?_)))
  · simp only [Apart, not_forall] at a; obtain ⟨x, k, k', e, n⟩ := a; exact ⟨(x, k, k'), Finset.mem_univ _, e, n⟩
  · rw [clash, ENNReal.ofReal_div_of_pos (by simp [Fintype.card_pos]), ENNReal.ofReal_mul (by simp)]
    simp [div_eq_mul_inv, sq]
theorem clash_nonneg : 0 ≤ clash N K C := by unfold clash; positivity
theorem le_clash {p : Prog (Point N K C) (Answer N K C Y) Prop} (H : ∀ h h', Apart h → Holds (join h h') Not p) :
    (rom N K C Y).Pr p ≤ clash N K C := by
  refine Env.pr_le_ofReal _ clash_nonneg ((rom_whole p).le.trans ((mean_mono _ fun h _ => mean_le _ fun h' _ => ?_).trans clash_mean))
  by_cases a : Apart h
  · simp [(H h h' a).zero]
  · rw [ind_pos a]; exact PMF.coe_le_one _ _
theorem eq_zero {p : Prog (Point N K C) (Answer N K C Y) Prop} (H : ∀ h h', Holds (join h h') Not p) : (rom N K C Y).Pr p = 0 := by
  simp [Env.Pr, rom_whole, fun h h' => (H h h').zero]

variable {h : Fin N × K → C} {h' : Outs N K C Y}
theorem verify_at (c x k) : Holds (join h h') (· = if h (x, k) = c x then some (h' ((c, x), k)) else none) ((vrf N K C Y).verify c x k) := by
  intro a ha
  change a ∈ (fixed (join h h') ((if h (x, k) = c x then some k else none).elim _ _)).support at ha
  split_ifs at ha ⊢ <;> exact (PMF.mem_support_pure_iff _ _).1 ha
theorem eval_at (c s x) : Holds (join h h') (· = some (h' ((c, x), s x))) ((vrf N K C Y).eval c s x) := .plain (fun _ => trivial) rfl
omit [Fintype K] [Nonempty K] [Fintype C] in
theorem first_at (a : Apart h) {c : Fin N → C} {x k} (e : h (x, k) = c x) {l} (hl : k ∈ l) : eval h (first N K C c x l) = some k := by
  induction l with
  | nil => cases hl
  | cons k' l ih =>
    simp only [first, eval_bind, eval_call]
    by_cases w : h (x, k') = c x
    · erw [if_pos w]; exact congrArg some (a x _ _ (w.trans e.symm))
    · erw [if_neg w]; exact ih ((List.mem_cons.1 hl).resolve_left fun u => w (u ▸ e))
theorem truth_eval (g : (z : Point N K C) → Answer N K C Y z) (c x) : eval g ((truth N K C Y).at' c x) =
    (eval (fun z => g (.inl z)) (first N K C c x Finset.univ.toList)).map fun v => g (.inr ((c, x), v)) := by
  have : eval g (left (first N K C c x Finset.univ.toList)) = _ := eval_via ..
  simp only [truth, Truth.hashed, outer, eval_bind, this]
  change _ = Option.map _ (Hop.eval (fun z => Hop.eval g (call (Sum.inl z))) _)
  cases Hop.eval (fun z => Hop.eval g (call (Sum.inl z))) (first N K C c x Finset.univ.toList) <;> rfl
theorem truth_at (a : Apart h) {c : Fin N → C} {x k} (e : h (x, k) = c x) :
    Holds (join h h') (· = some (h' ((c, x), k))) ((truth N K C Y).at' c x) := by
  refine .plain ((truth N K C Y).plain c x) ?_
  exact (truth_eval ..).trans (congrArg (Option.map _) (first_at a e (by simp)))
theorem keygen_eq : (vrf N K C Y).keygen = sample (unif (Fin N → K)) >>= fun s => (·, s) <$> each N fun x => call (R := Answer N K C Y) (.inl (x, s x)) := by
  simp only [left, via_bind, via_sample, via_each, via_call, bind_pure_comp, via_map]
theorem keygen_at : Holds (join h h') (fun k => ∀ x, h (x, k.2 x) = k.1 x) (vrf N K C Y).keygen := by
  rw [keygen_eq]; exact (Holds.any (sample _)).bind fun s _ => .plain (noDraw_map _ (noDraw_each fun _ => noDraw_call _)) fun x => by
    simp only [eval_map, eval_each, eval_call]; rfl
theorem fails_at (b) {c : Fin N → C} {s : Fin N → K} (e : ∀ x, h (x, s x) = c x) (x a) :
    Holds (join h h') Not ((vrf N K C Y).fails b c (s, s) x a) :=
  (eval_at c s x).bind fun y hy => (verify_at c x (s x)).map fun v hv => by simp [hy, hv, e]
/-- A goal on honest users is judged at keys that fit their seeds. -/
theorem users_at (U : (vrf N K C Y).Users) {α : Type} {win : ((vrf N K C Y).system U).Goal α} (A)
    (H : ∀ a s, (∀ i, (s.2.1 i).2 = (s.2.1 i).1 ∧ ∀ x, h (x, (s.2.1 i).1 x) = s.1 i x) → Holds (join h h') Not (win a s)) :
    Holds (join h h') Not ((((vrf N K C Y).system U).game win).run A ()) := by
  let I (s : ((vrf N K C Y).system U).State) := ∀ i, (s.2.1 i).2 = (s.2.1 i).1 ∧ ∀ x, h (x, (s.2.1 i).1 x) = s.1 i x
  refine Holds.bind (P := fun y => I y.2) (((Holds.each fun _ => keygen_at).map (P' := fun y => I (y.1, y.2, []))
    fun k u i => ⟨rfl, u i⟩).map fun _ u => u) fun y hy => (Holds.serve (I := I) (fun x s hs => ?_) _ hy).bind fun r u => H _ _ u
  rcases x with x | e | (⟨i, x, a⟩ | i) | p
  · exact (Holds.any _).map fun _ _ => hs
  · exact (Holds.any _).map fun _ _ => hs
  · refine .pure fun j => ?_
    by_cases e : j = i
    · subst e; simpa using hs j
    · simpa [update_of_ne e] using hs j
  · exact .pure hs
  · exact p.elim
theorem unique : Unique N K C Y := by
  refine ⟨fun x a => eq_zero fun h h' => keygen_at.bind fun k u => fails_at _ u x a,
    fun U due A => eq_zero fun h h' => users_at U A fun a s u => ?_,
    fun U A => ⟨eq_zero fun h h' => users_at U A fun a s u => ?_, fun A => le_clash fun h h' ap => users_at U A fun a s u => ?_⟩,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun l _ => .anyOf fun c => (verify_at _ _ _).bind fun v hv => ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun c _ => (verify_at _ _ _).bind fun v hv => (verify_at _ _ _).bind fun w hw => .pure ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun l _ => .anyOf fun c => (verify_at _ _ _).bind fun v hv => ?_,
    fun A => le_clash fun h h' ap => (Holds.any _).bind fun c _ => (verify_at _ _ _).bind fun v hv => (verify_at _ _ _).bind fun w hw => .pure ?_⟩
  · have := fails_at (h' := h') true (u a.1).2 a.2.1 a.2.2
    rw [Scheme.gaps, show s.2.1 a.1 = ((s.2.1 a.1).1, (s.2.1 a.1).1) from Prod.ext rfl (u a.1).1]; exact this.map fun _ n w => n w.2
  · rw [Scheme.errs, show s.2.1 a.1 = ((s.2.1 a.1).1, (s.2.1 a.1).1) from Prod.ext rfl (u a.1).1]; exact fails_at false (u a.1).2 a.2.1 a.2.2
  · refine (verify_at _ _ _).bind fun v hv => (eval_at _ _ _).bind fun y hy => .pure fun w => ?_
    split_ifs at hv with e
    · exact w.2 (by rw [hv, hy, ap _ _ _ (e.trans ((u a.1).2 _).symm)])
    · exact w.1 hv
  · split_ifs at hv with e
    · exact (truth_at ap e).bind fun t ht => .pure fun w => w.2 (hv.trans ht.symm)
    · exact (Holds.any _).bind fun t _ => .pure fun w => w.1 hv
  · split_ifs at hv hw with e e' <;> simp only [hv, hw, ne_eq, not_true, false_and, and_false, not_false_eq_true]
    simp [ap _ _ _ (e.trans e'.symm)]
  · split_ifs at hv with e
    · exact ((truth_at ap e).map (P' := (· = {h' _})) fun t ht => by rw [ht]; rfl).bind fun t ht => .pure (by rw [hv, ht]; simp [Verifier.seen])
    · exact (Holds.any _).bind fun t _ => .pure (by simp [hv, Verifier.seen])
  · split_ifs at hv hw with e e' <;> simp [hv, hw, Verifier.seen]
    rw [ap _ _ _ (e.trans e'.symm)]
theorem leaves_all {Q α : Type} {R : Q → Type} {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_mapped {Q α β : Type} {R : Q → Type} {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (p : Prog Q R α) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem graded : Graded N K C Y := by
  have card (o : Option Y) : o.toFinset.card ≤ 1 := by cases o <;> simp
  have one : (menu N K C Y).Single := fun c x => leaves_mapped card _
  refine ⟨⟨one, fun x a => (unique.1 x a).le⟩, ⟨Finset.singleton_injective, one, fun c x p => leaves_all (fun v => ?_) _,
    fun x a => ⟨(unique.1 x a).le, (eq_zero fun h h' => (Holds.any _).bind fun k _ => (eval_at _ _ _).map fun y hy => ?_).le⟩⟩,
    fun k => ⟨one_pos, fun _ _ _ _ => rfl, fun u v e => (Prod.mk.inj (Sum.inr.inj e)).1, fun g c x c' x' u ne => ?_,
      fun g c x => ?_, fun x => ?_⟩⟩
  · cases v <;> simp [Verifier.seen]
  · simp [hy, Verifier.seen]
  · rw [fixed_eval _ ((menu N K C Y).plain c x), fixed_eval _ ((menu N K C Y).plain c x)]
    refine congrArg _ ((eval_map ..).trans (.trans (congrArg _ ((truth_eval ..).trans (.trans ?_ (truth_eval ..).symm))) (eval_map ..).symm))
    congr 1
    · funext v; exact @update_of_ne _ _ (_) _ _ (fun e => ne (Prod.mk.inj (Sum.inr.inj e)).1.symm) _ _
    · congr 1; funext z; exact @update_of_ne _ _ (_) _ _ Sum.inl_ne_inr _ _
  · refine mean_le _ fun u _ => mean_le _ fun m hm => ?_
    rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hm
    obtain ⟨r, hr, rfl⟩ := hm
    simpa using lawWith_leaves (one c x) _ r hr
  · rw [Env.law_random, lazy_whole coins_redraw]
    simp only [mean_bind, mean_map]
    refine le_mean _ fun h _ => le_mean _ fun h' _ => le_mean _ fun m hm => ?_
    have : Holds (join h h') (·.card = 1) (do (vrf N K C Y).finds [()] (← (vrf N K C Y).keygen) x) :=
      keygen_at.bind fun k u => (verify_at _ _ _).bind fun v hv => .pure (by simp [hv, u])
    simp [this m hm]
end Vrf.Core.Table
