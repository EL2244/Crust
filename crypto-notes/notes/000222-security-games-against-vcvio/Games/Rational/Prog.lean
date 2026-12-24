import Games.Dice
import Games.Rational.Dice
/-! Programs with finite rational coins (notes 000010, 000007 and the machine part of 000001) against programs with dice, both ways. -/
open Sylvanite ENNReal
namespace Games.Rational
variable {Q Q' A A' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {x : Prop}

/-- The expectation of an extended non-negative function. -/
noncomputable def mean (d : Dist α) (f : α → ℝ≥0∞) : ℝ≥0∞ := (d.atoms.map fun a => .ofReal (a.2 : ℚ) * f a.1).sum

/-- `a ≤ b`, and `a = b` if `x` holds. -/
def Le (x : Prop) (a b : ℝ≥0∞) : Prop := a ≤ b ∧ (x → b ≤ a)

/-- The challenger `st` answers as the oracle `h` does, on states seen through `φ`; unless `x` holds, it may stop instead. -/
def Answers (x : Prop) (e : ∀ q, R q → A) (φ : σ → τ) (st : Step σ Q A) (h : ∀ q, τ → PMF (R q × τ)) : Prop :=
  ∀ s q (f : A × τ → ℝ≥0∞), Le x (mean (st s q) fun r => f (r.1, φ r.2)) (Ex (h q (φ s)) fun r => f (e q r.1, r.2))

/-- `T` runs as `c` does against all such challengers; unless `x` holds, it may stop instead. -/
def Plays (x : Prop) (e : ∀ q, R q → A) (T : Prog Q A α) (c : Comp Q R α) : Prop :=
  ∀ (σ τ : Type) (φ : σ → τ) st h, Answers x e φ st h → ∀ s f,
    Le x (mean (T.run st s) fun r => f (r.1, φ r.2)) (Ex (c.run h (φ s)) f)

theorem Le.refl (a) : Le x a a := ⟨le_rfl, fun _ => le_rfl⟩
theorem Le.trans {a b c} (h : Le x a b) (h' : Le x b c) : Le x a c := ⟨h.1.trans h'.1, fun y => (h'.2 y).trans (h.2 y)⟩
theorem Le.eq {a b} (h : Le x a b) (y : x) : a = b := h.1.antisymm (h.2 y)

theorem Ex_bind (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) : Ex (p.bind k) f = Ex p fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem Ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  classical
  rw [Ex, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply]
theorem Ex_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) : Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [← PMF.bind_pure_comp, Ex_bind]; simp [Ex_pure]
theorem Ex_unif [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) : Ex (PMF.uniformOfFintype α) f = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  simp [Ex, Finset.mul_sum]

theorem mean_pure (a : α) (f) : mean (.pure a) f = f a := by
  show ([(a, (1 : ℚ))].map _).sum = _
  simp
theorem mean_bind (d : Dist α) (k : α → Dist β) (f) : mean (d.bind k) f = mean d fun a => mean (k a) f := by
  show ((d.atoms.flatMap fun p => (k p.1).atoms.map fun r => (r.1, p.2 * r.2)).map _).sum = _
  unfold mean
  have hd := d.nn
  generalize d.atoms = l at hd
  induction l with
  | nil => rfl
  | cons p l ih =>
    have : (0 : ℝ) ≤ (p.2 : ℚ) := by exact_mod_cast hd p (by simp)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map,
      ih fun q h => hd q (by simp [h]), ← List.sum_map_mul_left]
    simp [Function.comp_def, ofReal_mul this, mul_assoc]
theorem mean_map (d : Dist α) (g : α → β) (f) : mean (d.map g) f = mean d fun a => f (g a) :=
  (mean_bind ..).trans (by simp [mean_pure])
theorem mean_unif (u : List α) (f) : mean (unif u) f = (u.length : ℝ≥0∞)⁻¹ * (u.map f).sum := by
  show ((u.map fun a => (a, (u.length : ℚ)⁻¹)).map _).sum = _
  rcases u with _ | ⟨a, u⟩
  · simp
  · rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun b _ => ?_)
    rw [Function.comp, Rat.cast_inv, ofReal_inv_of_pos (by simp; positivity), Rat.cast_natCast, ofReal_natCast]
theorem mean_mono (d : Dist α) {f g} (h : ∀ a, Le x (f a) (g a)) : Le x (mean d f) (mean d g) :=
  ⟨List.sum_le_sum fun a _ => mul_le_mul_right (h a.1).1 _, fun y => List.sum_le_sum fun a _ => mul_le_mul_right ((h a.1).2 y) _⟩
theorem mean_mono_supp (d : Dist α) {f g} (h : ∀ a, d.Supp a → Le x (f a) (g a)) : Le x (mean d f) (mean d g) := by
  have one {f g : α → ℝ≥0∞} (h : ∀ a, d.Supp a → f a ≤ g a) : mean d f ≤ mean d g := List.sum_le_sum fun a m => by
    rcases (d.nn a m).eq_or_lt with e | e
    · simp [← e]
    · exact mul_le_mul_right (h a.1 ⟨a.2, m, e⟩) _
  exact ⟨one fun a s => (h a s).1, fun y => one fun a s => (h a s).2 y⟩
theorem Ex_mono (p : PMF α) {f g} (h : ∀ a, Le x (f a) (g a)) : Le x (Ex p f) (Ex p g) :=
  ⟨ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a).1 _, fun y => ENNReal.tsum_le_tsum fun a => mul_le_mul_right ((h a).2 y) _⟩

theorem lsum_eq (l : List α) (f : α → ℚ) : lsum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- `mean` is the note's expectation. -/
theorem mean_eq (d : Dist α) (g : α → ℚ) (hg : ∀ a, 0 ≤ g a) : mean d (fun a => .ofReal (g a)) = .ofReal (d.E g : ℚ) := by
  show _ = ENNReal.ofReal (lsum d.atoms fun p => p.2 * g p.1 : ℚ)
  rw [mean, lsum_eq]
  have hd := d.nn
  generalize d.atoms = l at hd
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := fun q h => hd q (List.mem_cons_of_mem p h)
    have h0 := hd p (by simp)
    have : 0 ≤ (l.map fun p => p.2 * g p.1).sum := List.sum_nonneg (by simpa using fun _ a b m e => e ▸ mul_nonneg (h _ m) (hg a))
    simp only [List.map_cons, List.sum_cons, ih h, Rat.cast_add, Rat.cast_mul]
    rw [ofReal_add (by have := hg p.1; positivity) (by exact_mod_cast this), ofReal_mul (by exact_mod_cast h0)]

theorem mean_run_bind (st : Step σ Q A) (T : Prog Q A α) (k : α → Prog Q A β) (s f) :
    mean ((T.bind k).run st s) f = mean (T.run st s) fun r => mean ((k r.1).run st r.2) f := by
  induction T generalizing s with
  | ret a => exact (mean_pure (a, s) fun r => mean ((k r.1).run st r.2) f).symm
  | ask q c ih => exact (mean_bind ..).trans ((congrArg _ (funext fun r => ih _ _)).trans (mean_bind ..).symm)
  | coin d c ih => exact (mean_bind ..).trans ((congrArg _ (funext fun r => ih _ _)).trans (mean_bind ..).symm)

theorem mean_run_via (g : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (T : Prog Q A α) (t s f) :
    mean ((T.via g t).run st s) f = mean (T.run (wrap g st) (t, s)) fun r => f ((r.1, r.2.1), r.2.2) := by
  induction T generalizing t s with
  | ret a => simp only [via, run, mean_pure]
  | ask q c ih => simp only [via, run, mean_run_bind, mean_bind, wrap, mean_map, ih]
  | coin d c ih => simp only [via, run, mean_bind, ih]

theorem die_sum (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℝ≥0∞) :
    (Fintype.card (Fin (r.den - 1 + 1)) : ℝ≥0∞)⁻¹ * ∑ i : Fin (r.den - 1 + 1), (if (i : ℤ) < r.num then u else v) =
      .ofReal r * u + .ofReal (1 - r : ℚ) * v := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hr : (r : ℝ) = n / r.den := by rw [Rat.cast_def, hn]; simp
  obtain ⟨c, hc⟩ : ∃ c, r.den = n + c := Nat.exists_eq_add_of_le (by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [hr, div_le_one hd] at this; exact_mod_cast this)
  have h1r : ((1 - r : ℚ) : ℝ) = c / r.den := by
    push_cast; rw [hr]; field_simp; rw [hc]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => if (i : ℤ) < r.num then u else v), Fintype.card_fin, Nat.sub_add_cancel r.den_pos, h1r, hr, hn,
    ofReal_div_of_pos hd, ofReal_div_of_pos hd, ofReal_natCast, ofReal_natCast, ofReal_natCast]
  nth_rw 2 [hc]
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun i h => if_pos (by exact_mod_cast Finset.mem_range.1 h),
    Finset.sum_congr (s₂ := Finset.range c) rfl fun i h => if_neg (by push_cast; omega)]
  simp [ENNReal.div_eq_inv_mul, mul_add, mul_assoc]

/-- `roll` draws each atom with its weight. -/
theorem roll_mean {S : Faest.Sig} (h : ∀ q, τ → PMF (S.R q × τ)) (t f) (k : β → Faest.Prog S α) (z) (l : List (β × ℚ)) (m : ℚ)
    (h0 : ∀ p ∈ l, 0 ≤ p.2) (hm : (l.map (·.2)).sum ≤ m) :
    .ofReal m * Ex ((dice (roll k z l m)).run h t) f =
      (l.map fun a => ENNReal.ofReal (a.2 : ℚ) * Ex ((dice (k a.1)).run h t) f).sum +
        .ofReal (m - (l.map (·.2)).sum : ℚ) * Ex ((dice z).run h t) f := by
  induction l generalizing m with
  | nil => simp [roll]
  | cons a l ih =>
    obtain ⟨b, p⟩ := a
    have h1 := fun q h => h0 q (List.mem_cons_of_mem _ h)
    have hp : 0 ≤ p := h0 (b, p) (by simp)
    have hl : 0 ≤ (l.map (·.2)).sum := List.sum_nonneg (by simpa using fun _ a m => h1 _ m)
    simp only [List.map_cons, List.sum_cons] at hm ⊢
    rw [add_assoc, ← sub_sub, ← ih (m - p) h1 (by linarith), roll, dice, Comp.run, Ex_bind, Ex_unif]
    simp only [apply_ite dice, apply_ite fun c => Ex (Comp.run h c t) f]
    have hm0 : 0 ≤ m := by linarith
    rw [die_sum _ (div_nonneg hp hm0) (div_le_one_of_le₀ (by linarith) hm0), mul_add, ← mul_assoc, ← mul_assoc,
      ← ofReal_mul (by exact_mod_cast hm0), ← ofReal_mul (by exact_mod_cast hm0)]
    rcases hm0.eq_or_lt with rfl | hm1
    · simp [show p = 0 by linarith]
    · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm1.ne'
      congr 3 <;> push_cast <;> field_simp

theorem roll_le {S : Faest.Sig} (h : ∀ q, τ → PMF (S.R q × τ)) (t f) (k : β → Faest.Prog S α) (z) (d : Dist β) :
    Le (d.mass = 1 ∨ Ex ((dice z).run h t) f = 0) (mean d fun b => Ex ((dice (k b)).run h t) f) (Ex ((dice (roll k z d.atoms 1)).run h t) f) := by
  have m : d.mass = (d.atoms.map (·.2)).sum := (lsum_eq ..).trans (by simp)
  have := roll_mean h t f k z d.atoms 1 d.nn (m ▸ d.mass_le_one)
  simp only [Rat.cast_one, ofReal_one, one_mul] at this
  rw [this, ← m]
  exact ⟨le_self_add, by rintro (y | y) <;> simp [y, mean]⟩

/-- A program of the note runs as its form with dice, exactly so if no coin stops it. -/
theorem toDice_plays (e : ∀ q, R q → A) (a₀ : α) (T : Prog Q A α) (hT : x → Total T) : Plays x e T (dice (toDice e a₀ T)) := by
  intro σ τ φ st h H s f
  induction T generalizing s with
  | ret a => simp only [toDice, dice, run, Comp.run, mean_pure, Ex_pure]; exact .refl _
  | ask q k ih =>
    simp only [toDice, dice, run, Comp.run, mean_bind, Ex_bind]
    have := H s q fun r => Ex ((dice (toDice e a₀ (k r.1))).run h r.2) f
    refine (mean_mono _ fun r => ?_).trans this
    exact ih r.1 (fun y => hT y r.1) r.2
  | coin d k ih =>
    have m : d.mass = (d.atoms.map (·.2)).sum := (lsum_eq ..).trans (by simp)
    have := roll_mean (S := ⟨Q, R⟩) h (φ s) f (fun b => toDice e a₀ (k b)) (.pure a₀) d.atoms 1 d.nn (m ▸ d.mass_le_one)
    simp only [Rat.cast_one, ofReal_one, one_mul] at this
    simp only [toDice, run, mean_bind, this]
    refine (mean_mono_supp _ fun b m => ih b (fun y => (hT y).2 _ m) s).trans ⟨le_self_add, fun y => ?_⟩
    rw [← m, (hT y).1]; simp [mean]

/-- A program with dice runs as its form in the note. -/
theorem ofDice_plays (e : ∀ q, R q → A) (d : ∀ q, A → Option (R q)) (hd : ∀ q r, d q (e q r) = some r) (p : Dice Q R α) :
    Plays x e (ofDice d p) (dice p) := by
  intro σ τ φ st h H s f
  induction p generalizing s with
  | pure a => simp only [ofDice, dice, run, Comp.run, mean_pure, Ex_pure]; exact .refl _
  | unif n k ih =>
    simp only [ofDice, dice, run, Comp.run, mean_bind, Ex_bind]
    refine (mean_mono _ fun i => ih i s).trans ?_
    rw [mean_unif, Ex_unif, Fin.sum_univ_def]; simp only [List.length_finRange, Fintype.card_fin]; exact .refl _
  | query q k ih =>
    simp only [ofDice, dice, run, Comp.run, mean_bind, Ex_bind]
    have := H s q fun r => (d q r.1).elim 0 fun a => Ex ((dice (k a)).run h r.2) f
    simp only [hd, Option.elim_some] at this
    refine (mean_mono _ fun r => ?_).trans this
    cases d q r.1 with
    | some a => exact ih a r.2
    | none => simp only [run, mean_bind, mean_unif]; simpa using Le.refl _

/-- `bind` is `bind`. -/
theorem Plays.bind {e : ∀ q, R q → A} {T : Prog Q A α} {c} {k : α → Prog Q A β} {k'} (h : Plays x e T c) (hk : ∀ a, Plays x e (k a) (k' a)) :
    Plays x e (T.bind k) (c.bind k') := fun σ τ φ st o H s f => by
  rw [mean_run_bind, run_bind, Ex_bind]
  exact (mean_mono _ fun r : α × σ => hk r.1 σ τ φ st o H r.2 f).trans (h σ τ φ st o H s fun r => Ex ((k' r.1).run o r.2) f)

theorem Plays.ret {e : ∀ q, R q → A} (a : α) : Plays x e (.ret a) (.pure a) := toDice_plays e a (.ret a) fun _ => trivial

theorem Plays.ask {e : ∀ q, R q → A} (q) : Plays x e (.ask q .ret) (.query q fun r => .pure (e q r)) :=
  fun σ τ φ st o H s f => by simpa only [run, Comp.run, mean_bind, Ex_bind, mean_pure, Ex_pure] using H s q f

/-- `via` is `sim`. -/
theorem Plays.via {ρ} {e : ∀ q, R q → A} {e' : ∀ q, R' q → A'} {T : Prog Q A α} {c} {g : ρ → Q → Prog Q' A' (A × ρ)}
    {g' : ∀ q, ρ → Comp Q' R' (R q × ρ)} (h : Plays x e T c)
    (hg : ∀ t q, Plays x e' (g t q) ((g' q t).bind fun r : R q × ρ => Comp.pure (e q r.1, r.2))) (t) : Plays x e' (T.via g t) (c.sim g' t) :=
  fun σ τ φ st o H s f => by
    rw [mean_run_via, run_sim, Ex_map]
    refine h _ _ (fun u : ρ × σ => (u.1, φ u.2)) _ _ (fun u q f => ?_) (t, s) fun r => f ((r.1, r.2.1), r.2.2)
    have := hg u.1 q σ τ φ st o H u.2 fun r => f (r.1.1, r.1.2, r.2)
    simpa only [wrap, mean_map, Ex_map, run_bind, Ex_bind, Comp.run, Ex_pure] using this

theorem roll_cost {S : Faest.Sig} {w : S.Q → ℕ} {n} (k : β → Faest.Prog S α) (a₀ : α) (l : List (β × ℚ)) (h0 : ∀ p ∈ l, 0 ≤ p.2)
    (H : ∀ p ∈ l, 0 < p.2 → (dice (k p.1)).Cost w n) (m) : (dice (roll k (.pure a₀) l m)).Cost w n := by
  induction l generalizing m with
  | nil => exact .pure _ _
  | cons p l ih =>
    refine .sample _ _ _ fun i => ?_
    beta_reduce
    split
    · refine H p (by simp) ((h0 p (by simp)).lt_of_ne fun z => ?_)
      simp [← z] at *; omega
    · exact ih (fun q hq => h0 q (by simp [hq])) (fun q hq => H q (by simp [hq])) _

/-- A budget of the note bounds the cost of the form with dice. -/
theorem toDice_cost (e : ∀ q, R q → A) (a₀ : α) (w : Q → ℕ) (T : Prog Q A α) (n) (h : T.Budget w n) : (dice (toDice e a₀ T)).Cost w n := by
  induction T generalizing n with
  | ret a => exact .pure _ _
  | ask q k ih => rw [← Nat.add_sub_cancel' h.1]; exact .query _ _ _ fun r => ih _ _ (h.2 _)
  | coin d k ih => exact roll_cost (S := ⟨Q, R⟩) (fun b => toDice e a₀ (k b)) _ _ d.nn (fun p hp h0 => ih _ _ (h _ ⟨_, hp, h0⟩)) _

/-- The cost of a program with dice is a budget of its form in the note. -/
theorem ofDice_budget (d : ∀ q, A → Option (R q)) (w : Q → ℕ) (p : Dice Q R α) (n) (h : (dice p).Cost w n) : (ofDice d p).Budget w n := by
  induction p generalizing n with
  | pure a => trivial
  | unif m k ih => cases h with | sample _ _ _ h => exact fun b _ => ih b _ (h b)
  | query q k ih =>
    simp only [dice] at h
    generalize hc : Comp.query q (fun i => dice (k i)) = c at h
    cases h with
    | pure => cases hc
    | sample => cases hc
    | query q' k' n' h =>
      cases hc
      simp only [ofDice, Budget]
      refine ⟨Nat.le_add_right .., fun a => ?_⟩
      cases d q a with
      | some r => simpa using ih r _ (h r)
      | none => exact nofun

/-- The law of a uniform entry of a list. -/
noncomputable def entry (u : List A) (hu : u ≠ []) : PMF A := PMF.uniformOfFintype (Fin (u.length - 1 + 1)) |>.map fun i =>
  u[i.1]'(by have := List.length_pos_iff.2 hu; omega)

theorem Ex_entry (u : List A) (hu) (f) : Ex (entry u hu) f = mean (unif u) f := by
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hu
  rw [entry, Ex_map, Ex_unif, mean_unif, ← List.sum_ofFn]
  simp only [List.length_cons, Nat.add_sub_cancel, Fintype.card_fin]
  congr 2; exact List.ofFn_getElem_eq_map (a :: u) f

/-- On a list of all values without repeats it is the uniform law. -/
theorem entry_eq [Fintype A] [Nonempty A] (u : List A) (hu) (hn : u.Nodup) (ha : ∀ a, a ∈ u) : entry u hu = PMF.uniformOfFintype A := by
  classical
  ext a
  have e : u.toFinset = Finset.univ := by ext; simp [ha]
  have := Ex_entry u hu fun b => if b = a then 1 else 0
  rw [mean_unif, ← List.sum_toFinset _ hn, ← List.toFinset_card_of_nodup hn, e, Ex, tsum_eq_single a (by simp +contextual)] at this
  simpa using this

/-- The lazy oracle of the note is the lazy oracle of note 000005. -/
theorem lazy_answers [DecidableEq Q] (u : List A) (hu : u ≠ []) :
    Answers x (fun _ => id) (List.map fun p => (⟨p.1, p.2⟩ : Σ _ : Q, A)) (lazy u) (ro fun _ => entry u hu) := fun s q f => by
  have : Log.get (R := fun _ => A) (s.map fun p => ⟨p.1, p.2⟩) q = look s q := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      by_cases e : p.1 = q
      · subst e; simp [Log.get, look]
      · rw [look, if_neg e, ← ih]; exact List.dlookup_cons_ne (β := fun _ => A) _ ⟨p.1, p.2⟩ (Ne.symm e)
  rw [ro, this, lazy]
  cases look s q with
  | some y => simp only [mean_pure, Ex_pure]; exact .refl _
  | none => simp only [mean_map, Ex_map, Ex_entry]; exact .refl _

/-- The chance of `true` in the note is the mass of `true` in the random-oracle model. -/
theorem Plays.chance [DecidableEq Q] {T : Prog Q A Bool} {c} (h : Plays x (fun _ => id) T c) (u : List A) (hu : u ≠ []) :
    Le x (.ofReal (chance u T : ℚ)) (rom (fun _ => entry u hu) c true) := by
  have := h _ _ _ _ _ (lazy_answers u hu) [] fun r => .ofReal (ind r.1 : ℚ)
  rw [mean_eq _ (fun r : Bool × Table Q A => ind r.1) fun r => by cases r.1 <;> decide] at this
  have e : ∀ p : PMF Bool, p true = Ex p fun b => .ofReal (ind b : ℚ) := fun p => by simp [Ex, ind]
  rw [e, rom, Ex_map]; exact this

end Games.Rational
