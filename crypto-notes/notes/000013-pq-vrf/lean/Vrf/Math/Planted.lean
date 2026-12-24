import Vrf.Math.PiLaws
/-! # Hidden points of uniform tables

A uniform table may be drawn again at some points. A program notices a change of its oracles only by a call at which the answers
differ. If the place of the change is hidden, few calls find it. -/
noncomputable section
namespace Vrf.Math
open Classical Common Common.Subgaussian Function
open scoped ENNReal
variable {Q ι α A B Ω : Type} {R : Q → Type}

/-- Two numbers within `e` of each other. -/
def Nearby (a b e : ℝ≥0∞) : Prop := a ≤ b + e ∧ b ≤ a + e
namespace Nearby
variable {a b c e e' : ℝ≥0∞}
theorem of_eq (h : a = b) : Nearby a b e := ⟨h ▸ le_self_add, h ▸ le_self_add⟩
theorem symm (h : Nearby a b e) : Nearby b a e := ⟨h.2, h.1⟩
theorem mono (h : Nearby a b e) (l : e ≤ e') : Nearby a b e' := ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
theorem trans (h : Nearby a b e) (h' : Nearby b c e') : Nearby a c (e + e') :=
  ⟨h.1.trans (by rw [add_comm e, ← add_assoc]; gcongr; exact h'.1), h'.2.trans (by rw [← add_assoc]; gcongr; exact h.2)⟩
theorem add_left (h : Nearby a b e) (c : ℝ≥0∞) : Nearby (c + a) (c + b) e :=
  ⟨by rw [add_assoc]; exact add_le_add_right h.1 _, by rw [add_assoc]; exact add_le_add_right h.2 _⟩
theorem of_le_one (ha : a ≤ 1) (hb : b ≤ 1) (he : 1 ≤ e) : Nearby a b e := ⟨(ha.trans he).trans le_add_self, (hb.trans he).trans le_add_self⟩
/-- Equal unless `P` holds. -/
theorem except {P : Prop} (ha : a ≤ 1) (hb : b ≤ 1) (h : ¬ P → Nearby a b e) : Nearby a b (ind P + e) := by
  by_cases p : P
  · exact of_le_one ha hb (by rw [ind_pos p]; exact le_self_add)
  · exact (h p).mono le_add_self
theorem mean (p : PMF α) {f g d : α → ℝ≥0∞} (h : ∀ x, Nearby (f x) (g x) (d x)) : Nearby (mean p f) (mean p g) (mean p d) :=
  ⟨(mean_mono p fun x _ => (h x).1).trans_eq (mean_add ..), (mean_mono p fun x _ => (h x).2).trans_eq (mean_add ..)⟩
theorem mean' (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, Nearby (f x) (g x) e) : Nearby (Common.mean p f) (Common.mean p g) e :=
  mean_const p e ▸ mean p h
theorem sum [Fintype ι] {f g d : ι → ℝ≥0∞} (h : ∀ i, Nearby (f i) (g i) (d i)) : Nearby (∑ i, f i) (∑ i, g i) (∑ i, d i) :=
  ⟨(Finset.sum_le_sum fun i _ => (h i).1).trans_eq Finset.sum_add_distrib,
    (Finset.sum_le_sum fun i _ => (h i).2).trans_eq Finset.sum_add_distrib⟩
theorem abs_le (h : Nearby a b e) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (he : e ≠ ⊤) : |a.toReal - b.toReal| ≤ e.toReal :=
  _root_.abs_le.2 ⟨by linarith [toReal_le_add ha he h.2], by linarith [toReal_le_add hb he h.1]⟩
end Nearby

/-- After a call that `Z` marks, the result is false. -/
def Dooms (Z : Q → Prop) : Prog Q R Prop → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Dooms Z (k b)
  | .ask x k => (Z x → ∀ r, Leaves Not (k r)) ∧ ∀ r, Dooms Z (k r)
theorem dooms_none (p : Prog Q R Prop) : Dooms (fun _ => False) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨False.elim, ih⟩
theorem mean_doomed (g : (x : Q) → R x) {p : Prog Q R Prop} (h : Leaves Not p) : mean (fixed g p) ind = 0 := by
  induction p with
  | ret a => exact (mean_pure _ _).trans (ind_neg h)
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b (h b)).trans (mean_const ..))
  | ask x k ih => exact ih _ (h _)
/-- **A hidden change.** The oracles `G u` depend on a draw `u`. At each call they differ from `G₀` with chance at most `ε`, or the call dooms
the run. -/
theorem hidden_change (U : PMF Ω) (G : Ω → (x : Q) → R x) (G₀ : (x : Q) → R x) {o : Q → Bool} {Z : Q → Prop} {ε : ℝ≥0∞}
    (h : ∀ x, ¬ Z x → mean U (fun u => ind (G u x ≠ G₀ x)) ≤ (o x).toNat * ε) {p : Prog Q R Prop} {q : ℕ} (hp : p.Calls o q)
    (hz : Dooms Z p) : Nearby (mean U fun u => mean (fixed (G u) p) ind) (mean (fixed G₀ p) ind) (q * ε) := by
  induction p generalizing q with
  | ret a => exact .of_eq (mean_const U (mean (.pure a) ind))
  | draw l k ih =>
    simp only [fixed, mean_bind]; rw [mean_comm]
    exact .mean' _ fun b => ih b (hp b) (hz b)
  | ask x k ih =>
    by_cases z : Z x
    · exact .of_eq (((mean_congr _ fun u _ => mean_doomed _ (hz.1 z _)).trans (mean_const ..)).trans (mean_doomed _ (hz.1 z _)).symm)
    have a : Nearby (mean U fun u => mean (fixed (G u) (k (G u x))) ind) (mean U fun u => mean (fixed (G u) (k (G₀ x))) ind) _ :=
      .mean U fun u => .except (P := G u x ≠ G₀ x) (e := 0) (mean_le_one _ ind_le_one) (mean_le_one _ ind_le_one)
        fun e => .of_eq (by rw [not_not.1 e])
    refine (a.trans (ih _ (hp.2 _) (hz.2 _))).mono ?_
    simp only [add_zero]
    refine (add_le_add_left (h x z) _).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]

variable [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
/-- A uniform table, drawn again at the points `a i`. -/
theorem mean_plant [Fintype ι] [DecidableEq ι] {a : ι → A} (ha : Injective a) (φ : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) φ = mean (unif (A → B)) fun f => mean (unif (ι → B)) fun p => φ (extend a p f) := by
  have e : Involutive fun z : (A → B) × (ι → B) => (extend a z.2 z.1, z.1 ∘ a) := fun z => by
    refine Prod.ext (funext fun y => ?_) (funext fun i => ha.extend_apply _ _ i)
    by_cases h : ∃ i, a i = y
    · obtain ⟨i, rfl⟩ := h; exact ha.extend_apply _ _ i
    · simp [extend_apply' _ _ _ h]
  have := mean_unif_equiv e.toPerm fun z => φ z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa using this.symm
/-- The same at one point. -/
theorem mean_redraw (a : A) (φ : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) φ = mean (unif (A → B)) fun f => mean (unif B) fun b => φ (update f a b) := by
  have e : Involutive fun z : (A → B) × B => (update z.1 a z.2, z.1 a) := fun z => by simp
  have := mean_unif_equiv e.toPerm fun z => φ z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa using this.symm
omit [Fintype A] [DecidableEq A] in
theorem mean_guess (b : B) : mean (unif B) (fun y => ind (y = b)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by rw [mean_ind_eq, unif_apply]
theorem mean_entry (a : A) (φ : B → ℝ≥0∞) : mean (unif (A → B)) (fun f => φ (f a)) = mean (unif B) φ := by
  rw [mean_redraw a]; simp
theorem mean_two_entries {a a' : A} (h : a ≠ a') : mean (unif (A → B)) (fun f => ind (f a' = f a)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [mean_redraw a']; simp [update_of_ne h, mean_guess]
omit [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
/-- A union bound over a finite type. -/
theorem mean_exists_le [Fintype ι] (p : PMF α) {E : ι → α → Prop} {ε : ℝ≥0∞} (h : ∀ i, mean p (fun x => ind (E i x)) ≤ ε) :
    mean p (fun x => ind (∃ i, E i x)) ≤ Fintype.card ι * ε := by
  have := mean_ind_exists_le Finset.univ p E
  simp only [Finset.mem_univ, true_and] at this
  exact this.trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))
theorem pr_table (ω : PMF Ω) (g : Ω → (x : Q) → R x) (p : Prog Q R Prop) :
    (Core.table ω g).Pr p = (mean ω fun w => mean (fixed (g w) p) ind).toReal := by
  rw [Env.Pr, law_table, ← mean_ind_true, mean_bind]
end Vrf.Math
