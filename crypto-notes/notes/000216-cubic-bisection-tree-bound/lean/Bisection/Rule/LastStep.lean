import Bisection.Rule.Local
import Bisection.Rule.Rounds

/-! # From the messages to the colors on an edge (Lemma 7.6)

The views from the two ends of an edge give lower bounds for all the messages that enter either end. If these already
give an end the color `c`, then so do the true messages. -/

noncomputable section

open Finset MeasureTheory

namespace Bisection

/-- The vertex takes the color `c` if the third message, as `c` sees it, is `m`. -/
def View.takes (c : Bool) (v : View) (m : ℤ) : Bool := colorOf v.1 (seenBy c v.2.1) (seenBy c v.2.2) (seenBy c m) = c

variable {c : Bool} {k j : ℕ} {p : Masses} {F : Bool → Bool → Bool}

theorem View.Le.takes {v w : View} {m m' : ℤ} (h : v.Le w) (hm : m ≤ m') : v.takes c m → w.takes c m' := by
  obtain ⟨same, ha, hb⟩ := h
  cases c
  · simpa [View.takes, seenBy, same] using mt (colorOf_mono w.1 (neg_le_neg ha) (neg_le_neg hb) (neg_le_neg hm))
  · simpa [View.takes, seenBy, same] using colorOf_mono w.1 ha hb hm

/-- If the lower bounds for the messages give a vertex the color `c`, then so do the true messages. -/
theorem coloring_of_takes (later : k < j) (ℓ : Vertex → Label) (u : Vertex) (i : Fin 3)
    (h : (viewOf c k (branch ℓ u i)).takes c ((viewOf c k (branch ℓ (u.step i) i)).sends c)) : coloring ℓ j u = c := by
  have le : (viewOf c k (branch ℓ u i)).Le
      (ℓ u, seenBy c (message ℓ j (u.step (i + 1)) (i + 1)), seenBy c (message ℓ j (u.step (i + 2)) (i + 2))) :=
    ⟨rfl, favor_le_message c ℓ later.le .., favor_le_message c ℓ later.le ..⟩
  have twice (m : ℤ) : seenBy c (seenBy c m) = m := by cases c <;> simp [seenBy]
  simpa only [View.takes, twice, decide_eq_true_eq, coloring_eq ℓ j u i] using
    le.takes (favor_le_message c ℓ (k := k + 1) later (u.step i) i) h

/-- An event on an edge that can only gain from more ends of the color `c`. The arguments of `F` say which ends have
this color. -/
def IsIncreasing (F : Bool → Bool → Bool) : Prop := ∀ a b a' b' : Bool, (a → a') → (b → b') → F a b → F a' b'

instance : Decidable (IsIncreasing F) := by unfold IsIncreasing; infer_instance

/-- The last factor in (7.8): the event holds if the two ends have the views `v` and `w`. -/
def View.meets (c : Bool) (F : Bool → Bool → Bool) (v w : View) : Bool :=
  F (v.takes c (w.sends c)) (w.takes c (v.sends c))

theorem View.Le.meets {v v' w w' : View} (mono : IsIncreasing F) (hv : v.Le v') (hw : w.Le w') :
    v.meets c F w → v'.meets c F w' :=
  mono _ _ _ _ (hv.takes (hw.sends c)) (hw.takes (hv.sends c))

theorem sum_edgeSum_mul {α : Type} (s : Finset α) (d : α → Grid) (g : α → α → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, edgeSum (d a) (d b) * g a b =
      κ ^ 2 * ∑ x ∈ box, ∑ y ∈ box, ∑ a ∈ s, ∑ b ∈ s, d a x y * d b y x * g a b := by
  simp only [edgeSum, mul_sum, sum_mul, mul_assoc]
  exact sum_comm₂ ..

/-- **Lemma 7.6,** the inequality (7.8). -/
theorem IsBelow.sum_le_probability (h : IsBelow c k p) (later : k < j) (mono : IsIncreasing F) :
    ∑ v ∈ views, ∑ w ∈ views, edgeSum (viewMass p p v) (viewMass p p w) * ind (v.meets c F w) ≤
      (gaussians Site).real {Z | F (coloring (idealLabels Z) j root = c) (coloring (idealLabels Z) j root' = c)} := by
  let law (v : View) : Grid := fun x y => (gridD x y).real {t | viewOf c k t = v}
  let seen (Z : Site → ℝ) : View × View :=
    (viewOf c k (branch (idealLabels Z) root 0), viewOf c k (branch (idealLabels Z) (root.step 0) 0))
  have measurable (e : View × View) : MeasurableSet {Z | seen Z = e} := by
    have side (u : Vertex) (v : View) : MeasurableSet {Z | viewOf c k (branch (idealLabels Z) u 0) = v} :=
      (measurable_branch u 0).comp measurable_idealLabels (measurableSet_viewOf c k v)
    obtain ⟨v, w⟩ := e
    simp only [seen, Prod.mk.injEq]
    exact (side _ v).inter (side _ w)
  calc
    _ ≤ ∑ v ∈ views, ∑ w ∈ views, edgeSum (law v) (law w) * ind (v.meets c F w) := by
      rw [sum_edgeSum_mul, sum_edgeSum_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (sq_nonneg κ)
      exact (h.dominated_views x y).le₂ (h.dominated_views y x) _ (fun _ _ => ind_nonneg _)
        (fun _ _ w le => ind_mono (le.meets mono (.refl w))) fun v _ _ le => ind_mono ((View.Le.refl v).meets mono le)
    _ ≤ ∑ e ∈ views ×ˢ views, (gaussians Site).real {Z | seen Z = e} * ind (e.1.meets c F e.2) := by
      rw [sum_product]
      refine sum_le_sum fun v _ => sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (ind_nonneg _)
      simp only [seen, Prod.mk.injEq]
      exact edgeSum_le (measurableSet_viewOf c k v) (measurableSet_viewOf c k w) (fun _ _ => measureReal_nonneg)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) root 0
    _ = (gaussians Site).real {Z | (seen Z).1.meets c F (seen Z).2} :=
      sum_measureReal_mul_ind _ measurable (by simp [seen, viewOf_mem]) fun e => e.1.meets c F e.2
    _ ≤ _ := measureReal_mono fun Z => mono _ _ _ _
      (fun takes => decide_eq_true (coloring_of_takes later _ root 0 takes))
      fun takes => decide_eq_true (coloring_of_takes later _ (root.step 0) 0 (by rwa [Vertex.step_step]))

end Bisection
