import Vrf.Ring.Quantum.Proof.AnyKey
/-! # Pins and controls for the quantum trial game: one input, and keys and values are bits -/
noncomputable section
namespace Vrf.Ring.Owned.Witness
open Common Classical Function Vrf.Qrom
open scoped ENNReal

abbrev Bits' := QPlayer (fun _ : Empty => Unit) Unit Bool Bool Unit Unit
abbrev coin : PMF Unit := .pure ()
abbrev hit : QGoal Unit Bool Bool Unit Unit := qhitsAll (j := 1) (fun _ => ()) fun _ => {true}
abbrev steer (c : ℕ) : QGoal Unit Bool Bool Unit Unit := qsteers 0 c (fun _ => ()) fun _ => {true}
/-- Two public keys, each alone in its ring, have one output. -/
def equal : QGoal Unit Bool Bool Unit Unit := fun _ l => ∃ y, l = [⟨[true], (), y⟩, ⟨[false], (), y⟩]
def try' (k : Bool) (f : Bool → Bits') : Bits' := .ask (.inl (.inr (k, ()))) f
def tell' (l : List Bool) (f : Bits') : Bits' := .ask (.inr (l, ())) fun _ => f
/-- One query, and its answer as the output. -/
def once : Bits' := try' true fun y => .ret [⟨[true], (), y⟩]
/-- Two queries, and the better key is shown and used. -/
def better : Bits' := try' true fun y => try' false fun y' => tell' [y] (.ret [⟨[y], (), y || y'⟩])

def four (φ : Bool × Bool → Prop) : ℝ := ((if φ (true, true) then 1 else 0) + (if φ (true, false) then 1 else 0) +
  ((if φ (false, true) then 1 else 0) + (if φ (false, false) then 1 else 0))) / 4
theorem two_bits {A : Type} [Fintype (A → Bool)] (e : (A → Bool) ≃ Bool × Bool) (φ : (A → Bool) → Prop) :
    (mean (unif (A → Bool)) fun T => ind (φ T)).toReal = four fun u => φ (e.symm u) := by
  rw [← mean_unif_congr e.symm, mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ind_ne_top _]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ind, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
def keys : (Bool × Unit → Bool) ≃ Bool × Bool :=
  ⟨fun T => (T (true, ()), T (false, ())), fun u z => if z.1 then u.1 else u.2, fun _ => funext fun | (true, _) | (false, _) => rfl, fun _ => rfl⟩
theorem trial_eq {G : Type} {RG : G → Type} (g : Table RG) (Φ : QGoal Unit Bool Bool Unit Unit) (P : QPlayer RG Unit Bool Bool Unit Unit) :
    qtrial (.fixed g) coin Φ P = (mean (unif (Bool × Unit → Bool)) fun T => mean (fixed (Math.join g T) (P.run coin))
      fun r => ind ((∀ o ∈ r.1, ∃ pk ∈ o.keys, T (pk, o.x) = o.y) ∧ Φ r.2 r.1)).toReal := by
  rw [qtrial, Normal.beside_pr, Math.fixed_pr, Math.fixed_aside, random_unif, ← mean_ind_true]
  simp only [mean_bind, Math.fixed_fill, Math.fixed_seq, fair_fixed, Math.fixed_pure, mean_pure, not_exists, not_and, not_forall, not_not]
  congr! 7 with T r
  simp [Math.join]
theorem closed_eq (Φ) (P : Bits') (r : (Bool × Unit → Bool) → _) (h : ∀ T, fixed (Math.join (fun _ => ()) T) (P.run coin) = .pure (r T)) :
    qtrial .closed coin Φ P = four fun u => (∀ o ∈ (r (keys.symm u)).1, ∃ pk ∈ o.keys, keys.symm u (pk, o.x) = o.y) ∧
      Φ (r (keys.symm u)).2 (r (keys.symm u)).1 := by
  rw [Env.closed, trial_eq]; simp only [h, mean_pure]; exact two_bits keys _
theorem steer_iff (c k) (l) : steer c [((k, ()), ())] l ↔ k.toFinset.card ≤ c ∧ ∃ o ∈ l, (∀ a ∈ o.keys, a ∈ k) ∧ o.y = true := by
  have i : (fun a b => propDecidable (a = b)) = instDecidableEqBool := Subsingleton.elim ..
  refine ⟨fun ⟨late, e, early, eq, len, w⟩ => ?_, fun w => ⟨[], _, [], rfl, rfl, by rw [← i] at w; simpa using w⟩⟩
  obtain rfl := List.length_eq_zero_iff.1 len
  obtain ⟨rfl, e⟩ := List.append_inj' (s₁ := []) eq rfl
  obtain rfl := List.singleton_inj.1 e
  rw [← i]; simpa using w
/-- Pins: a message is logged with its coin. A true answer is fair, a guess is fair half the time, and an output in an empty ring never. -/
theorem trial_pins : (∀ (β : PMF Bool) (m : List Bool × Unit), Talks.run (R := fun _ : Empty => Unit) β (.ask (.inr m) .ret) =
      (fun b => (b, [(m, b)])) <$> sample β) ∧
    qtrial .closed coin (fun _ l => l.length = 1) once = 1 ∧
    qtrial .closed coin (fun _ _ => True) (.ret [⟨[true], (), true⟩] : Bits') = 1 / 2 ∧
    qtrial .closed coin (fun _ _ => True) (.ret [⟨[true, false], (), true⟩] : Bits') = 3 / 4 ∧
    qtrial .closed coin (fun _ _ => True) (.ret [⟨[], (), true⟩] : Bits') = 0 := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [closed_eq _ _ (fun T => ([⟨[true], (), T (true, ())⟩], [])) fun _ => rfl]; simp [four]; norm_num
  all_goals rw [closed_eq _ _ _ fun _ => rfl]; simp [four, keys] <;> norm_num
/-- One query hits a set of density 1/2 with chance 1/2, and two with chance 3/4, so the work is needed in both bounds. A key that
is not shown with the message does not count, nor do more keys than `c`, nor a run with no message. -/
theorem trial_needs : Counted first onLast 1 0 0 1 once ∧ Counted first onLast 1 0 0 2 better ∧
    qtrial .closed coin hit once = 1 / 2 ∧ qtrial .closed coin hit better = 3 / 4 ∧ qtrial .closed coin (steer 1) better = 3 / 4 ∧
    qtrial .closed coin (steer 1) (tell' [true] once) = 1 / 2 ∧ qtrial .closed coin (steer 1) (tell' [false] once) = 0 ∧
    qtrial .closed coin (steer 1) (tell' [true, false] once) = 0 ∧ qtrial .closed coin (steer 1) once = 0 := by
  have told (l T) : fixed (Math.join (fun _ => ()) T) ((tell' l once).run coin) = .pure ([⟨[true], (), T (true, ())⟩], [((l, ()), ())]) :=
    PMF.pure_bind ..
  have best (T) : fixed (Math.join (fun _ => ()) T) (better.run coin) =
    .pure ([⟨[T (true, ())], (), T (true, ()) || T (false, ())⟩], [(([T (true, ())], ()), ())]) := PMF.pure_bind ..
  refine ⟨(Counted.classical (by exact ⟨le_rfl, fun _ => trivial⟩)).mono zero_le le_rfl le_rfl le_rfl,
    (Counted.classical (by exact ⟨by decide, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)).mono zero_le le_rfl le_rfl le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [closed_eq _ _ (fun T => ([⟨[true], (), T (true, ())⟩], [])) fun _ => rfl]
    simp [four, keys, qhitsAll]; norm_num
  · rw [closed_eq _ _ _ best]; simp [four, keys, qhitsAll]; norm_num
  · rw [closed_eq _ _ _ best]; simp [four, keys, steer_iff]; norm_num
  · rw [closed_eq _ _ _ (told _)]; simp [four, keys, steer_iff]; norm_num
  · rw [closed_eq _ _ _ (told _)]; simp [four, keys, steer_iff]
  · rw [closed_eq _ _ _ (told _)]; simp [four, keys, steer_iff]
  · rw [closed_eq _ _ (fun T => ([⟨[true], (), T (true, ())⟩], [])) fun _ => rfl]; simp [qsteers, four]
/-- No player ties the outputs of two keys more than half the time. -/
theorem equal_le {G : Type} {RG : G → Type} {E : Env G RG} (hE : Quantum.Tabled E all) (P : QPlayer RG Unit Bool Bool Unit Unit) :
    qtrial E coin equal P ≤ 1 / 2 := by
  rw [qtrial, Normal.beside_pr]
  refine Normal.pr_le_const hE (by norm_num) fun g => ?_
  have := trial_eq g equal P
  rw [qtrial, Normal.beside_pr, Math.fixed_pr] at this
  rw [this]
  refine (ENNReal.toReal_mono (mean_ind_ne_top _ fun T => T (true, ()) = T (false, ())) (mean_mono _ fun T _ => mean_le _ fun r _ =>
    ind_mono ?_)).trans ?_
  · rintro ⟨fair, y, e⟩
    rw [e] at fair; simp at fair; rw [fair.1, fair.2]
  · rw [two_bits keys]; simp [four, keys]; norm_num
end Vrf.Ring.Owned.Witness
