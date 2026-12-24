import Vrf.Hash.Clock.Proof.Second
import Vrf.Hash.Clock.Statement
/-! The bound for the game on values. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Shape Vrf.Ahead Abs
open scoped ENNReal
variable {s : Shape} {Msg α : Type} [Finite Msg] {P : Player (Say.Reply (s := s) (Msg := Msg)) (Point s Msg) Node α} {x e : ℝ}

theorem genuine (hP : Rule P μ x e) : (mean (U ((Name s → Node) × Rows s Msg)) fun w => mean (U (Point s Msg ⊕ Name s → Node)) fun T =>
      val (host (send w.1 w.2) fun u => u.read w.1 w.2 T true) (fun _ u => ind (∃ f ∈ u.last, Own w.1 w.2 f ∧ u.New f)) P start) ≤
      .ofReal ((√((√(μ + e) + x) ^ 2 + μ + e) + x) ^ 2) := by
  have key := hP _ _ (U (((Name s → Node) × Rows s Msg) × (Point s Msg ⊕ Name s → Node))) start (fun w => send w.1.1 w.1.2)
    (fun b w u => u.read w.1.1 w.1.2 w.2 b) (fun w u => u.Hit w.1.1 w.1.2) (fun w _ u => ∃ f ∈ u.last, Own w.1.1 w.1.2 f ∧ u.New f)
    ((√(μ + e) + x) ^ 2 + μ) (by positivity) (fun _ _ _ => read_same) (fun P' => ?_) ?_
  · rwa [U_prod] at key
  all_goals simp only [U_prod]
  · rw [mean_comm]
    refine mean_le _ fun D _ => (mean_comm ..).trans_le (mean_le _ fun T _ => le_trans (mean_mono _ fun y _ => val_mono _ ?_ _ _)
      (unseen D T (fun r _ => r.elim (.inl 0) aim) P' start))
    exact fun r u => ind_mono fun ⟨p, a, h⟩ => by rw [show r = some p from a]; exact hit_aim h
  · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans ?_ (add_le_add (again hP) (show (mean (U (Name s → Node)) fun y => mean (U (Rows s Msg)) fun D =>
      mean (U (Point s Msg ⊕ Name s → Node)) fun T => val (host (send y D) fun u => u.read y D T false)
        (fun _ u => ind (∃ z, ¬ u.Seen D z ∧ (u.target D).test z (y z))) P start) ≤ _ from ?_))
    · rw [← mean_add]
      refine mean_mono _ fun y _ => ?_
      rw [mean_comm (U (Point s Msg ⊕ Name s → Node)), ← mean_add]
      refine mean_mono _ fun D _ => ?_
      rw [← mean_add]
      refine mean_mono _ fun T _ => ?_
      rw [← val_add]
      refine val_sim (r := fun u u' => u = u' ∧ u.Inv D) ?_ ?_ P ⟨rfl, inv_start⟩
      · rintro c u _ ⟨rfl, i⟩
        refine ⟨rfl, rfl, ?_⟩
        cases c; exacts [i.step _, i, i]
      · rintro _ u _ ⟨rfl, i⟩
        exact (ind_mono fun ⟨f, l, o, n⟩ => (own_cases i l o n).symm).trans (ind_or_le ..)
    · rw [mean_comm]
      exact mean_le _ fun D _ => (mean_comm ..).trans_le (mean_le _ fun T _ => unseen D T (fun _ u => u.target D) P start)

/-- The values of a table. -/
def sol (H : Point s Msg ⊕ Name s → Node) : Name s → Node := (solves H).exists.choose
omit [Finite Msg] in
theorem sol_iff (H : Point s Msg ⊕ Name s → Node) (y) : H ∘ pt y = y ↔ y = sol H :=
  ⟨fun h => (solves H).unique h (solves H).exists.choose_spec, fun h => h ▸ (solves H).exists.choose_spec⟩
def value (P : Player (Say.Reply (s := s) (Msg := Msg)) (Point s Msg) Node α) (g : Point s Msg → Node) (y : Name s → Node) : ℝ≥0∞ :=
  val (host (send y (rows g y)) fun _ => g) (fun _ u => ind (∃ f ∈ u.last, Accepts g y f ∧ u.New f)) P start
theorem core (hP : Rule P μ x e) : (mean (U (Point s Msg ⊕ Name s → Node)) fun H => value P (H ∘ .inl) (sol H)) ≤
    .ofReal (s.clash + (√(s.checks * μ + e) + x) ^ 2 + (√((√(μ + e) + x) ^ 2 + μ + e) + x) ^ 2) := by
  have c : 0 ≤ s.clash := by unfold Shape.clash; positivity
  rw [add_assoc, add_comm, ENNReal.ofReal_add (by positivity) c, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (program pt sol sol_iff (fun H y => value P (H ∘ .inl) y) fun _ _ => val_le _ (fun _ _ => ind_le_one _) _ _).trans
    (add_le_add (le_trans ?_ (add_le_add (second hP) (genuine hP))) apart)
  rw [← mean_add, U_prod]
  refine mean_mono _ fun y _ => ?_
  simp only [← mean_add, ← val_add]
  rw [← U_extend (dpt_one (y := y)), mean_comm, ← U_equiv cur.symm]
  refine mean_mono _ fun D _ => mean_mono _ fun T _ => ?_
  by_cases i : Injective (pt (Msg := Msg) y)
  swap; · simp [ind_neg i]
  rw [ind_pos i, one_mul, funext (read_true i)]
  refine le_trans (le_of_eq ?_) (val_mono _ (g := fun _ u => ind (∃ f ∈ u.last, Accepts (real y D T) y f ∧ u.New f))
    (fun _ u => le_trans (ind_mono fun ⟨f, l, a, n⟩ => ?_) (ind_or_le ..)) P start)
  · rw [value]; congr 2; exact congrArg _ rows_real
  · by_cases o : Own y D f
    exacts [.inr ⟨f, l, o, n⟩, .inl ⟨i, f, l, n.1, a, o⟩]
end Vrf.Hash.Clock
