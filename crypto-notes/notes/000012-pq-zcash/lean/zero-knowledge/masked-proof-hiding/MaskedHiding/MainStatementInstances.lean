import MaskedHiding.QuantumSimulationBound
/-! Non-vacuity for the main statements. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

/-- every law that depends on a finite table is computed with as many calls as there are points
(so hS and hV of extraction_bound hold for some c, c') -/
theorem computes_all {Pt Val α : Type} [Fintype Pt] [Nonempty Val] (f : (Pt → Val) → Law α) :
    ∃ F, Computes (Fintype.card Pt) F f := by
  have key : ∀ (l : List Pt) (f : (Pt → Val) → Law α), (∀ H H', (∀ p ∈ l, H p = H' p) → f H = f H') →
      ∃ F, Computes l.length F f := by
    intro l
    induction l with
    | nil =>
      intro f h
      obtain ⟨H0⟩ : Nonempty (Pt → Val) := inferInstance
      refine ⟨_, OAlg.coin 0 (f H0) _ fun a => .done 0 a, fun H => ext_E fun g => ?_⟩
      simp [h H H0 (by simp)]
    | cons x l ih =>
      intro f h
      choose F hF using fun y => ih (fun H => f (Function.update H x y)) fun H H' e => h _ _ fun p m => by
        by_cases c : p = x
        · simp [c]
        · simp [c, e p (by simpa [c] using m)]
      refine ⟨_, OAlg.call _ x F fun y => (hF y).1, fun H => ?_⟩
      have := (hF (H x)).2 H
      simp only [Function.update_eq_self] at this
      rw [Reproofs.map_map, this]
  simpa using key univ.toList f fun H H' e => congrArg f (funext fun p => e p (by simp))

variable {F : Type} [Field F] [Finite F]

/-- Seeded draws: one seed, stuck fresh word, two requests.  Inputs (0, 1) against (1, 0) have one
pattern; (0, 0) against (0, 1) agree on side 0 only.  The record is the draw. -/
theorem exampleSeeded :
    let g : (Bool → Bool) → Seeded Unit Unit Unit Bool (F × Unit) Unit Empty F Bool Bool (F × Unit) := fun i =>
      ⟨ret (), fun _ => .req false fun r₁ => .req true fun r₂ => .done (decide (r₂ = r₁)), fun _ _ => (),
        fun _ => .inl (), fun _ => 0, i, fun _ => id, fun _ _ d => d⟩
    ((g id).A ()).Always (fun q' q => (g id).tri q' = (g id).tri q ↔ (g not).tri q' = (g not).tri q) [] ∧
    ((g id).A ()).Reqs 2 ∧ (g id).col = 0 ∧
    ∀ (G : F → F → Bool → F × Unit), 1 - (Nat.card F : ℝ)⁻¹ - (g id).prfs G id
      ≤ adv ((g fun _ => false).real G id) ((g id).real G id) := by
  intro g
  have c : (g id).col = 0 := by simp [Seeded.col, g, Pr]
  refine ⟨by simp [g, Adv.Always, Seeded.tri], by simp [g, Adv.Reqs], c, fun G => ?_⟩
  have := repeated_seed (g fun _ => false) id G id id (fun _ => false) (fun _ _ => true) (ν := (Nat.card F : ℝ)⁻¹)
    (fun _ => by simp only [g, id]; congr!) (fun _ _ => by simp [g, Seeded.tri]) fun _ _ k => by
      have := w_map (unif (F × Unit)) (fun d => d) k
      rw [map_id', w_unif] at this
      simpa [g] using this.ge
  rw [show ({g (fun _ => false) with inp := id} : Seeded ..) = g id from rfl, c, sub_zero] at this
  exact this

/-- hidden_sets gives the search bound: one marked point, hidden among all points -/
theorem exampleHidden {B Pt : Type} [Fintype B] [Finite Pt] [Nonempty Pt] (A : QAdv B Pt Bool Empty Unit Bool)
    (ψ : Vec B) (h1 : ‖ψ‖ = 1) {d T' C' : ℕ} (b : A.Total d T' C' 0) :
    let run := fun h : Pt → Bool => A.pr (fun _ : Unit => h) (fun _ _ => ()) (fun s _ => s) (fun s _ _ => s) () ψ
    |run (fun _ => false) - (unif Pt).E fun z => run fun x => decide (z = x)|
      ≤ 2 * √(d * (T' * (Nat.card Pt : ℝ)⁻¹)) + C' * (Nat.card Pt : ℝ)⁻¹ := by
  have := hidden_sets (unif Pt) (fun _ (_ : Unit) _ => false) (fun z _ x => decide (z = x)) (fun _ _ _ => ())
    (fun _ _ _ => ()) (fun s _ => s) (fun s _ _ => s) (fun _ _ _ => True) (fun _ => True)
    ⟨fun _ _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ _ _ => ⟨trivial, rfl⟩⟩ (fun _ _ n => (n trivial).elim)
    (P := (Nat.card Pt : ℝ)⁻¹) (P' := 0) (by positivity) le_rfl (fun _ x _ => condLe_top (by
      have := w_map (unif Pt) (fun d => d) x
      rw [map_id', w_unif] at this
      simpa using this.ge)) (fun _ q => q.elim) A () ψ h1 b
  simpa only [E_const, mul_zero, add_zero] using this

/-- The hypothesis KS (a straight-line extractor against classical algorithms) is satisfiable: it holds with
error 0 when every accepted output has a witness and the extractor picks one. -/
theorem example_ks {Pt Val Out Wit : Type} [Finite Pt] [Finite Val] [Nonempty Val] [Nonempty Wit]
    (Acc : (Pt → Val) → Out → Prop) (R : Out → Wit → Prop) (h : ∀ H o, Acc H o → ∃ w, R o w) (Q : ℕ) :
    KS Acc (fun o _ => ¬ R o (epsilon (R o))) Q 0 := fun F _ =>
  E_le _ fun H => E_le _ fun r => by rw [if_neg fun c => c.2 (epsilon_spec (h _ _ c.1))]
end MaskedHiding.HidingStatements
