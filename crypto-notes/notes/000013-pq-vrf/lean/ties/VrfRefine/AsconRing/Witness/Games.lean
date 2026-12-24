import VrfRefine.AsconRing.Witness
import VrfRefine.AsconRing.Proof.Games
import Vrf.Ring.Witness.Hashed
/-! # The premises of the games hold, and broken code loses them -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code MeasureTheory
open Vrf.Core hiding table
/-- Outputs of the calls can be cut into the model's answers, and some outside calls compute all tables. -/
theorem family_met : Nonempty (setup.Outputs lanes In Bytes) ∧ ∀ ω u, ∃ F, Family ω u F :=
  ⟨outputs_exist .., fun _ u => ⟨fun _ => (computes_met u _).choose, fun _ => (computes_met u _).choose_spec⟩⟩
/-- A bound in the sense of Below bounds the mean, and a sure event has no bound below one. -/
theorem below_pins {ω} : (∀ (f : Tabs ω → ℝ) b, Integrable f (uniform ω) → (Below f b ↔ ∫ t, f t ∂uniform ω ≤ b)) ∧
    ∀ b, Below (ω := ω) (fun _ => 1) b ↔ 1 ≤ b := by
  have a (f : Tabs ω → ℝ) (b) (i : Integrable f (uniform ω)) : Below f b ↔ ∫ t, f t ∂uniform ω ≤ b :=
    ⟨fun ⟨_, l, j, e⟩ => (integral_mono i j l).trans e, fun e => ⟨f, le_rfl, i, e⟩⟩
  have : IsProbabilityMeasure (uniform ω) := by unfold uniform; infer_instance
  exact ⟨a, fun b => by rw [a _ _ (integrable_const _)]; simp⟩
theorem read_empty (g l x m) : Vrf.Vole.val g (model.verify l x m (strings.read empty)) = none :=
  verify_none (g := g) (x := x) (m := m) (π := _) (h := .inr (read_eq decode_empty))
/-- Control: a verifier that accepts all strings loses the game on counts, at all tables, with a claim that costs no call. -/
theorem lax_loses (c : strings.Code) (ω) (t : Tabs ω) (g) : let c' : strings.Code := { c with verify := fun _ _ _ _ => some (0 : Out) }
    let A : Unit → Prog _ (Calls ω) (List strings.Claim) := fun _ => pure [([], empty, empty, empty)]
    Owns A 0 0 0 1 ∧ (c'.ring (Calls ω)).exceeds (.fixed t) A = 1 ∧ ¬ strings.Carries c' (.fixed g) := by
  intro c' A
  have one {P} {O : P → Type} (E : Env P O) : (c'.ring O).exceeds E (fun _ => pure [([], empty, empty, empty)]) = 1 :=
    (Vrf.Math.pr_pure E _).trans (if_pos ⟨⟨empty, fun _ m => congrArg (·.2.1) (List.mem_singleton.1 m)⟩, Nat.one_pos⟩)
  refine ⟨⟨trivial, trivial, trivial, le_rfl⟩, one _, fun h => ?_⟩
  have k := h.2.1 fun _ => pure [([], empty, empty, empty)]
  have z : Wire.verdict (M := model) g (strings.claim ([], empty, empty, empty)) = none :=
    read_empty g _ _ _
  rw [one, Vrf.Core.Ring.exceeds, Vrf.Math.fixed_pr] at k
  erw [Vrf.Math.fixed_seq, PMF.pure_bind, Vrf.Math.fixed_seq, Vrf.Math.fixed_mapM g _ _ _ fun d _ => Wire.fixed_check strings_exact d,
    PMF.pure_bind] at k
  simp [z, PMF.pure_apply] at k
  linarith
/-- Control: the crate with a prover that hands out the empty string leaves a gap for sure, with a request that costs no call. -/
theorem mute_loses {ω u F} (hF : Family ω u F) (t : Tabs ω) :
    let c : strings.Code := { code (F t) u with prove := fun _ _ _ _ _ => .pure (some empty, ()) }
    let A : strings.Player (Calls ω) 1 (strings.Request 1) := fun pk => pure (0, List.replicate 1024 (pk 0), empty, empty, ())
    Asks A 0 0 0 0 ∧ (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) ∧
      ((c.ring (Calls ω)).system 1 false).chance (.fixed t) (c.ring (Calls ω)).gaps A = 1 := by
  intro c A
  have z (l x m) : (code (F t) u).verify l x m empty = none := by_contra fun n => n (((code_fits single (hF t)).sound _ _ _ _ n).trans
    (read_empty _ _ _ _))
  refine ⟨fun _ => ⟨trivial, trivial, trivial, trivial⟩, fun _ => List.length_replicate, ?_⟩
  simp only [System.chance, System.game, Quantum.Code.run, Vrf.Math.fixed_pr, Vrf.Math.fixed_seq, Vrf.Math.fixed_map, ← mean_ind_true,
    mean_bind, mean_map, A, serve_pure, Vrf.Math.fixed_pure, mean_pure, Vrf.Core.Ring.gaps, Vrf.Math.fixed_sample, c, Option.elim, z]
  rw [mean_congr _ (g' := fun _ => 1) fun v _ => ind_pos ⟨List.mem_replicate.2 ⟨by decide, rfl⟩, (eq_or_ne _ _).imp_right Ne.symm⟩, mean_const]
  rfl
end VrfRefine.AsconRing
