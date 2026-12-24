import VrfRefine.AsconRing.Proof.AesTransfer
import VrfRefine.AsconRing.Witness.Games
/-! # The premises of the games on the crate's calls hold, and broken code loses them -/
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Common Function Vrf.Ring Vrf.Ring.Code Vrf.Ring.Scheme Vrf.Qrom MeasureTheory
open Vrf.Core hiding table
/-- Some outside calls compute the tables of each draw of hashes and ciphers, and draws have mass one. -/
theorem drawn_met (ω) : (∃ F, Drawn (aesRun ω) .Aes withPerms F) ∧ IsProbabilityMeasure (draws ω) :=
  have : IsProbabilityMeasure (uniform ω) := by unfold uniform; infer_instance
  ⟨⟨fun _ => (computes_met .Aes _).choose, fun _ => (computes_met .Aes _).choose_spec⟩, by unfold draws; infer_instance⟩
/-- Both ciphers answer in both directions, by one permutation for each key. -/
theorem ciphers_pinned {ω} (o : Draw ω) : let t c := withPerms o (.inl (.inr (.inr c)))
    (∀ k x, t (.inl (k, true, x)) = o.2.1 k x ∧ t (.inl (k, false, o.2.1 k x)) = x) ∧
    ∀ k x, t (.inr (k, true, x)) = o.2.2 k x ∧ t (.inr (k, false, o.2.2 k x)) = x :=
  ⟨fun _ _ => ⟨rfl, Equiv.symm_apply_apply ..⟩, fun _ _ => ⟨rfl, Equiv.symm_apply_apply ..⟩⟩
variable {Z Ω : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : design.Z) → Prog Z R (design.RZ z)}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- A bound in the sense of Capped bounds the mean, and a sure event has no bound below one. -/
theorem capped_pins : (∀ (f : Ω → ℝ) b, Integrable f μ → (Capped μ f b ↔ ∫ o, f o ∂μ ≤ b)) ∧ ∀ b, Capped μ (fun _ => 1) b ↔ 1 ≤ b := by
  have a (f : Ω → ℝ) (b) (i : Integrable f μ) : Capped μ f b ↔ ∫ o, f o ∂μ ≤ b :=
    ⟨fun ⟨_, _, l, j, e⟩ => (integral_mono i j.1 l).trans (j.2.trans_le e), fun e => ⟨f, _, le_rfl, ⟨i, rfl⟩, e⟩⟩
  exact ⟨a, fun b => by rw [a _ _ (integrable_const _)]; simp⟩
omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- The games run the code of Statement/Games.lean, and the owner's game judges what that code accepts. -/
theorem crate_reads (X u) : (crateCode ρ X u).ring (Reach ρ) = (code X u).ring (Reach ρ) ∧
    ∀ (c : (spelt ρ).Code) t (N B : Type) (κ : PMF B) (Φ : QGoal In Block Out N B) l, steered c t κ Φ (pure l) =
      if Φ [] (l.filterMap fun d => (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩)) then 1 else 0 :=
  ⟨rfl, fun _ _ _ _ _ _ _ => Vrf.Math.pr_pure ..⟩
variable {t : Ω → (y : _) → Reach ρ y} {E₀ : Env Z R} (c : (spelt ρ).Code)
/-- A verifier that accepts all strings. -/
def lax : (spelt ρ).Code := { c with verify := fun _ _ _ _ => some (0 : Out) }
/-- Control: it meets no bound below one on counts, with a claim that costs no call. -/
theorem lax_unowned {ε} (h : Owned μ t E₀ (fun _ => lax c) ε) : 1 ≤ ε 0 0 0 1 := by
  have k := ((h 0 0 0 1).1 (fun _ => pure [([], empty, empty, empty)]) le_rfl
    (((closed _ _ _ _ _ _).2 _ _ _ _ ((closed _ _ _ _ _ _).1 0 (by trivial))).1 _ _ _ _ zero_le_one le_rfl le_rfl le_rfl)).2.2
  have one (o) : ((lax c).ring (Reach ρ)).exceeds (.fixed (t o)) (fun _ => pure [([], empty, empty, empty)]) = 1 :=
    (Vrf.Math.pr_pure _ _).trans (if_pos ⟨⟨empty, fun _ m => congrArg (·.2.1) (List.mem_singleton.1 m)⟩, Nat.one_pos⟩)
  rw [funext one, capped_pins.2] at k
  refine k.trans_eq (add_eq_left.2 ?_)
  have e : (ringsOn ρ).rings (Y := Out) (List.map (spelt ρ).claim [([], empty, empty, empty)]) = [] := by
    have : (ringsOn ρ).sub ((spelt ρ).claim ([], empty, empty, empty)) = none :=
      congrArg (Option.bind · _) (ring_none (N := 1024) (l := []) (by decide))
    rw [Listed.rings, List.map_singleton, List.filterMap_cons, this]; rfl
  refine (congrArg (fun f => (PMF.bind _ f True).toReal) (funext fun _ => (Env.law_pure ..).trans
    (congrArg PMF.pure (eq_false fun ⟨_, m, _⟩ => List.not_mem_nil (e ▸ m))))).trans ?_
  simp
/-- Control: beside no member it forges for sure. -/
theorem lax_forges {T z s v} (h : Kept μ t E₀ (fun _ => lax c) T z s v) : ∃ B : (ringsOn ρ).Player Out 0 Prop,
    1 ≤ z 0 0 v 0 + tell design.F (side E₀) ((ringsOn ρ).teller T B) + s 0 0 0 0 := by
  have k := ((h 0 0 0 0 0 c).2.2.2.2.1 (fun _ => pure ([], empty, empty, empty))
    ⟨(Vrf.Qrom.plays _ _ _ _ _ _ _ _ _ _).2.2.1 _ fun _ => trivial, fun _ => trivial⟩).2
  have one (o) : (((lax c).ring (Reach ρ)).system 0 false).chance (.fixed (t o)) ((lax c).ring (Reach ρ)).forges
      (fun _ => pure ([], empty, empty, empty)) = 1 := (Vrf.Math.pr_pure _ _).trans (if_pos ⟨nofun, nofun, fun i => i.elim0⟩)
  rw [funext one, capped_pins.2] at k
  exact ⟨_, by simpa using k⟩
/-- Control: a prover that hands out a string that its verifier refuses leaves a gap for sure. -/
theorem mute_incorrect (z : ∀ l x m, c.verify l x m empty = none) {η}
    (h : Correct μ t (fun _ => { c with prove := fun _ _ _ _ _ => .pure (some empty, ()) }) η) : 1 ≤ η := by
  have k := h 1 (fun pk => pure (0, List.replicate 1024 (pk 0), empty, empty, ())) fun _ => List.length_replicate
  refine capped_pins.2 _ |>.1 (Eq.mp (congrArg (Capped μ · η) (funext fun o => ?_)) k)
  simp only [System.chance, System.game, Quantum.Code.run, Vrf.Math.fixed_pr, Vrf.Math.fixed_seq, Vrf.Math.fixed_map, ← mean_ind_true,
    mean_bind, mean_map, serve_pure, Vrf.Math.fixed_pure, mean_pure, Vrf.Core.Ring.gaps, Vrf.Math.fixed_sample, Option.elim, z]
  rw [mean_congr _ (g' := fun _ => 1) fun v _ => ind_pos ⟨List.mem_replicate.2 ⟨by decide, rfl⟩, (eq_or_ne _ _).imp_right Ne.symm⟩, mean_const]
  rfl
end VrfRefine.AsconRing
