import Vrf.Vole.AesHide.Proof.Counts
import Vrf.Vole.AesHide.Proof.Traces
import Vrf.Math.Tables
/-! # The simulator of the system is `fake` with less remembered -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal
attribute [local irreducible] List.finRange

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (F : Faker O)
def tail (x : R.St × R.Say) (sent : O.Sent) (σ : O.Salt) (plan : F.Plan) (i : Fin O.C.counters) (c : S.Chal) (o : O.T.Open) (d : S.Draws) :
    Prog Z V (Option (O.Made F)) := do
  let some s ← O.T.regrow σ c o | pure none
  let v ← O.look x σ c s d
  pure (some ⟨σ, O.shown d v sent i o, ← F.note σ (O.shown d v sent i o), v.h, plan⟩)
theorem fake_parts (parts : O.Parts) (g) (x : R.St × R.Say) {sent σ} (h1 : fixed g O.nonce = .pure sent)
    (h2 : fixed g (O.salt x.1 sent) = .pure σ) (φ : Option (O.Made F) → ℝ≥0∞) :
    mean (fixed g (O.fake F x)) φ = mean F.plan fun p => (F.found p).elim (φ none) fun y => mean (F.opening y.2) fun o =>
      mean (unif S.Draws) fun d => mean (fixed g (tail F x sent σ p y.1 y.2 o d)) φ := by
  rw [(parts.2 F x).fixed_eq g]
  simp only [Math.fixed_seq, Math.fixed_sample, mean_bind, h1, h2, mean_pure]
  refine mean_congr _ fun p _ => ?_
  rcases F.found p with _ | ⟨i, c⟩
  · exact mean_pure _ _
  · simp only [Math.fixed_seq, Math.fixed_sample, mean_bind, Option.elim_some, tail]; rfl
variable {St W K : Type} (U : Outer R St W K) (t : ℕ) (s : St) (l : List (St × Option (O.Made F)))
theorem simulate_some {y} (h : ∀ p, (∀ y, p y = true ↔ U.st y.1 = U.st s) → l.find? p = some y) :
    (O.system F U True t).simulate s l = pure (y.2.map (·.π), l) := by
  simp only [Ops.system]; rw [h _ fun y => by simp]
theorem simulate_none (g) {a} (ha : U.fake s = .pure a) (h : ∀ p, (∀ y, p y = true ↔ U.st y.1 = U.st s) → l.find? p = none) (φ) :
    mean (fixed g ((O.system F U True t).simulate s l)) φ =
      mean (fixed g (O.fake F (U.st s, a))) fun m => φ (m.map (·.π), (s, m) :: l) := by
  simp only [Ops.system]; rw [h _ fun y => by simp]
  simp only [ha, Math.fixed_seq, Math.fixed_sample, Math.fixed_pure, PMF.pure_bind]
  exact (mean_bind _ _ _).trans (mean_congr _ fun _ _ => mean_pure _ _)
end Any
variable {P : Params} (g : (z : Z P) → V P z)
theorem free (z : Z P) (_ : linked z = false) : ((fun _ => true : Z P → Bool) z).toNat ≤ 1 := le_rfl
theorem fixed_tail (s : P.St) (w) (x : Drawn P) (i c) :
    fixed g (tail (faker P) (say s) () (g (.inl (.salt s))) x.1 i c x.2.1 x.2.2) = .pure (some (val g (rest s w x i c)).plain) := by
  rw [fixed_eq_val]
  · simp only [tail, rest, val_bind, val_pure, ops, leanTrees, val_map]; rfl
  · refine noDraw_bind (noDraw_map _ (cost_trees free ..).1) fun y => ?_
    split
    · exact noDraw_bind (cost_look free ..).1 fun _ => noDraw_bind (cost_note free ..).1 fun _ => trivial
    · trivial
theorem fixed_fake (s : P.St) (w) (φ : Option (Made P) → ℝ≥0∞) : mean (fixed g (fake s w)) φ =
    mean (unif (Drawn P)) fun x => ((faker P).found x.1).elim (φ none) fun y => φ (some (val g (rest s w x y.1 y.2))) := by
  rw [fake, Math.fixed_seq, Math.fixed_sample, mean_bind]
  refine mean_congr _ fun x _ => ?_
  generalize (faker P).found x.1 = y
  rcases y with _ | y
  · exact mean_pure _ _
  · exact (congrArg (mean · φ) (fixed_eq_val g (noDraw_map some (noDraw_rest s w x y.1 y.2)))).trans
      ((mean_pure _ _).trans (congrArg φ (val_map g some _)))
theorem fake_eq (parts : (ops P).Parts) (s : P.St) (w) (φ : Option ((ops P).Made (faker P)) → ℝ≥0∞) :
    mean (fixed g ((ops P).fake (faker P) (say s))) φ = mean (fixed g (fake s w)) fun m => φ (m.map Made.plain) := by
  rw [fake_parts (faker P) parts g (say s) (sent := ()) (σ := g (.inl (.salt s))) rfl rfl, fixed_fake, mean_unif_prod]
  refine mean_congr (unif (Plan P)) fun p _ => ?_
  dsimp only
  generalize (faker P).found p = y
  rcases y with _ | y
  · exact (mean_const _ _).symm
  · rw [Option.elim_some, mean_unif_prod]
    refine mean_congr (unif (Open P)) fun o _ => mean_congr (unif P.S.Draws) fun d _ => ?_
    exact (congrArg (mean · φ) (fixed_tail g s w (p, o, d) y.1 y.2)).trans (mean_pure _ _)
end Vrf.Vole.Cipher
