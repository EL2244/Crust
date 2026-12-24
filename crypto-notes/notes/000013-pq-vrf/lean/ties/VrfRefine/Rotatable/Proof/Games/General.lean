import Vrf.Transparency.Proof.Histories.Finder
import Vrf.Nizk.Proof.Rom
import Vrf.Core.Proof.Tables
import Vrf.Core.Statement.System
import Vrf.Vole.Proof.Val
/-! # From extraction to games that are judged on a table -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Common Vrf.Nizk Vrf.Vole Vrf.Transparency MeasureTheory
open Vrf.Core (anyOf)
variable {Z S W P K α β Br : Type} {V : Z → Type} {rel : S → W → Prop}

theorem val_mapM (g : (z : Z) → V z) (l : List α) (f : α → Prog Z V β) : val g (l.mapM f) = l.map fun a => val g (f a) := by
  induction l <;> simp [*]
theorem noDraw_mapM {f : α → Prog Z V β} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
theorem calls_mapM {o} {f : α → Prog Z V β} {n} (h : ∀ a, Law.Calls o (f a) n) (l : List α) : Law.Calls o (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact lawCalls_bind (h a) fun _ => lawCalls_bind (b := 0) ih fun _ => trivial
theorem leaves_mapM (f : α → Prog Z V β) (l : List α) : Leaves (·.length = l.length) (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind ih fun _ e => congrArg (· + 1) e
theorem val_anyOf (g : (z : Z) → V z) (l : List α) (f : α → Prog Z V Prop) : val g (anyOf l f) ↔ ∃ a ∈ l, val g (f a) := by
  induction l with
  | nil => simp [anyOf]
  | cons a l ih => rw [List.exists_mem_cons_iff, ← ih, anyOf, List.foldr_cons, val_bind, val_bind]; rfl
theorem noDraw_anyOf {f : α → Prog Z V Prop} (h : ∀ a, NoDraw (f a)) (l : List α) : NoDraw (anyOf l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact noDraw_bind (h a) fun _ => noDraw_bind ih fun _ => trivial
/-- On a table, a last step with no draw is a map. -/
theorem pr_val (g : (z : Z) → V z) (A : Prog Z V α) {w : α → Prog Z V Prop} (hw : ∀ a, NoDraw (w a)) :
    (Env.fixed g).Pr (A >>= w) = (Env.fixed g).Pr ((fun a => val g (w a)) <$> A) := by
  simp only [Env.Pr, Env.law_fixed, fixed_bind, fixed_map, fixed_eq_val g (hw _)]; rfl
theorem pr_rom (ν : (z : Z) → PMF (V z)) (p : World Nothing V Prop) : (rom .closed ν).Pr p = (Env.random ν).Pr (Hop.raise p) := by
  rw [Env.Pr, Env.Pr, Env.law_random, ← rom_own .closed, show own (Hop.raise p) = p from Hop.lower_raise p]
theorem fixed_verdicts (g : (z : Z) → V z) {Γ : System rel V P K} (hv : ∀ s π, NoDraw (Γ.verify s π)) (l : List (S × P)) :
    fixed g (Hop.raise (Γ.verdicts (RG := Nothing) l)) = .pure (l.map fun x => val g (Γ.verify x.1 x.2)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [System.verdicts] at ih ⊢
    rw [List.mapM_cons, Hop.raise_bind, show Hop.raise (own _) = _ from Hop.raise_lower _, fixed_bind_val g (hv ..), Hop.raise_bind,
      fixed_bind, ih, PMF.pure_bind]; rfl
theorem found {Γ : System rel V P K} {l : List (S × P)} {r : List (Bool × Option W)} {v : S × P → Bool}
    (h : List.Forall₂ (fun x => Γ.Good [] x.1) l r) (e : r.map Prod.fst = l.map v) :
    ∀ x ∈ l, v x → ∃ u ∈ r.filterMap (·.2), rel x.1 u := by
  induction h with
  | nil => simp
  | @cons a b _ _ k _ ih =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    intro x m t
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨u, hu, r⟩ := System.good_nil.1 k (e₁.trans t)
      exact ⟨u, List.mem_filterMap.2 ⟨b, .head _, hu⟩, r⟩
    · obtain ⟨u, hu, r⟩ := ih e₂ x m t
      obtain ⟨y, hy, r'⟩ := List.mem_filterMap.1 hu
      exact ⟨u, List.mem_filterMap.2 ⟨y, .tail _ hy, r'⟩, r⟩

variable {Γ : System rel V P K} (h0 : ∀ z, Γ.set Γ.start z = none) (hv : ∀ s π, NoDraw (Γ.verify s π))
  (B : Prog Z V α) (l : α → List (S × P))
variable (Γ) in
/-- The run of the extractor. -/
def dug := Hop.raise (Γ.ideal true (extractor (Hop.lower B) l))
include h0 hv
theorem fixed_dug (g : (z : Z) → V z) : fixed g ((fun r => (r.1.1, r.1.2.map Prod.fst)) <$> dug Γ B l) =
    (fixed g B).map fun a => (a, (l a).map fun x => val g (Γ.verify x.1 x.2)) := by
  rw [dug, ← Hop.raise_map, extractor, System.ideal_plain_checks true h0]
  simp only [Hop.raise_map, Hop.raise_bind, Hop.raise_lower, fixed_map, fixed_bind, fixed_verdicts g hv, PMF.pure_map]; rfl
theorem pr_dug (g : (z : Z) → V z) (w : α → Prop) : (Env.fixed g).Pr (w <$> B) = (Env.fixed g).Pr ((w ·.1.1) <$> dug Γ B l) := by
  have := congrArg (PMF.map (w ·.1)) (fixed_dug h0 hv B l g)
  rw [← fixed_map, Functor.map_map, PMF.map_comp] at this
  rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, this, fixed_map]; rfl
theorem dug_le (g : (z : Z) → V z) {ev : α × List (Bool × Option W) → Prop} (key : ∀ a ∈ (fixed g B).support, ∀ r,
    (∀ x ∈ l a, val g (Γ.verify x.1 x.2) = true → ∃ u ∈ r.filterMap (·.2), rel x.1 u) → ¬ ev (a, r)) :
    (Env.fixed g).Pr ((ev ·.1) <$> dug Γ B l) ≤
      (Env.fixed g).Pr (Hop.raise ((·.2.failed) <$> Γ.ideal true (extractor (Hop.lower B) l))) := by
  let E : Env (Empty ⊕ Z) (Two Nothing V) := Vrf.Core.read (.fixed g) fun | .inl e => e.elim | .inr z => call z
  have eE (p : World Nothing V Prop) : E.Pr p = (Env.fixed g).Pr (Hop.raise p) := by
    rw [Env.Pr, Env.Pr, Hop.raise, Vrf.Core.Proof.law_via]; congr 4
  have := Γ.le_simExt_add E (extractor (Hop.lower B) l) (A := (ev ·.1))
    (B := fun r => ev r.1 ∧ List.Forall₂ (fun x => Γ.Good [] x.1) (l r.1.1) r.1.2) (by
      rw [extractor, System.ideal_bind]
      refine Hop.leaves_bind (System.plain_kept true _ _) fun r j => ?_
      simp only [serve_map, leaves_map_iff]
      exact leaves_mono (System.checks_state true _ r.2) fun u k f a => ⟨a, (j.2.1 ▸ not_not.1 fun n => f (k.2.2.2 (.inr n)) :)⟩)
  rw [System.simExt, eE, eE, eE, Hop.raise_map, Hop.raise_map _ fun r : _ × Γ.State => ev r.1 ∧ List.Forall₂ (fun x => Γ.Good [] x.1) (l r.1.1) r.1.2] at this
  refine this.trans (add_le_of_nonpos_right ((Env.pr_mono_map _ _ (B := fun _ => False) fun r m ⟨a, c⟩ => ?_).trans
    (pr_zero _ (Hop.leaves_map _ fun _ => id)).le))
  have : (r.1.1, r.1.2.map Prod.fst) ∈ (fixed g ((fun r => (r.1.1, r.1.2.map Prod.fst)) <$> dug Γ B l)).support := by
    rw [fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, Env.law_fixed g _ ▸ m, rfl⟩
  rw [fixed_dug h0 hv] at this
  obtain ⟨b, mb, e⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
  exact key _ mb _ (found c e.symm) a
omit h0 hv
/-- A game that at each table is the chance of one program has a mean, and bounds at each table pass to the means. -/
theorem mean_le_add [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    {f : ((z : Z) → V z) → ℝ} {p p₁ p₂ p₃ : Prog Z V Prop} (e : ∀ g, f g = (Env.fixed g).Pr p)
    (le : ∀ g, f g ≤ (Env.fixed g).Pr p₁ + (Env.fixed g).Pr p₂ + (Env.fixed g).Pr p₃) :
    let μ := Measure.infinitePi fun z => (ν z).toMeasure
    Integrable f μ ∧ ∫ g, f g ∂μ ≤ (Env.random ν).Pr p₁ + (Env.random ν).Pr p₂ + (Env.random ν).Pr p₃ := by
  intro μ
  have M := (Vrf.Core.Proof.means Z V).2 ν
  have i : Integrable f μ := (funext e : f = _) ▸ (M p).1
  refine ⟨i, ?_⟩
  rw [(M _).2, (M _).2, (M _).2, ← integral_add (M _).1 (M _).1]
  exact (integral_mono i (((M _).1.add (M _).1).add (M _).1) le).trans_eq (integral_add ((M _).1.add (M _).1) (M _).1)
variable {B l} in
/-- The counts of the extractor. -/
theorem dug_counts {t np nv ns q m : ℕ} (lw : Γ.Lawful t np nv ns) (c : Law.Calls (fun _ => true) B q)
    (k : Leaves (fun a => (l a).length ≤ m) B) : (extractor (Hop.lower B) l : Trier Nothing V S W P K _).Fits q 0 m ∧
    Law.Calls (fun _ => true) (dug Γ B l) (q + nv * m) ∧ Leaves (fun r => (l r.1.1).length ≤ m ∧ r.1.2.length ≤ m) (dug Γ B l) := by
  have f := (Game.costs_same (Γ := Γ) (B := Hop.lower B) (l := l) (sus := fun _ _ => ([] : List Unit)) (holds := fun _ => True) q m
    (calls_own c) (leaves_via k _)).1
  refine ⟨f, calls_via_one (fun | .inl e => e.elim | .inr _ => Hop.calls_one _) (by simpa using lw.ideal_calls true f), ?_⟩
  refine leaves_via (leaves_served (A := fun r : α × List _ => (l r.1).length ≤ m ∧ r.2.length ≤ m) ?_ _ _) _
  exact Hop.leaves_bind (leaves_via (leaves_via k _) _) fun a k => leaves_map_iff.2
    (leaves_mono (leaves_mapM _ (l a)) fun _ e => ⟨k, e.trans_le k⟩)
end VrfRefine.Rotatable.Play
