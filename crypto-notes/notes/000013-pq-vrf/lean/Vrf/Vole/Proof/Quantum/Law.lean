import Vrf.Vole.Proof.Quantum.Agree
import Vrf.Math.Late.Main
/-! # Hidden entries written over uniform tables leave them uniform -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function
open scoped ENNReal
theorem pi_unif_family {I : Type} [Fintype I] (W : I → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] :
    (pi fun i => unif (W i)) = unif ((i : I) → W i) := by
  ext y
  rw [pi_apply, unif_apply, Fintype.card_pi, Nat.cast_prod, ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inr (by simp)]
  exact Finset.prod_congr rfl fun i _ => unif_apply _
theorem mean_write {Z I : Type} [Fintype Z] [Fintype I] {V : Z → Type} [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) (A : Z → Prop)
    (pos : Table V → I → Z) (hν : ∀ g i, ν (pos g i) = unif _) (inj : ∀ g, Injective (pos g)) (hA : ∀ g i, A (pos g i))
    (same : ∀ g g', (∀ z, ¬ A z → g z = g' z) → pos g = pos g') {W : Type} [Fintype W] [Nonempty W]
    (cast : (g : Table V) → W ≃ ((i : I) → V (pos g i))) (new : Table V → W → Table V)
    (at' : ∀ g y i, new g y (pos g i) = cast g y i) (off : ∀ g y z, (∀ i, pos g i ≠ z) → new g y z = g z) (φ : Table V → ℝ≥0∞) :
    mean (pi ν) φ = mean (pi ν) fun g => mean (unif W) fun y => φ (new g y) := by
  conv_lhs => rw [← overwrite Z I V ν A pos inj hA same]
  rw [mean_bind]
  refine congrArg _ (funext fun g => ?_)
  simp only [hν]
  rw [mean_map, pi_unif_family, ← mean_unif_congr (cast g)]
  refine congrArg _ (funext fun y => congrArg φ (funext fun z => ?_))
  split
  · next e =>
    have key : ∀ j (e' : pos g j = z), (e' ▸ cast g y j : V z) = new g y z := fun j e' => by subst e'; exact (at' ..).symm
    exact key _ _
  · next e => exact (off g y z fun i h => e ⟨i, h⟩).symm
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} [Fintype (Pt R X)]
theorem fill_or (A B : Ov X R) (g : Tab X R) : fill (A.or B) g = fill A (fill B g) := by
  funext z; simp only [Late.fill, Ov.or]; cases A z <;> rfl
theorem law_leaves (σ c seed) (φ : Tab X R → ℝ≥0∞) :
    mean (pi Pt.law) φ = mean (pi Pt.law) fun g => mean (unif _) fun t => φ (fill (leafOv σ c seed t) g) :=
  mean_write _ (fun _ => True) (fun _ i => Pt.leaf σ i (part c i) (seed i)) (fun _ _ => rfl) (fun _ _ _ e => by injection e) (fun _ _ => trivial)
    (fun _ _ _ => rfl) (fun _ => .refl _) _ (fun g y i => by simp [Late.fill, leafOv]) (fun g y z h => by
      cases z with
      | leaf σ' i j s =>
        simp only [Late.fill, leafOv]
        rw [if_neg fun e => h i (by rw [e.1, e.2.1, e.2.2])]; rfl
      | _ => rfl) φ
theorem law_labOv {ν : (z : Pt R X) → PMF z.Ans} (hν : ∀ σ t k l, ν (.label σ t k l) = unif _) (σ) (t : Tab X R → X.Tag) (l : Tab X R → S.E → Bits S.Label)
    (same : ∀ g g', (∀ z, ¬ z.isLabel σ → g z = g' z) → t g = t g' ∧ l g = l g') (φ : Tab X R → ℝ≥0∞) :
    mean (pi ν) φ = mean (pi ν) fun g => mean (unif _) fun y => φ (fill (labOv σ (t g) (l g) y) g) :=
  mean_write _ (Pt.isLabel σ) (fun g k => Pt.label σ (t g) k (l g k)) (fun _ _ => hν ..) (fun _ _ _ e => by injection e) (fun _ _ => rfl)
    (fun g g' h => by rw [(same g g' h).1, (same g g' h).2]) (fun _ => .refl _) _ (fun g y i => by simp [Late.fill, labOv]) (fun g y z h => by
      cases z with
      | label σ' t' k l' =>
        simp only [Late.fill, labOv]
        rw [if_neg fun e => h k (by rw [e.1, e.2.1, e.2.2])]; rfl
      | _ => rfl) φ
/-- The answers to all counters at one digest. -/
def planOv (h : X.D) (P : Kit.Plan X) : Ov X R
  | .grind h' i => if h' = h then some (P i).1 else none
  | .delta h' i => if h' = h then some (P i).2 else none
  | _ => none
def Pt.isLast : Pt R X → Prop | .grind .. | .delta .. => True | _ => False
theorem law_plan {ν : (z : Pt R X) → PMF z.Ans} (hν : ∀ z : Pt R X, z.isLast → ν z = unif _) (h : Tab X R → X.D) (same : ∀ g g', (∀ z, ¬ z.isLast → g z = g' z) → h g = h g') (φ : Tab X R → ℝ≥0∞) :
    mean (pi ν) φ = mean (pi ν) fun g => mean (unif _) fun P => φ (fill (planOv (h g) P) g) :=
  mean_write (I := Fin X.counters ⊕ Fin X.counters) _ Pt.isLast (fun g => Sum.elim (Pt.grind (h g)) (Pt.delta (h g)))
    (fun _ a => hν _ (by cases a <;> trivial))
    (fun _ a b e => by cases a <;> cases b <;> simp_all) (fun _ a => by cases a <;> trivial)
    (fun g g' e => by rw [same g g' e])
    (fun _ => ⟨fun P => fun | .inl i => (P i).1 | .inr i => (P i).2, fun y i => (y (.inl i), y (.inr i)), fun _ => rfl,
      fun y => funext fun a => by cases a <;> rfl⟩) _ (fun g y a => by cases a <;> simp [Late.fill, planOv]) (fun g y z e => by
      cases z with
      | grind h' i => simp only [Late.fill, planOv]; rw [if_neg fun a => e (.inl i) (by rw [a]; rfl)]; rfl
      | delta h' i => simp only [Late.fill, planOv]; rw [if_neg fun a => e (.inr i) (by rw [a]; rfl)]; rfl
      | _ => rfl) φ

/-! ## The labels that the verifier lacks follow from the hidden tapes -/
def tapesOf (g : Tab X R) (σ : X.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (t : (i : Fin S.τ) → S.Tape i) : S.Tapes :=
  fun i j => if j = part c i then ((t i).1, 0, 0) else g (.leaf σ i j (s i j))
def lacking (g : Tab X R) (σ : X.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (w : Bits S.Wit) (t : (i : Fin S.τ) → S.Tape i) (k : S.E) :
    Bits S.Label := label (corrected (rows s (tapesOf g σ c s t) c)
      (fun i => (t i).2.1 + w ∘ .inr + ∑ j, (tapesOf g σ c s t i j).2.1, 0) c) k + S.cut w
omit [Fintype (Pt R X)] in
theorem label_fix (r : S.Rows) (fix fix' : S.Fix) (c) (h : fix.1 = fix'.1) : label (corrected r fix c) = label (corrected r fix' c) := by
  funext k
  refine congrArg S.cut (Finset.sum_congr rfl fun p _ => ?_)
  simp only [corrected, dif_pos p.2, h]
namespace Kit
variable {κ : Kit R X ζ}
omit [Fintype (Pt R X)] in
theorem lack_eq {g σ x w sent P i c o d left} : let m := κ.mk' g x sent σ P i c o d left; let s := κ.seeds g σ c o
    m.v.t = tapesOf g σ c s (m.unseen w).1 ∧ (fun k => m.v.lab k + S.cut w) = lacking g σ c s w (m.unseen w).1 := by
  intro m s
  obtain ⟨_, _, _, a⟩ := Ops.looks (O := κ.O) g x σ c s d
  have et : m.v.t = tapesOf g σ c s (m.unseen w).1 := a.t
  refine ⟨et, funext fun k => ?_⟩
  rw [lacking, ← et, show m.v.lab = _ from a.lab]
  refine congrArg (· k + S.cut w) (label_fix _ _ _ _ (funext fun i => ?_))
  show d.1.1 i = (if h : S.lead i then d.1.1 ⟨i, h⟩ + w ∘ .inr + ∑ j, (m.v.t i j).2.1 else left ⟨i, h⟩) + w ∘ .inr + _
  rw [dif_pos i.2, add_right_comm _ (w ∘ Sum.inr) (∑ j, (m.v.t i j).2.1), add_cancel2, add_cancel2]
variable {ε : ℝ} (ok : κ.H.Ok ε) (hS : S.Exact)
include ok
theorem seeds_congr {g g' : Tab X R} {σ} (h : ∀ z, z.isNode σ → g z = g' z) (c o) : κ.seeds g σ c o = κ.seeds g' σ c o := by
  rw [seeds, seeds, (ok.regrow ..).2 g g' h]
include hS
theorem law_lack (x w sent σ P i c o) (ψ : ((i : Fin S.τ) → S.Tape i) → (S.Mask → Bits S.Spare) → Tab X R → ℝ≥0∞) :
    (mean (pi Pt.law) fun g => mean (unif S.Draws) fun d => mean (unif S.Left) fun left =>
      let m := κ.mk' g x sent σ P i c o d left; ψ (m.unseen w).1 (m.unseen w).2.1 (fill (lack m w) g)) =
    mean (unif _) fun t => mean (unif _) fun k => mean (pi Pt.law) (ψ t k) := by
  have one (t k) := law_labOv (ν := Pt.law) (fun _ _ _ _ => rfl) σ (fun g => X.tag fun i j => (tapesOf g σ c (κ.seeds g σ c o) t i j).1)
    (fun g => lacking g σ c (κ.seeds g σ c o) w t) (fun g g' h => by
      have e := seeds_congr ok (σ := σ) (fun z n => h z (by cases z <;> first | exact n.elim | exact id)) c o
      have e' : tapesOf g σ c (κ.seeds g σ c o) t = tapesOf g' σ c (κ.seeds g' σ c o) t := by
        rw [← e]; funext i j; simp only [tapesOf, h (.leaf ..) id]
      refine ⟨by rw [e'], funext fun k => ?_⟩
      rw [lacking, lacking, e', e]) (ψ t k)
  simp only [one]
  simp only [mean_comm (unif (S.Mask → Bits S.Spare)) (pi Pt.law)]
  rw [mean_comm (unif _) (pi Pt.law)]
  refine congrArg _ (funext fun g => ?_)
  have := mean_explain κ.O g x w σ c (κ.seeds g σ c o) hS fun y => ψ y.1 y.2.1 (fill (labOv σ
    (X.tag fun i j => (tapesOf g σ c (κ.seeds g σ c o) y.1 i j).1) (lacking g σ c (κ.seeds g σ c o) w y.1) y.2.2) g)
  rw [mean_unif_prod] at this
  conv at this => lhs; enter [2, t]; rw [mean_unif_prod]
  refine Eq.trans ?_ this.symm
  refine congrArg _ (funext fun d => congrArg _ (funext fun left => ?_))
  obtain ⟨a, b⟩ := lack_eq (κ := κ) (g := g) (σ := σ) (x := x) (w := w) (sent := sent) (P := P) (i := i) (c := c) (o := o) (d := d) (left := left)
  simp only [lack]
  rw [b, a]; rfl
/-- The coins and the table that a kept proof explains are uniform. -/
theorem law_all (x w sent σ P i c) (sh : κ.H.short c) (φ : κ.Coin → Tab X R → ℝ≥0∞) :
    (mean (κ.H.shown c) fun y => mean κ.H.rest fun u => mean (pi Pt.law) fun g => mean (unif S.Draws) fun d =>
      mean (unif S.Left) fun left => let m := κ.mk' g x sent σ P i c (κ.H.opens (w ∘ .inl) c y) d left
      φ (κ.H.shift (w ∘ .inl) c (κ.H.base c y u), (m.unseen w).2.1) (fill (κ.H.hid σ c y u (m.unseen w).1) (fill (lack m w) g))) =
    mean (unif κ.Coin) fun k => mean (pi Pt.law) (φ k) := by
  have one (y u) := law_lack ok hS x w sent σ P i c (κ.H.opens (w ∘ .inl) c y) fun t k g =>
    φ (κ.H.shift (w ∘ .inl) c (κ.H.base c y u), k) (fill (κ.H.hid σ c y u t) g)
  have two (y u) : (mean (unif _) fun t => mean (unif _) fun k => mean (pi Pt.law) fun g =>
      φ (κ.H.shift (w ∘ .inl) c (κ.H.base c y u), k) (fill (κ.H.hid σ c y u t) g)) = mean (pi Pt.law) fun g => mean (unif _) fun k =>
      φ (κ.H.shift (w ∘ .inl) c (κ.H.base c y u), k) (fill (κ.H.nodes σ c y u) g) := by
    rw [law_leaves σ c (κ.H.seed c y u), mean_comm (pi Pt.law)]
    refine congrArg _ (funext fun t => ?_)
    rw [mean_comm]; simp only [Paths.hid, fill_or]
  simp only [one, two]
  have := congrArg (mean · fun r => mean (unif _) fun k => φ (κ.H.shift (w ∘ .inl) c r.1, k) r.2) (ok.law σ c sh)
  simp only [mean_bind, mean_map] at this
  rw [this, mean_unif_prod, ← mean_unif_equiv (κ.H.shift (w ∘ .inl) c) fun a => mean (unif _) fun k => mean (pi Pt.law) (φ (a, k))]
  exact congrArg _ (funext fun a => mean_comm ..)
end Kit
end Vrf.Vole
