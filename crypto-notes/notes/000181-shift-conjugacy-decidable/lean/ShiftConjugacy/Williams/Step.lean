import ShiftConjugacy.Williams.Rays
/-!
# The conjugacy of a step RS → SR

Cut each edge of RS into an edge of R and an edge of S, and regroup the halves. This conjugacy induces v ↦ vR.
-/
namespace ShiftConjugacy.Regrouping
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- An edge of R followed by an edge of S. -/
@[ext] structure Halves (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) where
  fst : Arc R
  snd : Arc S
  meet : fst.2.1 = snd.1

/-- A way to cut the edges of RS. -/
structure Cut (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) where
  join : Halves R S ≃ Arc (R * S)
  src : ∀ p, (join p).1 = p.fst.1
  tgt : ∀ p, (join p).2.1 = p.snd.2.1

theorem exists_cut (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ) : Nonempty (Cut R S) := by
  have count (r s : κ → ℕ) : (Σ j, Fin (r j) × Fin (s j)) ≃ Fin (∑ j, r j * s j) := Fintype.equivOfCardEq (by simp)
  let f : Halves R S ≃ Σ i k j, Fin (R i j) × Fin (S j k) :=
    { toFun := fun p => ⟨p.fst.1, p.snd.2.1, p.fst.2.1, p.fst.2.2, p.snd.2.2.1, by rw [p.meet]; exact p.snd.2.2.2⟩
      invFun := fun ⟨i, k, j, a, b⟩ => ⟨⟨i, j, a⟩, ⟨j, k, b⟩, rfl⟩
      left_inv := by rintro ⟨⟨i, j, a⟩, ⟨j', k, b⟩, h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  exact ⟨f.trans (Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight fun k => count (R i) (S · k)),
    fun _ => rfl, fun _ => rfl⟩

variable {R : Matrix ι κ ℕ} {S : Matrix κ ι ℕ} (f : Cut R S) (g : Cut S R)

/-- The first half of the edge at time `i`. -/
def Cut.first (x : edgeShift (R * S)) (i : ℤ) : Arc R := (f.join.symm (arcAt x i)).fst

def Cut.second (x : edgeShift (R * S)) (i : ℤ) : Arc S := (f.join.symm (arcAt x i)).snd

theorem Cut.arcAt_eq {x : edgeShift (R * S)} {i : ℤ} {p : Halves R S} :
    arcAt x i = f.join p ↔ f.first x i = p.fst ∧ f.second x i = p.snd := by
  rw [← Equiv.symm_apply_eq, Halves.ext_iff]; rfl

theorem Cut.edge_eq {x y : edgeShift (R * S)} {i j : ℤ} :
    x.1 i = y.1 j ↔ f.first x i = f.first y j ∧ f.second x i = f.second y j := by
  rw [← arcAt_eq_iff, ← f.join.symm.injective.eq_iff, Halves.ext_iff]; rfl

theorem Cut.first_src (x : edgeShift (R * S)) (i : ℤ) : (f.first x i).1 = (x.1 i).src := by
  rw [first, ← f.src, Equiv.apply_symm_apply]; rfl

theorem Cut.second_tgt (x : edgeShift (R * S)) (i : ℤ) : (f.second x i).2.1 = (x.1 i).tgt := by
  rw [second, ← f.tgt, Equiv.apply_symm_apply]; rfl

/-- The second half of each edge is joined to the first half of the next, and the result is shifted by `a`. -/
def regroup (a : ℤ) (x : edgeShift (R * S)) : edgeShift (S * R) :=
  ofArcs (fun i => g.join ⟨f.second x (i + a), f.first x (i + a + 1), by rw [f.second_tgt, f.first_src, (x.2 _).2]⟩)
    fun i => by rw [g.tgt, g.src]; dsimp only; rw [add_right_comm i 1]; exact Halves.meet _

@[simp] theorem first_regroup (a : ℤ) (x : edgeShift (R * S)) (i : ℤ) :
    g.first (regroup f g a x) i = f.second x (i + a) :=
  congrArg Halves.fst (g.join.symm_apply_apply _)

@[simp] theorem second_regroup (a : ℤ) (x : edgeShift (R * S)) (i : ℤ) :
    g.second (regroup f g a x) i = f.first x (i + a + 1) :=
  congrArg Halves.snd (g.join.symm_apply_apply _)

theorem isBlockCode_regroup (a : ℤ) : IsBlockCode (regroup f g a) := by
  refine ⟨a.natAbs + 1, fun x y i j h => ?_⟩
  simp only [g.edge_eq, first_regroup, second_regroup, add_assoc]
  exact ⟨(f.edge_eq.1 (h _ (abs_le.2 (by omega)))).2, (f.edge_eq.1 (h _ (abs_le.2 (by omega)))).1⟩

theorem regroup_regroup {a b : ℤ} (h : a + b + 1 = 0) (x : edgeShift (R * S)) : regroup g f b (regroup f g a x) = x :=
  Subtype.ext <| funext fun i => by
    simp only [f.edge_eq, first_regroup, second_regroup, show i + b + a + 1 = i by omega,
      show i + b + 1 + a = i by omega, and_self]

def conjugacy : edgeShift (R * S) ≃ edgeShift (S * R) :=
  ⟨regroup f g 0, regroup g f (-1), regroup_regroup f g rfl, regroup_regroup g f rfl⟩

theorem isConjugacy : IsConjugacy (conjugacy f g) := ⟨isBlockCode_regroup f g 0, isBlockCode_regroup g f (-1)⟩

/-- The image of a ray is known up to the middle of its last edge. -/
theorem image_ray (x : edgeShift (R * S)) (s : ℕ) (y : edgeShift (S * R)) : y ∈ conjugacy f g '' ray x s ↔
    (∀ i < (s : ℤ) - 1, y.1 i = (regroup f g 0 x).1 i) ∧ g.first y (s - 1) = f.second x (s - 1) := by
  obtain ⟨z, rfl⟩ := (conjugacy f g).surjective y
  rw [(conjugacy f g).injective.mem_set_image]
  change (∀ i < (s : ℤ), z.1 i = x.1 i) ↔
    (∀ i < (s : ℤ) - 1, (regroup f g 0 z).1 i = _) ∧ g.first (regroup f g 0 z) _ = _
  simp only [f.edge_eq, g.edge_eq, first_regroup, second_regroup, add_zero]
  refine ⟨fun h => ⟨fun i hi => ⟨(h _ (by omega)).2, (h _ (by omega)).1⟩, (h _ (by omega)).2⟩,
    fun ⟨h, last⟩ i hi => ⟨?_, ?_⟩⟩
  · simpa using (h (i - 1) (by omega)).2
  · obtain rfl | ne := eq_or_ne i (s - 1)
    exacts [last, (h i (by omega)).1]

/-- So it has one ray for each edge of R that can complete it. -/
theorem isBeamAt_image [DecidableEq ι] [DecidableEq κ] (x : edgeShift (R * S)) (s : ℕ) :
    IsBeamAt s (conjugacy f g '' ray x s) (∑ j, R (x.1 s).src j • generator (S * R) s j) := by
  rw [← sum_arcs, src_eq_tgt, ← f.second_tgt]
  refine .fibers (g.second · (s - 1)) fun r => ?_
  simp only [image_ray]
  split_ifs with meet
  · refine (isBeamAt_branch (regroup f g 0 x) (sub_add_cancel (s : ℤ) 1).symm (g.join ⟨_, r, meet.symm⟩)).congr ?_ ?_
    · simp [g.arcAt_eq, and_assoc]
    · rw [g.tgt, g.src, ← g.first_src, first_regroup, add_zero, ite_eq_left rfl]
  · refine IsBeamAt.empty.congr (fun y => iff_false_intro ?_) rfl
    exact fun ⟨⟨_, first⟩, second⟩ => meet (by rw [← first, ← second]; exact (Halves.meet _).symm)

/-- **An elementary isomorphism is induced by a conjugacy.** -/
theorem realizable [DecidableEq ι] [DecidableEq κ] {φ : ModuleIso (R * S) (S * R)} (hφ : HasMatrix φ (toInt R) 0) :
    Realizable φ := by
  obtain ⟨f⟩ := exists_cut R S
  obtain ⟨g⟩ := exists_cut S R
  refine ⟨_, isConjugacy f g, induces_iff.2 fun x s => ⟨s, ?_⟩⟩
  simpa only [rayClass, hφ.generator, atLevel_eq_sum, toInt_apply, natCast_zsmul, add_zero]
    using isBeamAt_image f g x s

end ShiftConjugacy.Regrouping
