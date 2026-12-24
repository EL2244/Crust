import FourSphere.Consequences.EdgeLabels
import FourSphere.Consequences.Separation

/-!
# No computable bound on bistellar moves (Corollary 7.3)

With such a bound, an algorithm could try all short sequences of moves. It would reach the boundary of the 5-simplex
from every triangulation of the sphere, and from no manifold that is not simply connected.

The search is finite because a move adds at most one vertex, and we may give it the next unused name.
-/
namespace FourSphere

open Finset Complexity

namespace Bistellar

variable {F : Finset (Finset ℕ)} {A B σ : Finset ℕ} {n N : ℕ}

/-! ## Moves as operations on sets of faces -/

/-- The move that replaces `A ∗ ∂B` by `∂A ∗ B` is possible. -/
def Legal (F : Finset (Finset ℕ)) (A B : Finset ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (∀ σ ∈ F, ¬B ⊆ σ ∧ (A ⊆ σ → σ ⊆ A ∪ B)) ∧ ∀ b ∈ B, (A ∪ B).erase b ∈ F

/-- The result of that move. -/
def flip (F : Finset (Finset ℕ)) (A B : Finset ℕ) : Finset (Finset ℕ) :=
  F.filter (¬A ⊆ ·) ∪ ((A ∪ B).powerset.erase (A ∪ B)).filter (B ⊆ ·)

theorem mem_flip : σ ∈ flip F A B ↔ (σ ∈ F ∧ ¬A ⊆ σ) ∨ (B ⊆ σ ∧ σ ⊂ A ∪ B) := by
  simp only [flip, mem_union, mem_filter, mem_erase, mem_powerset, Finset.ssubset_iff_subset_ne]
  tauto

/-- **A move cannot make a complex simply connected.** Both `A ∗ ∂B` and `∂A ∗ B` are cones, so the labels of their
edges can be made trivial. -/
theorem Legal.cocyclesTrivial (legal : Legal F A B) (h : CocyclesTrivial (flip F A B)) : CocyclesTrivial F := by
  intro G _ g cocycle
  obtain ⟨⟨a₀, ha⟩, ⟨b₀, hb⟩, disjoint, faces, star⟩ := legal
  rw [Finset.disjoint_left] at disjoint
  let c (v : ℕ) : G := if v ∈ A ∪ B then g a₀ v else 1
  let g' (i j : ℕ) : G := if i ∈ A ∪ B ∧ j ∈ A ∪ B then 1 else c i * g i j * (c j)⁻¹
  have inside {i j} (hi : i ∈ A ∪ B) (hj : j ∈ A ∪ B) : g' i j = 1 := ite_eq_left ⟨hi, hj⟩
  have old {σ} (mem : σ ∈ F) {i j} (hi : i ∈ σ) (hj : j ∈ σ) : g' i j = c i * g i j * (c j)⁻¹ := by
    refine ite_eq_right_iff.2 fun both => ?_
    obtain ⟨b, hb, missing⟩ := not_subset.1 (faces σ mem).1
    simp only [c, ite_eq_left both.1, ite_eq_left both.2]
    rw [cocycle _ (star b hb) a₀ (mem_erase.2 ⟨fun e => disjoint ha (e ▸ hb), mem_union_left _ ha⟩)
      i (mem_erase.2 ⟨fun e => missing (e ▸ hi), both.1⟩) j (mem_erase.2 ⟨fun e => missing (e ▸ hj), both.2⟩),
      mul_inv_cancel]
  clear_value g' c
  obtain ⟨a, trivial⟩ := h G g' fun σ mem i hi j hj k hk => by
    obtain ⟨mem, -⟩ | ⟨-, sub, -⟩ := mem_flip.1 mem
    · simp [old mem, hi, hj, hk, ← cocycle σ mem i hi j hj k hk, mul_assoc]
    · simp [inside, sub hi, sub hj, sub hk]
  -- The labels of the vertices are constant on `∂A ∗ B`.
  have constant {σ} (misses : ¬A ⊆ σ) {v} (hv : v ∈ σ) : (if v ∈ A ∪ B then a b₀ else a v) = a v := by
    refine ite_eq_right_iff.2 fun mem => ?_
    obtain ⟨x, hx, missing⟩ := not_subset.1 misses
    have face : insert v B ∈ flip F A B := mem_flip.2 <| .inr ⟨subset_insert .., insert_subset mem subset_union_right,
      fun sub => (mem_insert.1 (sub (mem_union_left _ hx))).elim (fun e => missing (e ▸ hv)) (disjoint hx)⟩
    rw [← trivial _ face b₀ (mem_insert_of_mem hb) v (mem_insert_self ..), inside (mem_union_right _ hb) mem, mul_one]
  refine ⟨fun v => (if v ∈ A ∪ B then a b₀ else a v) * c v, fun σ mem i hi j hj => ?_⟩
  dsimp only
  rw [mul_assoc, ← eq_mul_inv_iff_mul_eq.1 (old mem hi hj), ← mul_assoc]
  by_cases contains : A ⊆ σ
  · have sub := (faces σ mem).2 contains
    rw [ite_eq_left (sub hi), ite_eq_left (sub hj), inside (sub hi) (sub hj), mul_one]
  · rw [constant contains hi, constant contains hj, trivial σ (mem_flip.2 (.inl ⟨mem, contains⟩)) i hi j hj]

/-! ## The search -/

/-- Some vertex spans a face with every edge. This holds for the boundary of the 5-simplex. -/
def HasApex (F : Finset (Finset ℕ)) : Prop :=
  ∃ ρ ∈ F, ∃ v ∈ ρ, ∀ σ ∈ F, ∀ i ∈ σ, ∀ j ∈ σ, ({v, i, j} : Finset ℕ) ∈ F

theorem HasApex.cocyclesTrivial : HasApex F → CocyclesTrivial F
  | ⟨_, _, v, _, apex⟩, _, _, g, cocycle =>
    ⟨g v, fun σ mem i hi j hj => cocycle _ (apex σ mem i hi j hj) v (by simp) i (by simp) j (by simp)⟩

open Classical in
/-- The results of all moves among the vertices below `N`. -/
noncomputable def neighbours (N : ℕ) (F : Finset (Finset ℕ)) : List (Finset (Finset ℕ)) :=
  (sorted (range N).powerset).flatMap fun A => ((sorted (range N).powerset).filter (Legal F A ·)).map (flip F A ·)

theorem mem_neighbours {F' : Finset (Finset ℕ)} :
    F' ∈ neighbours N F ↔ ∃ A B, A ∪ B ⊆ range N ∧ Legal F A B ∧ flip F A B = F' := by
  simp [neighbours, union_subset_iff, and_assoc]

open Classical in
/-- Try all sequences of at most `n` moves, on a complex whose vertices are below `N`. -/
noncomputable def search : ℕ → ℕ → Finset (Finset ℕ) → Bool
  | 0, _, F => HasApex F
  | n + 1, N, F => HasApex F || (neighbours (N + 1) F).any (search n (N + 1))

theorem computable_search : TuringComputable fun a : ℕ × ℕ × Finset (Finset ℕ) => search a.1 a.2.1 a.2.2 := by
  classical
  have powerset : TuringComputable fun s : Finset ℕ => s.powerset := by
    refine TuringComputable.congr (f := fun s : Finset ℕ =>
      (sorted s).foldr (fun v (S : Finset (Finset ℕ)) => S ∪ S.image (insert v ·)) {∅}) (by computable) fun s => ?_
    conv_lhs => rw [show s = (sorted s).toFinset by ext; simp]
    induction sorted s <;> simp [powerset_insert, *]
  have mem (σ : Finset ℕ) (F : Finset (Finset ℕ)) : σ ∈ F ↔ {σ} ⊆ F := singleton_subset_iff.symm
  have apex : IsDecidable {F | HasApex F} := by
    simp only [HasApex, mem (insert _ _)]
    computable
  have next : TuringComputable fun a : ℕ × Finset (Finset ℕ) => neighbours a.1 a.2 := by
    have : IsDecidable {a : Finset (Finset ℕ) × Finset ℕ × Finset ℕ | Legal a.1 a.2.1 a.2.2} := by
      simp only [Legal, mem (erase _ _)]
      computable
    unfold neighbours flip
    computable
  refine .of_rec (fun a => if a.1 = 0 then [] else (neighbours (a.2.1 + 1) a.2.2).map fun F => (a.1 - 1, a.2.1 + 1, F))
    (fun a l => decide (HasApex a.2.2) || l.any fun b => b) (·.1) (by grind) ?_ (by computable) (by computable)
  rintro ⟨_ | n, N, F⟩ <;> simp [search, Function.comp_def]

/-- The search succeeds only on simply connected complexes. -/
theorem cocyclesTrivial_of_search (h : search n N F) : CocyclesTrivial F := by
  induction n generalizing N F with
  | zero => exact HasApex.cocyclesTrivial (by simpa [search] using h)
  | succ n ih =>
    simp only [search, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, mem_neighbours] at h
    obtain apex | ⟨_, ⟨A, B, -, legal, rfl⟩, rest⟩ := h
    exacts [apex.cocyclesTrivial, legal.cocyclesTrivial (ih rest)]

/-! ## The names of the vertices do not matter -/

variable {K L : SimplicialComplex} {π : Equiv.Perm ℕ}

/-- Renaming the vertices by `π` turns the faces `F` into the complex `K`. -/
def Names (π : Equiv.Perm ℕ) (F : Finset (Finset ℕ)) (K : SimplicialComplex) : Prop := ∀ σ, σ ∈ F ↔ σ.image π ∈ K.faces

theorem Names.hasApex (names : Names π F K) (iso : K.Isomorphic (.simplexBoundary 5)) : HasApex F := by
  obtain ⟨ρ, iso⟩ := iso
  have mem (σ) : σ ∈ F ↔ (∀ v ∈ σ, ρ (π v) < 6) ∧ σ.card ≤ 5 := by
    simp [names σ, iso, SimplicialComplex.simplexBoundary, card_image_of_injective _ (Equiv.injective _), subset_iff]
  refine ⟨{π.symm (ρ.symm 0)}, by simp [mem], _, mem_singleton_self _, fun σ h i hi j hj => (mem _).2 ⟨?_, ?_⟩⟩
  · simp [((mem σ).1 h).1, hi, hj]
  · grind [card_insert_le, card_singleton]

/-- A move of the complex is a legal move of its copy. -/
theorem Names.move (names : Names π F K) (move : K.BistellarMove L) : ∃ A B, Legal F A B ∧ Names π (flip F A B) L := by
  obtain ⟨A, B, neA, neB, disjoint, missing, star, result⟩ := move
  have onto (s : Finset ℕ) : ∃ t : Finset ℕ, t.image π = s := ⟨s.image π.symm, by simp [image_image]⟩
  obtain ⟨⟨A, rfl⟩, B, rfl⟩ := And.intro (onto A) (onto B)
  have le {s t : Finset ℕ} : s.image π ⊆ t.image π ↔ s ⊆ t := image_subset_image_iff π.injective
  have lt {s t : Finset ℕ} : s.image π ⊂ t.image π ↔ s ⊂ t := and_congr le le.not
  have star (σ) (h : A ⊆ σ) : σ ∈ F ↔ σ ⊂ A ∪ B := by rw [names, star _ (le.2 h), ← image_union, lt]
  have disjoint : Disjoint A B := (disjoint_image π.injective).1 disjoint
  refine ⟨A, B, ⟨by simpa using neA, by simpa using neB, disjoint, fun σ mem => ⟨fun h => ?_, fun h => ?_⟩,
    fun b hb => ?_⟩, fun σ => by rw [mem_flip, result, ← image_union, le, le, lt, names]⟩
  · exact missing (K.down_closed _ ((names σ).1 mem) _ (le.2 h))
  · exact ((star σ h).1 mem).1
  · exact (star _ fun a ha => mem_erase.2 ⟨fun e => disjoint_left.1 disjoint ha (e ▸ hb), mem_union_left _ ha⟩).2
      (erase_ssubset (mem_union_right _ hb))

/-- If a move adds a vertex, it can be called `N`. -/
theorem Names.next_name (names : Names π (flip F A B) L) (legal : Legal F A B) (below : ∀ σ ∈ F, σ ⊆ range N) :
    ∃ π' B', A ∪ B' ⊆ range (N + 1) ∧ Legal F A B' ∧ Names π' (flip F A B') L := by
  have ⟨neA, ⟨b, hb⟩, disjoint, faces, star⟩ := legal
  rw [disjoint_left] at disjoint
  have small (b) (hb : b ∈ B) (v) (hv : v ∈ A ∪ B) (ne : v ≠ b) : v < N :=
    mem_range.1 (below _ (star b hb) (mem_erase.2 ⟨ne, hv⟩))
  by_cases old : b < N
  · exact ⟨π, B, fun v hv => mem_range.2 (by have := small b hb v hv; omega), legal, names⟩
  obtain rfl : B = {b} := eq_singleton_iff_unique_mem.2
    ⟨hb, fun b' hb' => by_contra fun ne => old (small b' hb' b (mem_union_right _ hb) (Ne.symm ne))⟩
  have facet : A ∈ F := by simpa [erase_insert fun h => disjoint h hb] using star b hb
  have fresh {σ} (mem : σ ∈ F) : N ∉ σ := fun h => by simpa using below σ mem h
  have fixed {σ} (mem : σ ∈ F) : σ.image (Equiv.swap N b) = σ := (image_congr fun v (hv : v ∈ σ) =>
    Equiv.swap_apply_of_ne_of_ne (by grind) (by have := mem_range.1 (below σ mem hv); omega)).trans image_id
  refine ⟨π * Equiv.swap N b, {N}, union_subset ((below A facet).trans (by simp)) (by simp),
    ⟨neA, by simp, by simpa using fresh facet, fun σ mem => ⟨by simpa using fresh mem, fun h v hv => ?_⟩,
      by simpa [erase_insert (fresh facet)]⟩, fun σ => ?_⟩
  · have := And.intro ((faces σ mem).2 h hv) (mem_range.1 (below σ mem hv))
    grind
  have le {s t : Finset ℕ} : s.image (Equiv.swap N b) ⊆ t.image (Equiv.swap N b) ↔ s ⊆ t :=
    image_subset_image_iff (Equiv.injective _)
  have lt {s t : Finset ℕ} : s.image (Equiv.swap N b) ⊂ t.image (Equiv.swap N b) ↔ s ⊂ t := and_congr le le.not
  have mem : σ.image (Equiv.swap N b) ∈ F ↔ σ ∈ F :=
    ⟨fun h => image_injective (Equiv.injective _) (fixed h) ▸ h, fun h => by rwa [fixed h]⟩
  rw [Equiv.Perm.coe_mul, ← image_image, ← names, mem_flip, mem_flip, mem, ← le (s := A), ← le (s := {N}), ← lt,
    image_union, fixed facet, image_singleton, Equiv.swap_apply_left]

/-- The search finds every short way to the boundary of the 5-simplex. -/
theorem Names.search (names : Names π F K) (below : ∀ σ ∈ F, σ ⊆ range N) (h : K.WithinMoves n (.simplexBoundary 5)) :
    search n N F := by
  induction n generalizing π F K N with
  | zero => simpa [Bistellar.search] using names.hasApex h
  | succ n ih =>
    simp only [Bistellar.search, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, mem_neighbours]
    refine h.imp names.hasApex fun ⟨L, move, rest⟩ => ?_
    obtain ⟨A, B, legal, names⟩ := names.move move
    obtain ⟨π, B, sub, legal, names⟩ := names.next_name legal below
    exact ⟨_, ⟨A, B, sub, legal, rfl⟩, ih names (fun σ mem =>
      (mem_flip.1 mem).elim (fun h => (below σ h.1).trans (by simp)) fun h => h.2.1.trans sub) rest⟩

end Bistellar

/-- **Corollary 7.3** follows from Theorem 1.1. -/
theorem SphereReduction.noComputableBoundOnMoves (reduction : SphereReduction) : NoComputableBoundOnMoves := by
  rintro ⟨f, hf, bound⟩
  replace hf := hf.turingComputable
  have faces := turingComputable_faces
  let input (M : TriangulatedManifold 4) := (f M.1.faces.card, (∑ σ ∈ M.1.faces, ∑ v ∈ σ, v) + 1, M.1.faces)
  obtain ⟨run, computable, eq⟩ : ∃ run : TriangulatedManifold 4 → Bool, TuringComputable run ∧
      ∀ M, run M = Bistellar.search (input M).1 (input M).2.1 (input M).2.2 :=
    ⟨_, Bistellar.computable_search.comp (g := input) (by unfold input; computable), fun _ => rfl⟩
  refine reduction.not_isDecidable (S := {M | run M}) (fun M sphere => (eq M).trans ?_) (fun M found => ?_)
    (by computable)
  · refine Bistellar.Names.search (π := 1) (by simp [Bistellar.Names, input]) (fun σ mem v hv => ?_) (bound M sphere)
    exact mem_range.2 (Nat.lt_succ_of_le ((single_le_sum (f := fun v => v) (by simp) hv).trans
      (single_le_sum (f := fun σ => ∑ v ∈ σ, v) (by simp) mem)))
  · exact M.1.isSimplyConnected_of_cocyclesTrivial M.2.2 (Bistellar.cocyclesTrivial_of_search ((eq M).symm.trans found))

end FourSphere
