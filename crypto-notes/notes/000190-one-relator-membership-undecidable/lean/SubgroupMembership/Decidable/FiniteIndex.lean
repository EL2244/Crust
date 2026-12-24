import SubgroupMembership.Decidable.PathProblem

/-!
# From a subgroup of finite index to the whole group

A drawing over the large group is covered by a drawing over the subgroup, with one copy of each point for each coset.
Its labels are computed by the rewriting process of Reidemeister and Schreier.
-/

namespace SubgroupMembership

open Complexity Function
open FreeGroup (evalWord)

variable {G G' : Type} [Group G] [Group G'] {f : G →* G'} {m n : ℕ} {t : Fin m → G'}

/-- The elements `t i` represent the left cosets of the image of `f`, each once. -/
structure IsTransversal (f : G →* G') (t : Fin m → G') : Prop where
  covers (g' : G') : ∃ i g, g' = t i * f g
  unique {i j g h} : t i * f g = t j * f h → i = j ∧ g = h

theorem exists_isTransversal (inj : Injective f) [f.range.FiniteIndex] :
    ∃ (m : ℕ) (t : Fin m → G'), IsTransversal f t := by
  choose rep hrep using QuotientGroup.mk_surjective (s := f.range)
  have coset (c) (g : G) : QuotientGroup.mk (rep c * f g) = c :=
    ((QuotientGroup.eq (s := f.range)).2 ⟨g, (inv_mul_cancel_left ..).symm⟩).symm.trans (hrep c)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (G' ⧸ f.range)
  refine ⟨m, fun i => rep (e.symm i), fun g' => ?_, fun {i j g h} eq => ?_⟩
  · obtain ⟨g, eq⟩ := QuotientGroup.eq.1 (hrep (QuotientGroup.mk g'))
    exact ⟨e (QuotientGroup.mk g'), g, by simp [eq]⟩
  · obtain rfl : i = j := e.symm.injective (by rw [← coset (e.symm i) g, eq, coset])
    exact ⟨rfl, inj (mul_left_cancel eq)⟩

/-- A representative is moved through a word, letter by letter, and leaves a word in Schreier's generators `y`. -/
theorem IsTransversal.exists_rewriting (ht : IsTransversal f t) (x : Fin n → G') :
    ∃ (k : ℕ) (y : Fin k → G) (rewrite : Word n × Fin m → Fin m × Word k), TuringComputable rewrite ∧
      ∀ w j, evalWord x w * t j = t (rewrite (w, j)).1 * f (evalWord y (rewrite (w, j)).2) := by
  choose next y eq using fun s : (Fin n × Bool) × Fin m => ht.covers (cond s.1.2 (x s.1.1) (x s.1.1)⁻¹ * t s.2)
  obtain ⟨k, ⟨⟨code, decode, decode_code, -⟩⟩⟩ := Finite.exists_equiv_fin ((Fin n × Bool) × Fin m)
  refine ⟨k, fun i => y (decode i),
    fun p => p.1.foldr (fun l r => (next (l, r.1), (code (l, r.1), true) :: r.2)) (p.2, []), by computable, fun w j => ?_⟩
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [FreeGroup.evalWord_cons, List.foldr_cons, Bool.cond_true, decode_code _, map_mul] at ih ⊢
    rw [mul_assoc, ih, ← mul_assoc, eq (l, _), mul_assoc]

/-- The drawing that covers `D`. The copy `i` of the point `p` has the number `m p + i`. -/
def covering (f : G →* G') (t : Fin m → G') (D : Drawing G' ℕ) : Drawing G ℕ :=
  {e | ∃ p g' q i j, (p, g', q) ∈ D ∧ g' * t j = t i * f e.2.1 ∧ e.1 = m * p + i ∧ e.2.2 = m * q + j}

/-- Paths project from the covering, and lift to it. -/
theorem IsTransversal.path_iff (ht : IsTransversal f t) {D : Drawing G' ℕ} {p q : ℕ} {i j : Fin m} {g' : G'} {g : G}
    (eq : g' * t j = t i * f g) : Path D p g' q ↔ Path (covering f t D) (m * p + i) g (m * q + j) := by
  constructor
  · intro path
    induction path generalizing i j g with
    | arrow h => exact .arrow ⟨_, _, _, i, j, h, eq, rfl, rfl⟩
    | refl =>
      obtain ⟨rfl, rfl⟩ := ht.unique (i := j) (g := 1) (by simpa using eq)
      exact .refl _
    | symm _ ih => simpa using (ih (i := j) (j := i) (g := g⁻¹) (by simp [inv_mul_eq_iff_eq_mul.1 eq, mul_assoc])).symm
    | @trans _ a _ b _ _ _ ih ih' =>
      obtain ⟨k, h, middle⟩ := ht.covers (b * t j)
      rw [mul_assoc, middle, ← mul_assoc] at eq
      simpa using (ih (i := i) (g := g * h⁻¹) (by simp [← mul_assoc, ← eq])).trans (ih' middle)
  · have project {a g b} (path : Path (covering f t D) a g b) :
        Path D (a / m) (t ⟨a % m, Nat.mod_lt _ i.pos⟩ * f g * (t ⟨b % m, Nat.mod_lt _ i.pos⟩)⁻¹) (b / m) := by
      induction path with
      | arrow h =>
        obtain ⟨p, g', q, i, j, mem, eq, rfl, rfl⟩ := h
        simpa [Nat.mul_add_div i.pos, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, ← eq] using Path.arrow mem
      | refl => simpa using .refl _
      | symm _ ih => simpa [mul_assoc] using ih.symm
      | trans _ _ ih ih' => simpa [mul_assoc] using ih.trans ih'
    exact fun path => by simpa [Nat.mul_add_div i.pos, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, ← eq] using project path

/-- **The path problem passes from a subgroup of finite index to the whole group.** -/
theorem HasDecidablePaths.of_finiteIndex (h : HasDecidablePaths G) (f : G →* G') (inj : Injective f)
    [f.range.FiniteIndex] : HasDecidablePaths G' := by
  intro n x
  obtain ⟨m, t, ht⟩ := exists_isTransversal inj
  obtain ⟨k, y, rewrite, _, eq⟩ := ht.exists_rewriting x
  obtain ⟨j₀, -⟩ := ht.covers 1
  let lift (e : Arrow n) (j : Fin m) : Arrow k :=
    (m * e.1 + (rewrite (e.2.1, j)).1, (rewrite (e.2.1, j)).2, m * e.2.2 + j)
  have lifted (arrows : List (Arrow n)) :
      drawingOf y (arrows.flatMap fun e => (allOf (Fin m)).map fun j => lift e j) = covering f t (drawingOf x arrows) := by
    ext ⟨a, g, b⟩
    simp only [drawingOf, covering, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map, mem_allOf, true_and]
    constructor
    · rintro ⟨_, ⟨⟨p, w, q⟩, mem, j, ⟨⟩⟩, rfl⟩
      exact ⟨p, _, q, _, j, ⟨w, mem, rfl⟩, eq w j, rfl, rfl⟩
    · rintro ⟨p, _, q, i, j, ⟨w, mem, rfl⟩, eq', rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := ht.unique ((eq w j).symm.trans eq')
      exact ⟨_, ⟨_, mem, j, rfl⟩, rfl⟩
  refine (h k y).of_reduces ⟨fun s => (s.1.flatMap fun e => (allOf (Fin m)).map fun j => lift e j, lift s.2 j₀),
    by unfold lift; computable, fun s => ?_⟩
  simp only [pathProblem, Set.mem_ofPred_eq, lifted]
  exact ht.path_iff (eq _ j₀)

end SubgroupMembership
