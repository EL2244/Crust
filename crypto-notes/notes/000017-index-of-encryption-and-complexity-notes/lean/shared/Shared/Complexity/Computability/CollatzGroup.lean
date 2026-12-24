import Shared.Algebra.Groups.FreeGroup
import Shared.Complexity.Definitions.WordProblem
import Shared.Complexity.Computability.Collatz
import Shared.Complexity.Computability.ColouredLines

/-!
# A finitely presented group that iterates a Collatz-like map

The construction is that of Aanderaa and Cohen, with one integer in place of two. The number `n` is stored as the conjugate
`xⁿ t x⁻ⁿ`. For each residue class there is a generator, conjugation by which performs a step of the map on that class.
A last generator `k` commutes with these and with `t`. It then commutes with `xⁿ t x⁻ⁿ` exactly when `n` leads to 0.
-/

namespace Complexity

open Function
open FreeGroup (evalWord lift of)

/-- A word is trivial in a presented group exactly when it is trivial wherever the relators are. -/
theorem mem_wordProblem_iff {α : Type} {R : List (List (α × Bool))} {w : List (α × Bool)} : w ∈ wordProblem R ↔
    ∀ (G : Type) [Group G] (f : α → G), (∀ r ∈ R, evalWord f r = 1) → evalWord f w = 1 := by
  constructor
  · intro h G _ f hf
    exact Subgroup.normalClosure_le_normal (N := (FreeGroup.lift f).ker) (s := FreeGroup.mk '' {r | r ∈ R})
      (by rintro _ ⟨r, hr, rfl⟩; exact hf r hr) ((QuotientGroup.eq_one_iff _).1 h)
  · intro h
    exact (PresentedGroup.mk_eq_lift _).trans (h _ _ fun r hr => (PresentedGroup.mk_eq_lift (FreeGroup.mk r)).symm.trans
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)))

namespace CollatzGroup

variable {G : Type} [Group G] {m : ℕ} {a g : ℕ → ℕ}

/-- The element that stores `n`. -/
def stored (x t : G) (n : ℕ) : G := x ^ n * t * (x ^ n)⁻¹

/-- The relations, for the map that takes `m * y + r` to `a r * y + g r`. -/
def Relations (a g : ℕ → ℕ) (x t k : G) (s : Fin m → G) : Prop :=
  k * t = t * k ∧ ∀ r, k * s r = s r * k ∧ s r * x ^ m = x ^ a r * s r ∧ s r * stored x t r = stored x t (g r) * s r

theorem Relations.commute {x t k : G} {s : Fin m → G} (h : Relations a g x t k s) (pos : 0 < m)
    (affine : ∀ r y, g (m * y + r) = a r * y + g r) {n : ℕ} (leads : ∃ i, g^[i] n = 0) :
    k * stored x t n = stored x t n * k := by
  obtain ⟨i, hi⟩ := leads
  induction i generalizing n with
  | zero => simpa [stored, show n = 0 from hi] using h.1
  | succ i ih =>
    obtain ⟨y, r, rfl⟩ : ∃ (y : ℕ) (r : Fin m), m * y + r = n := ⟨_, ⟨_, Nat.mod_lt n pos⟩, Nat.div_add_mod n m⟩
    obtain ⟨(hk : Commute k (s r)), (hx : SemiconjBy (s r) _ _), (ht : SemiconjBy (s r) _ _)⟩ := h.2 r
    have split (c b : ℕ) : stored x t (c * y + b) = (x ^ c) ^ y * stored x t b * ((x ^ c) ^ y)⁻¹ := by
      simp [stored, pow_add, pow_mul, mul_assoc]
    have step : s r * stored x t (m * y + r) = stored x t (g (m * y + r)) * s r := by
      rw [affine, split, split]
      exact ((hx.pow_right y).mul_right ht).mul_right (hx.pow_right y).inv_right
    rw [eq_inv_mul_of_mul_eq step]
    exact hk.inv_right.mul_right (Commute.mul_right (ih hi) hk)

/-! ## A group of permutations in which the converse holds

Each point of the coloured lines has three copies. The element `t` exchanges the first two over one point, and `k` exchanges
the last two over all points of one colour. -/

open ColouredLines

/-- A permutation of the points acts on their copies. -/
def onCopies : Equiv.Perm Point →* Equiv.Perm (Point × Fin 3) := .mk' (fun π => π.prodCongr (.refl _)) fun _ _ => rfl

theorem onCopies_apply (π : Equiv.Perm Point) (p : Point × Fin 3) : onCopies π p = (π p.1, p.2) := rfl

open Classical in
/-- Exchanging two copies over the points of `S`. -/
noncomputable def exchange (S : Point → Prop) (i j : Fin 3) : Equiv.Perm (Point × Fin 3) :=
  let f (p : Point × Fin 3) := (p.1, if S p.1 then Equiv.swap i j p.2 else p.2)
  have twice (p) : f (f p) = p := by by_cases h : S p.1 <;> simp [f, h]
  ⟨f, f, twice, twice⟩

open Classical in
theorem exchange_apply (S : Point → Prop) (i j : Fin 3) (p : Point × Fin 3) :
    exchange S i j p = (p.1, if S p.1 then Equiv.swap i j p.2 else p.2) := rfl

theorem onCopies_mul_exchange {π : Equiv.Perm Point} {S T : Point → Prop} (h : ∀ p, T (π p) ↔ S p) (i j : Fin 3) :
    onCopies π * exchange S i j = exchange T i j * onCopies π :=
  Equiv.ext fun p => by by_cases s : S p.1 <;> simp [onCopies_apply, exchange_apply, h, s]

theorem exists_model (pos : 0 < m) (apos : ∀ r, 0 < a r) (affine : ∀ r y, g (m * y + r) = a r * y + g r) (zero : g 0 = 0) :
    ∃ (x t k : Equiv.Perm (Point × Fin 3)) (s : Fin m → _), Relations a g x t k s ∧
      ∀ n, k * stored x t n = stored x t n * k → ∃ i, g^[i] n = 0 := by
  -- extend the map to all integers, and colour one line by whether a place leads to 0
  let F (z : ℤ) : ℤ := a (z % m).toNat * (z / m) + g (z % m).toNat
  have class_eq (r : Fin m) (y : ℤ) : F (m * y + r.val) = a r * y + g r := by
    obtain ⟨div, mod⟩ := (Int.ediv_emod_unique (a := m * y + r.val) (b := m) (r := r.val) (q := y) (by omega)).2
      ⟨add_comm .., by omega, by omega⟩
    simp only [F, div, mod, Int.toNat_natCast]
  have cast : Semiconj (fun n : ℕ => (n : ℤ)) g F := fun n => by
    obtain ⟨y, r, rfl⟩ : ∃ (y : ℕ) (r : Fin m), m * y + r = n := ⟨_, ⟨_, Nat.mod_lt n pos⟩, Nat.div_add_mod n m⟩
    simp only [affine, Nat.cast_add, Nat.cast_mul, class_eq]
  let L : Line := (fun z => ∃ i, F^[i] z = 0, fun _ => True)
  have invariant (z) : L.1 z ↔ L.1 (F z) :=
    ⟨fun ⟨i, h⟩ => ⟨i, by rw [← iterate_succ_apply, iterate_succ_apply', h]; simpa [zero] using (cast 0).symm⟩,
      fun ⟨i, h⟩ => ⟨i + 1, h⟩⟩
  choose s step keep base using fun r : Fin m =>
    exists_transfer pos (apos r) L (r := r.val) (b := g r) fun y => by rw [invariant, class_eq]
  have store (n : ℕ) : stored (onCopies shift) (exchange (· = (L, 0)) 0 1) n = exchange (· = (L, (n : ℤ))) 0 1 := by
    rw [stored, mul_inv_eq_iff_eq_mul, ← map_pow]
    exact onCopies_mul_exchange (fun ⟨j, z⟩ => by simp [shift_pow]) 0 1
  refine ⟨onCopies shift, exchange (· = (L, 0)) 0 1, exchange (¬colour ·) 1 2, fun r => onCopies (s r),
    ⟨Equiv.ext fun p => ?_, fun r => ⟨?_, ?_, ?_⟩⟩, fun n h => ?_⟩
  · have : colour (L, 0) := ⟨0, rfl⟩
    by_cases h : p.1 = (L, 0) <;> simp [exchange_apply, h, this]
  · exact (onCopies_mul_exchange (fun p => not_congr (keep r p)) 1 2).symm
  · simp only [← map_pow, ← map_mul, step]
  · rw [store, store]
    exact onCopies_mul_exchange (fun p => by rw [← base, (s r).injective.eq_iff]) 0 1
  · obtain ⟨i, hi⟩ : colour (L, n) := by
      by_contra no
      have := congrArg (fun π : Equiv.Perm (Point × Fin 3) => (π ((L, n), 0)).2) h
      simp only [store, Equiv.Perm.mul_apply, exchange_apply, no, not_false_eq_true, ite_true] at this
      exact absurd this (by decide)
    exact ⟨i, Int.natCast_eq_zero.1 ((cast.iterate_right i n).trans hi)⟩

/-- The commutator of `k` and `xⁿ t x⁻ⁿ`. -/
def testWord {α : Type} (x t k : α) (n : ℕ) : List (α × Bool) :=
  (k, true) :: List.replicate n (x, true) ++ (t, true) :: List.replicate n (x, false) ++
    (k, false) :: List.replicate n (x, true) ++ (t, false) :: List.replicate n (x, false)

theorem evalWord_testWord {α : Type} (f : α → G) (x t k : α) (n : ℕ) :
    evalWord f (testWord x t k n) = 1 ↔ f k * stored (f x) (f t) n = stored (f x) (f t) n * f k := by
  rw [← mul_inv_eq_one (a := f k * _)]
  simp [evalWord, testWord, stored, mul_assoc]

end CollatzGroup

open CollatzGroup in
/-- The question whether `n` leads to 0 is a question about a word in one finitely presented group. -/
theorem IsCollatzLike.exists_presentation {g : ℕ → ℕ} (h : IsCollatzLike g) (zero : g 0 = 0) :
    ∃ (d : ℕ) (R : List (List (Fin d × Bool))) (x t k : Fin d),
      ∀ n, (∃ i, g^[i] n = 0) ↔ testWord x t k n ∈ wordProblem R := by
  obtain ⟨m, pos, h⟩ := h
  choose a apos affine using h
  obtain ⟨x, t, k, s, free⟩ : ∃ (x t k : Fin (m + 3)) (s : Fin m → Fin (m + 3)),
      ∀ (G : Type) (x' t' k' : G) (s' : Fin m → G), ∃ f : _ → G, f x = x' ∧ f t = t' ∧ f k = k' ∧ (fun r => f (s r)) = s' :=
    ⟨0, Fin.succ 0, Fin.succ (Fin.succ 0), fun r => r.succ.succ.succ, fun G x t k s =>
      ⟨Fin.cases x (Fin.cases t (Fin.cases k s)), rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨word, hword⟩ : ∃ word : FreeGroup (Fin (m + 3)) → FreeGroup (Fin (m + 3)) → List (Fin (m + 3) × Bool),
      ∀ u v (G : Type) [Group G] (f : _ → G), evalWord f (word u v) = 1 ↔ lift f u = lift f v := by
    choose w hw using fun u : FreeGroup (Fin (m + 3)) => (Quot.exists_rep u : ∃ w, FreeGroup.mk w = u)
    refine ⟨fun u v => w (u * v⁻¹), fun u v G _ f => ?_⟩
    rw [show evalWord f (w (u * v⁻¹)) = lift f (u * v⁻¹) from congrArg (lift f) (hw _), map_mul, map_inv, mul_inv_eq_one]
  let R := word (of k * of t) (of t * of k) :: (List.finRange m).flatMap fun r =>
    [word (of k * of (s r)) (of (s r) * of k), word (of (s r) * of x ^ m) (of x ^ a r * of (s r)),
      word (of (s r) * stored (of x) (of t) r) (stored (of x) (of t) (g r) * of (s r))]
  have hR (G : Type) [Group G] (f : Fin (m + 3) → G) :
      (∀ w ∈ R, evalWord f w = 1) ↔ Relations a g (f x) (f t) (f k) fun r => f (s r) := by
    simp only [R, List.forall_mem_cons, List.forall_mem_flatMap, hword, Relations, stored, map_mul, map_inv, map_pow,
      FreeGroup.lift_apply_of]
    simp
  refine ⟨_, R, x, t, k, fun n => ?_⟩
  simp only [mem_wordProblem_iff, hR, evalWord_testWord]
  refine ⟨fun leads G _ f h => h.commute pos affine leads, fun h => ?_⟩
  obtain ⟨x', t', k', s', rel, conv⟩ := exists_model pos apos affine zero
  obtain ⟨f, rfl, rfl, rfl, rfl⟩ := free _ x' t' k' s'
  exact conv n (h _ f rel)

end Complexity
