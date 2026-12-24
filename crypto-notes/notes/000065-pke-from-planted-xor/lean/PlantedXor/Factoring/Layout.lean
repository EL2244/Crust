import PlantedXor.Factoring.Convexity
import PlantedXor.Factoring.Words

/-!
# Many products that share positions (the identity behind Lemma 12.1)

We are given one product for each block `(u, u')` of a matrix. It travels along the straight line from `u` to `u'`, one
step for each factor, and its position records where it is and how long its steps are. The factors of all products are
put into common matrices accordingly, so a path may change from one product to another where they meet.

A path that changes products is bent, and covers less distance than they do. So each block of the result is its own
product plus *cross terms* that come only from pairs that are farther apart.
-/

noncomputable section
namespace PlantedXor.Factoring
open Complexity Matrix
open Finset hiding product
open scoped Kronecker

variable {Z T U V A B C X : Type} {b n Λ : ℕ}

/-- One block of a matrix. -/
def block (N : Matrix (U × A) (V × B) F2) (u : U) (v : V) : Matrix A B F2 := N.submatrix (u, ·) (v, ·)

section
variable [Fintype Z] [DecidableEq U] [DecidableEq V]

/-- The sum of all matrices `F z`, each put into the block `(src z, dst z)`. -/
def layout (src : Z → U) (dst : Z → V) (F : Z → Matrix A B F2) : Matrix (U × A) (V × B) F2 :=
  of fun x y => ∑ z, if dst z = y.1 then if src z = x.1 then F z x.2 y.2 else 0 else 0

theorem block_mul_layout [Fintype U] [Fintype A] (N : Matrix (T × C) (U × A) F2) (src : Z → U) (dst : Z → V)
    (F : Z → Matrix A B F2) (t : T) (v : V) :
    block (N * layout src dst F) t v = ∑ z, if dst z = v then block N t (src z) * F z else 0 := by
  ext x y
  simp only [block, layout, submatrix_apply, of_apply, Matrix.mul_apply, Finset.mul_sum, Matrix.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : dst z = v
  · simp [h, Fintype.sum_prod_type_right, Matrix.mul_apply]
  · simp [h]

end

/-- A block is named by two points of the grid. -/
abbrev Line (b n : ℕ) : Type := Grid b n × Grid b n

/-- A place between the points of the grid, and a squared distance. -/
abbrev Position (b n k : ℕ) : Type := Grid b (k * n + 1) × Fin (b * n ^ 2 + 1)

/-- The position of the product for `z` after `i` of its `k` factors. -/
def position (k i : ℕ) (z : Line b n) : Position b n k := (waypoint k i z, sqDist z)

/-- The invariant after `i` factors, for the paths that start where `β` does. Here `N` is the product so far, `N'` is that of
the longer lines alone, and `M` is the product of `β` itself. Line `z` is about to pick up what is at `src z`. -/
structure Tracks (β : Line b n) (k i : ℕ) (src : Line b n → U) (N N' : Matrix (Grid b n × C) (U × A) F2)
    (M : Matrix C A F2) : Prop where
  longer : ∀ z, sqDist β < sqDist z → block N β.1 (src z) = block N' β.1 (src z)
  keepsUp : ∀ z, sqDist z ≤ sqDist β → progress β k (i + 1) β ≤ progress β k (i + 1) z →
    block N β.1 (src z) = if z = β then M else 0

variable {β : Line b n} {k i : ℕ}

theorem Tracks.start [DecidableEq A] (pos : 0 < k) :
    Tracks β k 0 (fun z => z.1) (1 : Matrix (Grid b n × A) (Grid b n × A) F2) 1 1 := by
  refine ⟨fun _ _ => rfl, fun z short kept => ?_⟩
  ext x y
  by_cases h : z = β
  · simp [block, h, Matrix.one_apply]
  · have apart : β.1 ≠ z.1 := fun eq => h ((keeps_up pos short kept).2 (waypoint_zero eq.symm))
    simp [block, h, apart, Matrix.one_apply]

section Step
variable [Fintype U] [DecidableEq U] [Fintype A] {src : Line b n → U} {N N' : Matrix (Grid b n × C) (U × A) F2}
  {M : Matrix C A F2} {F F' : Line b n → Matrix A B F2}

/-- After one more factor, a place that is not behind `β` has received nothing from the other short lines. -/
theorem Tracks.arrive [DecidableEq V] (h : Tracks β k i src N N' M)
    (hF : ∀ z, F' z = if sqDist β < sqDist z then F z else 0) (dst : Line b n → V) (v : V)
    (kept : ∀ z, sqDist z ≤ sqDist β → dst z = v → progress β k (i + 1) β ≤ progress β k (i + 1) z) :
    block (N * layout src dst F) β.1 v = block (N' * layout src dst F') β.1 v + if dst β = v then M * F β else 0 := by
  have own : (if dst β = v then M * F β else 0) = ∑ z, if z = β then (if dst z = v then M * F z else 0) else 0 := by
    rw [sum_ite_eq', ite_eq_left (mem_univ β)]
  rw [block_mul_layout, block_mul_layout, own, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases here : dst z = v
  · simp only [ite_eq_left here, hF]
    rcases lt_or_ge (sqDist β) (sqDist z) with long | short
    · rw [ite_eq_left long, ite_eq_right fun eq : z = β => long.ne (congrArg _ eq.symm), h.longer z long, add_zero]
    · rw [ite_eq_right (not_lt.2 short), h.keepsUp z short (kept z short here), Matrix.mul_zero, zero_add]
      split_ifs
      exacts [rfl, Matrix.zero_mul _]
  · simp [here]

theorem Tracks.step (h : Tracks β k i src N N' M) (hF : ∀ z, F' z = if sqDist β < sqDist z then F z else 0)
    (lt : i + 1 < k) :
    Tracks β k (i + 1) (position k (i + 1)) (N * layout src (position k (i + 1)) F)
      (N' * layout src (position k (i + 1)) F') (M * F β) := by
  have sameLength {z z' : Line b n} (eq : position k (i + 1) z = position k (i + 1) z') : sqDist z = sqDist z' :=
    congrArg Prod.snd eq
  refine ⟨fun z long => ?_, fun z short kept => ?_⟩
  · rw [h.arrive hF _ _ fun z' short eq => absurd ((sameLength eq).ge.trans short) (not_le.2 long),
      ite_eq_right fun eq => long.ne (sameLength eq), add_zero]
  · obtain ⟨keptBefore, met⟩ := keeps_up lt short kept
    have nothing : block (N' * layout src (position k (i + 1)) F') β.1 (position k (i + 1) z) = 0 := by
      rw [block_mul_layout]
      refine sum_eq_zero fun z' _ => ite_eq_right_iff.2 fun eq => ?_
      rw [hF, ite_eq_right (not_lt.2 ((sameLength eq).le.trans short)), Matrix.mul_zero]
    rw [h.arrive hF _ _ fun z' _ eq => keptBefore.trans (progress_congr lt.le (congrArg Prod.fst eq)).ge, nothing, zero_add]
    exact if_congr ⟨fun eq => met (congrArg Prod.fst eq).symm, fun eq => congrArg _ eq.symm⟩ rfl rfl

end Step

/-- The paper's matrices `F̂ᵢ`: the factors of all products, at their positions. -/
def assemble (w : Line b n → Word A B X Λ) : Word (Grid b n × A) (Grid b n × B) (Position b n (Λ + 2) × X) Λ :=
  (layout (fun z => z.1) (fun z => position (Λ + 2) 1 z) fun z => (w z).1,
    fun i => layout (fun z => position (Λ + 2) (i.val + 1) z) (fun z => position (Λ + 2) (i.val + 2) z) fun z => (w z).2.1 i,
    layout (fun z => position (Λ + 2) (Λ + 1) z) (fun z => z.2) fun z => (w z).2.2)

variable [Fintype X] [DecidableEq X]

/-- What the products of the longer lines contribute to the block `β`. -/
def crossTerms (w : Line b n → Word A B X Λ) (β : Line b n) : Matrix A B F2 :=
  block (product (assemble fun z => if sqDist β < sqDist z then w z else 0)) β.1 β.2

/-- **Each block is its own product plus cross terms.** -/
theorem block_product [Fintype A] (w : Line b n → Word A B X Λ) (β : Line b n) :
    block (product (assemble w)) β.1 β.2 = crossTerms w β + product (w β) := by
  classical
  let w' (z : Line b n) := if sqDist β < sqDist z then w z else 0
  have only {A' B'} (part : Word A B X Λ → Matrix A' B' F2) (zero : part 0 = 0) (z : Line b n) :
      part (w' z) = if sqDist β < sqDist z then part (w z) else 0 := by rw [apply_ite part, zero]
  have tracks (j : ℕ) (le : j ≤ Λ) : Tracks β (Λ + 2) (j + 1) (position (Λ + 2) (j + 1))
      ((assemble w).1 * (List.ofFn fun i => (assemble w).2.1 (Fin.castLE le i)).prod)
      ((assemble w').1 * (List.ofFn fun i => (assemble w').2.1 (Fin.castLE le i)).prod)
      ((w β).1 * (List.ofFn fun i => (w β).2.1 (Fin.castLE le i)).prod) := by
    induction j with
    | zero =>
      have first := (Tracks.start (β := β) (A := A) (k := Λ + 2) (by omega)).step (only (·.1) rfl) (by omega)
      simp only [Matrix.one_mul] at first
      simp only [List.ofFn_zero, List.prod_nil, Matrix.mul_one]
      exact first
    | succ j ih =>
      simp only [List.ofFn_succ_last, List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one, ← Matrix.mul_assoc]
      exact (ih (by omega)).step (only (·.2.1 ⟨j, le⟩) rfl) (by omega)
  have last := (tracks Λ le_rfl).arrive (only (·.2.2) rfl) (fun z => z.2) β.2
    fun z _ eq => (progress_congr le_rfl (waypoint_last eq)).ge
  rwa [ite_eq_left rfl] at last

/-! ## The secrets stay small -/

theorem product_rename {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ≃ X) (w : Word A B X Λ) :
    product (w.1.submatrix id e, fun i => (w.2.1 i).submatrix e e, w.2.2.submatrix e id) = product w := by
  have middle : (List.ofFn fun i => (w.2.1 i).submatrix e e).prod = (List.ofFn w.2.1).prod.submatrix e e := by
    simpa [Function.comp_def] using (map_list_prod (reindexAlgEquiv F2 F2 e.symm) (List.ofFn w.2.1)).symm
  simp only [product, middle, submatrix_mul_equiv]
  rfl

variable {R I : Type}

/-- The public part of the assembled product. The digits of the position join those that the secrets touch. -/
def assemblePublic (w : Line b n → Word A B (R × I) Λ) :
    Word (Grid b n × A) (Grid b n × B) ((Position b n (Λ + 2) × R) × I) Λ :=
  (of fun x y => (assemble w).1 x (y.1.1, y.1.2, y.2),
    fun i => of fun x y => (assemble w).2.1 i (x.1.1, x.1.2, x.2) (y.1.1, y.1.2, y.2),
    of fun x y => (assemble w).2.2 (x.1.1, x.1.2, x.2) y)

/-- The secrets of the assembled product. -/
def assembleSecrets (Z : Line b n → Fin Λ → Matrix R R F2) (i : Fin Λ) :
    Matrix (Position b n (Λ + 2) × R) (Position b n (Λ + 2) × R) F2 :=
  layout (fun z => position (Λ + 2) (i.val + 1) z) (fun z => position (Λ + 2) (i.val + 2) z) fun z => Z z i

/-- Digits that are spare in all products are spare in the assembled one. -/
theorem wordValue_assemble [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] (w : Line b n → Word A B (R × I) Λ)
    (Z : Line b n → Fin Λ → Matrix R R F2) :
    wordValue (assemblePublic w) (assembleSecrets Z) = product (assemble fun z => withSecrets (w z) (Z z)) := by
  have merge (p p' : Prop) [Decidable p] [Decidable p'] (s t c : F2) :
      (if p then if p' then s else 0 else 0) + (if p then if p' then t else 0 else 0) * c =
        if p then if p' then s + t * c else 0 else 0 := by split_ifs <;> simp
  rw [wordValue_eq, ← product_rename (Equiv.prodAssoc (Position b n (Λ + 2)) R I) (assemble _)]
  refine congrArg product (Prod.ext rfl (Prod.ext (funext fun i => Matrix.ext fun x y => ?_) rfl))
  simp only [withSecrets, assemblePublic, assembleSecrets, assemble, layout, Matrix.add_apply, kroneckerMap_apply, of_apply,
    submatrix_apply, Finset.sum_mul, ← sum_add_distrib, merge]
  rfl

end PlantedXor.Factoring
