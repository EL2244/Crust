import Shared.Quantum.Compressed.Collisions
import Shared.Quantum.Queries.Degree

/-!
# Decompressing many cells at once

Zhandry's compressed oracle writes a superposition of functions as a superposition of small databases. We show that
decompressing `S` cells, in a database with `t` entries, changes the amplitude of a collision by only `√(8St/N)`. Going
through the cells one at a time would put `S` outside the root. So we take a union bound over the pairs that might collide,
each of which is sensitive to two cells only.
-/

noncomputable section
namespace CollisionMemory.Parallel
open Matrix Shared.Quantum Finset Function
variable {X Y : Type}

/-- The cells `i` and `j` hold the same value. -/
def Collide (i j : X) (D : Database X Y) : Prop := i ≠ j ∧ D i = D j ∧ D j ≠ none

theorem Collide.hasCollision {i j : X} {D : Database X Y} (h : Collide i j D) : D.HasCollision :=
  let ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h.2.2
  ⟨i, j, y, h.1, h.2.1.trans hy, hy⟩

theorem cellSensitivity_collide_le [DecidableEq X] [Fintype Y] [Nonempty Y] (i j x : X) (D : Database X Y) :
    cellSensitivity (Collide i j) x D ≤ if x ∈ ({i, j} : Finset X) then 1 / (Fintype.card Y : ℝ) else 0 := by
  have value (c : Option Y) : (unif Y).pr (fun y => c = some y) ≤ 1 / Fintype.card Y :=
    (Law.pr_mono _ fun y hy => by simp [hy]).trans (pr_unif_eq (c.getD (Classical.arbitrary Y))).le
  split_ifs with mem <;> rw [mem_insert, mem_singleton] at mem
  · rcases mem with rfl | rfl
    · rw [cellSensitivity_of_not fun h => h.2.2 (h.2.1.symm.trans (update_self _ _ _))]
      exact (Law.pr_mono _ fun y ⟨ne, same, _⟩ => by rwa [update_self, update_of_ne ne.symm, eq_comm] at same).trans
        (value (D j))
    · rw [cellSensitivity_of_not fun h => h.2.2 (update_self _ _ _)]
      exact (Law.pr_mono _ fun y ⟨ne, same, _⟩ => by rwa [update_self, update_of_ne ne] at same).trans (value (D i))
  · rw [not_or] at mem
    simp [cellSensitivity, Collide, update_of_ne (Ne.symm mem.1), update_of_ne (Ne.symm mem.2)]

variable [Fintype X] [DecidableEq X]

theorem sum_sqrt_pair_le (Q : Finset X) (i j : X) (N : ℝ) :
    ∑ x ∈ Q, √(2 * if x ∈ ({i, j} : Finset X) then 1 / N else 0) ≤ √(8 / N) := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun _ _ _ => Real.sqrt_nonneg _).trans ?_
  rw [← sum_subset (subset_univ {i, j}) fun x _ hx => by rw [ite_eq_right hx, mul_zero, Real.sqrt_zero],
    sum_congr rfl fun x hx => by rw [ite_eq_left hx], sum_const, nsmul_eq_mul, show 8 / N = 2 ^ 2 * (2 * (1 / N)) by ring,
    Real.sqrt_mul (x := 2 ^ 2) (by positivity), Real.sqrt_sq zero_le_two]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (Real.sqrt_nonneg _)

variable [Fintype Y] [DecidableEq Y] {Q : Finset X} {S t d : ℕ}

variable (Y) in
/-- Decompresses the cells in `Q`, or compresses them again. -/
def toggle (Q : Finset X) : Op (Database X Y) := tensorPi fun x => if x ∈ Q then compression Y else 1

variable (Y) in
/-- Writes a function as a database in which all cells outside `Q` are compressed. -/
def view (Q : Finset X) : Matrix (Database X Y) (X → Y) ℂ :=
  tensorPi fun x => if x ∈ Q then basisMap some else compressValue Y

/-- The cells that may hold a value once `Q` is decompressed. -/
def present (Q : Finset X) (D : Database X Y) : Finset X := univ.filter fun x => x ∈ Q ∨ D x ≠ none

/-- The squared amplitude of a collision in the database, when the cells in `Q` are decompressed. -/
def collisionMass (Q : Finset X) (g : Ket (X → Y)) : ℝ := outcomeProb (view Y Q *ᵥ g) Database.HasCollision

theorem eq_of_toggle_ne_zero {D D' : Database X Y} (h : toggle Y Q D D' ≠ 0) {x : X} (outside : x ∉ Q) : D x = D' x :=
  by_contra fun ne => h (prod_eq_zero (mem_univ x) (by simp [outside, ne]))

variable [Nonempty Y]

/-- Each cell moves the amplitude of a property according to the sensitivity of the property to that cell. -/
theorem norm_proj_toggle_le {P : Database X Y → Prop} {p : X → ℝ} (h : ∀ x D, cellSensitivity P x D ≤ p x) (Q : Finset X)
    (ψ : Ket (Database X Y)) : ‖proj P *ᵥ toggle Y Q *ᵥ ψ‖₂ ≤ ‖proj P *ᵥ ψ‖₂ + (∑ x ∈ Q, √(2 * p x)) * ‖ψ‖₂ := by
  induction Q using Finset.induction_on generalizing ψ with
  | empty => simp [toggle]
  | insert x Q fresh ih =>
    have split : toggle Y (insert x Q) = toggle Y Q * onCell x (compression Y) := by
      rw [onCell_eq_tensorPi, toggle, toggle, tensorPi_mul]
      exact congrArg tensorPi (funext fun z => by by_cases hz : z = x <;> simp [hz, fresh])
    have one := (abs_norm₂_sub_le _ _).trans (norm₂_le_sqrt_mul (normSq_commutator_onCell_le (ψ := ψ) fun D _ => h x D))
    have rest := ih (onCell x (compression Y) *ᵥ ψ)
    rw [(isUnitary_compression.onCell x).norm₂_mulVec] at one rest
    rw [split, ← mulVec_mulVec, sum_insert fresh]
    linarith [(abs_le.1 one).2]

/-- A given pair collides with probability at most `8/N`, and only if its second cell is present. -/
theorem new_pair_le {φ : Ket (Database X Y)} (free : ∀ D, φ D ≠ 0 → ¬D.HasCollision) (i j : X) :
    outcomeProb (toggle Y Q *ᵥ φ) (Collide i j) ≤ 8 / Fintype.card Y * outcomeProb φ (j ∈ present Q ·) := by
  have := Classical.decPred (Collide (Y := Y) i j)
  have same : proj (Collide i j) *ᵥ toggle Y Q *ᵥ proj (j ∈ present Q ·) *ᵥ φ = proj (Collide i j) *ᵥ toggle Y Q *ᵥ φ := by
    ext D
    rw [proj_mulVec, proj_mulVec]
    refine ite_congr rfl (fun collide => sum_congr rfl fun D' _ => ?_) fun _ => rfl
    by_cases zero : toggle Y Q D D' = 0
    · simp only [zero, zero_mul]
    · rw [proj_mulVec, ite_eq_left]
      exact mem_filter.2 ⟨mem_univ _, or_iff_not_imp_left.2 fun outside => eq_of_toggle_ne_zero zero outside ▸ collide.2.2⟩
  have before : proj (Collide i j) *ᵥ proj (j ∈ present Q ·) *ᵥ φ = 0 := by
    ext D
    rw [proj_mulVec, proj_mulVec]
    exact ite_eq_right_iff.2 fun collide => ite_eq_right_iff.2 fun _ => by_contra (free D · collide.hasCollision)
  have moved := norm_proj_toggle_le (cellSensitivity_collide_le i j) Q (proj (j ∈ present Q ·) *ᵥ φ)
  rw [same, before, norm₂_zero, zero_add] at moved
  have squared := pow_le_pow_left₀ (norm₂_nonneg _)
    (moved.trans (mul_le_mul_of_nonneg_right (sum_sqrt_pair_le Q i j _) (norm₂_nonneg _))) 2
  rwa [mul_pow, Real.sq_sqrt (by positivity), norm₂_sq, norm₂_sq, ← outcomeProb_eq_normSq, ← outcomeProb_eq_normSq] at squared

/-- The union bound. A new collision has one of its cells in `Q`. -/
theorem new_collision_le {φ : Ket (Database X Y)} (hQ : Q.card ≤ S) (free : ∀ D, φ D ≠ 0 → ¬D.HasCollision)
    (small : ∀ D, φ D ≠ 0 → (present Q D).card ≤ t) :
    outcomeProb (toggle Y Q *ᵥ φ) Database.HasCollision ≤ 8 * S * t / Fintype.card Y * normSq φ := by
  have new {D} (nonzero : (toggle Y Q *ᵥ φ) D ≠ 0) : D.HasCollision → ∃ p ∈ Q ×ˢ univ, Collide p.1 p.2 D := by
    rintro ⟨i, j, y, ne, hi, hj⟩
    by_cases first : i ∈ Q
    · exact ⟨(i, j), by simp [first], ne, hi.trans hj.symm, by simp [hj]⟩
    by_cases second : j ∈ Q
    · exact ⟨(j, i), by simp [second], ne.symm, hj.trans hi.symm, by simp [hi]⟩
    obtain ⟨D', -, term⟩ := exists_ne_zero_of_sum_ne_zero nonzero
    rw [eq_of_toggle_ne_zero (left_ne_zero_of_mul term) ‹_›] at hi hj
    exact (free D' (right_ne_zero_of_mul term) ⟨i, j, y, ne, hi, hj⟩).elim
  have count : ∑ j, outcomeProb φ (j ∈ present Q ·) ≤ t * normSq φ := by
    simp only [outcomeProb_eq, normSq, Finset.mul_sum]
    refine sum_comm.trans_le (sum_le_sum fun D _ => ?_)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    by_cases zero : φ D = 0
    · simp [zero]
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (small D zero)) (sq_nonneg _)
  have := normSq_nonneg φ
  calc _ ≤ ∑ p ∈ Q ×ˢ univ, outcomeProb (toggle Y Q *ᵥ φ) (Collide p.1 p.2) := by
        classical
        refine le_of_le_of_eq (sum_le_sum fun D _ => ?_) sum_comm
        by_cases zero : (toggle Y Q *ᵥ φ) D = 0
        · simp [zero]
        split_ifs with collision
        · obtain ⟨p, mem, collide⟩ := new zero collision
          exact le_trans (by rw [ite_eq_left collide]) (single_le_sum (fun _ _ => ite_nonneg (sq_nonneg _) le_rfl) mem)
        · exact sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl
    _ ≤ ∑ p ∈ Q ×ˢ univ, 8 / Fintype.card Y * outcomeProb φ (p.2 ∈ present Q ·) := sum_le_sum fun _ _ => new_pair_le free _ _
    _ = Q.card * (8 / Fintype.card Y * ∑ j, outcomeProb φ (j ∈ present Q ·)) := by
        simp only [sum_product, sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ Q.card * (8 / Fintype.card Y * (t * normSq φ)) := by gcongr
    _ ≤ S * (8 / Fintype.card Y * (t * normSq φ)) := by gcongr
    _ = _ := by ring

theorem sqrt_collision_toggle_le {ψ : Ket (Database X Y)} (hQ : Q.card ≤ S) (small : ∀ D, ψ D ≠ 0 → (present Q D).card ≤ t) :
    √(outcomeProb (toggle Y Q *ᵥ ψ) Database.HasCollision) - √(outcomeProb ψ Database.HasCollision) ≤
      √(8 * S * t / Fintype.card Y) * ‖ψ‖₂ := by
  have unitary : IsUnitary (toggle Y Q) := isIsometry_tensorPi fun x => by
    split_ifs
    exacts [isUnitary_compression, isUnitary_one]
  have new := new_collision_le (φ := proj (fun D => ¬Database.HasCollision D) *ᵥ ψ) hQ
    (fun _ h => (of_proj_mulVec_ne_zero h).1) fun D h => small D (of_proj_mulVec_ne_zero h).2
  rw [outcomeProb_eq_normSq] at new
  rw [sqrt_outcomeProb, sqrt_outcomeProb, sub_le_iff_le_add']
  conv_lhs => rw [← proj_mulVec_add_not Database.HasCollision ψ, mulVec_add, mulVec_add]
  exact (norm₂_add_le _ _).trans (add_le_add ((norm₂_proj_mulVec_le _ _).trans_eq (unitary.norm₂_mulVec _))
    ((norm₂_le_sqrt_mul new).trans (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ _) (Real.sqrt_nonneg _))))

/-- An amplitude of degree `d` leaves at most `d` entries in the compressed cells. -/
theorem card_present_le {g : Ket (X → Y)} (degree : DegreeIn (fun f : X → Y => f) d g) {D : Database X Y}
    (nonzero : (view Y Q *ᵥ g) D ≠ 0) : (present Q D).card ≤ Q.card + d := by
  induction degree with
  | @add g g' _ _ ih ih' =>
    by_cases zero : (view Y Q *ᵥ g) D = 0
    · exact ih' (by rwa [← Pi.add_def, mulVec_add, Pi.add_apply, zero, zero_add] at nonzero)
    · exact ih zero
  | @reads g s few reads =>
    refine (card_le_card fun x mem => by_contra fun outside => ?_).trans ((card_union_le Q s).trans (by omega))
    rw [mem_union, not_or] at outside
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((mem_filter.1 mem).2.resolve_left outside.1)
    -- The cell `x` is in the uniform superposition, which is compressed to the empty cell.
    have uniform : onCell x (ketbra (uniformKet Y) (ket y)) *ᵥ g = uniformKet Y y • g := funext fun f => by
      rw [onCell_mulVec, ketbra_mulVec, braket_ket_left,
        reads (update f x y) f fun z hz => update_of_ne (ne_of_mem_of_not_mem hz outside.2) _ _]
      exact mul_comm _ _
    have empty : (view Y Q *ᵥ onCell x (ketbra (uniformKet Y) (ket y)) *ᵥ g) D = 0 := by
      rw [mulVec_mulVec, view, onCell_eq_tensorPi, tensorPi_mul]
      refine sum_eq_zero fun f _ => mul_eq_zero_of_left (prod_eq_zero (mem_univ x) ?_) _
      simp [outside.1, mul_ketbra, compressValue_mulVec_uniformKet, ketbra_apply, hy, ket_apply]
    rw [uniform, mulVec_smul] at empty
    exact mul_ne_zero (by simp [uniformKet]) nonzero empty

/-- **Decompressing `S` cells changes the amplitude of a collision by at most `√(8S(S + d)/N)`.** -/
theorem abs_sqrt_collisionMass_sub_le {g : Ket (X → Y)} (degree : DegreeIn (fun f : X → Y => f) d g) (hQ : Q.card ≤ S) :
    |√(collisionMass Q g) - √(collisionMass ∅ g)| ≤ √(8 * S * (S + d : ℕ) / Fintype.card Y) * ‖g‖₂ := by
  have isometry (Q : Finset X) : IsIsometry (view Y Q) := isIsometry_tensorPi fun x => by
    split_ifs
    exacts [isIsometry_basisMap (Option.some_injective Y), isIsometry_compressValue]
  obtain ⟨there, back⟩ : toggle Y Q * view Y (∅ : Finset X) = view Y Q ∧ toggle Y Q * view Y Q = view Y ∅ := by
    constructor <;> refine (tensorPi_mul _ _).trans (congrArg tensorPi (funext fun x => ?_)) <;>
      by_cases mem : x ∈ Q <;> simp [mem, compressValue, ← Matrix.mul_assoc]
  have up := sqrt_collision_toggle_le (ψ := view Y ∅ *ᵥ g) (t := S + d) hQ fun D nonzero => by
    have := card_present_le degree nonzero
    rw [card_empty] at this
    exact (card_le_card fun x => by simp [present]).trans ((card_union_le Q (present ∅ D)).trans (by omega))
  have down := sqrt_collision_toggle_le (ψ := view Y Q *ᵥ g) (t := S + d) hQ fun D nonzero =>
    (card_present_le degree nonzero).trans (by omega)
  rw [mulVec_mulVec, (isometry _).norm₂_mulVec] at up down
  rw [there] at up
  rw [back] at down
  exact abs_sub_le_iff.2 ⟨up, down⟩

end CollisionMemory.Parallel
