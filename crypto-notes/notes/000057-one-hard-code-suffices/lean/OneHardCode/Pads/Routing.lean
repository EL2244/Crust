import Shared.Complexity.Math.F2

/-!
# Many products in one

Each cell `(u, u')` of a block matrix has its own product of `K` matrices. They can all be computed by one product of `K`
block matrices that are not much larger. As in Behrend's construction, the block indices are points of a grid, and the
factors of a cell lie on the straight path from `u` to `u'`. The *level* of a cell is the squared length of its path, and
different levels are kept apart. Factors from different paths of one level also meet, but they form a crooked path, which
ends in a cell of a lower level.

These are Steps 1 and 2 of the proof of Lemma 11.3. In place of the strict triangle inequality for a whole path, we follow a
potential one step at a time.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Matrix

/-- Paths of `K` steps, one for each cell. A position is `live` for a cell at a time unless the cell's column is out of reach. -/
structure Routing {G : Type} (level : G × G → ℕ) (Pos : Type) (K : ℕ) where
  /-- Where the path of a cell is after a number of steps. -/
  pos : ℕ → G × G → Pos
  /-- The level of the paths that use a position. -/
  layer : Pos → ℕ
  /-- The positions at which a row starts, or a column ends. -/
  port : Pos → G → Prop
  live : G × G → ℕ → Pos → Prop
  layer_pos : ∀ i β, layer (pos i β) = level β
  start : ∀ β, port (pos 0 β) β.1
  finish : ∀ β, port (pos K β) β.2
  live_pos : ∀ β, ∀ i ≤ K, live β i (pos i β)
  live_start : ∀ β y, port y β.1 → layer y ≤ level β → live β 0 y → y = pos 0 β
  live_finish : ∀ β y, port y β.2 → live β K y
  live_step : ∀ β γ, ∀ i < K, live β (i + 1) (pos (i + 1) γ) → live β i (pos i γ) ∧ (pos i γ = pos i β → γ = β)

/-- Cell `β` of `M` is `U` of the data of that cell, plus a term that depends only on the data of higher levels. -/
def Triangular {ι X V : Type} [AddCommGroup V] (level : ι → ℕ) (M : (ι → X) → ι → V) (U : X → V) : Prop :=
  ∀ β x x', (∀ γ, level β < level γ → x γ = x' γ) → M x β - U (x β) = M x' β - U (x' β)

theorem Triangular.add {ι X V : Type} [AddCommGroup V] {level : ι → ℕ} {M M' : (ι → X) → ι → V} {U U' : X → V}
    (h : Triangular level M U) (h' : Triangular level M' U') : Triangular level (fun x β => M x β + M' x β) fun x => U x + U' x :=
  fun β x x' same => by simp only [add_sub_add_comm, h β x x' same, h' β x x' same]

/-- A cell of a block matrix. -/
def cell {G m n : Type} (M : Matrix (G × m) (G × n) F2) (β : G × G) : Matrix m n F2 := M.submatrix (β.1, ·) (β.2, ·)

namespace Routing
open Classical
variable {G Pos X m n o : Type} [Fintype G] {level : G × G → ℕ} {K i : ℕ} (A : Routing level Pos K)

/-- The block matrix for step `i` of all paths. -/
def pack (i : ℕ) (F : G × G → Matrix n o F2) : Matrix (Pos × n) (Pos × o) F2 :=
  .of fun x y => ∑ γ, if y.1 = A.pos (i + 1) γ then if x.1 = A.pos i γ then F γ x.2 y.2 else 0 else 0

/-- From the rows to the starts of their paths. -/
def enter (L : Matrix m n F2) : Matrix (G × m) (Pos × n) F2 := .of fun x y => if A.port y.1 x.1 then L x.2 y.2 else 0

/-- From the ends of the paths to their columns. -/
def leave (R : Matrix n o F2) : Matrix (Pos × n) (G × o) F2 := .of fun x y => if A.port x.1 y.1 then R x.2 y.2 else 0

theorem pack_add (F F' : G × G → Matrix n o F2) : A.pack i (F + F') = A.pack i F + A.pack i F' := by
  ext x y
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_) Finset.sum_add_distrib
  split_ifs <;> rfl

theorem mul_pack [Fintype Pos] [Fintype n] (M : Matrix m (Pos × n) F2) (F : G × G → Matrix n o F2) (a y c) :
    (M * A.pack i F) a (y, c) = ∑ γ, if y = A.pos (i + 1) γ then ∑ b, M a (A.pos i γ, b) * F γ b c else 0 := by
  simp only [Matrix.mul_apply, pack, of_apply, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun γ _ => ?_)
  by_cases h : y = A.pos (i + 1) γ <;> simp [h, Fintype.sum_prod_type_right]

/-- After `i` steps, the product `M` of the block matrices holds the product `U` of each cell on that cell's path. -/
structure Carries (i : ℕ) (M : (G × G → X) → Matrix (G × m) (Pos × n) F2) (U : X → Matrix m n F2) : Prop where
  own : ∀ β x a y c, A.layer y ≤ level β → A.live β i y → M x (β.1, a) (y, c) = if y = A.pos i β then U (x β) a c else 0
  layered : ∀ x x' a y c, (∀ γ, level γ = A.layer y → x γ = x' γ) → M x a (y, c) = M x' a (y, c)

omit [Fintype G] in
theorem carries_enter (L : Matrix m n F2) : A.Carries 0 (fun _ => A.enter L) fun _ : X => L where
  own β _ _ y _ low live := if_congr ⟨fun h => A.live_start β y h low live, fun h => h ▸ A.start β⟩ rfl rfl
  layered _ _ _ _ _ _ := rfl

variable {A} [Fintype Pos] [Fintype n] {M : (G × G → X) → Matrix (G × m) (Pos × n) F2} {U : X → Matrix m n F2}

theorem Carries.step (h : A.Carries i M U) (lt : i < K) (F : X → Matrix n o F2) :
    A.Carries (i + 1) (fun x => M x * A.pack i fun γ => F (x γ)) fun x => U x * F x where
  own β x a y c low live := by
    rw [mul_pack, Finset.sum_eq_single β (fun γ _ ne => ?_) (by simp)]
    · simp [h.own β x a _ _ (A.layer_pos i β).le (A.live_pos β i lt.le), Matrix.mul_apply]
    · refine ite_eq_right_iff.2 fun e => Finset.sum_eq_zero fun b _ => ?_
      subst e
      obtain ⟨live, same⟩ := A.live_step β γ i lt live
      rw [h.own β x a _ b (by simpa only [A.layer_pos] using low) live, ite_eq_right (mt same ne), zero_mul]
  layered x x' a y c same := by
    rw [mul_pack, mul_pack]
    refine Finset.sum_congr rfl fun γ _ => ite_congr rfl (fun e => Finset.sum_congr rfl fun b _ => ?_) fun _ => rfl
    rw [e, A.layer_pos] at same
    rw [same γ rfl, h.layered x x' a _ b (by rwa [A.layer_pos])]

omit [Fintype G] in
theorem Carries.triangular (h : A.Carries K M U) (R : Matrix n o F2) :
    Triangular level (fun x => cell (M x * A.leave R)) fun x => U x * R := fun β x x' same => by
  dsimp only
  ext a b
  have split (x : G × G → X) : cell (M x * A.leave R) β a b = (U (x β) * R) a b +
      ∑ y, if level β < A.layer y then ∑ c, M x (β.1, a) (y, c) * A.leave R (y, c) (β.2, b) else 0 := by
    have : (U (x β) * R) a b = ∑ y, if y = A.pos K β then (U (x β) * R) a b else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => ?_)
    by_cases high : level β < A.layer y
    · rw [ite_eq_left high, ite_eq_right fun e => by simp [e, A.layer_pos] at high, zero_add]
    by_cases port : A.port y β.2
    · simp only [h.own β x a y _ (not_lt.1 high) (A.live_finish β y port), ite_eq_right high, leave, of_apply, ite_eq_left port]
      split_ifs <;> simp [Matrix.mul_apply]
    · simp [leave, port, high, show y ≠ A.pos K β from fun e => port (e ▸ A.finish β)]
  show cell (M x * A.leave R) β a b - (U (x β) * R) a b = cell (M x' * A.leave R) β a b - (U (x' β) * R) a b
  rw [split, split, add_sub_cancel_left, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun y _ => ite_congr rfl (fun high => Finset.sum_congr rfl fun c _ => ?_) fun _ => rfl
  rw [h.layered x x' _ y c fun γ e => same γ (e ▸ high)]

end Routing

/-! ## Straight paths in a grid -/

/-- The grid of side `q` in `D` dimensions. -/
abbrev Grid (D q : ℕ) : Type := Fin D → Fin q

variable {D q K : ℕ}

/-- The squared distance of two points. -/
def sqDist (β : Grid D q × Grid D q) : Fin (D * q ^ 2 + 1) :=
  ⟨∑ t, ((β.2 t : ℤ) - β.1 t).natAbs ^ 2, Nat.lt_succ_of_le <|
    (Finset.sum_le_sum (g := fun _ => q ^ 2) fun t _ => Nat.pow_le_pow_left (by omega) 2).trans_eq (by simp)⟩

theorem cast_sqDist (β : Grid D q × Grid D q) : ((sqDist β : ℕ) : ℤ) = ∑ t, ((β.2 t : ℤ) - β.1 t) ^ 2 := by simp [sqDist]

/-- A grid with about `2 ^ H` points and few levels (Lemma 10.5). -/
theorem exists_grid {H : ℕ} (h : H ≤ D * D) : ∃ b, H ≤ b * D ∧ b * D ≤ H + D ∧ D * (2 ^ b) ^ 2 + 1 ≤ 2 ^ (3 * D + 2) := by
  refine ⟨H / D + 1, ?_, by have := Nat.div_mul_le_self H D; linarith, ?_⟩
  · rcases D.eq_zero_or_pos with rfl | pos
    exacts [h, (Nat.lt_mul_div_succ H pos).le.trans_eq (mul_comm _ _)]
  · have := Nat.div_le_of_le_mul h
    calc D * (2 ^ (H / D + 1)) ^ 2 < 2 ^ D * (2 ^ (H / D + 1)) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

/-- **Straight paths are a routing.** A position is a point of a grid that is `K` times finer, and a level. -/
theorem exists_routing (D : ℕ) (hq : 0 < q) (hK : 0 < K) :
    Nonempty (Routing (fun β : Grid D q × Grid D q => (sqDist β : ℕ)) (Grid D (K * q) × Fin (D * q ^ 2 + 1)) K) := by
  let d (β : Grid D q × Grid D q) (t) : ℤ := (β.2 t : ℤ) - β.1 t
  have (i : ℕ) (β : Grid D q × Grid D q) (t) : ∃ y : Fin (K * q), i ≤ K → ((y : ℕ) : ℤ) = K * (β.1 t : ℕ) + i * d β t := by
    by_cases le : i ≤ K
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      refine ⟨⟨k * β.1 t + i * β.2 t, ?_⟩, fun _ => by simp only [d]; push_cast; ring⟩
      linarith [Nat.mul_le_mul_left k (show β.1 t + 1 ≤ q from (β.1 t).2),
        Nat.mul_le_mul_left i (show β.2 t + 1 ≤ q from (β.2 t).2)]
    · exact ⟨⟨0, by positivity⟩, fun h => absurd h le⟩
  choose point on_line using this
  -- This potential is zero on the path of `β`, and a step in any other direction lowers it.
  let φ (β : Grid D q × Grid D q) (i : ℕ) (y : Grid D (K * q) × Fin (D * q ^ 2 + 1)) : ℤ :=
    ∑ t, 2 * (((y.1 t : ℕ) : ℤ) - (K * (β.1 t : ℕ) + i * d β t)) * d β t + (K - i) * (((y.2 : ℕ) : ℤ) - (sqDist β : ℕ))
  have own (β i) (le : i ≤ K) : φ β i (point i β, sqDist β) = 0 := by simp [φ, on_line i β _ le]
  have falls (β γ i) (lt : i < K) :
      φ β (i + 1) (point (i + 1) γ, sqDist γ) = φ β i (point i γ, sqDist γ) - ∑ t, (d γ t - d β t) ^ 2 := by
    simp only [φ, on_line (i + 1) γ _ lt, on_line i γ _ lt.le, cast_sqDist, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by simp only [d]; push_cast; ring
  refine ⟨{
    pos := fun i β => (point i β, sqDist β)
    layer := fun y => y.2
    port := fun y u => ∀ t, ((y.1 t : ℕ) : ℤ) = K * (u t : ℕ)
    live := fun β i y => 0 ≤ φ β i y
    layer_pos := fun _ _ => rfl
    start := fun β t => by simp [on_line 0 β t]
    finish := fun β t => by simp only [on_line K β t le_rfl, d]; ring
    live_pos := fun β i le => (own β i le).ge
    live_start := fun β y port low live => ?_
    live_finish := fun β y port => ?_
    live_step := fun β γ i lt live => ?_ }⟩
  · have live : (0 : ℤ) ≤ K * (((y.2 : ℕ) : ℤ) - (sqDist β : ℕ)) := by
      simpa only [φ, port, Nat.cast_zero, zero_mul, add_zero, sub_self, mul_zero, Finset.sum_const_zero, zero_add, sub_zero]
        using live
    have : (0 : ℤ) ≤ ((y.2 : ℕ) : ℤ) - (sqDist β : ℕ) := Int.nonneg_of_mul_nonneg_right live (by omega)
    refine Prod.ext (funext fun t => Fin.ext (Int.natCast_inj.1 ?_)) (Fin.ext (le_antisymm low (by dsimp only; omega)))
    simp [port, on_line 0 β t]
  · simp only [φ, port, sub_self, zero_mul, add_zero]
    exact (Finset.sum_eq_zero fun t _ => by simp only [d]; ring).ge
  · have live : 0 ≤ φ β (i + 1) (point (i + 1) γ, sqDist γ) := live
    rw [falls β γ i lt] at live
    refine ⟨by linarith [Finset.sum_nonneg (s := .univ) fun t _ => sq_nonneg (d γ t - d β t)], fun same => ?_⟩
    have same : (point i γ, sqDist γ) = (point i β, sqDist β) := same
    rw [same, own β i lt.le] at live
    have parallel (t) : d γ t = d β t := by
      nlinarith [Finset.single_le_sum (fun t _ => sq_nonneg (d γ t - d β t)) (Finset.mem_univ t)]
    have first (t) : ((γ.1 t : ℕ) : ℤ) = (β.1 t : ℕ) := by
      have := on_line i γ t lt.le
      rw [(Prod.mk.inj same).1, on_line i β t lt.le, parallel] at this
      exact (mul_left_cancel₀ (by omega) (add_right_cancel this)).symm
    ext t <;> have := first t <;> have := parallel t <;> simp only [d] at this <;> omega

end OneHardCode.Pads
