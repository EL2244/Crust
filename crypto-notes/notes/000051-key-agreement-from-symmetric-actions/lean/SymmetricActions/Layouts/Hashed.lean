import SymmetricActions.Classes.ThreeCases
import SymmetricActions.Layouts.Hashing
import SymmetricActions.Layouts.Root
import SymmetricActions.Layouts.Usable
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.Binary

/-! # Polynomially many layouts are enough (Section 15)

The parties try every choice of three anchors of constant size, and every hash function for the cells. Any large family of
small clusters fills one of these layouts. So if none of them is a false symmetry, then the points can be sorted. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Finset Complexity

namespace Layouts
variable {n ζ Z y s r m : ℕ} {K : Subgroup (Perm (Fin n))} {looksTrue : Claim n → Prop}

/-! ## The layouts -/

/-- The layout with the given anchors, in which the other points lie in the cells that `cell` names, if below `y`. -/
abbrev cellLayout (anchor : Fin 3 → Cluster n ζ) (y : ℕ) (cell : Fin n → ℕ) : Layout n :=
  ⟨ζ, anchor, (List.range y).map fun j => ({p | cell p = j ∧ ∀ i k, anchor i k ≠ p} : Finset (Fin n)), univ⟩

/-- The candidates of Construction 15.1: clusters of up to `Z` points, and `y` cells of about `s` points. -/
def hashed (Z y s n : ℕ) : List (Layout n) :=
  (List.range (Z + 1)).flatMap fun ζ =>
    (allOf ((Fin 3 → Cluster n ζ) × Fin (2 * n + 1) × (Fin (2 * ζ) → Fin (2 * n + 1)))).map
      fun c => cellLayout c.1 y fun p => cellOf s c.2.1 (c.2.2 ·) p

theorem ptime_hashed {e : ℕ → Tree} {y s : ℕ → ℕ} (hn : PTime e fun n => n) (hy : PTime e y) (hs : PTime e s) (Z : ℕ) :
    PTime e fun n => hashed Z (y n) (s n) n := by
  refine .flatMap_const fun ζ _ => ?_
  have anchors : Listed e fun n => Fin 3 → Cluster n ζ := .piConst _ (.piConst _ (by ptime))
  have polynomials : Listed e fun n => Fin (2 * ζ) → Fin (2 * n + 1) := .piConst _ (by ptime)
  have power {α : Type} {e : α → Tree} {p : α → ℕ} {i : α → Fin (2 * ζ)} (hp : PTime e p) (hi : PTime e i) :
      PTime e fun a => p a ^ (i a).val := .constCases (f := fun (i : Fin (2 * ζ)) a => p a ^ i.val) (fun _ => by ptime) hi
  unfold cellLayout cellOf
  ptime

theorem card_points_cellLayout (anchor : Fin 3 → Cluster n ζ) (y : ℕ) (cell : Fin n → ℕ) :
    #(cellLayout anchor y cell).points ≤ 3 * ζ + #{p | cell p < y} := by
  have sub : (cellLayout anchor y cell).points ⊆ univ.image (Function.uncurry anchor) ∪ univ.filter (cell · < y) := by
    intro p hp
    obtain ⟨i, k, rfl⟩ | ⟨_, hV, hp⟩ := Layout.mem_points.1 hp
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ (i, k)))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hV
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1.trans_lt (List.mem_range.1 hj)⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)

/-- If no usable candidate is a false symmetry, then clusters that look interchangeable are (Theorem 15.4, Step 2). -/
theorem manyClustersAreSymmetric (hy : 0 < y) (hs : 0 < s) (fits : y * s ≤ n) (dense : 2 * n ≤ 4 * y ^ 2 * s)
    (cells : n ≤ y ^ r) (sees : 3 * Z + 2 * (y * s) ≤ m)
    (none : ∀ L ∈ hashed Z y s n, L.Valid → L.ζ ≤ Z → n ≤ L.cells.length ^ r → #(L.points ∪ L.rest)ᶜ ≤ 0 →
      #L.points ≤ m → ¬L.IsFalseSymmetry K looksTrue) :
    ManyClustersAreSymmetric K looksTrue (2 * y * (4 * y ^ 2) ^ Z + 4) Z (m + 1) := by
  intro ζ pos small T cluster many apart u hu v hv uv looks
  obtain ⟨x, hx, new⟩ := exists_mem_notMem_of_card_lt_card (s := {u, v}) (t := T) (card_le_two.trans_lt (by omega))
  obtain ⟨ux, vx⟩ : u ≠ x ∧ v ≠ x := by simpa [eq_comm] using new
  let o := ![u, v, x]
  have oT : ∀ i, o i ∈ T := by simp [o, Fin.forall_fin_succ, hu, hv, hx]
  have distinct : ∀ i j, o i = o j → i = j := by simp [o, Fin.forall_fin_succ, uv, ux, vx, uv.symm, ux.symm, vx.symm]
  have inj (a) (ha : a ∈ T) (b) (hb : b ∈ T) (k l) (eq : cluster a k = cluster b l) : a = b ∧ k = l := by
    obtain rfl : a = b := by_contra fun ne => (apart a ha b hb ne).ne k l eq
    obtain rfl | ne := eq_or_ne a u
    exacts [⟨rfl, (apart a ha v hv uv).left eq⟩, ⟨rfl, (apart a ha u hu ne).left eq⟩]
  -- Hash the other clusters into the cells.
  obtain ⟨P, c, full, narrow⟩ := exists_hash (T := T \ univ.image o) (D := fun a => univ.image (cluster a)) (ζ := ζ)
    (fun a ha => by
      rw [card_image_of_injective _ fun k l eq => (inj a (sdiff_subset ha) a (sdiff_subset ha) k l eq).2, card_fin])
    (fun a ha b hb ne => by
      simpa [disjoint_left] using fun k l => ((apart a (sdiff_subset ha) b (sdiff_subset hb) ne).ne k l).symm)
    pos hy hs fits <|
    calc 2 * y * (2 * n) ^ ζ ≤ 2 * y * (4 * y ^ 2 * s) ^ ζ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dense ζ)
      _ = 2 * y * (4 * y ^ 2) ^ ζ * s ^ ζ := by rw [mul_pow _ s, ← mul_assoc]
      _ < _ := by
        have := Nat.mul_le_mul_left (2 * y) (Nat.pow_le_pow_right (show 0 < 4 * y ^ 2 by positivity) small)
        have := le_card_sdiff (univ.image o) T
        have : #(univ.image o) ≤ 3 := card_image_le
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  let L := cellLayout (fun i => cluster (o i)) y fun p => cellOf s P (c ·) p
  have narrow : #L.points ≤ m := (card_points_cellLayout ..).trans (by omega)
  have valid : L.Valid :=
    ⟨fun i j k l eq => (inj _ (oT i) _ (oT j) k l eq).imp_left (distinct i j),
      List.pairwise_map.2 (List.nodup_range.imp fun ne => disjoint_left.2 fun p h h' =>
        ne ((mem_filter.1 h).2.1.symm.trans (mem_filter.1 h').2.1)),
      List.forall_mem_map.2 fun _ _ i k h => (mem_filter.1 h).2.2 i k rfl, u, mem_univ u⟩
  have rotates (a) (ha : a ∈ T) (ne : v ≠ a) (p) (_ : p ∈ L.rest) : looksTrue (L.claim (cluster a) {p}) :=
    looks a ha ne _ ((card_union_le _ _).trans (Nat.add_le_add narrow (card_singleton p).le))
  have symmetric : L.LooksSymmetric looksTrue := by
    refine ⟨rotates x hx vx, List.forall_mem_map.2 fun j hj => ?_⟩
    obtain ⟨a, ha, inside⟩ := full j (List.mem_range.1 hj)
    obtain ⟨ha, other⟩ : a ∈ T ∧ ∀ i, o i ≠ a := by simpa using ha
    exact ⟨cluster a, fun k l eq => (inj a ha a ha k l eq).2, fun l => mem_filter.2 ⟨mem_univ _,
      inside _ (mem_image_of_mem _ (mem_univ l)), fun i k => (apart _ (oT i) a ha (other i)).ne k l⟩, rotates a ha (other 1)⟩
  obtain ⟨g, hg, same⟩ := not_not.1 <| not_and.1 (none L
    (List.mem_flatMap.2 ⟨ζ, List.mem_range.2 (by omega), List.mem_map.2 ⟨(_, P, c), mem_allOf _, rfl⟩⟩) valid small
    (by simpa [L] using cells) (by simp [L]) narrow) symmetric
  obtain rfl : g = rotation (cluster u) (cluster v) (cluster x) :=
    Equiv.ext fun p => same p _ (mem_agrees.2 ⟨mem_union_right _ (mem_univ p), rfl⟩)
  exact ⟨x, hx, ux, vx, hg⟩

/-! ## The parameters -/

/-- A mark on a small enough fraction of the points costs few guesses. -/
theorem exists_guesses_le {ε : ℝ} (pos : 0 < ε) :
    ∃ Z > 0, ∀ᶠ n : ℕ in atTop, ∀ M : Finset (Fin n), #M * Z ≤ n → (guesses [M] : ℝ) ≤ 2 ^ (ε * n) := by
  obtain ⟨δ, hδ, -, entropy⟩ := exists_binaryEntropy_le (show 0 < ε / 3 by positivity)
  obtain ⟨Z, hZ⟩ := exists_nat_one_div_lt hδ
  refine ⟨Z + 1, Z.succ_pos, ?_⟩
  filter_upwards [eventually_pow_le_two_rpow two_ne_zero 3 (show 0 < ε / 3 by positivity), eventually_mul_root_pow_le 1 1,
    eventually_ge_atTop 2] with n poly le two M small
  have sizes : (2 * (n + 1) : ℝ) ≤ 2 ^ (ε / 3 * n) := le_trans
    (by exact_mod_cast (show 2 * (n + 1) ≤ n ^ 3 by nlinarith [Nat.mul_le_mul two two])) (poly 1 (by simpa using le))
  have sets : (n.choose #M : ℝ) ≤ 2 ^ (ε / 3 * n) := by
    refine (choose_le_two_rpow_binaryEntropy (by nlinarith)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (entropy _ (by positivity) (le_trans ?_ hZ.le)) n.cast_nonneg
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast small
  calc (guesses [M] : ℝ) = 2 * (n + 1) * (n.choose #M : ℝ) ^ 2 := by simp [guesses]
    _ ≤ 2 ^ (ε / 3 * n) * (2 ^ (ε / 3 * n)) ^ 2 := by gcongr
    _ = _ := by rw [sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring

/-- With `s = n / y²`, the cells hold a fraction `1 / y` of the points, which is still more than `√n`. -/
theorem cell_size_bounds (hy : 0 < y) (large : 5 * y ^ 2 ≤ n) :
    0 < n / y ^ 2 ∧ y * (y * (n / y ^ 2)) ≤ n ∧ 2 * n ≤ 4 * y ^ 2 * (n / y ^ 2) ∧ n < (y * (n / y ^ 2)) ^ 2 := by
  have five : 5 ≤ n / y ^ 2 := (Nat.le_div_iff_mul_le (by positivity)).2 large
  have below := Nat.mul_div_le n (y ^ 2)
  have above := Nat.lt_mul_div_succ n (show 0 < y ^ 2 by positivity)
  generalize n / y ^ 2 = s at *
  have := Nat.mul_le_mul_left (y ^ 2) five
  have := Nat.mul_le_mul_left (y ^ 2 * s) five
  exact ⟨by omega, by linarith, by linarith, by linarith⟩

end Layouts

open Layouts in
/-- **Step 3 for Theorem 1.1.** Parties with polynomial time have enough layouts for a solver with time `2 ^ (δ n)`. -/
theorem enoughLayouts_linear {δ : ℝ} (hδ : 0 < δ) : EnoughLayouts (fun _ => 0) fun n => δ * n := by
  -- After `j` halvings a class is small. This sets the price of a halving, and the price sets the size of the clusters.
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / δ)
  have jpos : (0 : ℝ) < j := lt_trans (by positivity) hj
  have halvings : 1 ≤ 2 ^ j * δ := ((div_lt_iff₀ hδ).1 (hj.trans (by exact_mod_cast Nat.lt_two_pow_self))).le
  obtain ⟨Z, hZ, marking⟩ := exists_guesses_le (show 0 < δ / j * δ / 4 by positivity)
  have pos := (2 * Z + 1).add_one_ne_zero
  have hn := ptime_degree (d := fun _ => 0)
  have hy : PTime (clock fun _ => 0) (root (2 * Z + 1 + 1)) := by unfold root; ptime
  obtain ⟨layouts, usable, narrow, complete⟩ := exists_usable (.const 0)
    (w := fun n => (3 * Z + 2) * (root (2 * Z + 1 + 1) n * (n / root (2 * Z + 1 + 1) n ^ 2))) (by ptime)
    (ptime_hashed (s := fun n => n / root (2 * Z + 1 + 1) n ^ 2) hn hy (by ptime) Z) Z (2 * Z + 1 + 1)
  refine ⟨layouts, usable, fun C => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Z ^ Z * (3 * Z + 3) + 6 * Z + 6 := ⟨_, rfl⟩
  filter_upwards [marking, eventually_ge_atTop 2, eventually_lt_root pos c, eventually_mul_root_pow_le (2 * Z + 1) 5,
    eventually_mul_root_pow_le (2 * Z + 1) (2 ^ j * Z * (2 * 4 ^ Z + 4)), eventually_pow_le_two_rpow pos (C * c) hδ,
    eventually_pow_le_two_rpow pos (5 * c) (show 0 < δ / j * δ by positivity)] with n marking two large five many time naming
  have cells := (lt_root_pow pos n).le
  replace narrow := narrow n
  replace complete := complete n
  generalize root (2 * Z + 1 + 1) n = y at large five many time naming cells narrow complete
  have ypos : 0 < y := by omega
  obtain ⟨spos, sparse, dense, wide⟩ := cell_size_bounds ypos
    ((Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right ypos (by omega))).trans five)
  generalize n / y ^ 2 = s at spos sparse dense wide narrow complete
  -- The solver looks at a constant times as many points as the cells hold.
  have one : 1 ≤ y * s := Nat.mul_pos ypos spos
  have oneZ := Nat.mul_le_mul_left Z one
  have expand : c * (y * s) = Z ^ Z * (3 * Z + 3) * (y * s) + 6 * (Z * (y * s)) + 6 * (y * s) := by rw [hc]; ring
  refine ⟨c * (y * s), (Nat.sqrt_lt'.2 wide).trans_le (by omega), (Nat.mul_le_mul_right _ large.le).trans sparse,
    mul_assoc C c _ ▸ time _ sparse, fun L hL => (narrow L hL).trans_lt (by rw [add_mul, mul_assoc]; omega),
    fun K looksTrue none => ?_⟩
  have enough : (((2 * y * (4 * y ^ 2) ^ Z + 4) * Z : ℕ) : ℝ) ≤ δ * n := by
    have le : 2 ^ j * ((2 * y * (4 * y ^ 2) ^ Z + 4) * Z) ≤ n := le_trans (by
      have := Nat.mul_le_mul_left (2 ^ j * Z) (Nat.one_le_pow (2 * Z + 1) y ypos)
      rw [mul_pow, ← pow_mul]
      rw [pow_succ] at this ⊢
      linarith) many
    refine le_of_mul_le_mul_left (le_trans (b := (n : ℝ)) (by exact_mod_cast le) ?_) (show (0 : ℝ) < 2 ^ j by positivity)
    exact (le_mul_of_one_le_left n.cast_nonneg halvings).trans_eq (mul_assoc ..)
  have real := manyClustersAreSymmetric ypos spos ((Nat.le_mul_of_pos_left _ ypos).trans sparse) dense cells
    (m := (3 * Z + 2) * (y * s)) (by linarith only [oneZ])
    fun L hL valid ζ cells free points => none L (complete L hL valid ζ cells free points)
  exact real.sortable (b := 2 * (y * s)) (j := j) (price := δ / j) (room := le_rfl) (two := two) (enough := enough)
    (sees := by linarith only [oneZ, one])
    (lists := by omega)
    (few := by linarith only [wide, two])
    (le := by linarith only [expand, one, oneZ, hZ, Nat.mul_le_mul_left (Z ^ Z) one])
    (one := le_trans (Nat.one_le_cast.2 (Nat.mul_pos (by omega) hZ)) enough)
    (halvings := (le_mul_of_one_le_left n.cast_nonneg halvings).trans_eq (mul_assoc ..))
    (nonneg := by positivity)
    (budget := le_of_eq (by field_simp))
    (naming := by simpa only [mul_assoc] using naming _ sparse)
    (marking := fun M small => (marking M small).trans_eq (by congr 1; ring))

end SymmetricActions
