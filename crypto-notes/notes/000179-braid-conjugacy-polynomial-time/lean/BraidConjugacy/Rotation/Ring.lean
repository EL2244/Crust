import BraidConjugacy.Braids.Artin
import BraidConjugacy.Braids.Cable
import BraidConjugacy.Braids.Delete

/-!
# Peeling a ring of pegs off a rotation

Let `δ` be a `q`-th root of the full twist. A loop bounds a *petal* if its `q` images lie side by side. If a petal
encloses a single peg, then some braid moves its images to the last `q` pegs of the row. In this position `δ` turns
a ring of `q` pegs around the others, and on those it is again a `q`-th root of the full twist.
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup hiding map_mul map_inv
open Finset

variable {m n q i j k : ℕ} {β γ δ δ' ψ : Braid} {w x y x' y' : F}

/-! ## Products of loops around single pegs -/

/-- The products of loops that each go once around one peg, in the positive direction. -/
def positive : Submonoid F := .closure {x | ∃ i, Encircles x i}

theorem conj_mem_positive (h : x ∈ positive) (c : F) : c * x * c⁻¹ ∈ positive :=
  (Submonoid.closure_le (s := {x | ∃ i, Encircles x i}) (S := positive.comap (MulAut.conj c).toMonoidHom)).2
    (fun _ ⟨i, e⟩ => Submonoid.subset_closure ⟨i, e.conj c⟩) h

theorem smul_mem_positive (h : x ∈ positive) (β : Braid) : β • x ∈ positive :=
  (Submonoid.closure_le (s := {x | ∃ i, Encircles x i}) (S := positive.comap (MulDistribMulAction.toMonoidHom F β))).2
    (fun _ ⟨_, e⟩ => Submonoid.subset_closure ⟨_, e.smul β⟩) h

theorem around_mem_positive (lo hi : ℕ) : around lo hi ∈ positive := by
  induction hi with
  | zero => exact around_eq_one (Nat.zero_le lo) ▸ one_mem _
  | succ hi ih =>
    obtain h | h := le_or_gt lo hi
    · exact around_succ h ▸ mul_mem ih (Submonoid.subset_closure ⟨hi, encircles_of hi⟩)
    · exact around_eq_one (show hi + 1 ≤ lo from h) ▸ one_mem _

/-- The loop `y` goes around the pegs of `x` and possibly around more. -/
def Within (x y : F) : Prop := y * x⁻¹ ∈ positive

theorem Within.refl (x : F) : Within x x := by simp [Within]

theorem Within.trans (h : Within w x) (h' : Within x y) : Within w y := by
  simpa [Within, mul_assoc] using positive.mul_mem h' h

theorem Within.mul (h : Within x y) (h' : Within x' y') : Within (x * x') (y * y') := by
  simpa [Within, mul_assoc] using positive.mul_mem (conj_mem_positive h' y) h

theorem Within.smul (h : Within x y) (β : Braid) : Within (β • x) (β • y) := by
  simpa [Within, smul_mul', smul_inv'] using smul_mem_positive h β

/-! ## Petals -/

/-- `δ` is a `q`-th root of the full twist on `n` strands. -/
structure IsRoot (n q : ℕ) (δ : Braid) : Prop where
  mem : δ ∈ Br 0 n
  pos : 0 < q
  pow : δ ^ q = fullTwist n

/-- The product of the first `k` images of `w`, from right to left. -/
def images (δ : Braid) (w : F) : ℕ → F
  | 0 => 1
  | k + 1 => δ ^ k • w * images δ w k

/-- The `q` images of `w` lie side by side in the disc. -/
def IsPetal (n q : ℕ) (δ : Braid) (w : F) : Prop := Within (images δ w q) (around 0 n)

theorem inv_conj_pow (β δ : Braid) (k : ℕ) : (β⁻¹ * δ * β) ^ k = β⁻¹ * δ ^ k * β := by
  simpa using conj_pow (a := β⁻¹) (b := δ) (i := k)

theorem IsRoot.conj (h : IsRoot n q δ) (hβ : β ∈ Br 0 n) : IsRoot n q (β⁻¹ * δ * β) :=
  ⟨mul_mem (mul_mem (inv_mem hβ) h.mem) hβ, h.pos, by
    rw [inv_conj_pow, h.pow, (commute_fullTwist (inv_mem hβ)).eq, inv_mul_cancel_right]⟩

theorem IsPetal.mono (h : IsPetal n q δ y) (le : Within x y) : IsPetal n q δ x := by
  refine Within.trans ?_ h
  clear h
  induction q with
  | zero => exact .refl 1
  | succ q ih => exact (le.smul _).mul ih

theorem IsPetal.of_conj (hβ : β ∈ Br 0 n) (h : IsPetal n q (β⁻¹ * δ * β) w) : IsPetal n q δ (β • w) := by
  have (k : ℕ) : β • images (β⁻¹ * δ * β) w k = images δ (β • w) k := by
    induction k <;> simp_all [images, inv_conj_pow, mul_smul, smul_mul']
  simpa only [IsPetal, this, smul_around hβ le_rfl le_rfl] using Within.smul h β

/-! ## Rings -/

/-- The root `δ` passes the last `q` of the `m + q` pegs along the row, each to the place of its left neighbour. -/
structure HasRing (m q : ℕ) (δ : Braid) : Prop extends IsRoot (m + q) q δ where
  turns : ∀ j < q, δ ^ j • (of (m + q - 1) : F) = of (m + q - 1 - j)

/-- A petal around one peg can be made the last generator of a ring. This is Artin's theorem. -/
theorem IsPetal.exists_ring (h : IsPetal n q δ y) (hy : Encircles y i) :
    q ≤ n ∧ ∃ β ∈ Br 0 n, ∀ j < q, β • (of (n - 1 - j) : F) = δ ^ j • y := by
  obtain ⟨l, hl, e⟩ := Submonoid.exists_list_of_mem_closure h
  have prod (k : ℕ) : ((List.range k).map (δ ^ · • y)).reverse.prod = images δ y k := by
    induction k <;> simp_all [images, List.range_succ]
  obtain ⟨β, hβ, star⟩ := exists_starOf_eq (lo := 0) (hi := n) (l := l ++ ((List.range q).map (δ ^ · • y)).reverse)
    (fun x hx => (List.mem_append.1 hx).elim (hl x) fun k => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 k); exact ⟨_, hy.smul _⟩)
    (by rw [List.prod_append, prod, e, inv_mul_cancel_right])
  have len : n = l.length + q := by simpa [starOf] using congrArg List.length star
  refine ⟨by omega, β, hβ, fun j hj => ?_⟩
  have := congrArg (·.reverse[j]?) star
  rw [List.getElem?_reverse (by simp [starOf]; omega), List.reverse_append, List.reverse_reverse,
    List.getElem?_append_left (by simpa)] at this
  simpa [starOf, hj, show n - 1 - j < n by omega] using this

theorem keep_range (hx : x ∈ Fr 0 m) : keep (range m) x = x :=
  eq_on_Fr (keep (range m)) id hx fun i _ h => by
    rw [keep_of, ite_eq_left (mem_range.2 h), range_eq_Ico, rankIn_Ico h.le]; rfl

theorem keep_range_of_outside (hx : x ∈ Fr m n) : keep (range m) x = 1 :=
  eq_on_Fr (keep (range m)) (fun _ => 1) hx fun i h _ => by rw [keep_of, ite_eq_right (by simpa using h)]

/-- Deleting the other strands does not change how a braid permutes the first `m`. -/
theorem perm_delete_range (h : β • range m = range m) (hi : i < m) : perm (delete (range m) β) i = perm β i := by
  have mem : perm β i < m := mem_range.1 (h ▸ perm_mem_smul.2 (mem_range.2 hi))
  obtain ⟨c, e⟩ := encircles_iff.1 ((encircles_of i).smul β)
  refine ((encircles_of i).smul _).unique (encircles_iff.2 ⟨keep (range m) c, ?_⟩)
  have := keep_smul (range m) β (of i)
  rwa [h, e, map_mul, map_mul, map_inv, keep_range (of_mem_Fr (Nat.zero_le _) hi),
    keep_range (of_mem_Fr (Nat.zero_le _) mem), eq_comm] at this

/-- The loop around the last peg, after one full twist. -/
def lastPetal (n : ℕ) : F := around 0 n * of (n - 1) * (around 0 n)⁻¹

namespace HasRing

variable (h : HasRing m q δ)
include h

theorem images_last : images δ (of (m + q - 1)) q = around m (m + q) := by
  have (k : ℕ) (hk : k ≤ q) : images δ (of (m + q - 1)) k = around (m + q - k) (m + q) := by
    induction k with
    | zero => exact around_self.symm
    | succ k ih =>
      rw [images, ih (by omega), h.turns k hk, around_eq_of_mul (lo := m + q - (k + 1)) (by omega)]
      congr 2 <;> omega
  simpa using this q le_rfl

theorem pow_smul_last : δ ^ q • (of (m + q - 1) : F) = lastPetal (m + q) := by
  rw [h.pow, fullTwist_smul (of_mem_Fr (Nat.zero_le _) (by have := h.pos; omega)), lastPetal]

/-- Inside the ring, `δ` acts as the braid on the other strands does, up to a conjugation that does not depend
on `δ`. -/
theorem inside : δ • range m = range m ∧
    ∀ x ∈ Fr 0 m, δ • x = lastPetal (m + q) * delete (range m) δ • x * (lastPetal (m + q))⁻¹ := by
  have shift (w : F) (k : ℕ) : δ • images δ w k = δ ^ k • w * images δ w k * w⁻¹ := by
    induction k <;> simp_all [images, smul_mul', pow_succ', mul_smul, mul_assoc]
  have ring := shift (of (m + q - 1)) q
  rw [h.images_last, h.pow_smul_last] at ring
  have rest : around 0 m = around 0 (m + q) * (around m (m + q))⁻¹ :=
    eq_mul_inv_of_mul_eq (around_mul_around (Nat.zero_le m) (Nat.le_add_right m q))
  obtain ⟨γ, hγ, star⟩ := exists_starOf_eq (lo := 0) (hi := m)
    (l := (starOf δ 0 m).map (MulAut.conj (lastPetal (m + q))⁻¹))
    (fun x hx => by
      simp only [starOf, List.map_map, List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨_, ((encircles_of i).smul δ).conj _⟩)
    (by rw [← map_list_prod, prod_starOf, zero_add, rest, smul_mul', smul_inv', ring, smul_around h.mem le_rfl le_rfl,
          MulAut.conj_apply]
        simp only [lastPetal, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left, mul_inv_cancel, mul_one])
  have acts (x : F) (hx : x ∈ Fr 0 m) : δ • x = lastPetal (m + q) * γ • x * (lastPetal (m + q))⁻¹ :=
    eq_on_Fr (δ • ·) (fun x => lastPetal (m + q) * γ • x * (lastPetal (m + q))⁻¹) hx fun i _ hi => by
      simp only [starOf, List.map_map, Nat.sub_zero, List.map_inj_left, Function.comp, MulAut.conj_apply] at star
      simp [star i (by simpa using hi), mul_assoc]
  have fixed : δ • range m = range m := smul_strands_eq_self fun i hi => by
    rw [((encircles_of i).smul δ).unique (acts _ (of_mem_Fr (Nat.zero_le _) (mem_range.1 hi)) ▸
      ((encircles_of i).smul γ).conj _)]
    exact mem_range.2 (perm_mem_interval hγ (Nat.zero_le _) (mem_range.1 hi)).2
  suffices delete (range m) δ = γ from ⟨fixed, this ▸ acts⟩
  refine delete_eq (by simpa using hγ) fun i hi => ?_
  have mem : (of i : F) ∈ Fr 0 m := of_mem_Fr (Nat.zero_le _) (mem_range.1 hi)
  have last : keep (range m) (of (m + q - 1)) = 1 := by rw [keep_of, ite_eq_right (by have := h.pos; simp; omega)]
  rw [fixed, acts _ mem]
  simp only [lastPetal, map_mul, map_inv, last, keep_range mem, keep_range (smul_mem_Fr hγ mem), mul_one,
    mul_inv_cancel, one_mul, inv_one]

omit h in
theorem _root_.BraidConjugacy.Rotation.delete_range_mem (m : ℕ) (β : Braid) : delete (range m) β ∈ Br 0 m := by
  simpa using delete_mem (range m) β

/-- The braid inside the ring is a root of the full twist too. -/
theorem isRoot_delete : IsRoot m q (delete (range m) δ) := by
  refine ⟨delete_range_mem m δ, h.pos, ?_⟩
  rw [← delete_pow h.inside.1, h.pow]
  refine delete_eq (by simpa using fullTwist_mem m) fun i hi => ?_
  have mem : (of i : F) ∈ Fr 0 m := of_mem_Fr (Nat.zero_le _) (mem_range.1 hi)
  rw [smul_strands_eq_self (by simp [perm_fullTwist]), fullTwist_smul (Fr_mono le_rfl (Nat.le_add_right m q) mem),
    keep_range mem, fullTwist_smul mem, ← around_mul_around (Nat.zero_le m) (Nat.le_add_right m q)]
  simp only [map_mul, map_inv, keep_range mem, keep_range (around_mem_Fr le_rfl le_rfl),
    keep_range_of_outside (around_mem_Fr le_rfl le_rfl), mul_one]

/-- A petal inside the ring is a petal of the whole rotation. -/
theorem isPetal_of_delete (hy : y ∈ Fr 0 m) (petal : IsPetal m q (delete (range m) δ) y) : IsPetal (m + q) q δ y := by
  have acts := h.inside.2
  have mem := delete_range_mem m δ
  generalize delete (range m) δ = γ at *
  have pos : lastPetal (m + q) ∈ positive := Submonoid.subset_closure ⟨_, (encircles_of _).conj _⟩
  have ring (k : ℕ) : images δ (lastPetal (m + q)) k = δ ^ q • images δ (of (m + q - 1)) k := by
    induction k with
    | zero => exact (smul_one _).symm
    | succ k ih => rw [images, images, ih, ← h.pow_smul_last, smul_mul', smul_smul, smul_smul, pow_mul_comm]
  generalize lastPetal (m + q) = z at *
  have conj (k : ℕ) : ∀ x ∈ Fr 0 m, δ ^ k • x = images δ z k * γ ^ k • x * (images δ z k)⁻¹ := by
    induction k with
    | zero => simp [images]
    | succ k ih =>
      intro x hx
      simp only [pow_succ, mul_smul, acts x hx, smul_mul', smul_inv', ih _ (smul_mem_Fr mem hx), images, mul_assoc,
        mul_inv_rev]
  have split (k : ℕ) : images δ (z * y) k = images δ z k * images γ y k := by
    induction k with
    | zero => exact (one_mul _).symm
    | succ k ih => simp only [images, smul_mul', ih, conj k y hy, mul_assoc, inv_mul_cancel_left]
  refine IsPetal.mono (y := z * y) ?_ (by simpa [Within] using pos)
  rw [IsPetal, split, ring, h.images_last, h.pow, fullTwist_smul (around_mem_Fr (Nat.zero_le m) le_rfl),
    ← around_mul_around (Nat.zero_le m) (Nat.le_add_right m q)]
  simpa [Within, mul_assoc] using conj_mem_positive petal (around 0 m * around m (m + q) * (around 0 m)⁻¹)

/-- Each generator of the ring is a petal. -/
theorem isPetal_of (h₁ : m ≤ j) (h₂ : j < m + q) : IsPetal (m + q) q δ (of j) := by
  have last : IsPetal (m + q) q δ (of (m + q - 1)) := by
    rw [IsPetal, h.images_last, Within, ← around_mul_around (Nat.zero_le m) (Nat.le_add_right m q),
      mul_inv_cancel_right]
    exact around_mem_positive 0 m
  have := IsPetal.of_conj (δ := δ) (q := q) (w := of (m + q - 1)) (pow_mem h.mem (m + q - 1 - j))
    (by rwa [mul_assoc, ← pow_succ', pow_succ, inv_mul_cancel_left])
  rwa [h.turns _ (by omega), show m + q - 1 - (m + q - 1 - j) = j by omega] at this

/-- Two rotations with the same ring are conjugated by whatever conjugates them inside it. -/
theorem conj (h' : HasRing m q δ') (hψ : ψ ∈ Br 0 m) (e : ψ * delete (range m) δ = delete (range m) δ' * ψ) :
    ψ * δ = δ' * ψ := by
  have mem := Br_mono le_rfl (Nat.le_add_right m q) hψ
  have pos := h.pos
  have fixed : ψ • lastPetal (m + q) = lastPetal (m + q) := by
    simp only [lastPetal, smul_mul', smul_inv', smul_around mem le_rfl le_rfl,
      smul_of_of_outside hψ (i := m + q - 1) (by omega)]
  refine Br.ext (mul_mem mem h.mem) (mul_mem h'.mem mem) fun i _ hi => ?_
  obtain lt | le := lt_or_ge i m
  · have x : (of i : F) ∈ Fr 0 m := of_mem_Fr (Nat.zero_le _) lt
    rw [mul_smul, mul_smul, h.inside.2 _ x, h'.inside.2 _ (smul_mem_Fr hψ x)]
    simp only [smul_mul', smul_inv', fixed, smul_smul, e]
  have turn {δ : Braid} (h : HasRing m q δ) : δ • (of i : F) = if i = m then lastPetal (m + q) else of (i - 1) := by
    have := h.turns (m + q - 1 - i) (by omega)
    rw [show m + q - 1 - (m + q - 1 - i) = i by omega] at this
    rw [← this, smul_smul, ← pow_succ']
    split_ifs with k
    · rw [show m + q - 1 - i + 1 = q by omega, h.pow_smul_last]
    · exact (h.turns _ (by omega)).trans (congrArg of (by omega))
  rw [mul_smul, mul_smul, smul_of_of_outside hψ (.inr le), turn h, turn h']
  split_ifs
  exacts [fixed, smul_of_of_outside hψ (by omega)]

theorem perm_pow_last (hj : j < q) : perm (δ ^ j) (m + q - 1) = m + q - 1 - j :=
  ((encircles_of _).smul (δ ^ j)).unique (h.turns j hj ▸ encircles_of _)

end HasRing

end BraidConjugacy.Rotation
