import StaticForgery
import CoverCertificates
import PatternCounts
open Finset Walk SiblingCounting LadderHypertree
namespace CodedHypertree
open SkipHypertree (Dg pre)

/-- the integers 0 to 19 as distinct field elements, in any way -/
def pt {K : Type} (pts : Fin 20 ↪ K) (i : ℕ) : K := pts ⟨i % 20, Nat.mod_lt _ (by decide)⟩
lemma pt_inj {K : Type} {pts : Fin 20 ↪ K} {i j : ℕ} (hi : i < 20) (hj : j < 20) (h : pt pts i = pt pts j) : i = j := by
  have := congrArg Fin.val (pts.injective h)
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this

abbrev profile : List ℕ := 1 :: 2 :: List.replicate 11 4
/-- the 180 bits of a head's output that the decoder reads: two zero bits and the digits -/
abbrev Bits := Dig (pb profile) (pW profile) 2
def digit (Y : Bits) (j t : ℕ) : ℕ :=
  if h : j < profile.length then if h' : t < pb profile ⟨j, h⟩ then (Y.2 ⟨j, h⟩ ⟨t, h'⟩).val else 0 else 0
def pos (e : ℕ) : Pos := (e / 4, ⟨e % 4, Nat.mod_lt _ (by decide)⟩)
def mask (m : ℕ) (d : Dg) : Bool := decide (m < 5 ∨ (m - 5) % 3 ≠ 0 ∨ d.val < 2)

variable {K X E : Type} [Field K] (pts : Fin 20 ↪ K) (H : Nd 75 → X → (Dg → Fin 2 → K) → Bits × E)
  (lab : Bits × E → Fin 2 → K) (c0 : Fin 2 → K) (z : Dg → Fin 2 → K)

/-- The main set: heights (10, 5¹⁰), ladder (1, 2, 4¹¹; 2), window 4, a walk of 75 layers, labels of two
elements of a field K, which the scheme takes to be GF(2⁶⁴). The topmost selector node of a tree of height 5 has two children. E holds the output bits
that the decoder does not read. -/
def mainSet : Par 75 K (Fin 2) X (Bits × E) where
  D := 11
  s k := if k = 0 then 5 else 3
  T := 13
  b j := if j ≤ 1 then 1 else if j = 2 then 2 else 4
  w := 4
  al i := pt pts (4 * i.1 + i.2.val)
  be p := pt pts (16 + p)
  ok := mask
  H := H
  lab := lab
  c0 := c0
  z := z
  dig o j t := pos (digit o.1 (j - 1) t)
  zero o := o.1.1 = 0

local notation "P₀" => mainSet pts H lab c0 z

/-- the main set meets the hypotheses of correctness, forge and Scheme.forge_le, whatever the hash and the points -/
theorem main_shape : Shape P₀ := by
  refine ⟨fun j p hp q hq h => ?_, rfl, Nat.one_pos, (by decide : 0 < 13), fun k => ?_, by decide⟩
  · have b : (P₀).b j ≤ 4 := by simp only [mainSet]; split_ifs <;> omega
    have hp := mem_range.1 (mem_coe.1 hp); have hq := mem_range.1 (mem_coe.1 hq)
    have := pt_inj (i := 16 + p) (j := 16 + q) (by omega) (by omega) h; omega
  · simp only [mainSet]; split_ifs <;> omega

/-- the verifier hashes 639 rows, and one call more gives the digest -/
theorem main_rows : {ρ | Used P₀ ρ}.ncard + 1 = 640 := by
  have e : {ρ | Used P₀ ρ} = ((rows P₀).toFinset : Set Row) := by ext ρ; simp [mem_rows]
  have : (rows P₀).Nodup ∧ (rows P₀).length = 639 := by
    let l : List Row := (List.range 12).flatMap (fun k => (List.range ((if k < 11 then if k = 0 then 5 else 3
      else 75) + 1)).map (.a k)) ++ (List.range 11).flatMap fun k => (List.range 13).flatMap fun j =>
        (List.range (if j + 1 ≤ 1 then 1 else if j + 1 = 2 then 2 else 4)).map (.l k (j+1))
    exact (by decide +kernel : l.Nodup ∧ l.length = 639)
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup this.1, this.2]

lemma prof (j : Fin profile.length) : (P₀).b (j + 1) = pb profile j ∧ pW profile j = 4 * (P₀).b j ∧ pW profile j ≤ 16 := by
  simp only [mainSet]; revert j; decide
lemma dig_eq (o : Bits × E) (j : Fin profile.length) (t : Fin (pb profile j)) :
    (P₀).dig o (j + 1) t = pos (o.1.2 j t) := by simp [mainSet, digit]
lemma al_pos (e) : (P₀).al (pos e) = pt pts e := by simp only [mainSet, pos, Nat.div_add_mod]

lemma valid_iff (o : Bits × E) : Valid P₀ o ↔ o.1.1 = 0 ∧ ∀ j, Function.Injective (o.1.2 j) := by
  have key : ∀ (j : Fin profile.length) (p q : Fin (pb profile j)),
      (P₀).al ((P₀).dig o (j + 1) p) = (P₀).al ((P₀).dig o (j + 1) q) ↔ o.1.2 j p = o.1.2 j q := fun j p q => by
    rw [dig_eq, dig_eq, al_pos, al_pos]
    have := (prof pts H lab c0 z j).2.2
    exact ⟨fun h => Fin.ext (pt_inj (by omega) (by omega) h), fun h => by rw [h]⟩
  refine and_congr Iff.rfl ⟨fun h j p q e => Fin.ext (h.1 (j + 1) j.1.succ_pos j.2 ?_ ?_ ((key j p q).2 e)),
    fun h => ⟨fun j j1 j2 p hp q hq e => ?_, fun j hj t ht => ?_⟩⟩
  · rw [(prof pts H lab c0 z j).1]; simp
  · rw [(prof pts H lab c0 z j).1]; simp
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [(prof pts H lab c0 z ⟨j, j2⟩).1, mem_coe, mem_range] at hp hq
    exact congrArg Fin.val (h ⟨j, j2⟩ ((key ⟨j, j2⟩ ⟨p, hp⟩ ⟨q, hq⟩).1 e))
  · obtain ⟨a, b, _⟩ := prof pts H lab c0 z ⟨j, hj⟩
    have := dig_eq pts H lab c0 z o ⟨j, hj⟩ ⟨t, a ▸ ht⟩
    rw [show (P₀).dig o (j + 1) t = _ from this]
    have c := (o.1.2 ⟨j, hj⟩ ⟨t, a ▸ ht⟩).2
    show _ / 4 < (P₀).b j
    simp only at b; omega

/-- at least one output in 752 is valid -/
theorem main_valid (e : E) : Fintype.card Bits ≤ 752 * cnt fun Y : Bits => Valid P₀ (Y, e) := by
  classical
  simp only [valid_iff]
  have := count_accept (pb profile) (pW profile) 2
  rw [card_dig, cnt_eq]
  exact cert_1_2_fours_11.2.1.trans (Nat.mul_le_mul_left _ (le_of_eq (by convert this.symm)))

/-- at most a fraction 2^-128 of the outputs is valid with the pattern of a given valid output -/
theorem main_pattern (o : Bits × E) (ho : Valid P₀ o) (e : E) :
    cnt (fun Y : Bits => Valid P₀ (Y, e) ∧ SamePattern P₀ (Y, e) o) * 2 ^ 128 ≤ Fintype.card Bits := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (cert_hit cert_1_2_fours_11 (fun j => univ.image (o.1.2 j)) fun j => by
    rw [card_image_of_injective _ (((valid_iff pts H lab c0 z o).1 ho).2 j), card_univ, Fintype.card_fin])
  rw [← cnt_eq]
  refine cnt_mono fun Y h => ⟨h.1.1, fun j => ?_⟩
  have := h.2 (j + 1) j.1.succ_pos j.2
  have im : ∀ o : Bits × E, (range ((P₀).b (j + 1))).image ((P₀).dig o (j + 1))
      = (univ.image (o.1.2 j)).image fun e => pos e.val := fun o => by
    rw [(prof pts H lab c0 z j).1, image_image]
    ext i
    simp only [mem_image, mem_range, mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨t, ht, c⟩ => ⟨⟨t, ht⟩, (dig_eq pts H lab c0 z o j ⟨t, ht⟩).symm.trans c⟩,
      fun ⟨t, c⟩ => ⟨t, t.2, (dig_eq pts H lab c0 z o j t).trans c⟩⟩
  rw [im, im] at this
  refine image_injective (fun a b c => Fin.ext ?_) this
  simp only [pos, Prod.mk.injEq, Fin.mk.injEq] at c; omega

/-- the strings of index digits -/
abbrev Index := {I : Fin 35 → Dg // ∀ m : Fin 35, mask m (I m)}
def Index.digits (I : Index) (m : ℕ) : Dg := if h : m < 35 then I.1 ⟨m, h⟩ else 0

lemma card_index : Fintype.card Index = 2 ^ 60 := by
  rw [Fintype.card_subtype, show (univ.filter fun I : Fin 35 → Dg => ∀ m : Fin 35, mask m (I m))
    = Fintype.piFinset fun m : Fin 35 => univ.filter fun d => mask m d from by ext; simp, Fintype.card_piFinset]
  decide +kernel

/-- the last case of forge, for 2^64 uniform digests of which the forger has any released: at most 2^-122 -/
theorem main_cover (q : ℕ) (hq : q = 2 ^ 64) (sel : Runs Index q 75 → Set (Fin q)) (I : Index) (y : Fin 75 → Dg) :
    pr (fun s : Runs Index q 75 => ∀ t ≤ 75, ∃ i ∈ sel s,
      pre (s.1 i).digits (off P₀ (P₀).D) = pre I.digits (off P₀ (P₀).D) ∧ Match y (P₀).w t (s.2 i)) ≤ 1 / 2 ^ 122 := by
  classical
  refine le_trans ?_ (h_16_4_75 Index _ q card_index (Nat.pow_le_pow_right (by decide) (by decide))
    (by rw [hq]; push_cast; norm_num) sel I y)
  unfold pr cov
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  rw [← cnt_eq]
  refine cnt_mono fun s h t ht => ?_
  obtain ⟨i, hi, e, m⟩ := h t ht
  refine ⟨i, hi, Subtype.ext (funext fun p => ?_), m⟩
  rw [show off P₀ (P₀).D = 35 by simp only [off, mainSet]; decide] at e
  simpa [Index.digits] using List.map_inj_left.1 e p (List.mem_range.2 p.2)

#print axioms main_shape
#print axioms main_rows
#print axioms main_valid
#print axioms main_pattern
#print axioms main_cover
end CodedHypertree
