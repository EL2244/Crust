import Vrf.Ring.Proof.OrderCount
import Vrf.Vole.Proof.CompleteFigures
/-! # The share of short openings in the seed tree of ref.py -/
noncomputable section
namespace Vrf.Ring.Order
open Classical Vrf.Vole Vrf.Math Finset Code
section
variable {τ : ℕ} [NeZero τ] {n : Fin τ → ℕ}
def idx (m j : ℕ) : Idx m := fun t => bit j t
theorem num_idx {m j : ℕ} (h : j < 2 ^ (m + 1)) : num (idx m j) = j := Nat.eq_of_testBit_eq fun i => by
  rw [num, Nat.testBit_ofBits]; split
  · by_cases e : j.testBit i <;> simp [idx, bit, e]
  · exact (Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))).symm
omit [NeZero τ] in
/-- A numbering in the same order that leaves no gap below x gives the place of x. -/
theorem spot_of {g : Leaf n → ℕ} (inj : Function.Injective g) {x : Leaf n} (h : ∀ y, key y < key x ↔ g y < g x)
    (full : ∀ m < g x, ∃ y, g y = m) : spot x = size n + g x := by
  rw [spot, ← card_range (g x), ← card_image_of_injective _ inj]
  congr 2; ext m
  simp only [mem_image, mem_filter, mem_univ, true_and, h, mem_range]
  exact ⟨fun ⟨_, a, b⟩ => b ▸ a, fun a => have ⟨y, e⟩ := full m a; ⟨y, e ▸ a, e⟩⟩
/-- While all groups have the index, no place is skipped. -/
theorem spot_low {J : ℕ} (hJ : ∀ i, J ≤ 2 ^ (n i + 1)) {x : Leaf n} (h : num x.2 < J) : spot x = size n + key x :=
  spot_of key_inj (fun _ => .rfl) fun m l => ⟨⟨⟨m % τ, Nat.mod_lt _ (NeZero.pos τ)⟩, idx _ (m / τ)⟩, by
    have : m / τ < J := Nat.div_lt_of_lt_mul (l.trans_le (by have := x.1.2; rw [key]; nlinarith))
    rw [key, num_idx (this.trans_le (hJ _)), Nat.div_add_mod]⟩
/-- The r-th index of group i that stands at T or later. -/
theorem window {T i r c W : ℕ} (hi : i < τ) (hr : r < c) (hc : τ * c ≤ W) :
    T ≤ τ * ((T + τ - 1 - i) / τ + r) + i ∧ τ * ((T + τ - 1 - i) / τ + r) + i < T + W := by
  have a := Nat.div_add_mod (T + τ - 1 - i) τ
  have b := Nat.mod_lt (T + τ - 1 - i) (NeZero.pos τ)
  have : τ * (r + 1) ≤ τ * c := Nat.mul_le_mul_left _ hr
  rw [mul_add] at this ⊢; omega
end

variable (G : Gadget) [NeZero G.τ] (lead : ∀ i, G.lead i)
include lead in
theorem share {J w lo B c a cap : ℕ} (hJ : ∀ i, J ≤ 2 ^ (G.n i + 1)) (h₁ : size G.n ≤ lo * 2 ^ w)
    (h₂ : (lo + B) * 2 ^ w ≤ size G.n + G.τ * J) (h₃ : G.τ * c ≤ 2 ^ w) (h₄ : (lo + B) * 2 ^ w ≤ 2 ^ 16)
    (h₅ : 1 + ∑ k ∈ range 15, level G.τ w lo B a k ≤ cap + G.τ) :
    ways B a G.τ 0 * c ^ G.τ ≤ Nat.card {x : G.Chal // x ≠ 0 ∧ Fits G (heap G.n 2, heap G.n 3) cap x} + 1 := by
  let j (x : (Fin G.τ → Fin B) × (Fin G.τ → Fin c)) (i : Fin G.τ) : ℕ :=
    ((lo + x.1 i) * 2 ^ w - size G.n + G.τ - 1 - i) / G.τ + x.2 i
  have k (x) (i : Fin G.τ) : j x i < J ∧ (size G.n + (G.τ * j x i + i)) / 2 ^ w = lo + x.1 i := by
    have u := window (T := (lo + x.1 i) * 2 ^ w - size G.n) i.2 (x.2 i).2 h₃
    have v : (lo + x.1 i + 1) * 2 ^ w ≤ (lo + B) * 2 ^ w := Nat.mul_le_mul_right _ (by have := (x.1 i).2; omega)
    have v' : lo * 2 ^ w ≤ (lo + x.1 i) * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
    rw [add_one_mul] at v
    refine ⟨Nat.lt_of_mul_lt_mul_left (a := G.τ) (by simp only [j]; omega), Nat.div_eq_of_lt_le (by simp only [j]; omega) ?_⟩
    rw [add_one_mul]; simp only [j]; omega
  have nj (x i) : num (idx (G.n i) (j x i)) = j x i := num_idx ((k x i).1.trans_le (hJ i))
  have sp (x i) : spot ⟨i, idx (G.n i) (j x i)⟩ / 2 ^ w = lo + x.1 i := by
    rw [spot_low hJ (by rw [nj]; exact (k x i).1), key, nj]; exact (k x i).2
  let F (x) : G.Chal := fun p => idx _ (j x p.1.1) p.1.2
  have part (x i) : Gadget.part (F x) i = idx _ (j x i) := funext fun _ => dif_pos (lead i)
  have inj : Function.Injective F := fun x y e => by
    have e' (i) : idx (G.n i) (j x i) = idx _ (j y i) := by rw [← part, e, part]
    have e₁ : x.1 = y.1 := funext fun i => Fin.ext (Nat.add_left_cancel ((sp x i).symm.trans (by rw [e', sp])))
    refine Prod.ext e₁ (funext fun i => Fin.ext ?_)
    have := (nj x i).symm.trans ((congrArg num (e' i)).trans (nj y i))
    simpa only [j, e₁, Nat.add_left_cancel_iff] using this
  have fits (x) (few : #(∅ ∪ univ.image x.1) ≤ a) : Fits G (heap G.n 2, heap G.n 3) cap (F x) := by
    have r (i) : lo * 2 ^ w ≤ spot ⟨i, idx (G.n i) (j x i)⟩ ∧ spot ⟨i, idx (G.n i) (j x i)⟩ < (lo + B) * 2 ^ w :=
      ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).1 (by rw [sp]; omega),
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).1 (by rw [sp]; have := (x.1 i).2; omega)⟩
    have s := sum_le_sum fun k (_ : k ∈ range 15) => card_level r (a := a) (by
      simp only [sp]
      refine le_trans (le_of_eq ?_) ((card_image_le (f := fun b : Fin B => lo + b)).trans few)
      rw [empty_union, image_image]; rfl) k
    have t := count_le_levels (fun i => idx (G.n i) (j x i)) fun i => (r i).2.trans_le h₄
    rw [Fits, funext (part x)]
    exact Nat.le_of_add_le_add_right (t.trans ((Nat.add_le_add_left s 1).trans h₅))
  have := card_ways a G.τ (∅ : Finset (Fin B))
  rw [Fintype.card_fin, card_empty] at this
  calc _ = #((({g : Fin G.τ → Fin B | #(∅ ∪ univ.image g) ≤ a} : Finset _) ×ˢ univ).image F) := by
        rw [card_image_of_injective _ inj, card_product, this]; simp
    _ ≤ #(insert 0 (univ.filter fun x : G.Chal => x ≠ 0 ∧ Fits G (heap G.n 2, heap G.n 3) cap x)) := card_le_card fun y m => by
        obtain ⟨x, u, rfl⟩ := mem_image.1 m
        exact mem_insert.2 (or_iff_not_imp_left.2 fun z => mem_filter.2 ⟨mem_univ _, z, fits x (mem_filter.1 (mem_product.1 u).1).2⟩)
    _ ≤ _ := (card_insert_le ..).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
omit [NeZero G.τ] in
/-- If m − 1 of the 2^b challenges serve and a share 2^-w passes the work, all 2^32 counters fail with chance at most 2^-e. -/
theorem miss_le (z : Sizes) (short : G.Chal → Prop) {m b s w e : ℕ} (h : m ≤ Nat.card {x : G.Chal // x ≠ 0 ∧ short x} + 1)
    (hb : Nat.card G.Chal = 2 ^ b) (h₁ : z.num = 2 ^ s) (h₂ : z.den = 2 ^ (s + w)) (h₃ : z.counters = 2 ^ 32)
    (he : 7 * e * 2 ^ (b + w) ≤ 10 * (m - 1) * 2 ^ 32) : (1 - valid G z short) ^ z.counters ≤ 1 / 2 ^ e := by
  have c : Nat.card {x : G.Chal // x ≠ 0 ∧ short x} ≤ 2 ^ b := hb ▸ Nat.card_le_card_of_injective _ Subtype.val_injective
  have v : valid G z short = Nat.card {x : G.Chal // x ≠ 0 ∧ short x} / 2 ^ (b + w) := by
    rw [valid, hb, h₁, h₂, min_eq_left (Nat.pow_le_pow_right two_pos (by omega))]; push_cast; rw [pow_add, pow_add]; field_simp
  generalize Nat.card {x : G.Chal // x ≠ 0 ∧ short x} = k at h c v
  have a : (7 * e * 2 ^ (b + w) : ℝ) ≤ 10 * k * 2 ^ 32 := by
    exact_mod_cast he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have u : valid G z short ≤ 1 := by
    rw [v, div_le_one (by positivity)]; exact_mod_cast c.trans (Nat.pow_le_pow_right two_pos (by omega))
  have l : 7 * e ≤ 10 * valid G z short * 2 ^ 32 := by
    rw [v, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact a
  generalize valid G z short = p at u l
  have l2 := Real.log_two_lt_d9
  have n : (z.counters : ℝ) = 2 ^ 32 := by rw [h₃]; norm_num
  calc (1 - p) ^ z.counters ≤ Real.exp (-p) ^ z.counters := pow_le_pow_left₀ (sub_nonneg.2 u) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (z.counters * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(e * Real.log 2)) := Real.exp_le_exp.2 (by rw [n]; nlinarith [e.cast_nonneg (α := ℝ)])
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
end Vrf.Ring.Order
