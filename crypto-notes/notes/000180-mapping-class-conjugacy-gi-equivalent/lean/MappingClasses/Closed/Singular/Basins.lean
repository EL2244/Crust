import MappingClasses.Circle.Order

/-!
# A map of the circle with a fixed point

Our circle is countable, and the fixed points that matter are not points of it but Dedekind cuts. We *open* the circle
at one of them, that is, choose a linear order with the same cyclic order, so that the map becomes increasing. The other
fixed cuts then divide the line into *basins*. Within a basin all points ascend or all descend, and every orbit runs
from one end to the other. A *period* of a basin is the interval between a point and its image.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {α : Type*} [order : LinearOrder α] {ψ : Perm α} {u v x y z z' : α}

/-! ## Opening the circle -/

/-- Starting from `p`, one meets `x` before `y`. -/
private def Before (p x y : α) : Prop := x = p ∧ y ≠ p ∨ Ccw p x y

/-- An orbit that is confined to an interval is monotone, so it ends up on one side of every point. -/
private theorem eventually_before (hψ : PreservesOrder ψ) (h : ∀ n : ℕ, Ccw u ((ψ ^ n) z) v)
    (h' : ∀ n : ℕ, Ccw v ((ψ ^ n) z') u) (x : α) :
    (∀ᶠ n : ℕ in atTop, Before u x ((ψ ^ n) z)) ∨ ∀ᶠ n : ℕ in atTop, ¬ Before u x ((ψ ^ n) z) := by
  have step (m n : ℕ) : Ccw u ((ψ ^ (m + 1)) z) ((ψ ^ (n + 1)) z) ↔ Ccw u ((ψ ^ m) z) ((ψ ^ n) z) := by
    have seen (m n k : ℕ) : Ccw u ((ψ ^ m) z) ((ψ ^ n) z) ↔ Ccw ((ψ ^ k) z') ((ψ ^ m) z) ((ψ ^ n) z) := by
      by_picture [h m, h n, h' k]
    rw [seen _ _ (0 + 1), seen _ _ 0]
    simp only [pow_succ', Perm.mul_apply, hψ.ccw_iff]
  have settle (P : ℕ → Prop) (keeps : ∀ n, P n → P (n + 1)) : (∀ᶠ n in atTop, P n) ∨ ∀ᶠ n in atTop, ¬ P n := by
    by_cases some : ∃ n, P n
    · obtain ⟨n, hn⟩ := some
      exact .inl (eventually_atTop.2 ⟨n, fun _ le => monotone_nat_of_le_succ (f := P) keeps le hn⟩)
    · exact .inr (.of_forall (not_exists.1 some))
  have same (n : ℕ) : Ccw u ((ψ ^ n) z) ((ψ ^ (n + 1)) z) ↔ Ccw u ((ψ ^ 0) z) ((ψ ^ (0 + 1)) z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, ih]
  by_cases up : Ccw u ((ψ ^ 0) z) ((ψ ^ (0 + 1)) z)
  · exact settle _ fun n hn => by by_picture [hn, (same n).2 up]
  · have := settle (fun n => ¬ Before u x ((ψ ^ n) z)) fun n hn => by by_picture [hn, mt (same n).1 up, h n]
    simpa only [not_not] using this.symm

/-- If two orbits are confined to complementary intervals, then the circle can be opened so that `ψ` is increasing. We
open it at the limit of the first orbit. -/
theorem exists_linearOrder (hψ : PreservesOrder ψ) (h : ∀ n : ℕ, Ccw u ((ψ ^ n) z) v)
    (h' : ∀ n : ℕ, Ccw v ((ψ ^ n) z') u) :
    ∃ o : LinearOrder α, @Ccw α o = @Ccw α order ∧ ∀ x y, o.lt x y → o.lt (ψ x) (ψ y) := by
  let r (x y : α) : Prop := ∀ᶠ n : ℕ in atTop, Before ((ψ ^ n) z) x y
  have total {x y : α} (lt : Before u x y) : r x y ∨ r y x := by
    obtain hx | hx := eventually_before hψ h h' x
    · obtain hy | hy := eventually_before hψ h h' y
      · exact .inl (hy.mono fun n hy => by by_picture [lt, hy])
      · exact .inr ((hx.and hy).mono fun n hn => by by_picture [lt, hn])
    · exact .inl (hx.mono fun n hx => by by_picture [lt, hx])
  replace total {x y : α} (ne : x ≠ y) : r x y ∨ r y x :=
    (show Before u x y ∨ Before u y x by by_picture [ne]).elim total fun lt => (total lt).symm
  have sound {a b c : α} (ab : r a b) (bc : r b c) : Ccw a b c := by
    obtain ⟨n, hn⟩ := (ab.and bc).exists
    by_picture [hn]
  have same (a b c : α) : r a b ∧ r b c ∨ r b c ∧ r c a ∨ r c a ∧ r a b ↔ Ccw a b c := by
    refine ⟨?_, fun abc => ?_⟩
    · rintro (h | h | h)
      exacts [sound h.1 h.2, (sound h.1 h.2).rotate.rotate, (sound h.1 h.2).rotate]
    · have h₁ : ¬ (r a c ∧ r c b) := fun h => abc.asymm (sound h.1 h.2)
      have h₂ : ¬ (r b a ∧ r a c) := fun h => abc.rotate.asymm (sound h.1 h.2)
      have h₃ : ¬ (r c b ∧ r b a) := fun h => abc.rotate.rotate.asymm (sound h.1 h.2)
      have := total abc.ne₁₂
      have := total abc.ne₂₃
      have := total abc.ne₁₃
      clear sound total
      clear_value r
      grind
  have : IsStrictTotalOrder α r :=
    { trichotomous := fun x y h₁ h₂ => by_contra fun ne => (total ne).elim h₁ h₂
      irrefl := fun x h => (sound h h).ne₁₂ rfl
      trans := fun a b c ab bc => (ab.and bc).mono fun n hn => by by_picture [hn] }
  refine ⟨@linearOrderOfSTO α r this fun _ _ => Classical.dec _, by funext a b c; exact propext (same a b c),
    fun x y (lt : r x y) => show ∀ᶠ _ in atTop, _ from ?_⟩
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  simpa only [r, Before, pow_succ', Perm.mul_apply, hψ.ccw_iff, ne_eq, ψ.injective.eq_iff] using lt

/-! ## Basins -/

/-- The interval that the orbit of `y` spans. -/
def basin (ψ : Perm α) (y : α) : Set α := {z | ∃ m n : ℤ, (ψ ^ m) y ≤ z ∧ z ≤ (ψ ^ n) y}

theorem mem_basin_self : y ∈ basin ψ y := ⟨0, 0, le_rfl, le_rfl⟩

theorem basin_inv : basin ψ⁻¹ y = basin ψ y := by
  ext z
  constructor <;> rintro ⟨m, n, h⟩ <;> exact ⟨-m, -n, by simpa only [inv_zpow', neg_neg] using h⟩

theorem basin_convex (hu : u ∈ basin ψ y) (hv : v ∈ basin ψ y) (h : u ≤ z) (h' : z ≤ v) : z ∈ basin ψ y :=
  let ⟨m, _, hm, _⟩ := hu
  let ⟨_, n, _, hn⟩ := hv
  ⟨m, n, hm.trans h, h'.trans hn⟩

/-- A point outside a basin lies on one side of it. -/
theorem basin_side (hz : z ∈ basin ψ y) (hz' : z' ∈ basin ψ y) (hu : u ∉ basin ψ y) :
    u < z ∧ u < z' ∨ z < u ∧ z' < u := by
  have h₁ : ¬ (z ≤ u ∧ u ≤ z') := fun h => hu (basin_convex hz hz' h.1 h.2)
  have h₂ : ¬ (z' ≤ u ∧ u ≤ z) := fun h => hu (basin_convex hz' hz h.1 h.2)
  by_picture [h₁, h₂]

/-- Seen from outside, a basin has its linear order. -/
theorem basin_ccw_iff (hz : z ∈ basin ψ y) (hz' : z' ∈ basin ψ y) (hu : u ∉ basin ψ y) : Ccw u z z' ↔ z < z' := by
  by_picture [basin_side hz hz' hu]

/-- Moving a point within its basin does not change its position relative to other points. -/
theorem basin_ccw (h : Ccw z u v) (hz : z ∈ basin ψ y) (hz' : z' ∈ basin ψ y) (hu : u ∉ basin ψ y)
    (hv : v ∉ basin ψ y) : Ccw z' u v := by
  by_picture [basin_side hz hz' hu, basin_side hz hz' hv, h]

/-- Going counterclockwise, `z` comes after the basin of `x` and before that of `y`. -/
def Between (ψ : Perm α) (x y z : α) : Prop := ∀ p ∈ basin ψ x, ∀ q ∈ basin ψ y, Ccw p z q

theorem Between.notMem_left (h : Between ψ x y z) : z ∉ basin ψ x := fun hz => (h z hz y mem_basin_self).ne₁₂ rfl

theorem Between.notMem_right (h : Between ψ x y z) : z ∉ basin ψ y := fun hz => (h x mem_basin_self z hz).ne₂₃ rfl

variable (hψ : StrictMono ψ)
include hψ

theorem strictMono_inv : StrictMono (ψ⁻¹ : Perm α) := fun _ _ h => hψ.lt_iff_lt.1 (by simpa using h)

theorem strictMono_pow (n : ℕ) : StrictMono (ψ ^ n : Perm α) := hψ.iterate n

theorem strictMono_zpow : ∀ n : ℤ, StrictMono (ψ ^ n : Perm α)
  | (n : ℕ) => strictMono_pow hψ n
  | .negSucc n => strictMono_inv (strictMono_pow hψ (n + 1))

theorem zpow_le_zpow_apply {m n : ℤ} (h : (ψ ^ m) x ≤ (ψ ^ n) y) (k : ℤ) : (ψ ^ (k + m)) x ≤ (ψ ^ (k + n)) y := by
  simpa only [zpow_add, Perm.mul_apply] using (strictMono_zpow hψ k).monotone h

theorem zpow_mem_basin (hz : z ∈ basin ψ y) (k : ℤ) : (ψ ^ k) z ∈ basin ψ y :=
  let ⟨m, n, hm, hn⟩ := hz
  ⟨k + m, k + n, by simpa using zpow_le_zpow_apply hψ (n := 0) (y := z) hm k,
    by simpa using zpow_le_zpow_apply hψ (m := 0) (x := z) hn k⟩

theorem pow_mem_basin (hz : z ∈ basin ψ y) (k : ℕ) : (ψ ^ k) z ∈ basin ψ y := by
  simpa only [zpow_natCast] using zpow_mem_basin hψ hz k

theorem basin_symm (hz : z ∈ basin ψ y) : y ∈ basin ψ z :=
  let ⟨m, n, hm, hn⟩ := hz
  ⟨-n, -m, by simpa using zpow_le_zpow_apply hψ (m := 0) (x := z) hn (-n),
    by simpa using zpow_le_zpow_apply hψ (n := 0) (y := z) hm (-m)⟩

theorem basin_eq (hz : z ∈ basin ψ y) : basin ψ z = basin ψ y := by
  have sub {y z : α} (hz : z ∈ basin ψ y) : basin ψ z ⊆ basin ψ y := fun _ ⟨m, n, hm, hn⟩ =>
    basin_convex (zpow_mem_basin hψ hz m) (zpow_mem_basin hψ hz n) hm hn
  exact Set.Subset.antisymm (sub hz) (sub (basin_symm hψ hz))

theorem mem_basin_iff : z ∈ basin ψ y ↔ basin ψ z = basin ψ y := ⟨basin_eq hψ, fun h => h ▸ mem_basin_self⟩

theorem zpow_mem_basin_iff (k : ℤ) : (ψ ^ k) z ∈ basin ψ y ↔ z ∈ basin ψ y := by
  rw [mem_basin_iff hψ, mem_basin_iff hψ, basin_eq hψ (zpow_mem_basin hψ mem_basin_self k)]

/-- Distinct basins are disjoint. -/
theorem notMem_basin (h : x ∉ basin ψ y) (hz : z ∈ basin ψ x) : z ∉ basin ψ y := by
  rwa [mem_basin_iff hψ, basin_eq hψ hz, ← mem_basin_iff hψ]

/-- Three distinct basins have a cyclic order. -/
theorem ccw_of_mem_basins {x' y' : α} (h : Ccw x y z) (xy : x ∉ basin ψ y) (yz : y ∉ basin ψ z) (zx : z ∉ basin ψ x)
    (hx : x' ∈ basin ψ x) (hy : y' ∈ basin ψ y) (hz : z' ∈ basin ψ z) : Ccw x' y' z' := by
  have h₁ := basin_ccw h mem_basin_self hx (mt (basin_symm hψ) xy) zx
  have h₂ := basin_ccw h₁.rotate mem_basin_self hy (mt (basin_symm hψ) yz) (notMem_basin hψ xy hx)
  exact (basin_ccw h₂.rotate mem_basin_self hz (notMem_basin hψ (mt (basin_symm hψ) zx) hx)
    (notMem_basin hψ yz hy)).rotate

theorem preservesOrder_zpow (n : ℤ) : PreservesOrder (ψ ^ n : Perm α) := fun _ _ _ h => by
  simpa only [ccw_def, (strictMono_zpow hψ n).lt_iff_lt] using h

theorem between_of_ccw (h : Ccw x z y) (xy : x ∉ basin ψ y) (zx : z ∉ basin ψ x) (zy : z ∉ basin ψ y) :
    Between ψ x y z := fun _ hp _ hq =>
  ccw_of_mem_basins hψ h (mt (basin_symm hψ) zx) zy (mt (basin_symm hψ) xy) hp mem_basin_self hq

theorem between_zpow (h : Between ψ x y z) (n : ℤ) : Between ψ x y ((ψ ^ n) z) := fun p hp q hq => by
  simpa using preservesOrder_zpow hψ n (h _ (zpow_mem_basin hψ hp (-n)) _ (zpow_mem_basin hψ hq (-n)))

theorem zpow_lt_of_descends (down : ψ y < y) {m n : ℤ} (h : m < n) : (ψ ^ n) y < (ψ ^ m) y :=
  strictAnti_int_of_succ_lt (f := fun n => (ψ ^ n) y) (fun n => by simpa [zpow_add] using strictMono_zpow hψ n down) h

theorem zpow_le_of_descends (down : ψ y < y) {m n : ℤ} (h : m ≤ n) : (ψ ^ n) y ≤ (ψ ^ m) y := by
  obtain rfl | h := h.eq_or_lt
  exacts [le_rfl, (zpow_lt_of_descends hψ down h).le]

/-- In a descending basin, every point sinks below every other. -/
theorem eventually_lt (down : ψ y < y) (hz : z ∈ basin ψ y) (hz' : z' ∈ basin ψ y) :
    ∀ᶠ n : ℕ in atTop, (ψ ^ n) z < z' := by
  obtain ⟨-, a, -, ha⟩ := hz
  obtain ⟨b, -, hb, -⟩ := hz'
  refine eventually_atTop.2 ⟨(b - a + 1).toNat, fun n hn => ?_⟩
  have h : (ψ ^ n) z ≤ (ψ ^ (n + a)) y := by simpa using zpow_le_zpow_apply hψ (m := 0) (x := z) ha n
  exact h.trans_lt ((zpow_lt_of_descends hψ down (by omega)).trans_le hb)

theorem inv_descends (up : x < ψ x) : ψ⁻¹ x < x := hψ.lt_iff_lt.1 (by simpa using up)

theorem inv_ascends (down : ψ y < y) : y < ψ⁻¹ y := hψ.lt_iff_lt.1 (by simpa using down)

/-- In an ascending basin, every point rises above every other. -/
theorem eventually_gt (up : x < ψ x) (hz : z ∈ basin ψ x) (hz' : z' ∈ basin ψ x) :
    ∀ᶠ n : ℕ in atTop, z' < (ψ ^ n) z := by
  rw [← basin_inv] at hz hz'
  refine (eventually_lt (strictMono_inv hψ) (inv_descends hψ up) hz' hz).mono fun n h => ?_
  simpa using strictMono_pow hψ n h

theorem descends_of_mem (down : ψ y < y) (hz : z ∈ basin ψ y) : ψ z < z := by
  by_contra h
  obtain ⟨n, hn⟩ := (eventually_lt hψ down hz hz).exists
  exact hn.not_ge (hψ.monotone.monotone_iterate_of_le_map (not_lt.1 h) n.zero_le)

/-- Two orbits in one basin end up on the same side of any point that is not fixed. -/
theorem eventually_same_side (moves : ψ u ≠ u) (hz : z ∈ basin ψ y) :
    (∀ᶠ n : ℕ in atTop, u < (ψ ^ n) y ∧ u < (ψ ^ n) z) ∨ ∀ᶠ n : ℕ in atTop, (ψ ^ n) y < u ∧ (ψ ^ n) z < u := by
  by_cases hu : u ∈ basin ψ y
  · have hy := basin_symm hψ hu
    rw [← basin_eq hψ hu] at hz
    obtain down | up := lt_or_gt_of_ne moves
    · exact .inr ((eventually_lt hψ down hy mem_basin_self).and (eventually_lt hψ down hz mem_basin_self))
    · exact .inl ((eventually_gt hψ up hy mem_basin_self).and (eventually_gt hψ up hz mem_basin_self))
  · have side {z : α} (hz : z ∈ basin ψ y) (n : ℕ) := basin_side mem_basin_self (pow_mem_basin hψ hz n) hu
    refine (lt_or_ge u y).imp (fun h => .of_forall fun n => ?_) fun h => .of_forall fun n => ?_ <;>
      by_picture [h, side mem_basin_self n, side hz n]

end MappingClasses.Singular
