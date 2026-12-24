import ArbitraryGates.Recursion.Oracle
import ArbitraryGates.Moves.RadixSort
import ArbitraryGates.Moves.SendReceive
import Superlinear.Sums.ArraySums

/-! # Cheap routing would move data cheaply (Lemma 9.5)

The companion note 000139 shows that signed sums cannot do both look-ups and translations cheaply. A translation is a
permutation, and look-ups are done by sorting the addresses together with the table. So each has an exact program with
a few calls to the routing function, and we remove the calls.

An overhead asks for every accuracy. The paper removes the calls anew for each. We remove them once and then amplify the
result, which saves the paper's factor log bₜ. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {α : Type} [Strings α] {F : α → ℝ} {E G L b c d data m p r u κ : ℕ}

/-- `F` has the values 0, 1 and -1, and an exact program of cost `c` outputs its value as a pair of bits. -/
def Evaluates (O : Oracle) (F : α → ℝ) (c : ℕ) : Prop :=
  ∃ f : α → F2 × F2, (∀ x, F x = signedValue (f x)) ∧ Solves O 1 (fun _ => True) (fun x y => y = f x) c

/-! ## Two programs -/

/-- Half of each group holds a copy of the table, and the other half holds addresses. -/
theorem Router.evaluates_lookups (R : Router O G L b d u) (short : p < b) (room : 2 * 2 ^ m ≤ G * 2 ^ b) :
    Evaluates O (lookups p m) (10 ^ 9 * (L * (G * 2 ^ b * u))) := by
  have ⟨_, _, _, _, words, _⟩ := R
  have base := R.base_pos
  have groups : 0 < G := Nat.pos_of_ne_zero fun zero => by simp [zero] at room
  have price : 0 < u := lt_of_lt_of_le (by positivity) words
  have : Nonempty (Fin G) := ⟨⟨0, groups⟩⟩
  have half : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  obtain ⟨seat⟩ : Nonempty (Word m ↪ Fin G × Word (b - 1)) :=
    Embedding.nonempty_of_card_le (by lengths; rw [half] at room; linarith)
  have table : 2 ^ p ≤ 2 ^ (b - 1) := two_pow_le
  have lookup := (R.sorter.lookup (Word (b - 1)) (Word p) (F2 × F2) (by lengths; omega) (by cost)).each (N' := 1)
    (Fin G) (by simp)
  refine ⟨fun x => (∏ i, (x.1 (x.2 i)).1, ∑ i, (x.1 (x.2 i)).2), fun x => (signedValue_prod _ _).symm, ?_⟩
  refine (lookup.start (s := 0) fun (x : (Word p → F2 × F2) × (Word m → Word p)) g =>
    (x.1, fun a => x.2 (invFun seat (g, a)))).output
    (fun z => (∏ i, (z.2 (seat i).1 (seat i).2).1, ∑ i, (z.2 (seat i).1 (seat i).2).2)) (fun x z found => ?_)
    (cheap := by cost [show 2 ^ m ≤ G * 2 ^ b by omega])
  simp only [found, Prod.mk.eta, leftInverse_invFun seat.injective _]

/-- Add the offset to the last `p` bits of each address. Each bit of a word then belongs to a translated bit array. -/
theorem Router.evaluates_translations (R : Router O G L b d u) (groups : 0 < G) (short : p ≤ b) :
    Evaluates O (translations p (G * 2 ^ (b - p) * b)) (10 ^ 9 * (L * (G * 2 ^ b * u))) := by
  classical
  have ⟨permute, _, _, _, words, _⟩ := R
  have base := R.base_pos
  have price : b ≤ u := le_trans (by cost) words
  have : Nonempty (Fin G) := ⟨⟨0, groups⟩⟩
  generalize arrays : G * 2 ^ (b - p) * b = S
  have total : S * 2 ^ p = G * 2 ^ b * b := by rw [← arrays, ← Nat.pow_sub_mul_pow 2 short]; ring
  have array : Fin S ≃ Fin G × Word (b - p) × Fin b := Fintype.equivOfCardEq (by lengths; rw [← arrays, mul_assoc])
  have length : len (Word b) = len (Word (b - p) × Word p) := by lengths; omega
  let label (g : Word p) (i : Word b) : Word b :=
    let a := recode (Word (b - p) × Word p) i
    recode (Word b) (a.1, a.2 + g)
  have permutes (g) : Bijective (label g) := ((recodeEquiv length).trans
    (((Equiv.refl _).prodCongr (Equiv.addRight g)).trans (recodeEquiv length).symm)).bijective
  refine ⟨fun x => (if ∀ ι a, x.2.2 ι (a + x.1) = x.2.1 ι a then 1 else 0, 0),
    fun x => by rw [signedValue_test, ind_eq_ite]; exact if_congr Iff.rfl rfl rfl, ?_⟩
  refine (((permute (Word b) (by cost)).each (N' := 1) (Fin G) (by simp)).start
    (fun (x : Word p × (Fin S → Word p → F2) × (Fin S → Word p → F2)) t => (label x.1, fun i c =>
      let a := recode (Word (b - p) × Word p) i
      x.2.1 (array.symm (t, a.1, c)) a.2)) (by unfold label; gates)).output
    (fun z => (if z.1.2.2 = fun ι a => z.2 (array ι).1 (recode (Word b) ((array ι).2.1, a)) (array ι).2.2
      then 1 else 0, 0)) (fun x z moved => ?_) fun x _ _ => permutes _
  have arrives (ι a) : z (array ι).1 (recode (Word b) ((array ι).2.1, a + x.1)) (array ι).2.2 = x.2.1 ι a := by
    simpa [label, recode_recode length.ge] using
      congrFun ((moved (array ι).1).2 (recode (Word b) ((array ι).2.1, a))) (array ι).2.2
  refine congrArg (·, 0) (if_congr (funext_iff.trans (forall_congr' fun ι => ?_)) rfl rfl)
  rw [funext_iff, (Equiv.addRight x.1).surjective.forall]
  simp only [Equiv.coe_addRight, arrives]

/-! ## Removing the calls -/

/-- Remove the calls, amplify, and weight each output with the value that it stands for. -/
theorem Evaluates.hasOverhead (h : Evaluates O F c) (removable : O.Removable E) (calls : c ≤ 2 ^ r * O.price)
    (large : 8 ≤ data) (accurate : data ≤ 2 ^ r * E) (cheap : 2 ^ 100 * (r + 1) * (2 ^ r * O.price) ≤ κ * data)
    (pos : 0 < κ) : HasOverhead F data (10 ^ 4 * κ) := by
  intro θ times
  obtain ⟨f, value, program⟩ := h
  have once := (removable r ((program.runs f fun _ _ h => ⟨trivial, h⟩).le calls)).mono cheap accurate
  obtain ⟨T, sum, close⟩ := once.amplify ⟨_, f, fun _ _ => rfl⟩ (by positivity) large times
  refine ⟨_, (sum.mul (.value (Circ.snd Circ.id))).sum.mono (by cost), fun x => le_trans ?_ (close x univ)⟩
  rw [value, ← sum_ind_eq (f x) signedValue, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  simp only [← sub_mul, abs_mul, true_and]
  exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using (hasHeight_signedValue y).2)

/-- **Lemma 9.5.** If a level routes with `κ` gates for each bit, then look-ups and translations with a somewhat shorter
address have the overhead O(κ), with a constant that depends only on `L`. -/
theorem exists_overhead (base : 4 ∣ L) (pos : 0 < L) : ∃ C, ∀ b κ G p, RoutesCheaply L b κ G → 0 < G → 8 ≤ κ →
    L ^ 14 ∣ b → b ≤ 2 * p → p < b → LookupsHaveOverhead p (C * κ) ∧ TranslationsHaveOverhead p (C * κ) := by
  obtain ⟨r, enough⟩ : ∃ r, 2 * 10 ^ 9 * L + L ^ 14 < 2 ^ r := ⟨_, Nat.lt_two_pow_self⟩
  refine ⟨10 ^ 4 * (2 ^ 109 * (r + 1) * 2 ^ r * L), fun b κ G p routes groups large ⟨x, length⟩ long short => ?_⟩
  have : 4 ^ 14 ≤ b := (Nat.pow_le_pow_left (Nat.le_of_dvd pos base) 14).trans (Nat.le_of_dvd (by omega) ⟨x, length⟩)
  obtain ⟨O, price, -, router, removable⟩ := routes.exists_oracle base length (by omega) groups large
  have : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
  -- In both tasks the amount of data is about the total length of the addresses in one call.
  have finish {α : Type} [Strings α] {F : α → ℝ} {data : ℕ}
      (h : Evaluates O F (10 ^ 9 * (L * (G * 2 ^ b * (2 * (κ * (64 * (L * b))))))))
      (atMost : data ≤ G * 2 ^ b * b) (atLeast : G * 2 ^ b * b ≤ 8 * data) :
      HasOverhead F data (10 ^ 4 * (2 ^ 109 * (r + 1) * 2 ^ r * L) * κ) := by
    have := Nat.le_mul_of_pos_left b (by positivity : 0 < G * 2 ^ b)
    rw [mul_assoc]
    refine h.hasOverhead (r := r) removable ?_ (by omega) (atMost.trans ?_) ?_ (by positivity)
    · rw [mul_left_comm _ 2, ← price]
      linarith [Nat.mul_le_mul_right O.price (show 2 * 10 ^ 9 * L ≤ 2 ^ r by omega)]
    · cost [show L ^ 14 ≤ 2 ^ r by omega]
    · rw [price]
      linarith [Nat.mul_le_mul_left ((r + 1) * 2 ^ r * L * κ) atLeast]
  constructor
  · obtain ⟨m, wide, room, full⟩ : ∃ m ≥ p, 2 * 2 ^ m ≤ G * 2 ^ b ∧ G * 2 ^ b ≤ 4 * 2 ^ m := by
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have below := Nat.mul_le_mul_right (2 ^ b) (Nat.pow_log_le_self 2 groups.ne')
      have above := Nat.mul_le_mul_right (2 ^ b) (Nat.lt_pow_succ_log_self one_lt_two G).le
      refine ⟨Nat.log 2 G + b, by omega, ?_⟩
      simp only [Nat.pow_succ, pow_add] at above ⊢
      constructor <;> linarith
    exact ⟨m, wide, finish (router.evaluates_lookups short room) (by cost [show 2 ^ m ≤ G * 2 ^ b by omega])
      (by linarith [Nat.mul_le_mul full long])⟩
  · have total : G * 2 ^ (b - p) * b * 2 ^ p = G * 2 ^ b * b := by rw [← Nat.pow_sub_mul_pow 2 short.le]; ring
    exact ⟨_, Nat.mul_pos (by positivity) (by omega), finish (router.evaluates_translations groups short.le) total.le
      (by omega)⟩

end ArbitraryGates
