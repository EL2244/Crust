import Shared.Complexity.PolyTime.Binary.Nat

/-! Integers and rational numbers in binary. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] {m n k : α → ℕ} {x y : α → ℤ}
  {l : ∀ a, List (ι a)} {s : ∀ a, Finset (ι a)}

/-! ## Integers -/

@[ptime] protected theorem BTime.natAbs (hx : BTime e x) : BTime e fun a => (x a).natAbs := PTree.snd hx
theorem BTime.negative (hx : BTime e x) : PDec e fun a => x a < 0 :=
  PTime.congr (f := fun a => decide (x a < 0)) (PTree.fst hx) fun _ => decide_eq_decide.2 .rfl
/-- An integer is computed from its sign and its absolute value. -/
theorem BTime.of_sign (sign : PDec e fun a => x a < 0) (abs : BTime e fun a => (x a).natAbs) : BTime e x :=
  PTree.node (PTime.decide sign) abs
/-- The difference of two natural numbers. -/
theorem BTime.of_sub (hm : BTime e m) (hn : BTime e n) (h : ∀ a, x a = m a - n a) : BTime e x :=
  .of_sign ((PDec.ltBinary hm hn).congr fun a => by rw [h]; omega)
    (((hm.subNat hn).addNat (hn.subNat hm)).congr fun a => by rw [h]; omega)

@[ptime] protected theorem BTime.toNat (hx : BTime e x) : BTime e fun a => (x a).toNat :=
  (BTime.ite hx.negative (.const 0) hx.natAbs).congr fun _ => by split_ifs <;> omega
@[ptime] theorem BTime.negInt (hx : BTime e x) : BTime e fun a => -x a :=
  .of_sub (hx.natAbs.subNat hx.toNat) hx.toNat fun _ => by omega
@[ptime] theorem BTime.natCastInt (hn : BTime e n) : BTime e fun a => (n a : ℤ) := .of_sub hn (.const 0) fun _ => by simp
@[polytime] theorem PTime.btimeInt (hx : PTime e x) : BTime e x :=
  .of_sub hx.toNat.btime hx.negInt.toNat.btime fun _ => by omega
@[ptime] theorem BTime.addInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a + y a :=
  .of_sub (hx.toNat.addNat hy.toNat) (hx.negInt.toNat.addNat hy.negInt.toNat) fun _ => by omega
@[ptime] theorem BTime.subInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a - y a :=
  (hx.addInt hy.negInt).congr fun _ => sub_eq_add_neg ..
@[ptime] theorem BTime.mulInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a * y a := by
  refine .of_sub (m := fun a => (x a).toNat * (y a).toNat + (-x a).toNat * (-y a).toNat)
    (n := fun a => (x a).toNat * (-y a).toNat + (-x a).toNat * (y a).toNat) (by polytime) (by polytime) fun a => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (x a), ← Int.toNat_sub_toNat_neg (y a)]
  push_cast
  ring
@[polytime] theorem PDec.ltBinaryInt (hx : BTime e x) (hy : BTime e y) : PDec e fun a => x a < y a :=
  (hx.subInt hy).negative.congr fun _ => by omega
@[polytime] theorem PDec.leBinaryInt (hx : BTime e x) (hy : BTime e y) : PDec e fun a => x a ≤ y a :=
  (PDec.ltBinaryInt hy hx).not.congr fun _ => not_lt.symm
@[polytime] theorem PDec.dvdBinaryInt (hx : BTime e x) (hy : BTime e y) : PDec e fun a => x a ∣ y a :=
  (PDec.dvdBinary hx.natAbs hy.natAbs).congr fun _ => Int.natAbs_dvd_natAbs.symm
@[ptime] theorem BTime.absInt (hx : BTime e x) : BTime e fun a => |x a| :=
  hx.natAbs.natCastInt.congr fun _ => (Int.natCast_natAbs _).symm
@[ptime] theorem BTime.maxInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => max (x a) (y a) :=
  (BTime.ite (.leBinaryInt hx hy) hy hx).congr fun _ => max_def ..
@[ptime] theorem BTime.minInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => min (x a) (y a) :=
  (BTime.ite (.leBinaryInt hx hy) hx hy).congr fun _ => min_def ..
@[ptime] theorem BTime.emodInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a % y a := by
  refine BTime.congr (f := fun a => if y a = 0 then x a else
    (((x a + (x a).natAbs * (y a).natAbs).toNat % (y a).natAbs : ℕ) : ℤ)) (by polytime) fun a => ?_
  split
  · simp [*]
  · have : ((x a).natAbs : ℤ) ≤ (x a).natAbs * (y a).natAbs := le_mul_of_one_le_right (by omega) (by omega)
    rw [Int.natCast_mod, Int.toNat_of_nonneg (by omega), Int.add_mul_emod_self_right, Int.natCast_natAbs, Int.emod_abs]
@[ptime] theorem BTime.edivInt (hx : BTime e x) (hy : BTime e y) : BTime e fun a => x a / y a :=
  BTime.congr (by polytime) fun a => ediv_eq_natAbs_div (x a) (y a)
/-- From binary to unary, for an integer of polynomial size. -/
theorem BTime.ptimeInt (hx : BTime e x) (small : PBound e fun a => (x a).natAbs) : PTime e x :=
  .of_sub (hx.toNat.ptime (small.of_le fun _ => by omega)) (hx.negInt.toNat.ptime (small.of_le fun _ => by omega))
    fun _ => by omega

section
variable {f : ∀ a, ι a → ℤ}
@[ptime] theorem BTime.listSumInt (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ((l a).map (f a)).sum := by
  refine .of_sub (.listSumNat (f := fun a i => (f a i).toNat) hl hf.toNat)
    (.listSumNat (f := fun a i => (-f a i).toNat) hl hf.negInt.toNat) fun a => ?_
  induction l a with
  | nil => rfl
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
@[ptime] theorem BTime.listProdInt (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ((l a).map (f a)).prod := by
  refine BTime.congr (f := fun a => (if (l a).countP (fun i => decide (f a i < 0)) % 2 = 0 then 1 else -1) *
    ((((l a).map fun i => (f a i).natAbs).prod : ℕ) : ℤ)) (by polytime) fun a => ?_
  induction l a with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.countP_cons, Int.natCast_mul, Int.natCast_natAbs, decide_eq_true_eq]
    rcases lt_or_ge (f a i) 0 with neg | nonneg
    · rw [abs_of_neg neg, ite_eq_left neg]
      split_ifs <;> first | omega | ring
    · rw [abs_of_nonneg nonneg, ite_eq_right (not_lt.2 nonneg), Nat.add_zero]
      ring
@[ptime] theorem BTime.sumInt (hs : PTime e s) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ∑ i ∈ s a, f a i := (BTime.listSumInt hs.sorted hf).congr fun _ => (sum_map_sorted ..).symm
@[ptime] theorem BTime.prodInt (hs : PTime e s) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ∏ i ∈ s a, f a i := (BTime.listProdInt hs.sorted hf).congr fun _ => (prod_map_sorted ..).symm
end
@[ptime] theorem BTime.powInt (hx : BTime e x) (hk : PTime e k) : BTime e fun a => x a ^ k a :=
  (BTime.prodInt (f := fun a _ => x a) hk.finsetRange hx.weaken).congr fun _ => by simp

/-! ## Rational numbers -/

variable {p q : α → ℚ}

@[ptime] theorem BTime.ratNum (hq : BTime e q) : BTime e fun a => (q a).num := PTree.fst hq
@[ptime] theorem BTime.ratDen (hq : BTime e q) : BTime e fun a => (q a).den := PTree.snd hq
@[ptime] protected theorem BTime.mkRat (hx : BTime e x) (hn : BTime e n) : BTime e fun a => mkRat (x a) (n a) :=
  have num : BTime e fun a => (mkRat (x a) (n a)).num := by simp only [Rat.num_mkRat]; polytime
  have den : BTime e fun a => (mkRat (x a) (n a)).den := by simp only [Rat.den_mkRat]; polytime
  PTree.node num den
/-- A fraction, not necessarily in lowest terms. -/
theorem BTime.of_div (hx : BTime e x) (hn : BTime e n) (h : ∀ a, q a = x a / n a) : BTime e q :=
  (hx.mkRat hn).congr fun a => (h a).trans (Rat.mkRat_eq_div ..).symm

@[ptime] theorem BTime.intCastRat (hx : BTime e x) : BTime e fun a => (x a : ℚ) := .of_div hx (.const 1) fun _ => by simp
@[ptime] theorem BTime.natCastRat (hn : BTime e n) : BTime e fun a => (n a : ℚ) :=
  hn.natCastInt.intCastRat.congr fun _ => by simp
@[ptime] theorem BTime.addRat (hp : BTime e p) (hq : BTime e q) : BTime e fun a => p a + q a :=
  BTime.congr (by polytime) fun a => Rat.add_def' (p a) (q a)
@[ptime] theorem BTime.mulRat (hp : BTime e p) (hq : BTime e q) : BTime e fun a => p a * q a :=
  .of_div (hp.ratNum.mulInt hq.ratNum) (hp.ratDen.mulNat hq.ratDen) fun a => by
    rw [Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
@[ptime] theorem BTime.negRat (hq : BTime e q) : BTime e fun a => -q a :=
  ((BTime.const (-1)).mulRat hq).congr fun _ => by simp
@[ptime] theorem BTime.subRat (hp : BTime e p) (hq : BTime e q) : BTime e fun a => p a - q a :=
  (hp.addRat hq.negRat).congr fun _ => sub_eq_add_neg ..
@[ptime] theorem BTime.invRat (hq : BTime e q) : BTime e fun a => (q a)⁻¹ := by
  refine .of_div (hq.ratDen.natCastInt.mulInt hq.ratNum) (hq.ratNum.natAbs.mulNat hq.ratNum.natAbs) fun a => ?_
  rw [← Int.cast_natCast (R := ℚ) ((q a).num.natAbs * (q a).num.natAbs), Int.natAbs_mul_self]
  conv_lhs => rw [← Rat.num_div_den (q a), inv_div]
  push_cast
  obtain h | h := eq_or_ne ((q a).num : ℚ) 0
  · simp [h]
  · rw [mul_div_mul_right _ _ h]
@[ptime] theorem BTime.divRat (hp : BTime e p) (hq : BTime e q) : BTime e fun a => p a / q a :=
  (hp.mulRat hq.invRat).congr fun _ => div_eq_mul_inv ..
@[polytime] theorem PDec.leRat (hp : BTime e p) (hq : BTime e q) : PDec e fun a => p a ≤ q a :=
  (PDec.leBinaryInt (.const 0) (hq.subRat hp).ratNum).congr fun _ => by rw [Rat.num_nonneg, sub_nonneg]
@[polytime] theorem PDec.ltRat (hp : BTime e p) (hq : BTime e q) : PDec e fun a => p a < q a :=
  (PDec.leRat hq hp).not.congr fun _ => not_le.symm
@[ptime] theorem BTime.maxRat (hp : BTime e p) (hq : BTime e q) : BTime e fun a => max (p a) (q a) :=
  (BTime.ite (.leRat hp hq) hq hp).congr fun _ => max_def ..
@[ptime] theorem BTime.minRat (hp : BTime e p) (hq : BTime e q) : BTime e fun a => min (p a) (q a) :=
  (BTime.ite (.leRat hp hq) hp hq).congr fun _ => min_def ..
@[ptime] theorem BTime.absRat (hq : BTime e q) : BTime e fun a => |q a| :=
  (hq.maxRat hq.negRat).congr fun _ => abs_eq_max_neg
@[ptime] theorem BTime.floorRat (hq : BTime e q) : BTime e fun a => ⌊q a⌋ :=
  (hq.ratNum.edivInt hq.ratDen.natCastInt).congr fun _ => Rat.floor_def'
@[ptime] theorem BTime.ceilRat (hq : BTime e q) : BTime e fun a => ⌈q a⌉ :=
  hq.negRat.floorRat.negInt.congr fun _ => by rw [Int.floor_neg, neg_neg]

variable {f : ∀ a, ι a → ℚ}

@[ptime] theorem BTime.listProdRat (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ((l a).map (f a)).prod := by
  refine .of_div (.listProdInt (f := fun a i => (f a i).num) hl hf.ratNum)
    (.listProdNat (f := fun a i => (f a i).den) hl hf.ratDen) fun a => ?_
  induction l a with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm, Rat.num_div_den]
/-- A sum of fractions is brought to a common denominator. -/
@[ptime] theorem BTime.listSumRat (hl : PTime e l) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ((l a).map (f a)).sum := by
  obtain ⟨D, hD, h⟩ : ∃ D : α → ℕ, BTime e D ∧ ∀ a, D a ≠ 0 ∧ ∀ i ∈ l a, (f a i).den ∣ D a :=
    ⟨_, .listProdNat (f := fun a i => (f a i).den) hl hf.ratDen, fun a =>
      ⟨List.prod_ne_zero (by simp), fun i hi => List.dvd_prod (List.mem_map_of_mem hi)⟩⟩
  refine .of_div (x := fun a => ((l a).map fun i => (f a i).num * (D a / (f a i).den : ℕ)).sum) (by polytime) hD fun a => ?_
  obtain ⟨ne, dvd⟩ := h a
  rw [eq_div_iff (Nat.cast_ne_zero.2 ne)]
  generalize l a = l, D a = D at dvd
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_mul, ih fun j hj => dvd j (List.mem_cons_of_mem _ hj), Int.cast_add, add_left_inj]
    obtain ⟨c, rfl⟩ := dvd i List.mem_cons_self
    rw [Nat.mul_div_cancel_left _ (f a i).den_pos, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul,
      Int.cast_natCast]
@[ptime] theorem BTime.sumRat (hs : PTime e s) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ∑ i ∈ s a, f a i := (BTime.listSumRat hs.sorted hf).congr fun _ => (sum_map_sorted ..).symm
@[ptime] theorem BTime.prodRat (hs : PTime e s) (hf : BTime (ext e ι) fun p => f p.1 p.2) :
    BTime e fun a => ∏ i ∈ s a, f a i := (BTime.listProdRat hs.sorted hf).congr fun _ => (prod_map_sorted ..).symm
@[ptime] theorem BTime.powRat (hq : BTime e q) (hk : PTime e k) : BTime e fun a => q a ^ k a :=
  (BTime.prodRat (f := fun a _ => q a) hk.finsetRange hq.weaken).congr fun _ => by simp

end Complexity
