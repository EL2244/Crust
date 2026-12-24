import Shared.Complexity.PolyTime.Calculus.MoreLists

/-! Further rules for numbers in unary: comparisons, maxima, sums and quotients of integers, and `Fin n`. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {e : α → Tree} {β ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (ι a)]
variable {m n : α → ℕ} {x y : α → ℤ} {s : ∀ a, Finset (ι a)}

omit [∀ a, Coded (β a)] in
@[ptime] protected theorem PDec.ge [∀ a, LE (β a)] {f g : ∀ a, β a} (h : PDec e fun a => g a ≤ f a) :
    PDec e fun a => f a ≥ g a := h
omit [∀ a, Coded (β a)] in
@[ptime] protected theorem PDec.gt [∀ a, LT (β a)] {f g : ∀ a, β a} (h : PDec e fun a => g a < f a) :
    PDec e fun a => f a > g a := h

/-! ## Natural numbers -/

@[ptime] theorem PTime.natPred (hn : PTime e n) : PTime e fun a => (n a).pred := hn.pred
@[ptime] theorem PTime.gcdNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => Nat.gcd (m a) (n a) := by
  have le (a) : Nat.gcd (m a) (n a) ≤ m a + n a := by
    rcases (m a).eq_zero_or_pos with h | h
    · simp [h]
    · exact (Nat.gcd_le_left _ h).trans (Nat.le_add_right ..)
  obtain ⟨g, hg, h⟩ := PDec.exists_ptime_nat (e := e)
    (p := fun a g => g ∣ m a ∧ g ∣ n a ∧ ∀ d < m a + n a + 1, d ∣ m a → d ∣ n a → d ∣ g) (hm.addNat hn).pbound (by ptime)
    fun a => ⟨_, le a, Nat.gcd_dvd_left .., Nat.gcd_dvd_right .., fun _ _ => Nat.dvd_gcd⟩
  exact hg.congr fun a => Nat.dvd_antisymm
    ((h a).2.2.2 _ (Nat.lt_succ_of_le (le a)) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
    (Nat.dvd_gcd (h a).2.1 (h a).2.2.1)
@[ptime] theorem PDec.coprime (hm : PTime e m) (hn : PTime e n) : PDec e fun a => Nat.Coprime (m a) (n a) :=
  PDec.eq (hm.gcdNat hn) (.const 1)
@[ptime] theorem PTime.icoNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => Finset.Ico (m a) (n a) :=
  PTime.congr (f := fun a => (Finset.range (n a)).filter (m a ≤ ·)) (by ptime) fun _ => Finset.ext (by simp [and_comm])
@[ptime] theorem PTime.iccNat (hm : PTime e m) (hn : PTime e n) : PTime e fun a => Finset.Icc (m a) (n a) :=
  (hm.icoNat hn.succ).congr fun _ => Finset.ext (by simp [Nat.lt_succ_iff])
@[ptime] theorem PTime.supNat {f : ∀ a, ι a → ℕ} (hs : PTime e s) (hf : PTime (ext e ι) fun p => f p.1 p.2) :
    PTime e fun a => (s a).sup (f a) :=
  .of_pdec_le (PDec.congr (p := fun x : Σ _ : α, ℕ => ∀ i ∈ s x.1, f x.1 i ≤ x.2) (by ptime) fun _ => Finset.sup_le_iff)
    ((hs.sumNat hf).pbound.of_le fun _ => Finset.sup_le fun _ => Finset.single_le_sum fun _ _ => Nat.zero_le _)
@[ptime] protected theorem PTime.findGreatest {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)] (hn : PTime e n)
    (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) : PTime e fun a => Nat.findGreatest (p a) (n a) :=
  .natRecurrence (σ := fun a => Nat.findGreatest (p a)) (f := fun a i x => if p a (i + 1) then i + 1 else x)
    (fun _ _ _ => Nat.findGreatest_succ _) hn (.const 0) (by ptime) hn.pbound
    fun _ _ hi => (Nat.findGreatest_le _).trans hi
@[ptime] theorem PDec.ballLE {p : α → ℕ → Prop} (hn : PTime e n) (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) :
    PDec e fun a => ∀ i ≤ n a, p a i := (PDec.ballLT hn.succ hp).congr fun _ => by simp only [Nat.lt_succ_iff]
@[ptime] theorem PDec.bexLE {p : α → ℕ → Prop} (hn : PTime e n) (hp : PDec (ext e fun _ => ℕ) fun x => p x.1 x.2) :
    PDec e fun a => ∃ i ≤ n a, p a i := (PDec.bexLT hn.succ hp).congr fun _ => by simp only [Nat.lt_succ_iff]

/-! ## Integers -/

@[ptime] theorem PTime.absInt (hx : PTime e x) : PTime e fun a => |x a| :=
  hx.natAbs.natCastInt.congr fun _ => (Int.natCast_natAbs _).symm
@[ptime] theorem PTime.maxInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => max (x a) (y a) :=
  (PTime.ite (.leInt hx hy) hy hx).congr fun _ => max_def ..
@[ptime] theorem PTime.minInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => min (x a) (y a) :=
  (PTime.ite (.leInt hx hy) hx hy).congr fun _ => min_def ..
@[ptime] theorem PTime.powConstInt (hx : PTime e x) (k : ℕ) : PTime e fun a => x a ^ k := by
  induction k with
  | zero => exact (PTime.const 1).congr fun _ => pow_zero _
  | succ k ih => exact (ih.mulInt hx).congr fun _ => pow_succ ..
@[ptime] theorem PDec.dvdInt (hx : PTime e x) (hy : PTime e y) : PDec e fun a => x a ∣ y a :=
  (PDec.dvdNat hx.natAbs hy.natAbs).congr fun _ => Int.natAbs_dvd_natAbs.symm

/-- A quotient of integers in terms of a quotient of natural numbers. -/
theorem ediv_eq_natAbs_div (x y : ℤ) : x / y =
    if 0 ≤ (x - x % y) * y then (((x - x % y).natAbs / y.natAbs : ℕ) : ℤ) else -(((x - x % y).natAbs / y.natAbs : ℕ) : ℤ) := by
  obtain rfl | hy := eq_or_ne y 0
  · simp
  have pos : 0 < y * y := mul_self_pos.2 hy
  rw [show x - x % y = y * (x / y) by rw [Int.emod_def]; ring, Int.natAbs_mul,
    Nat.mul_div_cancel_left _ (Int.natAbs_pos.2 hy)]
  generalize x / y = q
  split_ifs with h
  · have : 0 ≤ q := by by_contra! neg; nlinarith
    omega
  · have : q < 0 := by by_contra! nonneg; exact h (by nlinarith)
    omega

@[ptime] theorem PTime.edivInt (hx : PTime e x) (hy : PTime e y) : PTime e fun a => x a / y a :=
  PTime.congr (by ptime) fun a => ediv_eq_natAbs_div (x a) (y a)
@[ptime] theorem PTime.listSumInt {l : α → List ℤ} (hl : PTime e l) : PTime e fun a => (l a).sum := by
  refine .of_sub (m := fun a => ((l a).map fun z => z.toNat).sum) (n := fun a => ((l a).map fun z => (-z).toNat).sum)
    (by ptime) (by ptime) fun a => ?_
  induction l a with
  | nil => rfl
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
@[ptime] theorem PTime.sumInt {f : ∀ a, ι a → ℤ} (hs : PTime e s) (hf : PTime (ext e ι) fun p => f p.1 p.2) :
    PTime e fun a => ∑ i ∈ s a, f a i := (hs.sorted.map hf).listSumInt.congr fun _ => (sum_map_sorted ..).symm

/-! ## The types `Fin n` -/

variable {i j : ∀ a, Fin (n a)}

@[ptime] theorem PTime.finRev (hn : PTime e n) (hi : PTime e i) : PTime e fun a => (i a).rev :=
  PTime.subNat hn (PTime.succ hi)
theorem PTime.finAdd (hn : PTime e n) (hi : PTime e i) (hj : PTime e j) : PTime e fun a => i a + j a :=
  (PTime.addNat hi hj).modNat hn
theorem PTime.finSub (hn : PTime e n) (hi : PTime e i) (hj : PTime e j) : PTime e fun a => i a - j a :=
  ((PTime.subNat hn hj).addNat hi).modNat hn
@[ptime] theorem PTime.finOfNat [∀ a, NeZero (n a)] (hn : PTime e n) (hm : PTime e m) :
    PTime e fun a => Fin.ofNat (n a) (m a) := hm.modNat hn
@[ptime] theorem PTime.finDivNat {k : ∀ a, Fin (m a * n a)} (hn : PTime e n) (hk : PTime e k) :
    PTime e fun a => (k a).divNat := PTime.divNat hk hn
@[ptime] theorem PTime.finModNat {k : ∀ a, Fin (m a * n a)} (hn : PTime e n) (hk : PTime e k) :
    PTime e fun a => (k a).modNat := PTime.modNat hk hn

end Complexity
