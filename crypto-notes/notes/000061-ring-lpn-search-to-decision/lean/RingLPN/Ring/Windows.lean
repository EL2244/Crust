import RingLPN.Ring.Basic

/-!
# Information sets of cyclic codes (Lemma 7.2(a))

The ideals of the ring are the binary cyclic codes. In one of dimension `h`, any `h` cyclically consecutive coefficients (a
*window*) can be chosen freely, and they determine the others.

Take the least `h` for which a window determines the codeword. Then some codeword starts with `h - 1` zeros and a one,
and its rotations form a triangular system, which spans all windows.
-/

noncomputable section
namespace RingLPN
open Complexity Finset

variable {n : ℕ} [NeZero n]

/-- The `h` coefficients from position `p` onwards. -/
def R.window (h : ℕ) (p : ZMod n) (x : R n) : Fin h → F2 := fun i => x.coeff (p + i.val)

namespace Cyclic

/-- The dimension of an ideal over `F₂`. -/
def dim (I : Ideal (R n)) : ℕ := Module.finrank F2 I

theorem card_eq (I : Ideal (R n)) : Nat.card I = 2 ^ dim I := by
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, dim]

theorem dim_le (I : Ideal (R n)) : dim I ≤ n :=
  (I.restrictScalars F2).finrank_le.trans_eq (by simp [Module.finrank_eq_card_basis (AddMonoidAlgebra.basis (ZMod n) F2)])

theorem dim_mono {I J : Ideal (R n)} (le : J ≤ I) : dim J ≤ dim I :=
  Submodule.finrank_mono (s := J.restrictScalars F2) (t := I.restrictScalars F2) le

/-- Only the zero codeword starts with `h` zeros. -/
private def Determined (I : Ideal (R n)) (h : ℕ) : Prop := ∀ x ∈ I, (∀ i < h, x.coeff (i : ℕ) = 0) → x = 0

variable {I : Ideal (R n)} {h : ℕ} {x : R n}

/-- The rotations of a codeword that starts with `h` zeros and a one span all beginnings of length up to `h + 1`. -/
private theorem exists_beginning {y : R n} (mem : y ∈ I) (zeros : ∀ i < h, y.coeff (i : ℕ) = 0) (one : y.coeff h = 1)
    (v : ℕ → F2) : ∀ m ≤ h + 1, ∃ x ∈ I, ∀ i < m, x.coeff (i : ℕ) = v i
  | 0, _ => ⟨0, I.zero_mem, nofun⟩
  | m + 1, le => by
    obtain ⟨x, hx, agree⟩ := exists_beginning mem zeros one v m (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, h = m + d := ⟨h - m, by omega⟩
    refine ⟨x + ((v m - x.coeff m) • mono (-d : ZMod n)) * y, I.add_mem hx (I.mul_mem_left _ mem), fun i hi => ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      R.coeff_mono_mul, sub_neg_eq_add, ← Nat.cast_add]
    obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [zeros _ (by omega), agree i lt, mul_zero, add_zero]
    · rw [one]
      ring

private theorem exists_length (I : Ideal (R n)) :
    ∃ h, Determined I h ∧ ∀ v : ℕ → F2, ∃ x ∈ I, ∀ i < h, x.coeff (i : ℕ) = v i := by
  classical
  have all : ∃ h, Determined I h := ⟨n, fun x _ zeros => R.ext fun j => by simpa using zeros j.val j.val_lt⟩
  obtain ⟨h, determined, least⟩ : ∃ h, Determined I h ∧ ∀ m < h, ¬ Determined I m :=
    ⟨_, Nat.find_spec all, fun _ => Nat.find_min all⟩
  refine ⟨h, determined, fun v => ?_⟩
  obtain _ | h := h
  · exact ⟨0, I.zero_mem, nofun⟩
  obtain ⟨y, mem, zeros, nonzero⟩ : ∃ y ∈ I, (∀ i < h, y.coeff (i : ℕ) = 0) ∧ y ≠ 0 := by
    simpa [Determined] using least h h.lt_succ_self
  refine exists_beginning mem zeros ((F2.eq_zero_or_one _).resolve_left fun zero => nonzero ?_) v _ le_rfl
  exact determined y mem fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (zeros i) fun eq => eq ▸ zero

private theorem exists_bijective (I : Ideal (R n)) :
    ∃ h, ∀ p, Function.Bijective fun x : I => R.window h p x.val := by
  obtain ⟨h, determined, free⟩ := exists_length I
  refine ⟨h, fun p => ⟨fun x y eq => Subtype.ext (CharTwo.add_eq_zero.1 ?_), fun v => ?_⟩⟩
  · have zero := determined _ (I.mul_mem_left (mono (-p)) (I.add_mem x.2 y.2)) fun i hi => by
      rw [R.coeff_mono_mul, sub_neg_eq_add, add_comm (i : ZMod n), AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (congrArg (· + _) (congrFun eq ⟨i, hi⟩)).trans (CharTwo.add_self_eq_zero _)
    simpa [← mul_assoc, R.mono_mul_mono] using congrArg (mono p * ·) zero
  · obtain ⟨x, mem, agree⟩ := free fun i => if hi : i < h then v ⟨i, hi⟩ else 0
    exact ⟨⟨mono p * x, I.mul_mem_left _ mem⟩, funext fun i => by simpa [R.window] using agree i i.2⟩

/-- **Lemma 7.2(a).** In an ideal of dimension `h`, any `h` consecutive positions form an information set. -/
theorem window_bijective (I : Ideal (R n)) (p : ZMod n) : Function.Bijective fun x : I => R.window (dim I) p x.val := by
  obtain ⟨h, bijective⟩ := exists_bijective I
  have size : Nat.card I = 2 ^ h := (Nat.card_eq_of_bijective _ (bijective 0)).trans (by simp)
  obtain rfl := Nat.pow_right_injective le_rfl ((card_eq I).symm.trans size)
  exact bijective p

theorem eq_of_window_eq {y : R n} {p : ZMod n} (hx : x ∈ I) (hy : y ∈ I) (eq : x.window (dim I) p = y.window (dim I) p) :
    x = y := Subtype.mk.inj (@(window_bijective I p).1 ⟨x, hx⟩ ⟨y, hy⟩ eq)

/-! ## A window of a random codeword is uniform -/

theorem law_window {Ω : Type} [AddGroup Ω] [Finite Ω] (f : Ω → R n) (add : ∀ a b, f (a + b) = f a + f b)
    (onto : ∀ x ∈ I, ∃ a, f a = x) (p : ZMod n) : (law fun a => (f a).window (dim I) p) = unif _ := by
  refine law_of_surjective (.mk' (fun a => (f a).window (dim I) p) fun a b => congrArg _ (add a b)) fun v => ?_
  obtain ⟨x, rfl⟩ := (window_bijective I p).2 v
  exact (onto x x.2).imp fun _ eq => congrArg (R.window (dim I) p) eq

theorem law_window_mul (x : R n) (p : ZMod n) : (law fun a => (a * x).window (dim (Ideal.span {x})) p) = unif _ :=
  law_window (· * x) (fun _ _ => add_mul ..) (fun _ => Ideal.mem_span_singleton'.1) p

theorem pr_eq_zero_le {Ω : Type} [AddGroup Ω] [Finite Ω] (f : Ω → R n) (add : ∀ a b, f (a + b) = f a + f b)
    (onto : ∀ x ∈ I, ∃ a, f a = x) : (unif Ω).pr (f · = 0) ≤ 1 / 2 ^ dim I :=
  calc _ ≤ (unif Ω).pr fun a => (f a).window (dim I) 0 = 0 := Law.pr_mono _ fun _ eq => congrArg _ eq
    _ = _ := by simpa using pr_eq_of_unif (law_window f add onto 0) 0

/-! ## Averaging over the windows -/

theorem sum_windows (h : ℕ) (g : ZMod n → ℕ) : ∑ p : ZMod n, ∑ i : Fin h, g (p + i.val) = h * ∑ j, g j := by
  rw [sum_comm]
  exact (sum_congr rfl fun (i : Fin h) _ => Equiv.sum_comp (Equiv.addRight (i.val : ZMod n)) g).trans (by simp)

/-- Some window has no more than its share of the ones. -/
theorem exists_light_window {ι : Type} [Fintype ι] (h : ℕ) (x : ι → R n) :
    ∃ p, n * ∑ t, hammingNorm ((x t).window h p) ≤ h * ∑ t, (x t).weight := by
  refine (exists_le_of_sum_le univ_nonempty (le_of_eq ?_)).imp fun _ => And.right
  simp only [R.weight, hammingNorm, card_filter, sum_const, card_univ, ZMod.card, smul_eq_mul]
  rw [← mul_sum, sum_comm, mul_sum _ _ h]
  exact congrArg _ (sum_congr rfl fun t _ => sum_windows h fun j => if (x t).coeff j ≠ 0 then 1 else 0)

/-- Some window has at least its share of the set `G`. -/
theorem exists_full_window (h : ℕ) (G : Finset (ZMod n)) : ∃ p : ZMod n, h * #G ≤ n * #{i : Fin h | p + i.val ∈ G} := by
  refine (exists_le_of_sum_le univ_nonempty (le_of_eq ?_)).imp fun _ => And.right
  simp only [card_filter, sum_const, card_univ, ZMod.card, smul_eq_mul]
  rw [← mul_sum, sum_windows h fun j => if j ∈ G then 1 else 0]
  simp

/-- A nonzero codeword has a one in every window. -/
theorem le_dim_mul_weight (mem : x ∈ I) (nonzero : x ≠ 0) : n ≤ dim I * x.weight := by
  obtain ⟨p, light⟩ := exists_light_window (dim I) fun _ : Unit => x
  have pos : hammingNorm (x.window (dim I) p) ≠ 0 := fun zero =>
    nonzero (eq_of_window_eq mem I.zero_mem (hammingNorm_eq_zero.1 zero))
  exact (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero pos)).trans (by simpa using light)

end Cyclic
end RingLPN
