import ShiftConjugacy.Obstruction.Necklaces
import ShiftConjugacy.ObstructionGroup
/-!
# Sign and gyration numbers

A *reading* spells each periodic point as a sequence over an ordered alphabet. This picks a base point on each orbit,
and puts the orbits in order. Between two readings, the gyration number adds up how far the base points move, and the
sign counts the pairs of orbits that change places. Both are additive.

For a conjugacy h, the two readings of a point x are the edges of x and the edges of h(x). When h is an automorphism,
these are the sign and gyration numbers of Boyle and Krieger.

Throughout, `P` is a finite set of points of least period `j`, and `f`, `g` and `h` are readings.
-/
namespace ShiftConjugacy.SignGyration
open Finset SymbolicDynamics.FullShift
variable {E F L M : Type} [LinearOrder L] [AddCommGroup M]

/-- The base points for the reading `f`, one on each orbit. -/
def bases (j : ℕ) (P : Finset (ℤ → E)) (f : (ℤ → E) → ℤ → L) : Finset (ℤ → E) := P.filter fun x => start j (f x) = 0

/-- The gyration number: the sum, over the orbits, of the distance from the base point for `f` to that for `g`. -/
def gyration (j : ℕ) (P : Finset (ℤ → E)) (f g : (ℤ → E) → ℤ → L) : ZMod j :=
  ∑ x ∈ bases j P f, (start j (g x) : ZMod j)

/-- The sign number. Each pair of orbits that change places contributes `w`, which will have order 2. So the sum is `w`
if the orbits undergo an odd permutation, and 0 otherwise. -/
def sign (j : ℕ) (P : Finset (ℤ → E)) (f g : (ℤ → E) → ℤ → L) (w : M) : M :=
  ∑ x ∈ bases j P f, ∑ y ∈ bases j P f,
    if necklace j (f x) < necklace j (f y) ∧ necklace j (g y) < necklace j (g x) then w else 0

/-- **The sign-gyration number modulo k** of Kim, Roush and Wagoner: the gyration number of the orbits of length k, plus
half a turn for each odd permutation of the orbits of length k/2, k/4, …. The compatibility condition of Boyle and
Krieger says that it is 0. Here `P j` is the set of points of least period `j`. -/
noncomputable def signGyration (k : ℕ) (P : ℕ → Finset (ℤ → E)) (f g : (ℤ → E) → ℤ → L) : ZMod k :=
  gyration k (P k) f g + ∑ j ∈ range (k / 2 + 1), sign j (P j) f g (halfTurns j k)

/-- `P` is a union of orbits of length `j`, and `f` is a reading of it. -/
structure Reads (j : ℕ) (P : Finset (ℤ → E)) (f : (ℤ → E) → ℤ → L) : Prop where
  period : ∀ {x}, x ∈ P → Period x j
  closed : ∀ {x}, x ∈ P → ∀ i, shift i x ∈ P
  map_shift : ∀ i x, f (shift i x) = shift i (f x)
  inj : ∀ {x y}, x ∈ P → y ∈ P → f x = f y → x = y

/-- The base point of the orbit of `x`. -/
def base (j : ℕ) (f : (ℤ → E) → ℤ → L) (x : ℤ → E) : ℤ → E := shift (start j (f x)) x

variable {j k : ℕ} {P : Finset (ℤ → E)} {f g h : (ℤ → E) → ℤ → L} {x y : ℤ → E} {w : M}

theorem mem_bases : x ∈ bases j P f ↔ x ∈ P ∧ start j (f x) = 0 := mem_filter

theorem mem_of_mem_bases (hx : x ∈ bases j P f) : x ∈ P := (mem_bases.1 hx).1

theorem base_of_mem (hx : x ∈ bases j P f) : base j f x = x := by simp [base, (mem_bases.1 hx).2]

theorem halfTurns_eq_zero (h : k < 2 * j) : halfTurns j k = 0 := ite_eq_right fun ⟨i, e⟩ => by
  have := Nat.le_mul_of_pos_left (2 * j) (Nat.two_pow_pos i)
  rw [pow_succ, mul_assoc] at e
  omega

theorem map_sign {M' : Type} [AddCommGroup M'] (φ : M →+ M') : φ (sign j P f g w) = sign j P f g (φ w) := by
  rw [sign, map_sum]
  refine sum_congr rfl fun x _ => (map_sum ..).trans (sum_congr rfl fun y _ => ?_)
  split_ifs
  exacts [rfl, map_zero φ]

/-- It takes two orbits to make an odd permutation. -/
theorem sign_eq_zero (h : 2 ≤ #(bases j P f) → w = 0) : sign j P f g w = 0 :=
  sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right_iff.2 fun lt =>
    h (one_lt_card.2 ⟨x, hx, y, hy, by rintro rfl; exact lt_irrefl _ lt.1⟩)

/-! ## One base point on each orbit -/

namespace Reads
variable (hf : Reads j P f)
include hf

omit [LinearOrder L] in
theorem period_apply (hx : x ∈ P) : Period (f x) j :=
  (period_congr fun i => by rw [← hf.map_shift]; exact ⟨hf.inj (hf.closed hx i) hx, congrArg f⟩).2 (hf.period hx)

theorem necklace_shift (hx : x ∈ P) (i : ℤ) : necklace j (f (shift i x)) = necklace j (f x) := by
  rw [hf.map_shift, (hf.period_apply hx).necklace_shift]

theorem start_shift (hx : x ∈ P) (i : ℤ) : (start j (f (shift i x)) : ZMod j) = start j (f x) - i := by
  rw [hf.map_shift, (hf.period_apply hx).start_shift]

theorem base_mem (hx : x ∈ P) : base j f x ∈ bases j P f :=
  mem_bases.2 ⟨hf.closed hx _, by rw [base, hf.map_shift, (hf.period_apply hx).start_shift_eq_zero, Int.cast_natCast]⟩

theorem base_eq (hx : x ∈ P) (hy : y ∈ P) (e : necklace j (f x) = necklace j (f y)) : base j f x = base j f y :=
  hf.inj (hf.closed hx _) (hf.closed hy _) (by
    rw [base, base, hf.map_shift, hf.map_shift]; exact (hf.period_apply hx).shift_start_eq (hf.period_apply hy) e)

theorem base_shift (hx : x ∈ bases j P f) (i : ℤ) : base j f (shift i x) = x :=
  have hP := mem_of_mem_bases hx
  (hf.base_eq (hf.closed hP i) hP (hf.necklace_shift hP i)).trans (base_of_mem hx)

/-- The necklace determines the orbit. -/
theorem necklace_eq_iff (hx : x ∈ P) (hy : y ∈ P) : necklace j (f x) = necklace j (f y) ↔ ∃ i, y = shift i x := by
  refine ⟨fun e => ⟨start j (f x) + -start j (f y), ?_⟩, fun ⟨i, e⟩ => by rw [e, hf.necklace_shift hx]⟩
  simpa [base, ← shift_add] using congrArg (shift (-start j (f y) : ℤ)) (hf.base_eq hx hy e).symm

/-- Different base points lie on different orbits, in any reading. -/
theorem necklace_ne (hg : Reads j P g) (hx : x ∈ bases j P f) (hy : y ∈ bases j P f) (ne : x ≠ y) :
    necklace j (g x) ≠ necklace j (g y) := fun e => by
  obtain ⟨i, rfl⟩ := (hg.necklace_eq_iff (mem_of_mem_bases hx) (mem_of_mem_bases hy)).1 e
  exact ne ((hf.base_shift hx i).symm.trans (base_of_mem hy))

/-- A sum over the orbits may use the base points of any reading. -/
theorem sum_base (hg : Reads j P g) (φ : (ℤ → E) → M) : ∑ x ∈ bases j P f, φ (base j g x) = ∑ x ∈ bases j P g, φ x :=
  sum_nbij' (base j g) (base j f) (fun _ hx => hg.base_mem (mem_of_mem_bases hx))
    (fun _ hx => hf.base_mem (mem_of_mem_bases hx)) (fun _ hx => hf.base_shift hx _)
    (fun _ hx => hg.base_shift hx _) fun _ _ => rfl

/-- Each orbit has `j` points. -/
theorem card_eq : #P = j * #(bases j P f) := by
  rw [← card_range j, ← card_product, card_range]
  refine card_bij (fun x _ => (start j (f x), base j f x))
    (fun x hx => mem_product.2 ⟨mem_range.2 (start_spec (hf.period hx).pos _).1, hf.base_mem hx⟩)
    (fun x _ y _ e => ?_) ?_
  · obtain ⟨e, e'⟩ := Prod.mk.inj e
    rwa [base, base, e, shift_inj] at e'
  · rintro ⟨n, x⟩ hx
    obtain ⟨hn, hx⟩ := mem_product.1 hx
    have hP := mem_of_mem_bases hx
    refine ⟨shift (-n) x, hf.closed hP _, Prod.ext ?_ (hf.base_shift hx _)⟩
    refine ((hf.period_apply (hf.closed hP _)).start_eq_iff (mem_range.1 hn)).2 ?_
    rw [hf.start_shift hP, (mem_bases.1 hx).2]
    simp

/-- The same count for the points that have a shift-invariant property. -/
theorem card_filter (Q : (ℤ → E) → Prop) [DecidablePred Q] (hQ : ∀ x i, Q x → Q (shift i x)) :
    #(P.filter Q) = j * #((bases j P f).filter Q) := by
  have : Reads j (P.filter Q) f := ⟨fun hx => hf.period (mem_filter.1 hx).1,
    fun hx i => mem_filter.2 ⟨hf.closed (mem_filter.1 hx).1 i, hQ _ i (mem_filter.1 hx).2⟩, hf.map_shift,
    fun hx hy => hf.inj (mem_filter.1 hx).1 (mem_filter.1 hy).1⟩
  rw [this.card_eq, bases, bases, filter_comm]

/-! ## Additivity -/

theorem gyration_add (hg : Reads j P g) (hh : Reads j P h) :
    gyration j P f g + gyration j P g h = gyration j P f h := by
  rw [gyration, gyration, ← hf.sum_base hg, ← sum_add_distrib]
  exact sum_congr rfl fun x hx => by rw [base, hh.start_shift (mem_of_mem_bases hx)]; simp

end Reads

/-- A sum over ordered pairs vanishes if each pair cancels against its reverse. -/
theorem sum_pairs_eq_zero {α : Type} {s : Finset α} {t : α → α → M} (diag : ∀ x, t x x = 0)
    (cancel : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → t x y + t y x = 0) : ∑ x ∈ s, ∑ y ∈ s, t x y = 0 := by
  rw [← sum_product']
  refine sum_involution (fun p _ => p.swap) (fun p hp => ?_) (fun p _ h e => h ?_)
    (fun p hp => mem_product.2 (mem_product.1 hp).symm) fun _ _ => rfl
  · by_cases e : p.1 = p.2
    · simp [e, diag]
    · exact cancel _ (mem_product.1 hp).1 _ (mem_product.1 hp).2 e
  · rw [show p.2 = p.1 from congrArg Prod.fst e, diag]

/-- Of three orders on a pair, an even number of the three comparisons disagree. -/
theorem inversions_cancel {K : Type} [LinearOrder K] {a b a' b' a'' b'' : K} (hw : w + w = 0) (h : a ≠ b) (h' : a' ≠ b')
    (h'' : a'' ≠ b'') :
    (if a < b ∧ b' < a' then w else 0) + (if a' < b' ∧ b'' < a'' then w else 0) - (if a < b ∧ b'' < a'' then w else 0) +
    ((if b < a ∧ a' < b' then w else 0) + (if b' < a' ∧ a'' < b'' then w else 0) -
      if b < a ∧ a'' < b'' then w else 0) = 0 := by
  rcases lt_or_gt_of_ne h with h | h <;> rcases lt_or_gt_of_ne h' with h' | h' <;>
    rcases lt_or_gt_of_ne h'' with h'' | h'' <;> simp [h, h', h'', lt_asymm h, lt_asymm h', lt_asymm h'', hw]

/-- The sign is additive, because each pair of orbits changes places an even number of times on a round trip. -/
theorem Reads.sign_add (hf : Reads j P f) (hg : Reads j P g) (hh : Reads j P h) (hw : w + w = 0) :
    sign j P f g w + sign j P g h w = sign j P f h w := by
  have rebased : sign j P g h w = ∑ x ∈ bases j P f, ∑ y ∈ bases j P f,
      if necklace j (g x) < necklace j (g y) ∧ necklace j (h y) < necklace j (h x) then w else 0 := by
    simp only [sign, ← hf.sum_base hg]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [base, hg.necklace_shift, hh.necklace_shift, mem_of_mem_bases hx, mem_of_mem_bases hy]
  rw [rebased, ← sub_eq_zero]
  simp only [sign, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_pairs_eq_zero (fun x => by simp) fun x hx y hy ne => ?_
  convert inversions_cancel hw (hf.necklace_ne hf hx hy ne) (hf.necklace_ne hg hx hy ne) (hf.necklace_ne hh hx hy ne)

variable {P : ℕ → Finset (ℤ → E)}

/-- **The sign-gyration number is additive.** -/
theorem signGyration_add (hf : ∀ j, Reads j (P j) f) (hg : ∀ j, Reads j (P j) g) (hh : ∀ j, Reads j (P j) h) :
    signGyration k P f g + signGyration k P g h = signGyration k P f h := by
  rw [signGyration, signGyration, add_add_add_comm, (hf k).gyration_add (hg k) (hh k), ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun j _ => (hf j).sign_add (hg j) (hh j) (halfTurns_add_self j k))

/-! ## Changes that make no difference -/

/-- Nothing moves between two readings that put the words in the same order. -/
theorem signGyration_of_same_order (hf : ∀ j, Reads j (P j) f) (hg : ∀ j, Reads j (P j) g)
    (same : ∀ j, ∀ x ∈ P j, ∀ y ∈ P j, word j (f x) < word j (f y) ↔ word j (g x) < word j (g y)) :
    signGyration k P f g = 0 := by
  have starts {j x} (hx : x ∈ P j) : start j (g x) = start j (f x) := by
    simp only [start, ← (hf j).map_shift, ← (hg j).map_shift, same j _ ((hf j).closed hx _) _ ((hf j).closed hx _)]
  rw [signGyration, gyration, sum_eq_zero, sum_eq_zero, add_zero]
  · refine fun j _ => sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right ?_
    have hx := mem_of_mem_bases hx
    have hy := mem_of_mem_bases hy
    simp only [necklace, starts hx, starts hy, ← (hf j).map_shift, ← (hg j).map_shift,
      same j _ ((hf j).closed hx _) _ ((hf j).closed hy _)]
    exact fun h => lt_asymm h.1 h.2
  · intro x hx
    rw [starts (mem_of_mem_bases hx), (mem_bases.1 hx).2, Nat.cast_zero]

/-- The points may be renamed. -/
theorem signGyration_bijOn {Q : ℕ → Finset (ℤ → F)} {f' g' : (ℤ → F) → ℤ → L} (φ : (ℤ → E) → ℤ → F)
    (bij : ∀ j ≤ k, Set.BijOn φ (P j) (Q j)) (hf : ∀ j, ∀ x ∈ P j, f' (φ x) = f x)
    (hg : ∀ j, ∀ x ∈ P j, g' (φ x) = g x) : signGyration k P f g = signGyration k Q f' g' := by
  have same_sum {j} (hj : j ≤ k) (t : (ℤ → L) → (ℤ → L) → ZMod k) :
      ∑ x ∈ bases j (P j) f, t (f x) (g x) = ∑ x ∈ bases j (Q j) f', t (f' x) (g' x) := by
    rw [bases, bases, sum_filter, sum_filter]
    exact sum_nbij φ (fun _ hx => (bij j hj).1 hx) (bij j hj).2.1 (bij j hj).2.2 fun x hx => by
      rw [hf j x hx, hg j x hx]
  refine congrArg₂ _ (same_sum le_rfl fun _ y => start k y) (sum_congr rfl fun j hj => ?_)
  have hj : j ≤ k := by have := mem_range.1 hj; omega
  exact (sum_congr rfl fun x _ => same_sum hj fun a b =>
    if necklace j (f x) < necklace j a ∧ necklace j b < necklace j (g x) then halfTurns j k else 0).trans
    (same_sum hj fun a b => ∑ y ∈ bases j (Q j) f',
      if necklace j a < necklace j (f' y) ∧ necklace j (g' y) < necklace j b then halfTurns j k else 0)

end ShiftConjugacy.SignGyration
