import RamSpace.Algorithm
import Shared.Algebra.MvPolynomial.FiniteField

/-!
# The procedures are correct, and their stack is small

This is Proposition 5.2 together with the count of Lemma 6.2 and Table 1. Each lemma says what a procedure does, for all
contents of the registers, and how many bits it adds to the stack of the procedures that it calls. They form a chain

  `State` of earlier epochs → `Cell` → `Weight` → `Evaluate` → `Add` → `State` of this epoch,

and `state_returns` goes through it once for each epoch.
-/

namespace RamSpace

open Finset Proc

variable {F : Type} [Field F] {w a b : ℕ}

/-- **Lemma 5.1.** A pad `u` cancels from every polynomial of low degree. In characteristic two the sign disappears. -/
theorem sum_over_pads [Fintype F] [DecidableEq F] {P : Register F b w → Register F b w} {d : ℕ}
    (low : ∀ k ℓ, DegreeLE (fun X => P X k ℓ) d) (large : d + 2 ≤ Fintype.card F) (u Y : Register F b w) :
    ∑ c ∈ univ.erase (0 : F), P (c • u + Y) = -P Y := by
  have all : ∑ c : F, P (c • u + Y) = 0 := by
    funext k ℓ
    have line : HasDegreeLE (fun c : Unit → F => P (c () • u + Y) k ℓ) (d * 1) :=
      (low k ℓ).comp fun i => ((HasDegreeLEIn.coord ()).mul_const (u i.1 i.2)).add (.const (Y i.1 i.2))
    rw [Finset.sum_apply, Finset.sum_apply, ← (Equiv.funUnique Unit F).sum_comp]
    exact line.sum_eq_zero (by rw [Fintype.card_unit]; omega)
  rw [sum_erase_eq_sub (mem_univ _), all, zero_smul, zero_add, zero_sub]

theorem wordOf_vectorOf [DecidableEq F] (s : Word w) : wordOf (vectorOf s : Fin w → F) = s := by
  ext ℓ hℓ
  simp [wordOf, vectorOf, hℓ]

theorem size_word_le (s : Word w) : size s ≤ w := size_le_of_count_le s le_rfl

/-! ## What a procedure may do -/

variable [DecidableEq F] [Numbered F] [Counted F] (M : Machine w)

/-- The procedure returns `r` and restores both registers, whatever they held. Its stack has at most `s` bits. -/
def Returns {β : Type} (p : Routine F a w β) (r : β) (s : ℕ) : Prop :=
  ∀ R, Runs (fun c => Add F M a c.1 c.2.1 c.2.2) p R r R s

/-- The procedure adds `f A` to `B` and restores `A`, whatever they held. Its stack has at most `s` bits. -/
def Adds (p : Routine F a w Unit) (f : Register F (a * a) w → Register F (a * a) w) (s : ℕ) : Prop :=
  ∀ A B, Runs (fun c => Add F M a c.1 c.2.1 c.2.2) p (A, B) () (A, B + f A) s

variable {M} {s e j L : ℕ}

theorem Adds.forEach {ι : Type} [Numbered ι] [Counted ι] [Fintype ι] {p : ι → Routine F a w Unit}
    {f : ι → Register F (a * a) w → Register F (a * a) w} {k : ℕ} (h : ∀ i, Adds M (p i) (f i) s) (bits : count ι ≤ 2 ^ k) :
    Adds M (forEach p) (fun A => ∑ i, f i A) (s + (k + 1)) := by
  intro A B
  have counter : size (count ι) ≤ k + 1 := natSize_le_succ bits
  refine (Runs.fold (s' := s) (fun _ => ()) (fun n => (A, B + ∑ i ∈ range n, entry (fun i => f (nth i) A) i))
    (fun i => ?_) fun _ _ => by rw [size_unit]; omega).cast (by simp) ?_
  · exact (h (nth i) _ _).cast rfl (by rw [sum_range_succ, entry_val, add_assoc])
  · simp only [← Fin.sum_univ_eq_sum_range, entry_val, nth_bijective.sum_comp (f · A)]

/-! ## The chain -/

variable [Fintype F]

variable (F w a L) in
/-- The field is larger than the degree, and a scalar or the number of a step has `L` bits. -/
structure Parameters : Prop where
  pos : 0 < a
  degree : (a + 1) * (a * a) * w + 2 ≤ Fintype.card F
  scalars : count F ≤ 2 ^ L
  steps : a * (a * a) < 2 ^ L

variable (par : Parameters F w a L)
include par

omit [Field F] [DecidableEq F] in
theorem Parameters.size_le {n : ℕ} (h : n ≤ a) : size n ≤ L :=
  Nat.size_le.2 ((h.trans (Nat.le_mul_of_pos_right a (Nat.mul_pos par.pos par.pos))).trans_lt par.steps)

section Past

variable (he : e ≤ a) (past : ∀ i ≤ e * (a * a), Returns M (State F M a i) (M.state i) s)
include he past

theorem cell_returns (α : Word w) : Returns M (Cell F M a e α) (M.memory (e * (a * a)) α) (s + (L + 2 * w)) := fun R => by
  have counter : size (e * (a * a)) ≤ L := Nat.size_le.2 ((Nat.mul_le_mul_right _ he).trans_lt par.steps)
  refine Runs.fold (s' := s + w) (fun i => M.memory i α) (fun _ => R) (fun i => ?_) fun i _ => ?_
  · rw [M.memory_succ]
    exact (past (i + 1) i.2 R).keep (size_word_le _) .read
  · have := size_word_le (M.memory i α)
    omega

theorem weight_runs (j : ℕ) (g : Guess a w) (R : Register F (a * a) w × Register F (a * a) w) :
    Runs (fun c => Add F M a c.1 c.2.1 c.2.2) (Weight F M a e j g) R (weight M (e * (a * a)) (j * a) R.1 g a) R
      (s + (3 * L + 3 * w) + L + w) := by
  refine ((past _ le_rfl R).mono (by omega)).keep (size_word_le _) (Runs.read.keep (size_le_of_count_le _ par.scalars) ?_)
  refine Runs.fold (s' := s + (L + 2 * w) + w) (weight M _ _ R.1 g) (fun _ => R) (fun i => ?_) fun i _ => ?_
  · exact (cell_returns par he past _ R).keep (size_word_le _) .read
  · have := par.size_le le_rfl
    have := size_le_of_count_le (weight M (e * (a * a)) (j * a) R.1 g i) par.scalars
    omega

/-- **Lemma 6.1.** A paused evaluation keeps little more than one guess. -/
theorem evaluate_adds (j : ℕ) (σ : F) : Adds M (Evaluate F M a e j σ) (fun A => σ • extend M a (e * (a * a)) (j * a) A)
    (s + ((a + 5) * w + 5 * L + 1)) := fun A B => by
  have guesses := Adds.forEach (M := M) (ι := Guess a w) (k := w * (a + 1))
    (f := fun g A => σ • weight M (e * (a * a)) (j * a) A g a • blockOf M (j * a) g)
    (p := fun g => let! W ← Weight F M a e j g; update fun R => (R.1, R.2 + σ • W • blockOf M (j * a) g))
    (s := s + (3 * L + 3 * w) + L + w + L) (fun g A B => by
      refine (weight_runs par he past j g (A, B)).keep (size_le_of_count_le _ par.scalars) ?_
      exact .update) (pow_mul 2 w _).ge
  refine ((Runs.update.seq (guesses _ _)).cast rfl ?_).mono (le_of_eq (by ring))
  simp only [extend, smul_add, smul_sum, add_assoc]

end Past

/-- The recursion of Cook and Mertz, which keeps a few scalars and indices for each block. -/
theorem call_adds (he : e ≤ a)
    (evaluate : ∀ j (σ : F), Adds M (Evaluate F M a e j σ) (fun A => σ • extend M a (e * (a * a)) (j * a) A) s)
    (hj : j ≤ a) (σ : F) :
    Adds (a := a) M (call (e, j, σ)) (fun _ => σ • history M (e * (a * a)) (j * a)) (s + (j + 1) * (6 * L + 4)) := by
  have argument {j} (hj : j ≤ a) (σ : F) : size (e, j, σ) ≤ 5 * L + 2 := by
    have := size_pair_le e (j, σ); have := size_pair_le j σ
    have := par.size_le he; have := par.size_le hj; have := size_le_of_count_le σ par.scalars
    omega
  induction j generalizing σ with
  | zero =>
    have empty : history M (e * (a * a)) (0 * a) = (0 : Register F (a * a) w) := by funext k ℓ; simp [history]
    exact fun A B => (Runs.call (s' := 0) (c := (e, 0, σ)) (.read (f := fun _ => ())) (by have := argument hj σ; omega)).cast
      rfl (by rw [empty, smul_zero, add_zero])
  | succ j ih =>
    have hm : j * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
    set Y : Register F (a * a) w := history M (e * (a * a)) (j * a)
    set P : Register F (a * a) w → _ := extend M a (e * (a * a)) (j * a)
    -- By induction we can add any multiple of the shorter history `Y` to the first register.
    have first (ρ : F) (A B) : Runs (fun c => Add F M a c.1 c.2.1 c.2.2) (AddToFirst F a e j ρ) (A, B) () (A + ρ • Y, B)
      (s + (j + 1) * (6 * L + 4)) := Runs.update.seq ((ih (by omega) ρ B A).seq .update)
    -- So the round for `c` adds `-σ • P (c • A + Y)` to the second register.
    have rounds : Adds M (Add F M a e (j + 1) σ) (fun A => ∑ c : F, if c = 0 then 0 else -σ • P (c • A + Y))
        (s + (j + 1) * (6 * L + 4) + (L + 1)) := by
      rw [Add, ite_eq_right j.succ_ne_zero]
      refine Adds.forEach (ι := F) (fun c A B => ?_) par.scalars
      by_cases zero : c = 0 <;> simp only [zero, ite_true, ite_false]
      · exact Runs.read.cast rfl (by rw [add_zero])
      · exact (Runs.update.seq <| (first 1 _ _).seq <| ((evaluate j (-σ) _ _).mono (Nat.le_add_right ..)).seq <|
          (first (-1) _ _).seq .update).cast rfl (by simp [zero, P])
    -- In the sum the pad `A` cancels.
    have cancel (A) : (∑ c : F, if c = 0 then 0 else -σ • P (c • A + Y)) = σ • history M (e * (a * a)) ((j + 1) * a) :=
      calc _ = -σ • ∑ c ∈ univ.erase (0 : F), P (c • A + Y) := by rw [smul_sum, ← filter_ne', sum_filter]; simp only [ite_not]
        _ = σ • P Y := by rw [sum_over_pads (degree_extend M hm) par.degree, neg_smul_neg]
        _ = _ := by rw [Nat.succ_mul, ← extend_history M hm]
    refine fun A B => (Runs.call (c := (e, j + 1, σ)) (rounds A B) ?_).cast rfl (congrArg (A, B + ·) (cancel A))
    have := argument hj σ
    rw [Nat.succ_mul (j + 1)]
    omega

omit par [Fintype F] in
/-- One state is read off the padded history. -/
theorem state_returns_of_adds {k : ℕ} (hk : k < a * a)
    (add : ∀ σ : F, Adds (a := a) M (call (e, a, σ)) (fun _ => σ • history M (e * (a * a)) (a * a)) s)
    (scalars : count F ≤ 2 ^ L) :
    Returns M (State F M a (e * (a * a) + k + 1)) (M.state (e * (a * a) + k + 1)) (s + w + L * w) := by
  rintro ⟨A, B⟩
  have epoch : (e * (a * a) + k) / (a * a) = e := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have changed : wordOf (entry (B + (1 : F) • history M (e * (a * a)) (a * a)) k - entry B k) =
      M.state (e * (a * a) + k + 1) := by
    rw [← wordOf_vectorOf (F := F) (M.state _), ← entry_history M hk le_rfl]
    simp [entry, hk]
  simp only [State, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, epoch, Nat.mul_add_mod_of_lt hk, ← changed]
  exact (Runs.read.keep (size_le_of_count_le _ ((Nat.pow_le_pow_left scalars w).trans (pow_mul 2 L w).ge)) <|
    ((add 1 A B).mono (Nat.le_add_right ..)).seq <| Runs.read.keep (size_word_le _) <|
    (add (-1) _ _).seq .read).cast rfl (by simp)

variable (w a L) in
/-- What a paused replay keeps on the stack. -/
def bookmark : ℕ :=
  ((a + 5) * w + 5 * L + 1) -- one guess
    + (a + 1) * (6 * L + 4) -- a few scalars for each block
    + (w + L * w)           -- one word of the pad

/-- **Proposition 5.2 and Lemma 6.2.** A replay in the first `e` epochs returns the state and restores the registers. Its stack
holds at most one bookmark for each epoch. -/
theorem state_returns (he : e ≤ a) : ∀ i ≤ e * (a * a), Returns M (State F M a i) (M.state i) (e * bookmark w a L) := by
  induction e with
  | zero =>
    intro i hi R
    obtain rfl : i = 0 := by omega
    exact .read
  | succ e ih =>
    have he : e ≤ a := by omega
    intro i hi R
    rw [Nat.succ_mul] at hi ⊢
    rcases le_or_gt i (e * (a * a)) with earlier | now
    · exact (ih he i earlier R).mono (Nat.le_add_right ..)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt now
      have add := call_adds par he (evaluate_adds par he (ih he)) le_rfl
      refine (state_returns_of_adds (by omega) add par.scalars R).mono ?_
      generalize e * bookmark w a L = below
      unfold bookmark
      omega

end RamSpace
