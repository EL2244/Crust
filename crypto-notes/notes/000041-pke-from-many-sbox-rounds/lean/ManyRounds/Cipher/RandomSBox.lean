import ManyRounds.Cipher.Invertible

/-! # A random S-box spreads what it is given

Everything here comes from one symmetry: the entries of a random S-box that have not been read can be exchanged. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u : ℕ}

namespace SBox
variable {K : BinaryField u} {T : Finset (Word K)} {σ : Word K}

/-- The function f looks only at the entries in T. -/
def Reads {α : Type} (T : Finset (Word K)) (f : SBox K → α) : Prop :=
  ∀ S S' : SBox K, (∀ σ ∈ T, S.1 σ = S'.1 σ) → f S = f S'

/-- An unread entry can be replaced by the average over all unread entries. -/
theorem ex_unread {f : SBox K → ℝ} (reads : Reads T f) (g : Word K → ℝ) (unread : σ ∉ insert 0 T) :
    #(insert 0 T)ᶜ * (unif (SBox K)).ex (fun S => f S * g (S.1 σ)) =
      (unif (SBox K)).ex fun S => f S * ∑ τ ∈ (insert 0 T)ᶜ, g (S.1 τ) := by
  simp only [mul_sum]
  rw [Law.ex_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun τ hτ => ?_
  have fixed (a) (ha : a ∈ insert 0 T) : Equiv.swap σ τ a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun h => unread (h ▸ ha)) fun h => mem_compl.1 hτ (h ▸ ha)
  let exchange (S : SBox K) : SBox K :=
    ⟨(Equiv.swap σ τ).trans S.1, (congrArg S.1 (fixed 0 (mem_insert_self _ _))).trans S.2⟩
  have twice : Involutive exchange := fun S => Subtype.ext (Equiv.ext fun a => congrArg S.1 (Equiv.swap_apply_self σ τ a))
  refine (congrArg (·.ex fun S => f S * g (S.1 σ)) (law_bijective twice.bijective)).symm.trans ?_
  refine congrArg (unif (SBox K)).ex (funext fun S => ?_)
  show f (exchange S) * g (S.1 (Equiv.swap σ τ σ)) = _
  rw [reads (exchange S) S fun a ha => congrArg S.1 (fixed a (mem_insert_of_mem ha)), Equiv.swap_apply_left]

theorem card_unread (few : 2 * (#T + 1) ≤ 4 ^ u) : (4 : ℝ) ^ u ≤ 2 * #(insert 0 T)ᶜ := by
  have words : Fintype.card (Word K) = 4 ^ u := by
    rw [Fintype.card_fun, K.card, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]; rfl
  have : 4 ^ u ≤ 2 * #(insert 0 T)ᶜ := by
    have := card_insert_le 0 T
    rw [card_compl, words]
    omega
  exact_mod_cast this

/-- Whatever we know of up to half of the entries, one more is nearly uniform. -/
theorem pr_and_mem {E : SBox K → Prop} (reads : Reads T E) (unread : σ ∉ insert 0 T) (few : 2 * (#T + 1) ≤ 4 ^ u)
    (A : Finset (Word K)) :
    (unif (SBox K)).pr (fun S => E S ∧ S.1 σ ∈ A) ≤ (unif (SBox K)).pr E * (2 * #A / 4 ^ u) := by
  have average := ex_unread (f := fun S => if E S then 1 else 0) (fun S S' h => by simp only [reads S S' h])
    (fun y => if y ∈ A then 1 else 0) unread
  have joint : (unif (SBox K)).pr (fun S => E S ∧ S.1 σ ∈ A) =
      (unif (SBox K)).ex fun S => (if E S then 1 else 0) * if S.1 σ ∈ A then 1 else 0 := by
    rw [Law.pr_eq]
    exact congrArg _ (funext fun S => by by_cases h : E S <;> simp [h])
  have bound : #(insert 0 T)ᶜ * (unif (SBox K)).pr (fun S => E S ∧ S.1 σ ∈ A) ≤ #A * (unif (SBox K)).pr E := by
    rw [joint, average, Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun S => ?_
    rw [mul_comm, sum_boole]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by split <;> norm_num)
    exact card_le_card_of_injOn S.1 (fun a ha => (mem_filter.1 ha).2) fun _ _ _ _ h => S.1.injective h
  have := mul_le_mul_of_nonneg_right (card_unread few) ((unif (SBox K)).pr_nonneg fun S => E S ∧ S.1 σ ∈ A)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- On up to half of the nonzero inputs, the values of a random S-box are as good as independent, up to a factor 2 each. -/
theorem pr_forall_mem (K : BinaryField u) (T : Finset (Word K)) (nonzero : 0 ∉ T) (few : 2 * #T ≤ 4 ^ u)
    (A : Word K → Finset (Word K)) :
    (unif (SBox K)).pr (fun S => ∀ σ ∈ T, S.1 σ ∈ A σ) ≤ ∏ σ ∈ T, (2 * #(A σ) / 4 ^ u : ℝ) := by
  induction T using Finset.induction_on with
  | empty => exact (Law.pr_le_one _ _).trans_eq prod_empty.symm
  | insert σ T new ih =>
    rw [card_insert_of_notMem new] at few
    rw [mem_insert, not_or] at nonzero
    have step := pr_and_mem (E := fun S => ∀ σ ∈ T, S.1 σ ∈ A σ) (σ := σ)
      (fun S S' h => propext (forall₂_congr fun σ hσ => by rw [h σ hσ]))
      (by rw [mem_insert, not_or]; exact ⟨Ne.symm nonzero.1, new⟩) few (A σ)
    rw [prod_insert new, mul_comm]
    refine le_trans (Law.pr_mono _ fun S h => ?_) (step.trans
      (mul_le_mul_of_nonneg_right (ih nonzero.2 (by omega)) (by positivity)))
    exact ⟨fun τ hτ => h τ (mem_insert_of_mem hτ), h σ (mem_insert_self _ _)⟩

/-- Two entries are almost uncorrelated. -/
theorem abs_correlation_le (four : 4 ≤ 4 ^ u) {g : Word K → ℝ} (bounded : ∀ y, |g y| = 1) (balanced : ∑ y, g y = 0)
    {σ τ : Word K} (ne : σ ≠ τ) : |(unif (SBox K)).ex fun S => g (S.1 τ) * g (S.1 σ)| ≤ 4 / 4 ^ u := by
  have main {σ τ : Word K} (ne : σ ≠ τ) (nonzero : σ ≠ 0) :
      |(unif (SBox K)).ex fun S => g (S.1 τ) * g (S.1 σ)| ≤ 4 / 4 ^ u := by
    have average := ex_unread (T := {τ}) (σ := σ) (f := fun S => g (S.1 τ))
      (fun S S' h => congrArg g (h τ (mem_singleton_self τ))) g (by simp [ne, nonzero])
    have rest (S : SBox K) : |g (S.1 τ) * ∑ a ∈ ({0, τ} : Finset (Word K))ᶜ, g (S.1 a) - 0| ≤ 2 := by
      have total := (sum_add_sum_compl {0, τ} fun a => g (S.1 a)).trans ((Equiv.sum_comp S.1 g).trans balanced)
      rw [sub_zero, abs_mul, bounded, one_mul, eq_neg_of_add_eq_zero_right total, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [bounded, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_two
    have bound := (unif (SBox K)).abs_ex_sub_const_le rest
    rw [sub_zero, ← average, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at bound
    have := mul_le_mul_of_nonneg_right (card_unread (T := {τ}) (by rwa [card_singleton]))
      (abs_nonneg ((unif (SBox K)).ex fun S => g (S.1 τ) * g (S.1 σ)))
    rw [le_div_iff₀ (by positivity)]
    linarith
  by_cases zero : σ = 0
  · simpa only [mul_comm] using main ne.symm (zero ▸ ne.symm)
  · exact main ne zero

variable {α : Type} (X : Finset α) (input : α → Word K) (A : α → Finset (Word K)) {m k : ℕ}

/-- The moments of the number of items a whose input is mapped into a small set `A a`. In a product of k items, each one
either repeats an entry that has been read, or reads a new one. -/
theorem moment_le (small : ∀ a, #(A a) ≤ 2 ^ u) (spread : ∀ σ, #(X.filter fun a => input a = σ) ≤ m)
    (few : 2 * k ≤ 4 ^ u) (n : ℕ) : ∀ (T : Finset (Word K)) (E : SBox K → Prop), Reads T E → #T + n ≤ k →
    (unif (SBox K)).ex (fun S => if E S then (#(X.filter fun a => S.1 (input a) ∈ A a) : ℝ) ^ n else 0) ≤
      (unif (SBox K)).pr E * (k * m + 2 * #X / 2 ^ u) ^ n := by
  induction n with
  | zero => exact fun T E _ _ => by simp only [pow_zero, mul_one]; exact (Law.pr_eq _ _).ge
  | succ n ih =>
    intro T E reads room
    have nonneg := (unif (SBox K)).pr_nonneg E
    have one (a : α) : (unif (SBox K)).pr (fun S => E S ∧ S.1 (input a) ∈ A a) ≤
        (unif (SBox K)).pr E * ((if input a ∈ insert 0 T then 1 else 0) + 2 / 2 ^ u) := by
      split
      · exact (Law.pr_mono _ fun _ h => h.1).trans
          (le_mul_of_one_le_right nonneg (le_add_of_nonneg_right (by positivity)))
      · next unread =>
        refine (pr_and_mem reads unread (by omega) _).trans (mul_le_mul_of_nonneg_left ?_ nonneg)
        have : (#(A a) : ℝ) ≤ 2 ^ u := by exact_mod_cast small a
        rw [zero_add, div_le_div_iff₀ (by positivity) (by positivity), show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
          mul_assoc]
        gcongr
    have repeated : #(X.filter fun a => input a ∈ insert 0 T) ≤ k * m := by
      refine (card_le_card fun a ha => ?_).trans ((card_biUnion_le_card_mul (insert 0 T) _ m fun σ _ => spread σ).trans
        (Nat.mul_le_mul_right m ((card_insert_le 0 T).trans (by omega))))
      exact mem_biUnion.2 ⟨_, (mem_filter.1 ha).2, mem_filter.2 ⟨(mem_filter.1 ha).1, rfl⟩⟩
    have all : ∑ a ∈ X, (unif (SBox K)).pr (fun S => E S ∧ S.1 (input a) ∈ A a) ≤
        (unif (SBox K)).pr E * (k * m + 2 * #X / 2 ^ u) := by
      refine (sum_le_sum fun a _ => one a).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast repeated) (le_of_eq (by ring))) nonneg
    have next (a : α) := ih (insert (input a) T) (fun S => E S ∧ S.1 (input a) ∈ A a)
      (fun S S' h => by simp only [reads S S' fun σ hσ => h σ (mem_insert_of_mem hσ), h _ (mem_insert_self _ _)])
      (by have := card_insert_le (input a) T; omega)
    refine le_trans (le_of_eq ?_) ((sum_le_sum (s := X) fun a _ => next a).trans ?_)
    · rw [← Law.ex_sum]
      refine congrArg _ (funext fun S => ?_)
      by_cases h : E S
      · simp only [h, true_and, ite_true]
        rw [← sum_filter, sum_const, nsmul_eq_mul, pow_succ']
      · simp [h]
    · rw [← sum_mul, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right all (by positivity)

theorem pr_many_hits (small : ∀ a, #(A a) ≤ 2 ^ u) (spread : ∀ σ, #(X.filter fun a => input a = σ) ≤ m)
    (few : 2 * k ≤ 4 ^ u) :
    (unif (SBox K)).pr (fun S => (2 * (k * m + 2 * #X / 2 ^ u) : ℝ) < #(X.filter fun a => S.1 (input a) ∈ A a)) ≤
      1 / 2 ^ k := by
  have moment := moment_le X input A small spread few k ∅ (fun _ => True) (fun _ _ _ => rfl) (by simp)
  obtain rfl | some := X.eq_empty_or_nonempty
  · rw [Law.pr_eq]
    refine Law.ex_le_const _ fun S => ?_
    rw [ite_eq_right (by rw [filter_empty, card_empty, not_lt, Nat.cast_zero]; positivity)]
    positivity
  have := card_pos.2 some
  have pos : (0 : ℝ) < k * m + 2 * #X / 2 ^ u := by positivity
  generalize (k * m + 2 * #X / 2 ^ u : ℝ) = μ at *
  simp only [ite_true] at moment
  have markov := (unif (SBox K)).pr_ge_le (φ := fun S => (#(X.filter fun a => S.1 (input a) ∈ A a) : ℝ) ^ k)
    (fun _ => by positivity) (c := (2 * μ) ^ k) (by positivity)
  refine le_trans (Law.pr_mono _ fun S h => pow_le_pow_left₀ (by positivity) h.le k) (markov.trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (moment.trans (mul_le_of_le_one_left (by positivity) (Law.pr_le_one _ _)))
    (by positivity)

end SBox

/-- If at most m of the states share an input at the cell γ, then after a round not many more share a value in a half
that comes from the column of γ. -/
theorem Design.round_spreads (C : Design D u) {α : Type} (X : Finset α) (x : α → State D C.K) {j m k : ℕ} {γ β : Cell D}
    {s : Fin 2} (feeds : C.column j γ = β s) (spread : ∀ σ, #(X.filter fun a => x a γ = σ) ≤ m) (few : 2 * k ≤ 4 ^ u) :
    (unif (Layer D C.K)).pr (fun S => ∃ v, (2 * (k * m + 2 * #X / 2 ^ u) : ℝ) <
      #(X.filter fun a => C.round j S (x a) β s = v)) ≤ 2 ^ u / 2 ^ k := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ k) fun v => ?_).trans
    (by rw [C.K.card, mul_one_div]; push_cast; exact le_rfl)
  -- Fix the S-boxes of the other cells.
  refine (isPart_update (K := fun _ : Cell D => SBox C.K) γ).pr_le fun S => ?_
  let M := C.matrix j (β s) s (β (s + 1))
  let rest (a : α) := ∑ δ ∈ (univ.filter fun δ => C.column j δ = β s).erase γ, M (δ 0) * (S δ).1 (x a δ) s
  have value (S' : SBox C.K) (a : α) : C.round j (update S γ S') (x a) β s = M (γ 0) * S'.1 (x a γ) s + rest a := by
    unfold Design.round Design.mix
    rw [← add_sum_erase _ _ (mem_filter.2 ⟨mem_univ γ, feeds⟩)]
    simp only [substitute, update_self]
    exact congrArg _ (sum_congr rfl fun δ hδ => by rw [update_of_ne (ne_of_mem_erase hδ)])
  have small (a : α) : #(univ.filter fun y : Word C.K => M (γ 0) * y s + rest a = v) ≤ 2 ^ u := by
    rw [← C.K.card, ← card_univ]
    refine card_le_card_of_injOn (· (s + 1)) (fun _ _ => mem_univ _) fun y hy y' hy' h => halves_ext s ?_ h
    exact mul_left_cancel₀ ((C.suitable j (β s) s).entry_ne_zero _ _)
      (add_right_cancel ((mem_filter.1 hy).2.trans (mem_filter.1 hy').2.symm))
  simpa only [value, mem_filter, mem_univ, true_and] using SBox.pr_many_hits X (x · γ) _ small spread few

end ManyRounds
