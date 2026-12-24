import KeysThatCompose.Statements.MissingCipher
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# The demands are consistent in an ideal model (Section 5)

This is the usual argument for generic groups, and it works for any finite group of keys. Beside each name that the
attacker has met we note a *term*, which says how the element of that name depends on the secrets. Two different terms
rarely have the same value, and as long as they do not, a new name is only a random string.

A query takes two steps: from a name to its element (`Unlikely.element`), and from another element to its name
(`Unlikely.name`). Each step adds at most one entry to the notes.
-/

noncomputable section
namespace KeysThatCompose
open Cryptography Finset
open Equiv (Perm)

namespace RandomNames
variable {G : Type} [Group G] {t m : ℕ}

/-! ## Terms -/

/-- The secret key, and the elements whose names are the `t` known plaintexts. -/
abbrev Secrets (G : Type) (t : ℕ) : Type := G × (Fin t → G)

/-- Start from a known plaintext or the identity, perhaps apply the secret key, and then apply a known key. -/
structure Term (G : Type) (t : ℕ) where
  plaintext : Option (Fin t)
  encrypted : Bool
  key : G

def Term.value (τ : Term G t) (s : Secrets G t) : G :=
  τ.key * (if τ.encrypted then s.1 else 1) * τ.plaintext.elim 1 s.2

variable [Fintype G]

theorem pr_unif_prod' {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (E : α × β → Prop) :
    (unif (α × β)).pr E = (unif β).ex fun b => (unif α).pr fun a => E (a, b) := by
  rw [unif_prod]
  exact Law.pr_prod' (unif α) (unif β) E

theorem pr_le_of_unique {E : G → Prop} (unique : ∀ a b, E a → E b → a = b) : (unif G).pr E ≤ 1 / Fintype.card G := by
  obtain ⟨a, only⟩ : ∃ a, ∀ b, E b → b = a := by
    by_cases some : ∃ a, E a
    exacts [some.imp fun a ha b hb => unique b a hb ha, ⟨1, fun b hb => (some ⟨b, hb⟩).elim⟩]
  exact (Law.pr_mono _ only).trans_eq (pr_unif_eq a)

/-- If only one of two terms depends on a plaintext, then at most one choice of that plaintext makes them coincide. -/
theorem Term.pr_coincide_of_plaintext {τ σ : Term G t} {i : Fin t} (uses : τ.plaintext = some i)
    (ignores : σ.plaintext ≠ some i) :
    ((unif (Secrets G t)).pr fun s => τ.value s = σ.value s) ≤ 1 / Fintype.card G := by
  rw [pr_unif_prod]
  refine Law.ex_le_const _ fun g => ?_
  rw [← pr_unif_comp (law_update (K := fun _ => G) i), pr_unif_prod]
  refine Law.ex_le_const _ fun y => pr_le_of_unique fun a b ha hb => ?_
  have same (c : G) : σ.value (g, Function.update y i c) = σ.value (g, y) := by
    obtain ⟨_ | j, _, _⟩ := σ
    exacts [rfl, by simp [value, show j ≠ i from fun h => ignores (congrArg some h)]]
  simpa [value, uses, -mul_ite] using (ha.trans (same a)).trans (hb.trans (same b)).symm

/-- Different terms rarely have the same value. -/
theorem Term.pr_coincide {τ σ : Term G t} (different : τ ≠ σ) :
    ((unif (Secrets G t)).pr fun s => τ.value s = σ.value s) ≤ 1 / Fintype.card G := by
  by_cases same : τ.plaintext = σ.plaintext
  · -- At most one secret key makes them coincide.
    rw [pr_unif_prod']
    refine Law.ex_le_const _ fun y => pr_le_of_unique fun g g' hg hg' => ?_
    obtain ⟨p, _ | _, c⟩ := τ <;> obtain ⟨_, _ | _, c'⟩ := σ <;> obtain rfl : p = _ := same <;>
      simp [value] at hg hg' different
    exacts [(different hg).elim, mul_left_cancel (hg.symm.trans hg'), mul_left_cancel (hg.trans hg'.symm),
      (different hg).elim]
  · rcases uses : τ.plaintext with _ | i
    · obtain ⟨i, uses'⟩ := Option.ne_none_iff_exists'.1 (uses ▸ Ne.symm same)
      exact (Law.pr_congr _ fun _ => eq_comm).trans_le (pr_coincide_of_plaintext uses' (uses' ▸ same))
    · exact pr_coincide_of_plaintext uses (uses ▸ Ne.symm same)

/-! ## Notes -/

/-- The names that the attacker has met, with a term for each. -/
structure Notes (G : Type) (t : ℕ) where
  names : Finset G
  term : G → Term G t

/-- An event depends on the names and on the secrets. -/
abbrev Event (G : Type) (t : ℕ) : Type := Perm G → Secrets G t → Prop

variable [DecidableEq G]

namespace Notes
variable (N : Notes G t) {E E' : Event G t}

def Correct : Event G t := fun name s => ∀ x ∈ N.names, name ((N.term x).value s) = x

def add (x : G) (τ : Term G t) : Notes G t := ⟨insert x N.names, Function.update N.term x τ⟩

/-- The probability that the notes are correct and `E` happens. It is scaled up by the number of ways in which the terms
could have been given distinct names, and so plays the part of a conditional probability. -/
def chance (E : Event G t) : ℝ :=
  (Fintype.card G).descFactorial #N.names * (unif (Perm G × Secrets G t)).pr fun p => N.Correct p.1 p.2 ∧ E p.1 p.2

/-- Names say nothing about the secrets. -/
theorem chance_le {F : Secrets G t → Prop} (h : ∀ name s, N.Correct name s → E name s → F s) :
    N.chance E ≤ (unif (Secrets G t)).pr F := by
  classical
  rw [chance, pr_unif_prod', ← Law.ex_const_mul, Law.pr_eq _ F]
  refine Law.ex_mono _ fun s => ?_
  by_cases possible : ∃ name, N.Correct name s ∧ E name s
  · obtain ⟨name, correct, happens⟩ := possible
    have distinct : Set.InjOn (fun x => (N.term x).value s) N.names := fun x hx y hy same =>
      (correct x hx).symm.trans ((congrArg name same).trans (correct y hy))
    have rare := pr_perm_forall_mem_eq N.names distinct (Set.injOn_id _)
    rw [ite_eq_left (h name s correct happens)]
    refine (mul_le_mul_of_nonneg_left ((Law.pr_mono _ fun _ => And.left).trans_eq rare) (Nat.cast_nonneg _)).trans ?_
    rw [mul_one_div]
    exact div_self_le_one _
  · rw [Law.pr_eq_zero _ (not_exists.1 possible), mul_zero]
    positivity

theorem chance_mono (h : ∀ name s, N.Correct name s → E name s → E' name s) : N.chance E ≤ N.chance E' :=
  mul_le_mul_of_nonneg_left (Law.pr_mono _ fun _ hp => ⟨hp.1, h _ _ hp.1 hp.2⟩) (Nat.cast_nonneg _)

theorem chance_le_sum (F : G → Event G t) (h : ∀ name s, E name s → ∃ x, F x name s) :
    N.chance E ≤ ∑ x, N.chance (F x) := by
  simp only [chance, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (le_trans (Law.pr_mono _ fun _ hp => (h _ _ hp.2).imp fun _ => .intro hp.1)
    (Law.pr_exists_le _ _)) (Nat.cast_nonneg _)

theorem chance_add {x : G} (new : x ∉ N.names) (τ : Term G t) (E : Event G t) :
    (N.add x τ).chance E = #N.namesᶜ * N.chance fun name s => name (τ.value s) = x ∧ E name s := by
  have correct (name s) : (N.add x τ).Correct name s ↔ N.Correct name s ∧ name (τ.value s) = x := by
    simp only [Correct, add, forall_mem_insert, Function.update_self]
    exact and_comm.trans <| and_congr_left' <| forall₂_congr fun y old => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem old new)]
  simp only [chance, correct, and_assoc]
  rw [add, card_insert_of_notMem new, Nat.descFactorial_succ, card_compl, Nat.cast_mul, mul_assoc]

end Notes

/-! ## Following the attacker step by step -/

/-- Whatever the notes say, `E` is no likelier than one lucky guess, or a coincidence in the next `m` entries. -/
def Unlikely (m : ℕ) (E : Event G t) : Prop :=
  ∀ N : Notes G t, N.chance E ≤ (1 + m * (#N.names + m)) / Fintype.card G

theorem unlikely_guess (g : G) : Unlikely m fun _ (s : Secrets G t) => g = s.1 := fun N => by
  refine (N.chance_le fun _ s _ right => by simpa [Term.value] using right).trans <|
    (Term.pr_coincide (τ := ⟨none, false, g⟩) (σ := ⟨none, true, 1⟩) (by simp)).trans ?_
  generalize #N.names = k
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)

namespace Unlikely
variable {E : Event G t} {F : G → Event G t}

theorem succ (h : Unlikely m E) : Unlikely (m + 1) E := fun N =>
  (h N).trans <| div_le_div_of_nonneg_right (by norm_cast; grind) (Nat.cast_nonneg _)

/-- A new entry may coincide with any of the old ones, and the bound leaves room for that. -/
theorem new_entry (h : Unlikely m E) (N : Notes G t) {x : G} (new : x ∉ N.names) (τ : Term G t) :
    #N.namesᶜ * (N.chance fun name s => name (τ.value s) = x ∧ E name s) ≤
      (1 + m * (#N.names + 1 + m)) / Fintype.card G := by
  simpa only [N.chance_add new, show #(N.add x τ).names = _ from card_insert_of_notMem new, Nat.cast_succ] using
    h (N.add x τ)

/-- The attacker may be told the name of a term. -/
theorem name (h : ∀ x, Unlikely m (F x)) (τ : Term G t) :
    Unlikely (m + 1) fun name s => F (name (τ.value s)) name s := fun N => by
  by_cases noted : ∃ x ∈ N.names, N.term x = τ
  · obtain ⟨x, old, rfl⟩ := noted
    exact (N.chance_mono fun _ _ correct happens => correct x old ▸ happens).trans ((h x).succ N)
  let named (x : G) : ℝ := N.chance fun name s => name (τ.value s) = x ∧ F x name s
  -- An old name means a coincidence.
  have old : ∑ x ∈ N.names, named x ≤ #N.names * (1 / Fintype.card G) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x old =>
      (N.chance_le fun name _ correct happens => name.injective ((correct x old).trans happens.1.symm)).trans
        (Term.pr_coincide fun same => noted ⟨x, old, same⟩)
  -- A new name is added to the notes.
  have new : ∑ x ∈ N.namesᶜ, named x ≤ (1 + m * (#N.names + 1 + m)) / Fintype.card G := by
    rcases N.namesᶜ.eq_empty_or_nonempty with none | some
    · rw [none, sum_empty]
      generalize #N.names = k, Fintype.card G = size
      positivity
    · obtain ⟨x, new, largest⟩ := exists_max_image _ named some
      exact (sum_le_card_nsmul _ _ _ largest).trans <|
        (nsmul_eq_mul ..).trans_le ((h x).new_entry N (mem_compl.1 new) τ)
  calc _ ≤ ∑ x, named x := N.chance_le_sum _ fun _ _ happens => ⟨_, rfl, happens⟩
    _ ≤ _ := (sum_add_sum_compl N.names named).symm.trans_le (add_le_add old new)
    _ ≤ _ := by
      rw [mul_one_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_cast; grind) (Nat.cast_nonneg _)

/-- Every name stands for a term. If the attacker has made the name up, then we tell her its element. -/
theorem element (h : ∀ τ : Term G t, Unlikely m fun name s => F (τ.value s) name s) (x : G) :
    Unlikely (m + 1) fun name s => F (name.symm x) name s := fun N => by
  by_cases old : x ∈ N.names
  · exact (N.chance_mono fun name _ correct happens => name.eq_symm_apply.2 (correct x old) ▸ happens).trans
      ((h (N.term x)).succ N)
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let constant (c : G) : Term G t := ⟨none, false, c⟩
  have split := N.chance_le_sum (E := fun name s => F (name.symm x) name s)
    (fun c name s => name ((constant c).value s) = x ∧ F ((constant c).value s) name s)
    fun name _ happens => ⟨name.symm x, by simpa [constant, Term.value] using happens⟩
  have sure := (N.chance_le (E := fun name s => F (name.symm x) name s) fun _ _ _ _ => trivial).trans (Law.pr_le_one ..)
  generalize (N.chance fun name s => F (name.symm x) name s) = p at split sure ⊢
  have new : #N.namesᶜ * p ≤ 1 + m * (#N.names + 1 + m) := by
    refine (mul_le_mul_of_nonneg_left split (Nat.cast_nonneg _)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun c _ => (h (constant c)).new_entry N old (constant c)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
  rw [le_div_iff₀' pos, ← card_add_card_compl N.names, Nat.cast_add, add_mul]
  exact (add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) sure) new).trans (by norm_cast; grind)

/-- She may be told the names of `k` pairs of terms. -/
theorem pairs {k : ℕ} {F : (Fin k → G × G) → Event G t} (h : ∀ pairs, Unlikely m (F pairs)) (τ σ : Fin k → Term G t) :
    Unlikely (m + 2 * k) fun name s => F (fun i => (name ((τ i).value s), name ((σ i).value s))) name s := by
  induction k with
  | zero => simpa [Subsingleton.elim _ (Fin.elim0 : Fin 0 → G × G)] using h Fin.elim0
  | succ k ih =>
    have rest (x y : G) := ih (fun pairs => h (Fin.cons (x, y) pairs)) (Fin.tail τ) (Fin.tail σ)
    show Unlikely (m + 2 * k + 1 + 1) _
    convert Unlikely.name (fun x => Unlikely.name (rest x) (σ 0)) (τ 0) using 1
    funext name s
    exact congrArg (F · name s) (Fin.cons_self_tail _).symm

end Unlikely

/-- The oracle encrypts the name of `y` under `h` to the name of `h * y`. -/
def encrypt (name : Perm G) (query : G × G) : G := name (query.1 * name.symm query.2)

/-- An attacker with `q` queries is unlikely to find the key. -/
theorem unlikely_run {A : QueryAlg (G × G) G G} {q : ℕ} (few : A.AtMost q) :
    Unlikely (2 * q) fun name (s : Secrets G t) => A.run (encrypt name) = s.1 := by
  induction A generalizing q with
  | ret g => exact unlikely_guess g
  | ask query next ih =>
    obtain _ | q := q
    · exact few.elim
    refine .element (m := 2 * q + 1) (F := fun y name s => (next (name (query.1 * y))).run (encrypt name) = s.1)
      (fun τ => ?_) query.2
    simpa only [Term.value, mul_assoc] using Unlikely.name (fun x => ih x (few x)) { τ with key := query.1 * τ.key }

end RandomNames

open RandomNames in
theorem random_names_resist_key_recovery : RandomNamesResistKeyRecovery := fun n t q A few => by
  have unlikely := Unlikely.pairs (fun pairs => unlikely_run (t := t) (few pairs)) (fun i => ⟨some i, false, 1⟩)
    (fun i => ⟨some i, true, 1⟩) ⟨∅, fun _ => ⟨none, false, 1⟩⟩
  refine le_trans (le_of_eq ?_) (unlikely.trans ?_)
  · unfold encrypt
    simp [Notes.chance, Notes.Correct, Term.value]
  · rw [Fintype.card_perm, Fintype.card_fin, card_empty]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    push_cast
    linarith [t.cast_nonneg (α := ℝ), q.cast_nonneg (α := ℝ)]

end KeysThatCompose
