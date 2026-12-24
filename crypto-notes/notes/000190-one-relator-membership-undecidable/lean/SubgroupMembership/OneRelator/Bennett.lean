import SubgroupMembership.OneRelator.Gadgets
import Shared.Complexity.Computability.WhilePrograms

/-!
# Running a program reversibly (Lemma 5.4)

A gadget follows a program and notes in a counter, wherever two branches meet, which one it came from. Bennett's method
erases this history: run the program, copy the result, and run the program backwards.

The programs are while programs on counters, in place of the paper's counter machines, so that the gadget can be built by
recursion on the program.
-/

namespace SubgroupMembership

open Complexity Function Gadget
open WhileProgram (regs)

/-- Distinct primes for the counters of a program, for its history, and for a spare counter. -/
structure Layout where
  counter : ℕ → Counter
  history : Counter
  spare : Counter
  injective : Injective counter
  history_ne : ∀ i, history ≠ counter i
  spare_ne : ∀ i, spare ≠ counter i
  spare_ne_history : spare ≠ history

namespace Layout

variable (L : Layout)

/-- The paper's gadget `𝒩`. -/
def simulate : WhileProgram → Gadget Unit Unit
  | .inc i => inc (L.counter i)
  | .dec i => test (L.counter i) ≫ join L.spare L.history
  | .seq P Q => simulate P ≫ simulate Q
  | .loop i P => (join L.spare L.history ≫ test (L.counter i) ≫ skip.beside (inc (L.counter i) ≫ simulate P)).loop

/-- The value with the history `h`, in which the counter `i` holds the number of times that `i` occurs in the list `l`.
The factor `w` holds any other counters. -/
def value (l : List ℕ) (h w : ℕ) : ℕ := L.history ^ h * ((l.map fun i => (L.counter i).val).prod * w)

/-- The number `w` uses none of the primes of the layout. -/
structure Avoids (w : ℕ) : Prop where
  counter : ∀ i, ¬(L.counter i).val ∣ w
  history : ¬L.history.val ∣ w
  spare : ¬L.spare.val ∣ w

/-- The relation `T` between values changes the program's counters from `s` to `s'`. It may add to the history, but what
it adds does not depend on the other counters. -/
def Performs (T : ℕ → ℕ → Prop) (s s' : ℕ → ℕ) : Prop := ∀ (l : List ℕ) h, (∀ i, l.count i = s i) →
  ∃ (l' : List ℕ) (h' : ℕ), (∀ i, l'.count i = s' i) ∧ ∀ w, L.Avoids w → T (L.value l h w) (L.value l' h' w)

variable {L} {T T' T'' : ℕ → ℕ → Prop} {s s' s'' : ℕ → ℕ} {i : ℕ}

theorem Performs.mono (h : L.Performs T s s') (imp : ∀ {a b}, T a b → T' a b) : L.Performs T' s s' := fun l k hl =>
  let ⟨l', k', hl', t⟩ := h l k hl
  ⟨l', k', hl', fun w hw => imp (t w hw)⟩

theorem Performs.trans (h : L.Performs T s s') (h' : L.Performs T' s' s'') (imp : ∀ {a b c}, T a b → T' b c → T'' a c) :
    L.Performs T'' s s'' := fun l k hl =>
  let ⟨l', k', hl', t⟩ := h l k hl
  let ⟨l'', k'', hl'', t'⟩ := h' l' k' hl'
  ⟨l'', k'', hl'', fun w hw => imp (t w hw) (t' w hw)⟩

theorem dvd_prod {p : Counter} {l : List ℕ} :
    p.val ∣ (l.map fun i => (L.counter i).val).prod ↔ ∃ i ∈ l, p = L.counter i := by
  induction l <;> simp_all

variable (L)

theorem performs_inc (i : ℕ) (s : ℕ → ℕ) : L.Performs ((inc (L.counter i)).Takes () · () ·) s (update s i (s i + 1)) :=
  fun l h hl => ⟨i :: l, h, fun j => by rw [List.count_cons, update_apply]; grind,
    fun w _ => (inc_takes _ _).congr rfl (by simp only [value, List.map_cons, List.prod_cons]; ring)⟩

theorem performs_yes (pos : s i ≠ 0) : L.Performs ((test (L.counter i)).Takes () · yes ·) s (update s i (s i - 1)) := by
  refine fun l h hl => ⟨l.erase i, h, fun j => by rw [List.count_erase, update_apply]; grind,
    fun w _ => (test_yes _ _).congr ?_ rfl⟩
  have mem : i ∈ l := List.count_pos_iff.1 (by rw [hl]; omega)
  simp only [value, ((List.perm_cons_erase mem).map _).prod_eq, List.map_cons, List.prod_cons]
  ring

theorem performs_no (zero : s i = 0) : L.Performs ((test (L.counter i)).Takes () · no ·) s s := fun l h hl =>
  have : i ∉ l := List.count_eq_zero.1 ((hl i).trans zero)
  ⟨l, h, hl, fun w hw => test_no (by simp [value, dvd_prod, L.injective.eq_iff, (L.history_ne i).symm, hw.counter, this])⟩

theorem performs_join (e : Two) (s : ℕ → ℕ) : L.Performs ((join L.spare L.history).Takes e · () ·) s s := fun l h hl =>
  ⟨l, 2 * h + bit e, hl, fun _ hw => join_takes L.spare_ne_history (by simp [dvd_prod, L.spare_ne, hw.spare])
    (by simp [dvd_prod, L.history_ne, hw.history]) h e⟩

/-- The gadget follows the program. -/
theorem performs_simulate {P : WhileProgram} (run : P.Runs s s') : L.Performs ((L.simulate P).Takes () · () ·) s s' := by
  induction P generalizing s s' with
  | inc i => cases run; exact L.performs_inc i s
  | dec i =>
    cases run
    by_cases zero : s i = 0
    · rw [update_eq_self_iff.2 (by omega)]
      exact (L.performs_no zero).trans (L.performs_join no _) .andThen
    · exact (L.performs_yes zero).trans (L.performs_join yes _) .andThen
  | seq P Q hP hQ => cases run with | seq first second => exact (hP first).trans (hQ second) .andThen
  | loop i P hP =>
    let g := join L.spare L.history ≫ test (L.counter i) ≫ skip.beside (inc (L.counter i) ≫ L.simulate P)
    suffices ∀ e, L.Performs (g.Leaves e · () ·) s s' from this no
    generalize eq : WhileProgram.loop i P = Q at run
    induction run with
    | inc | dec | seq => cases eq
    | done zero =>
      cases eq
      exact fun e => (L.performs_join e _).trans (L.performs_no zero) fun a b =>
        (a.andThen (b.andThen skip_takes.left)).leaves
    | @again _ _ s u _ pos body _ _ rest =>
      cases eq
      -- the test takes 1 from the counter, and it is put back
      have restore := L.performs_inc i (update s i (s i - 1))
      rw [update_self, update_idem, Nat.sub_add_cancel (by omega), update_eq_self] at restore
      have body : L.Performs ((inc (L.counter i) ≫ L.simulate P).Takes () · () ·) _ u := restore.trans (hP body) .andThen
      have round : L.Performs ((test (L.counter i) ≫ skip.beside (inc (L.counter i) ≫ L.simulate P)).Takes () · yes ·) s u :=
        (L.performs_yes pos).trans body fun a b => a.andThen b.right
      exact fun e =>
        ((L.performs_join e s).trans (T'' := (g.Takes e · yes ·)) round .andThen).trans (rest rfl yes) Takes.again

/-- On the input `x` it ends with the output `y` and some history. -/
theorem simulate_takes {P : WhileProgram} {x y : ℕ} (run : P.Runs (regs [x]) (regs [0, y])) : ∃ h : ℕ, ∀ w, L.Avoids w →
    (L.simulate P).Takes () (L.counter 0 ^ x * w) () (L.counter 1 ^ y * (w * L.history ^ h)) := by
  obtain ⟨l, h, hl, takes⟩ := L.performs_simulate run (.replicate x 0) 0 (by rintro (_ | _) <;> simp [List.count_replicate])
  obtain rfl : l = .replicate y 1 :=
    List.perm_replicate.1 (List.perm_iff_count.2 (by rintro (_ | _ | _) <;> simp [hl, List.count_replicate]))
  exact ⟨h, fun w hw => (takes w hw).congr (by simp [value]) (by simp [value]; ring)⟩

/-- There are enough primes for a layout that has the input in the counter `p` and does not use the counter `q`. -/
theorem exists_avoids {p q : Counter} (ne : p ≠ q) :
    ∃ L : Layout, L.counter 0 = p ∧ (∀ i, L.counter i ≠ q) ∧ L.history ≠ q ∧ L.spare ≠ q := by
  obtain ⟨r, inj, fresh⟩ : ∃ r : ℕ → Counter, Injective r ∧ ∀ i, r i ≠ p ∧ r i ≠ q :=
    have others := (Set.toFinite {p, q}).infinite_compl.natEmbedding
    ⟨fun i => others i, Subtype.val_injective.comp others.injective, fun i => not_or.1 (others i).2⟩
  obtain ⟨hp, hq⟩ := forall_and.1 fresh
  refine ⟨⟨fun | 0 => p | i + 1 => r (i + 2), r 0, r 1, ?_, ?_, ?_, by simp [inj.eq_iff]⟩, rfl, ?_, hq 0, hq 1⟩
  · rintro (_ | _) (_ | _) <;> simp [inj.eq_iff, hp, (hp _).symm]
  all_goals rintro (_ | _) <;> simp [inj.eq_iff, hp, hq, ne]

end Layout

/-- **Lemma 5.4.** Some gadget takes `p ^ x` to `p ^ x * q ^ y` whenever the program computes `y` from `x`. -/
theorem Gadget.exists_eval (P : WhileProgram) {p q : Counter} (ne : p ≠ q) :
    ∃ g : Gadget Unit Unit, ∀ x y, P.Runs (regs [x]) (regs [0, y]) → g.Takes () (p ^ x) () (p ^ x * q ^ y) := by
  obtain ⟨L, rfl, counter, history, spare⟩ := Layout.exists_avoids ne
  have avoids (y : ℕ) : L.Avoids (q ^ y) := ⟨by simp [counter], by simp [history], by simp [spare]⟩
  refine ⟨L.simulate P ≫ copy (L.counter 1) q L.spare ≫ (L.simulate P).reverse, fun x y run => ?_⟩
  obtain ⟨h, forward⟩ := L.simulate_takes run
  have copies := copy_takes (w := L.history ^ h) (L.spare_ne 1).symm (counter 1) spare (by simp [(L.history_ne 1).symm])
    (by simp [L.spare_ne_history]) y
  exact .andThen ((forward _ (avoids 0)).congr (by simp) (by simp)) (copies.andThen (forward _ (avoids y)).reverse)

end SubgroupMembership
