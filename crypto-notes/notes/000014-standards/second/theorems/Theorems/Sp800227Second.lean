import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Standards.Basic.Lemmas
import Standards.Sp800227Second

/-! # SP 800-227, second text: runs and probabilities -/
namespace Standards.Sp800227Second
variable {α β : Type}

namespace Prob

@[simp] theorem run_pure (a : α) (t) : (pure a : Prob α).run t = .ok (a, t) := rfl
@[simp] theorem run_lift (x : Det α) (t) : (liftM x : Prob α).run t = (·, t) <$> x := rfl

/-- Equation 4: the second algorithm takes the coins that the first has left. -/
@[simp] theorem run_bind (A : Prob α) (f : α → Prob β) (t) :
    (A >>= f).run t = A.run t >>= fun x => (f x.1).run x.2 := by
  change (A.bind f).run t = _
  induction A generalizing t with
  | leaf result => cases result <;> rfl
  | flip next ih => cases t; exacts [rfl, ih ..]

@[simp] theorem run_map (g : α → β) (A : Prob α) (t) : (g <$> A).run t = Prod.map g id <$> A.run t := by
  refine (run_bind A _ t).trans ?_
  cases A.run t <;> rfl

/-- A random string is the next `n` coins. -/
theorem run_random {n : Nat} (x : Vector Bool n) (t) : (random n).run (x ++ t) = .ok (x, t) := by
  induction n generalizing t with
  | zero => simp [random, Vector.eq_empty (xs := x)]
  | succ n ih =>
    obtain ⟨x, b, rfl⟩ : ∃ y b, x = Vector.push y b := ⟨x.pop, x.back, by simp⟩
    rw [random, run_bind, Vector.toList_push, List.append_assoc, ih]; rfl

theorem run_random_short {n : Nat} {t : Bits} (h : t.length < n) : (random n).run t = .error .generator := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : t.length = n
    · have := run_random (first n t) []
      rw [toList_first, List.take_of_length_le (by omega), List.append_nil] at this
      rw [random, run_bind, this]; rfl
    · rw [random, run_bind, ih (by omega)]; rfl

theorem run_randomBytes {n : Nat} (x : Vector Byte n) (t) :
    (randomBytes n).run (bitsOfBytesMsb x ++ t) = .ok (x, t) := by
  have := run_random (first (8 * n) (bitsOfBytesMsb x)) t
  rw [toList_first, List.take_of_length_le (by simp)] at this
  rw [randomBytes, run_map, this]
  refine congrArg (fun y => Except.ok (y, t)) (Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_))
  rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_of_length_le (by simp)]

/-- No path has more than `n` coins. -/
inductive Within : Prob α → Nat → Prop
  | leaf {result n} : Within (leaf result) n
  | flip {next n} : (∀ b, Within (next b) n) → Within (flip next) (n + 1)

/-- 2.2: the probability is the share of the strings of coins that lead to a result in `E`. -/
theorem Pr_eq (E : α → Bool) {A : Prob α} {n} (h : A.Within n) :
    A.Pr E = (∑ r : Fin n → Bool, ((A.run (List.ofFn r)).toOption.any (E ·.1)).toNat : ℚ) / 2 ^ n := by
  induction h with
  | @leaf result n =>
    rcases result with _ | a
    · simp [Pr, run, Functor.map, Except.map, Except.toOption]
    · cases h : E a <;> simp [Pr, run, Functor.map, Except.map, Except.toOption, h]
  | flip _ ih =>
    rw [Pr, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, run]
    rw [pow_succ, ← add_div, div_div, add_comm]; rfl

theorem lawful : LawfulMonad Prob := .mk' _
  (fun A => by
    change A.bind _ = A
    induction A with
    | leaf result => cases result <;> rfl
    | flip next ih => exact congrArg flip (funext ih))
  (fun _ _ => rfl)
  (fun A f g => by
    change (A.bind f).bind g = A.bind _
    induction A with
    | leaf result => cases result <;> rfl
    | flip next ih => exact congrArg flip (funext ih))

attribute [instance] lawful

/-- An event that is certain after each value of a random string is certain. -/
theorem Pr_random (E : β → Bool) {n} (f : Vector Bool n → Prob β) (h : ∀ x, (f x).Pr E = 1) :
    (random n >>= f).Pr E = 1 := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [random, bind_assoc]
    exact ih _ fun x => show (Pr E (f _) + Pr E (f _)) / 2 = 1 by rw [h, h, add_self_div_two]

end Prob

/-- 2.2 Example 1: the keys always agree. -/
theorem DONOTUSE.correct (r s) : (DONOTUSE r s).Correct 0 := fun _ => by
  simp only [KEM.experiment, DONOTUSE, map_eq_pure_bind, bind_assoc, pure_bind, sub_zero]
  refine ge_of_eq (Prob.Pr_random _ _ fun _ => Prob.Pr_random _ _ fun _ => ?_)
  exact if_yes (decide_eq_true rfl) 1 0

/-- C.2: such nonces do not repeat. -/
theorem Stamped.nodup {l : List (Nat × Nat)} (h : Stamped l) : l.Nodup := by
  have : l.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := by
    rw [← @List.isChain_iff_pairwise _ _ _ ⟨by grind⟩]
    fun_induction Stamped l with
    | case1 t i t' i' rest ih => simp at h; exact .cons_cons (by grind) (ih h.2)
    | case2 l hl => match l with | [] => simp | [_] => simp | _ :: _ :: _ => exact absurd rfl (hl _ _ _ _ _)
  exact this.imp (by grind)

end Standards.Sp800227Second
