import Vrf.Hash.Clock.Statement
import Vrf.Hash.Proof.Cost
import Vrf.Hash.Proof.Schemes
import Common.Tools.Calls
/-! Clocked keys from one monad to another, and counts of their hashes. -/
namespace Vrf.Hash.Clock
open Common
variable {s : Shape} {Msg α β : Type} {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M']

section Sim
variable (S : Sim M M')
theorem sim_each {n : ℕ} {f : Fin n → M α} {f' : Fin n → M' α} (h : ∀ i, S.rel (f i) (f' i)) : S.rel (each n f) (each n f') := by
  induction n with
  | zero => exact S.pure _
  | succ n ih => exact S.bind (h 0) fun _ => S.bind (ih fun i => h i.succ) fun _ => S.pure _
theorem sim_elim {o : Option α} {p : M β} {p' : M' β} {f : α → M β} {f' : α → M' β} (h : S.rel p p') (k : ∀ a, S.rel (f a) (f' a)) :
    S.rel (o.elim p f) (o.elim p' f') := by cases o; exacts [h, k _]
theorem sim_run {f : ℕ → Half → M Half} {f' : ℕ → Half → M' Half} (h : ∀ j x, S.rel (f j x) (f' j x)) (a n x) :
    S.rel (run f a n x) (run f' a n x) := by
  induction n generalizing a x with
  | zero => exact S.pure _
  | succ n ih => exact S.bind (h ..) (ih _)
theorem sim_first {f : α → M (Option β)} {f' : α → M' (Option β)} (h : ∀ a, S.rel (f a) (f' a)) (l) :
    S.rel (first f l) (first f' l) := by
  induction l with
  | nil => exact S.pure _
  | cons a l ih => exact S.bind (h a) fun _ => sim_elim S ih fun _ => S.pure _
variable [LawfulMonad M] [LawfulMonad M'] {H : Point s Msg → M Node} {H' : Point s Msg → M' Node} (h : ∀ x, S.rel (H x) (H' x))
include h
theorem sim_short (p) : S.rel (short H p) (short H' p) := S.map _ (h p)
theorem sim_steps (k i a n x) : S.rel (steps H k i a n x) (steps H' k i a n x) := sim_run S (fun _ _ => sim_short S h _) ..
theorem sim_ticks (k a n x) : S.rel (ticks H k a n x) (ticks H' k a n x) := sim_run S (fun _ _ => sim_short S h _) ..
theorem sim_par (l i x y) : S.rel (par H l i x y) (par H' l i x y) := sim_short S h _
theorem sim_digits (k r t m c) : S.rel (digits H k r t m c) (digits H' k r t m c) := S.map _ (h _)
theorem sim_least (k r t m) : S.rel (least H k r t m) (least H' k r t m) :=
  sim_first S (fun _ => S.map _ (sim_digits S h ..)) _
theorem sim_values (e d) : S.rel (values H e d) (values H' e d) :=
  sim_each S fun _ => S.bind (sim_short S h _) fun _ => sim_steps S h ..
theorem sim_entry (x k o) : S.rel (entry H x k o) (entry H' x k o) :=
  S.bind (h _) fun _ => S.bind (sim_short S h _) fun _ => S.pure _
theorem sim_leafOf (e) : S.rel (leafOf H e) (leafOf H' e) :=
  S.bind (sim_values S h ..) fun _ => S.bind (sim_ticks S h ..) fun _ => sim_short S h _
theorem sim_enter (x k l) : S.rel (enter H x k l) (enter H' x k l) :=
  S.bind (h _) fun _ => S.bind (S.mapM (sim_entry S h _ _) _) fun _ => S.pure _
theorem sim_keygen (x) : S.rel (keygen H x) (keygen H' x) :=
  S.bind (sim_each S fun _ => S.bind (S.walk (fun _ _ => h _) ..) fun _ => S.bind (sim_entry S h ..) (sim_leafOf S h)) fun _ =>
    S.bind (sim_each S fun _ => S.node (sim_par S h) (fun _ => S.pure _) ..) fun _ => S.bind (sim_enter S h ..) fun _ => S.pure _
theorem sim_tick (u) : S.rel (tick H u) (tick H' u) :=
  S.ite (S.pure _) (S.ite (sim_enter S h ..) (S.bind (S.mapM (fun _ => S.bind (sim_ticks S h ..) fun _ => S.pure _) _) fun _ => S.pure _))
theorem sim_spend (u m l) : S.rel (spend H u m l) (spend H' u m l) := by
  induction l with
  | nil => exact S.pure _
  | cons e l ih =>
    exact S.bind (sim_least S h ..) fun _ => sim_elim S ih fun _ => S.bind (sim_values S h ..) fun _ =>
      S.bind (S.siblings (sim_par S h) (fun _ => S.pure _) ..) fun _ => S.pure _
theorem sim_sign (u m) : S.rel (sign H u m) (sign H' u m) :=
  S.bind (sim_spend S h ..) fun _ => S.map _ (S.ite (sim_tick S h _) (S.pure _))
theorem sim_root (t m σ) : S.rel (root H t m σ) (root H' t m σ) :=
  S.ite (S.pure _) (S.bind (sim_digits S h ..) fun _ => sim_elim S (S.pure _) fun _ =>
    S.bind (sim_each S fun _ => sim_steps S h ..) fun _ => S.bind (sim_ticks S h ..) fun _ =>
      S.bind (sim_short S h _) fun _ => S.map _ (S.climb (sim_par S h) ..))
end Sim

section Cost
/-- The count on all paths, and the length of a log. -/
def Cost.all {Q : Type} (R : Q → Type) (o : Q → Bool) : Cost (Prog Q R) :=
  ⟨fun p n => p.Calls o n, fun _ => trivial, Prog.Calls.bind, Prog.Calls.mono⟩
def Cost.log (P : Type) : Cost (Log P) :=
  ⟨fun u n => u.2.length ≤ n, fun _ => le_rfl, fun h k => by rw [Log.bind_snd, List.length_append]; exact add_le_add h (k _),
    le_trans⟩
variable (C : Cost M)
theorem cost_each {n : ℕ} {f : Fin n → M α} {a : Fin n → ℕ} (h : ∀ i, C.le (f i) (a i)) : C.le (each n f) (∑ i, a i) := by
  induction n with
  | zero => exact C.pure _
  | succ n ih => rw [Fin.sum_univ_succ]; exact C.bind (h 0) fun _ => C.bind_pure (ih fun i => h i.succ)
theorem cost_run {f : ℕ → Half → M Half} {a : ℕ} (h : ∀ j x, C.le (f j x) a) (j n x) : C.le (run f j n x) (a * n) := by
  induction n generalizing j x with
  | zero => exact C.pure _
  | succ n ih => exact C.mono (C.bind (h ..) (ih _)) (by rw [Nat.mul_succ]; omega)
theorem cost_first {f : α → M (Option β)} {a : ℕ} (h : ∀ x, C.le (f x) a) (l) : C.le (first f l) (a * l.length) := by
  induction l with
  | nil => exact C.pure _
  | cons x l ih =>
    refine C.mono (C.bind (b := a * l.length) (h x) fun o => ?_) (by rw [List.length_cons, Nat.mul_succ]; omega)
    cases o; exacts [ih, C.mono (C.pure _) (Nat.zero_le _)]
variable [LawfulMonad M] {H : Point s Msg → M Node} {a : ℕ} (h : ∀ x, C.le (H x) a)
include h
theorem cost_short (p) : C.le (short H p) a := C.map _ (h p)
theorem cost_steps (k i j n x) : C.le (steps H k i j n x) (a * n) := cost_run C (fun _ _ => cost_short C h _) ..
theorem cost_ticks (k j n x) : C.le (ticks H k j n x) (a * n) := cost_run C (fun _ _ => cost_short C h _) ..
theorem cost_least (k r t m) : C.le (least H k r t m) (a * s.tries) :=
  C.mono (cost_first C (fun _ => C.map _ (C.map _ (h _))) _) (by simp)
theorem cost_values (e d) : C.le (values H e d) (a * (s.c.v * s.c.L)) :=
  C.mono (cost_each C (a := fun _ => a * s.c.L) fun i => C.mono (C.bind (cost_short C h _) fun _ => cost_steps C h ..)
    (by have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt (d i).2); rw [Nat.mul_succ] at this; omega)) (by simp [mul_left_comm])
theorem cost_spend (u m l) : C.le (spend H u m l) (a * (s.tries * l.length + s.c.v * s.c.L + 2 ^ s.g)) := by
  induction l with
  | nil => exact C.mono (C.pure _) (Nat.zero_le _)
  | cons e l ih =>
    refine C.mono (C.bind (b := a * (s.tries * l.length + s.c.v * s.c.L + 2 ^ s.g)) (cost_least C h ..) fun o => ?_)
      (by rw [List.length_cons]; exact le_of_eq (by ring))
    cases o with
    | none => exact ih
    | some d =>
      refine C.mono (C.bind (cost_values C h ..) fun _ =>
        C.bind_pure (C.siblings (fun _ _ _ _ => cost_short C h _) (fun _ => C.pure _) ..)) ?_
      rw [add_zero, ← mul_add]; exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_add_left ..) (Nat.sub_le ..))
theorem cost_root (t m σ) : C.le (root H t m σ) (a * s.checks) := by
  unfold root
  split_ifs with l
  · exact C.mono (C.pure _) (Nat.zero_le _)
  · rw [digits, bind_map_left]
    refine C.mono (C.bind (b := a * (s.c.v * s.c.top - s.c.sum + (s.w - 1) + 1 + s.g)) (h _) fun x => ?_)
      (le_of_eq (by unfold Shape.checks; ring))
    split_ifs with f
    · refine C.mono (C.bind (cost_each C fun _ => cost_steps C h ..) fun _ => C.bind (cost_ticks C h ..) fun _ =>
        C.bind (cost_short C h _) fun _ => C.map _ (C.climb (fun _ _ _ _ => cost_short C h _) ..)) ?_
      generalize s.c.read x = d at f ⊢
      have e : ∑ i, (s.c.top - d i : ℕ) + ∑ i, (d i : ℕ) = s.c.v * s.c.top := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ =>
          Nat.sub_add_cancel (show (d i : ℕ) ≤ s.c.top from Nat.le_sub_one_of_lt (d i).2)]
        simp
      rw [show ∑ i, (d i : ℕ) = s.c.sum from f] at e
      rw [← Finset.mul_sum, show ∑ i, (s.c.top - d i : ℕ) = s.c.v * s.c.top - s.c.sum by omega, not_not.1 l]
      have := Nat.mul_le_mul_left a (Nat.sub_le (s.w - 1) (t % s.w))
      simp only [mul_add, mul_one]; omega
    · exact C.mono (C.pure _) (Nat.zero_le _)
end Cost
theorem checks : Checks := fun _ _ _ e t m σ => by
  have := cost_root (Cost.all _ fun _ => true) (H := oracle e) (a := 1) (fun p => Prog.Calls.call_one (R := fun _ => Node) (o := fun _ => true) (e p)) t m σ
  rwa [one_mul] at this
end Vrf.Hash.Clock
