import AdaptiveCoinFlipping.Forcing
import Shared.Probability.Concentration.Binomial

/-!
# The best attack on a poll

Majority and the veto are both polls: every player casts a random vote, and the outcome depends on how many of the
votes are `true`. If one kind of vote is always at least as good for the adversary as the other, then adaptivity gains
it nothing. With `k` corruptions, it does best to add `k` such votes to `n - k` honest ones.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Protocol

variable {n m k : ℕ} {q : ℝ} {v b : Bool} {f : ℕ → Bool}

/-- Each voter says `true` with probability `q`. If `x` of them do, the outcome is `f x`. -/
def poll (q : ℝ) (voters : List (Fin n)) (f : ℕ → Bool) : Protocol n Bool :=
  inTurn (fun _ => coin q) voters fun votes => output (f (votes.count true))

theorem poll_cons (i : Fin n) (others : List (Fin n)) :
    poll q (i :: others) f = message i (coin q) fun a => poll q others fun x => f (x + a.toNat) := by
  refine congrArg (message i (coin q)) (funext fun a => ?_)
  cases a <;> simp [poll]

/-- Changing a vote to `v` never spoils the outcome `b`. -/
def Favors (v b : Bool) (f : ℕ → Bool) : Prop := ∀ (x : ℕ) (a : Bool), f (x + a.toNat) = b → f (x + v.toNat) = b

theorem Favors.shift (h : Favors v b f) (y : ℕ) : Favors v b fun x => f (x + y) := fun x a => by
  simpa only [Nat.add_right_comm x _ y] using h (x + y) a

/-- The chance of `b` when `k` votes `v` are added to `m` honest ones. -/
def stuffed (q : ℝ) (v b : Bool) (m k : ℕ) (f : ℕ → Bool) : ℝ := (binomial m q).pr fun x => f (x + k * v.toNat) = b

theorem stuffed_zero : stuffed q v b 0 0 f = (Law.pure (f 0)).mass b := by
  simp [stuffed, Law.pr_pure, Law.mass_pure]

theorem stuffed_succ_honest :
    stuffed q v b (m + 1) k f = (coin q).ex fun a => stuffed q v b m k fun x => f (x + a.toNat) := by
  rw [stuffed, binomial_succ]
  refine Law.ex_congr _ fun a => (binomial m q).pr_congr fun x => ?_
  cases a <;> simp [Nat.add_comm 1, Nat.add_right_comm _ 1]

theorem stuffed_succ_corrupted : stuffed q v b m (k + 1) f = stuffed q v b m k fun x => f (x + v.toNat) := by
  simp only [stuffed, Nat.succ_mul, Nat.add_assoc]

theorem Favors.stuffed_le (hf : Favors v b f) (a : Bool) :
    (stuffed q v b m k fun x => f (x + a.toNat)) ≤ stuffed q v b m (k + 1) f := by
  rw [stuffed_succ_corrupted]
  exact Law.pr_mono _ fun _ => hf _ a

theorem mass_outcome_idle_poll (voters : List (Fin n)) :
    ((poll q voters f).outcome .idle).mass b = stuffed q v b voters.length 0 f := by
  induction voters generalizing f with
  | nil => exact stuffed_zero.symm
  | cons i others ih =>
    simp only [poll_cons, outcome_idle_message, Law.mass_bind, ih, List.length_cons, stuffed_succ_honest]

/-- The attack: corrupt the first `k` voters. -/
theorem canForceFrom_poll (hv : v ∈ (coin q).support) (voters : List (Fin n)) {C : Finset (Fin n)} {K : ℕ}
    (length : voters.length = m + k) (budget : C.card + k ≤ K) :
    (poll q voters f).CanForceFrom C K b (stuffed q v b m k f) := by
  induction voters generalizing m k f C with
  | nil =>
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := Nat.add_eq_zero_iff.1 length.symm
    rw [stuffed_zero]
    exact canForceFrom_output (Nat.cast_le.2 budget) _
  | cons i others ih =>
    rw [poll_cons]
    obtain _ | k := k
    · obtain rfl : others.length + 1 = m := length
      simpa only [ite_self, stuffed_succ_honest] using canForceFrom_message (i := i) (Nat.cast_le.2 budget)
        (subset_refl (coin q).support) fun a =>
          ih (f := fun x => f (x + a.toNat)) (m := others.length) (k := 0) rfl budget
    · have := C.card_insert_le i
      refine (canForceFrom_message (C := insert i C) (ν := .pure v) (Nat.cast_le.2 (by omega)) (by simpa using hv)
        fun a => ih (m := m) (k := k) (Nat.succ.inj length) (by omega)).mono (C.subset_insert i) ?_
      simp [stuffed_succ_corrupted]

/-- No adversary that corrupts at most `k` of the voters does better. -/
theorem mass_outcome_poll_le (hf : Favors v b f) (voters : List (Fin n)) (A : Adversary n Bool)
    (length : voters.length = m + k) (few : ∀ h, voters.countP (· ∈ A.corrupted h) ≤ k) :
    ((poll q voters f).outcome A).mass b ≤ stuffed q v b m k f := by
  induction voters generalizing m k f A with
  | nil =>
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := Nat.add_eq_zero_iff.1 length.symm
    exact stuffed_zero.ge
  | cons i others ih =>
    rw [List.length_cons] at length
    rw [poll_cons, outcome_message, Law.mass_bind]
    by_cases stuff : i ∈ A.corrupted [] ∨ m = 0
    · -- Count this vote among the `k`. Whatever it is, `v` would be as good.
      have fewer (h : List Bool) : others.countP (· ∈ A.corrupted h) < k := by
        rcases stuff with corrupted | rfl
        · have := few h
          rwa [List.countP_cons_of_pos (by simpa using A.corrupted_nil_subset h corrupted)] at this
        · exact List.countP_le_length.trans_lt (by omega)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (fewer []))
      exact Law.ex_le_const _ fun a =>
        (ih (hf.shift _) (A.after a) (by omega) fun h => Nat.le_of_lt_succ (fewer (a :: h))).trans (hf.stuffed_le a)
    · -- Count it among the `m` honest votes.
      obtain ⟨honest, hm⟩ := not_or.1 stuff
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
      rw [ite_eq_right honest, stuffed_succ_honest]
      exact Law.ex_mono _ fun a => ih (hf.shift _) (A.after a) (by omega) fun h =>
        (List.sublist_cons_self i others).countP_le.trans (few (a :: h))

/-- The best use of `k` corruptions is to add `k` favorable votes to `n - k` honest ones. -/
theorem canForce_poll_iff (hv : v ∈ (coin q).support) (hf : Favors v b f) (hk : k ≤ n) {p : ℝ} :
    (poll q (List.finRange n) f).CanForce k b p ↔ p ≤ stuffed q v b (n - k) k f := by
  have length : (List.finRange n).length = n - k + k := by rw [List.length_finRange, Nat.sub_add_cancel hk]
  refine ⟨fun ⟨A, _, few, wins⟩ => wins.trans (mass_outcome_poll_le hf _ A length fun h => ?_),
    (canForceFrom_poll hv _ (C := ∅) length (by simp)).canForce.mono le_rfl⟩
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  exact (Finset.card_le_card fun i hi => by simpa using hi).trans (Nat.cast_le.1 (few h))

end AdaptiveCoinFlipping
