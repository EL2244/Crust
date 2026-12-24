import AnyHardCode.Protocol.Attempts
import AnyHardCode.Protocol.Tracks.Track

/-! # An attempt with constant correlation (Section 14.2)

The parties draw bits `a` and `b`, and carry out one track with the parities `(a, b)` and one with `(a + 1, b + 1)`. (The paper
has two of each, which only changes a constant.) The attempt is always kept if `a = b`, and with probability 1/2 otherwise.
In a kept attempt, Bob's choices are uniform and determine the view. -/

noncomputable section
namespace AnyHardCode.Track
open Complexity

/-- The fresh bits of one party, for both tracks. -/
abbrev Fresh (m : ℕ) : Type := F2 → Fin (m + 2) → F2

/-- A vector continued by zeros. -/
def pad {n : ℕ} (v : Fin n → F2) (k : ℕ) : F2 := if h : k < n then v ⟨k, h⟩ else 0

theorem pad_of_lt {n k : ℕ} (v : Fin n → F2) (h : k < n) : pad v k = v ⟨k, h⟩ := dite_eq_left h

theorem pad_add {n : ℕ} (v v' : Fin n → F2) : pad (v + v') = fun k => pad v k + pad v' k :=
  funext fun k => by unfold pad; split_ifs <;> simp

/-- Construction 14.2, for two tracks. The copy `(t, γ)` is copy `γ` of track `t`, and round `j` is step `m - j`. -/
def attempt (m : ℕ) : Attempt m (F2 × F2) (F2 × Fresh m) (F2 × Fresh m) where
  planA := unif _
  planB := unif _
  secret := fun (a, κ) j (t, γ) => secret (a.val + t.val) (pad (κ t)) (m - j) γ
  move := fun (b, χ) j (t, γ) =>
    if (m - j) % 2 = (b.val + t.val) % 2 then .relay (γ + 1 + Φ (pad (χ t)) (m - j)) (t, pad (χ t) (m - j + 1))
    else .ask (γ + 1 + pad (χ t) (m - j))
  legal := fun (b, χ) j _ (t, γ) _ (t', γ') => by
    simp only [show m - (j + 1) + 1 = m - j by omega]
    grind
  announce c := c
  keeps := fun (a, κ) c => decide (c (a, 1) = pad (κ a) 0)
  bitA := fun (a, _) => a
  bitB := fun (b, _) _ => b

variable {m : ℕ} (a b : F2) (ω : Fresh m × Fresh m)

/-- Bob's choices in track `t`. -/
def choices (t : F2) : ℕ → F2 := choice (a.val + t.val) (b.val + t.val) (pad (ω.1 t)) (pad (ω.2 t))

/-- Alice checks the track in which her parity is even. -/
abbrev Accepts : Prop := choices a b ω a 0 = pad (ω.1 a) 0

theorem kinds_eq (j : ℕ) (s : F2 × F2) :
    (attempt m).kinds ((a, ω.1), (b, ω.2)) j s = s.2 + 1 + choices a b ω s.1 (m - j) := by
  simp only [Attempt.kinds, attempt, choices, choice]
  split_ifs <;> simp only [Move.kind_ask, Move.kind_relay]
  ring

theorem kept_eq : (attempt m).kept ((a, ω.1), (b, ω.2)) = decide (Accepts a b ω) := by
  show decide ((attempt m).kinds ((a, ω.1), (b, ω.2)) m (a, 1) = pad (ω.1 a) 0) = _
  simp only [kinds_eq, Nat.sub_self, CharTwo.add_self_eq_zero, zero_add]

/-- The view of a kept attempt, as a function of Bob's choices. -/
def viewOf (c : F2 → Fin (m + 1) → F2) : Attempt.View m (F2 × F2) where
  kind := fun j (t, γ) => γ + 1 + pad (c t) (m - j)
  secret := fun j (t, γ) => (γ + 1 + pad (c t) (m - j)) * (pad (c t) (m - (j + 1)) + Φ (pad (c t)) (m - (j + 1)))
  announced := fun (t, γ) => γ + 1 + c t 0
  kept := true

theorem view_eq (accepts : Accepts a b ω) :
    (attempt m).view ((a, ω.1), (b, ω.2)) = viewOf fun t i => choices a b ω t i := by
  have entry (t j) : pad (fun i : Fin (m + 1) => choices a b ω t i) (m - j) = choices a b ω t (m - j) := dite_eq_left (by omega)
  have sums (t j) : Φ (pad fun i : Fin (m + 1) => choices a b ω t i) (m - j) = Φ (choices a b ω t) (m - j) :=
    Φ_congr fun k _ _ => dite_eq_left (by omega)
  simp only [Attempt.view, viewOf, funext (kinds_eq a b ω _), kept_eq, entry, sums, Nat.sub_self]
  refine Attempt.View.ext rfl (funext₂ fun j (t, γ) => ?_) rfl (decide_eq_true accepts)
  dsimp only
  obtain rfl | empty := (by decide : ∀ u v : F2, u = v ∨ u + 1 + v = 0) γ (choices a b ω t (m - j))
  · refine congrArg _ (Eq.trans ?_ (secret_eq (fun even => ?_) _))
    · rw [show m - (j + 1) + 1 = m - j by omega]
      rfl
    · rwa [(by decide : ∀ a t : F2, (a.val + t.val) % 2 = 0 → t = a) _ _ even]
  · rw [empty, zero_mul, zero_mul]

/-- **Lemma 14.4, the check.** It fails with probability 1/2 if the bits differ, and never if they agree. -/
theorem pr_accepts : (unif (Fresh m × Fresh m)).pr (Accepts a b) = if a = b then 1 else 1 / 2 := by
  have parity : 0 % 2 = (b.val + a.val) % 2 ↔ a = b := by revert a b; decide
  split_ifs with same
  · refine Law.pr_eq_one _ fun ω => ?_
    rw [Accepts, choices, choice, ite_eq_left (parity.2 same), secret, ite_eq_left (by omega), Φ_zero, add_zero]
  · have one (u : F2) : ((unif (Fresh m)).pr fun χ => χ a 0 = u) = 1 / 2 := by
      rw [unif_pi, Law.pr_pi_apply (fun _ : F2 => unif (Fin (m + 2) → F2)) a fun v => v 0 = u, unif_pi,
        Law.pr_pi_apply (fun _ : Fin (m + 2) => unif F2) 0 (· = u), pr_unif_eq, ZMod.card]
      norm_num
    rw [Law.pr_congr _ (F := fun ω : Fresh m × Fresh m => ω.2 a 0 = ω.1 a 0) fun ω => by
      rw [Accepts, choices, choice, ite_eq_right (mt parity.1 same)]; rfl, pr_unif_prod]
    simp only [one, Law.ex_const]

/-- **Lemma 14.4, the choices.** They are uniform in an accepted attempt, since they are linear in the fresh bits and can be
shifted at will without disturbing the check. -/
theorem ex_accepts (g : (F2 → Fin (m + 1) → F2) → ℝ) :
    ((unif (Fresh m × Fresh m)).ex fun ω => if Accepts a b ω then g fun t i => choices a b ω t i else 0) =
      (unif (Fresh m × Fresh m)).pr (Accepts a b) * (unif _).ex g := by
  have shift (c : F2 → Fin (m + 1) → F2) :
      ((unif (Fresh m × Fresh m)).ex fun ω => if Accepts a b ω then g fun t i => choices a b ω t i else 0) =
        (unif (Fresh m × Fresh m)).ex fun ω =>
          if Accepts a b ω then g ((fun t (i : Fin (m + 1)) => choices a b ω t i) + c) else 0 := by
    let δ : Fresh m × Fresh m := (fun t k => pad (c t) k + Φ (pad (c t)) k, fun t k => pad (c t) k)
    have moved (ω t) (i : Fin (m + 1)) : choices a b (ω + δ) t i = choices a b ω t i + c t i := by
      have target : choices a b δ t i = pad (c t) i :=
        choice_eq (fun k _ => pad_of_lt (δ.1 t) (by omega)) fun k _ => pad_of_lt (δ.2 t) (by omega)
      rw [← pad_of_lt (c t) i.2, ← target]
      simp only [choices, Prod.fst_add, Prod.snd_add, Pi.add_apply, pad_add, choice_add]
    have check (ω) : Accepts a b (ω + δ) ↔ Accepts a b ω := by
      have : pad ((ω + δ).1 a) 0 = pad (ω.1 a) 0 + c a 0 := by simp [pad, δ, Φ_zero]
      rw [Accepts, this, show choices a b (ω + δ) a 0 = _ from moved ω a 0, add_left_inj]
      rfl
    rw [← ex_unif_comp (law_add_right δ)]
    simp only [check, moved]
    rfl
  refine ((Law.ex_const (unif _) _).symm.trans (Law.ex_congr _ shift)).trans ?_
  rw [Law.ex_comm, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun ω => ?_
  split_ifs
  · rw [ex_unif_comp (law_add_left _), one_mul]
  · simp

theorem ex_score (u : F2) (f : Attempt.View m (F2 × F2) → ℝ) :
    ((unif (Fresh m × Fresh m)).ex fun ω =>
      (attempt m).score u ((a, ω.1), (b, ω.2)) * f ((attempt m).view ((a, ω.1), (b, ω.2)))) =
      (if b = u then 1 else -1) * ((if a = b then 1 else 1 / 2) * (unif _).ex fun c => f (viewOf c)) := by
  rw [← pr_accepts (m := m), ← ex_accepts, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun ω => ?_
  by_cases accepts : Accepts a b ω
  · rw [Attempt.score, kept_eq, ite_eq_left (decide_eq_true accepts), ite_eq_left accepts, view_eq a b ω accepts]
    rfl
  · rw [Attempt.score, kept_eq, ite_eq_right (mt of_decide_eq_true accepts), ite_eq_right accepts, zero_mul, mul_zero]

theorem ex_plans (f : (F2 × Fresh m) × F2 × Fresh m → ℝ) : (attempt m).plans.ex f =
    (unif F2).ex fun a => (unif F2).ex fun b => (unif (Fresh m × Fresh m)).ex fun ω => f ((a, ω.1), (b, ω.2)) := by
  simp only [Attempt.plans, attempt, Law.ex_prod, ex_unif_pair]
  exact Law.ex_congr _ fun a => Law.ex_comm ..

theorem hides : (attempt m).Hides := fun f => by
  simp only [ex_plans, ex_score, ex_unif_F2, zero_ne_one, one_ne_zero, ite_true, ite_false]
  ring

theorem correlation_eq : (attempt m).correlation = 1 / 4 := by
  have mean (a b u) := ex_score (m := m) a b u fun _ => 1
  simp only [mul_one, Law.ex_const] at mean
  show ((attempt m).plans.ex fun w => (attempt m).score w.1.1 w) = _
  norm_num [ex_plans, mean, ex_unif_F2]

end AnyHardCode.Track
