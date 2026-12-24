import LearningDnf.Background.Chance

/-! # Rejection sampling with a fixed budget

A trial is a pair of a bit, which says whether it is accepted, and a value. Each of s slots takes the first accepted one of
its own n trials. If all slots are filled, they hold independent samples of an accepted trial. -/

noncomputable section
namespace LearningDnf.Boosting
open Pke Finset Chance

variable {α β Ω Ω' : Type} {n s : ℕ}

/-- `Fin.comp_cons`, in the form in which it occurs under an expectation. -/
private theorem comp_cons (g : α → β) (a : α) (ρ : Fin n → α) :
    (fun r => g ((Fin.cons a ρ : Fin (n + 1) → α) r)) = Fin.cons (g a) fun r => g (ρ r) := Fin.comp_cons g a ρ

variable [Zero β]

def firstAccepted : {n : ℕ} → (Fin n → F2 × β) → F2 × β
  | 0, _ => (0, 0)
  | _ + 1, z => if (z 0).1 = 1 then z 0 else firstAccepted (Fin.tail z)

/-- Whether all slots were filled, and their contents. -/
def collect (z : Fin s → Fin n → F2 × β) : F2 × (Fin s → β) :=
  (∏ r, (firstAccepted (z r)).1, fun r => (firstAccepted (z r)).2)

theorem hasCirc_firstAccepted [Bits β] (n : ℕ) :
    HasCirc (fun z : Fin n → F2 × β => firstAccepted z) (n * (3 * len (F2 × β))) := by
  induction n with
  | zero => exact (IsProj.const ((0, 0) : F2 × β)).hasCirc
  | succ n ih =>
    have head : IsProj fun z : Fin (n + 1) → F2 × β => z 0 := by fun_prop
    exact ((head.fst.hasCirc (s := 0)).ite (head.hasCirc (s := 0)) (ih.comp_proj IsProj.id.tail)).mono (le_of_eq (by ring))

theorem hasCirc_collect [Bits β] {M : ℕ} (two : 2 ≤ M) (hs : s ≤ M) (hn : n ≤ M) (short : len (F2 × β) ≤ M) :
    HasCirc (fun z : Fin s → Fin n → F2 × β => collect z) (M ^ 6) := by
  have slot (r : Fin s) : HasCirc (fun z : Fin s → Fin n → F2 × β => firstAccepted (z r)) (n * (3 * len (F2 × β))) :=
    (hasCirc_firstAccepted n).comp_proj (by fun_prop)
  refine ((HasCirc.prod univ fun r _ => IsProj.id.fst.comp_circ (slot r)).prodMk
    (HasCirc.pi_const (f := fun z r => (firstAccepted (z r)).2) fun r => IsProj.id.snd.comp_circ (slot r))).mono ?_
  rw [card_univ, Fintype.card_fin]
  monomial_bound two

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

/-- The mean over an event is its probability times the conditional mean. -/
theorem ex_ite_eq (E : Ω → Prop) [DecidablePred E] [Nonempty {ω // E ω}] (g : Ω → ℝ) :
    ((unif Ω).ex fun ω => if E ω then g ω else 0) = (unif Ω).pr E * (unif {ω // E ω}).ex fun ω => g ω.1 := by
  have := Fintype.ofFinite Ω
  have pos : (0 : ℝ) < Fintype.card {ω // E ω} := Nat.cast_pos.2 Fintype.card_pos
  rw [ex_unif, ex_unif, pr_unif, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← Fintype.card_subtype,
    ← sum_filter, sum_subtype (p := E) _ (by simp), div_mul_div_comm, mul_comm (Fintype.card Ω : ℝ),
    mul_div_mul_left _ _ pos.ne']

omit [Zero β] in
theorem ex_all_succeed {Y : Ω → F2 × β} {X : Ω' → β} {p : ℝ}
    (h : ∀ g : β → ℝ, ((unif Ω).ex fun ω => if (Y ω).1 = 1 then g (Y ω).2 else 0) = p * (unif Ω').ex fun ω => g (X ω))
    (φ : (Fin s → β) → ℝ) :
    ((unif (Fin s → Ω)).ex fun ω => if ∏ r, (Y (ω r)).1 = 1 then φ fun r => (Y (ω r)).2 else 0) =
      p ^ s * (unif (Fin s → Ω')).ex fun ω => φ fun r => X (ω r) := by
  induction s with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, φ = fun _ => c := ⟨φ nofun, funext fun _ => congrArg φ (funext nofun)⟩
    simp
  | succ s ih =>
    have := h fun b => p ^ s * (unif (Fin s → Ω')).ex fun ω => φ (Fin.cons b fun r => X (ω r))
    rw [Law.ex_const_mul, ← mul_assoc, ← pow_succ'] at this
    rw [ex_cons, ex_cons]
    simp only [comp_cons X]
    refine Eq.trans (ex_congr _ fun a => ?_) this
    rw [← ih fun y => φ (Fin.cons (Y a).2 y)]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, F2.mul_eq_one_iff, comp_cons fun ω => (Y ω).2]
    by_cases first : (Y a).1 = 1
    · simp only [first, true_and, ite_true]
    · simp only [first, false_and, ite_false, Law.ex_const]

variable (trial : Ω → F2 × β) [Nonempty {ω // (trial ω).1 = 1}]

theorem ex_firstAccepted (n : ℕ) (g : β → ℝ) :
    ((unif (Fin n → Ω)).ex fun ω =>
      if (firstAccepted fun j => trial (ω j)).1 = 1 then g (firstAccepted fun j => trial (ω j)).2 else 0) =
    (1 - (1 - (unif Ω).pr fun ω => (trial ω).1 = 1) ^ n) * (unif {ω // (trial ω).1 = 1}).ex fun ω => g (trial ω.1).2 := by
  induction n with
  | zero => simp [firstAccepted]
  | succ n ih =>
    generalize later : (1 - (1 - (unif Ω).pr fun ω => (trial ω).1 = 1) ^ n) * _ = c at ih
    rw [ex_cons]
    refine (ex_congr _ (ψ := fun a => (if (trial a).1 = 1 then g (trial a).2 - c else 0) + c) fun a => ?_).trans ?_
    · simp only [comp_cons trial, firstAccepted, Fin.cons_zero, Fin.tail_cons]
      by_cases first : (trial a).1 = 1
      · simp only [first, ite_true, Law.ex_const, sub_add_cancel]
      · simp only [first, ite_false, ih, zero_add]
    · rw [Law.ex_add, ex_ite_eq, Law.ex_sub, Law.ex_const, Law.ex_const, ← later]
      ring

/-- Given that all slots are filled, their contents are independent accepted values. -/
theorem ex_collect (φ : (Fin s → β) → ℝ) :
    ((unif (Fin s → Fin n → Ω)).ex fun ω =>
      if (collect fun r j => trial (ω r j)).1 = 1 then φ (collect fun r j => trial (ω r j)).2 else 0) =
    (1 - (1 - (unif Ω).pr fun ω => (trial ω).1 = 1) ^ n) ^ s *
      (unif (Fin s → {ω // (trial ω).1 = 1})).ex fun ω => φ fun r => (trial (ω r).1).2 :=
  ex_all_succeed (ex_firstAccepted trial n) φ

end LearningDnf.Boosting
