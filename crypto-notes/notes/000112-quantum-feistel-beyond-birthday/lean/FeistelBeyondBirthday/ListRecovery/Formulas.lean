import Shared.Probability.Events

/-! # Sets of plaintexts with a short description

A set of plaintexts is described by a Boolean formula in the statements "in round `h` it reads the entry `y`". A formula is a
property of the sequence of entries read, so it is chosen without knowing the key. There are few short formulas, and a union bound
can run over all of them. -/

noncomputable section
namespace FeistelBeyondBirthday.ListRecovery
open Finset

variable {G : Type} {I J : Set ℕ} {F F' : (ℕ → G) → Prop} {n : ℕ} {s s' : ℝ}

/-- `F` has a formula with `n` leaves that mentions only the rounds in `I`. -/
inductive HasFormula (I : Set ℕ) : ((ℕ → G) → Prop) → ℕ → Prop
  | const (v : Bool) : HasFormula I (fun _ => v) 1
  | literal {h : ℕ} (mem : h ∈ I) (y : G) (v : Bool) : HasFormula I (fun z => z h = y ↔ v) 1
  | and {F F' n n'} : HasFormula I F n → HasFormula I F' n' → HasFormula I (fun z => F z ∧ F' z) (n + n')
  | or {F F' n n'} : HasFormula I F n → HasFormula I F' n' → HasFormula I (fun z => F z ∨ F' z) (n + n')

theorem HasFormula.pos (h : HasFormula I F n) : 0 < n := by induction h <;> omega

theorem HasFormula.dependsOn (hF : HasFormula I F n) : DependsOn F I := fun z z' same => by
  induction hF with
  | const => rfl
  | literal mem => simp only [same _ mem]
  | and _ _ ih ih' => exact congrArg₂ And ih ih'
  | or _ _ ih ih' => exact congrArg₂ Or ih ih'

/-- `F` has a formula with at most `s` leaves that mentions only the rounds in `I`. -/
def Describable (I : Set ℕ) (F : (ℕ → G) → Prop) (s : ℝ) : Prop := ∃ n, HasFormula I F n ∧ n ≤ s

namespace Describable

theorem one_le (h : Describable I F s) : 1 ≤ s :=
  let ⟨_, hF, hn⟩ := h
  (Nat.one_le_cast.2 hF.pos).trans hn

theorem congr (h : Describable I F s) (same : ∀ z, F z ↔ F' z) (hs : s ≤ s') : Describable I F' s' := by
  obtain rfl : F = F' := funext fun z => propext (same z)
  exact h.imp fun _ h => ⟨h.1, h.2.trans hs⟩

theorem mono (h : Describable I F s) (sub : I ⊆ J) : Describable J F s := by
  refine h.imp fun n => And.imp_left fun hF => ?_
  clear h
  induction hF with
  | const v => exact .const v
  | literal mem y v => exact .literal (sub mem) y v
  | and _ _ ih ih' => exact ih.and ih'
  | or _ _ ih ih' => exact ih.or ih'

theorem and : Describable I F s → Describable I F' s' → Describable I (fun z => F z ∧ F' z) (s + s')
  | ⟨_, h, hn⟩, ⟨_, h', hn'⟩ => ⟨_, h.and h', (Nat.cast_add _ _).trans_le (add_le_add hn hn')⟩

theorem or : Describable I F s → Describable I F' s' → Describable I (fun z => F z ∨ F' z) (s + s')
  | ⟨_, h, hn⟩, ⟨_, h', hn'⟩ => ⟨_, h.or h', (Nat.cast_add _ _).trans_le (add_le_add hn hn')⟩

theorem not (h : Describable I F s) : Describable I (fun z => ¬F z) s := by
  refine h.imp fun n => And.imp_left fun hF => ?_
  clear h
  induction hF with
  | const v => simpa using HasFormula.const (G := G) (I := I) (!v)
  | literal mem y v => have := HasFormula.literal mem y (!v); cases v <;> simpa using this
  | and _ _ ih ih' => simpa only [not_and_or] using ih.or ih'
  | or _ _ ih ih' => simpa only [not_or] using ih.and ih'

theorem exists_mem {ι : Type} {F : ι → (ℕ → G) → Prop} {s : ι → ℝ} (h : ∀ j, Describable I (F j) (s j)) (S : Finset ι) :
    Describable I (fun z => ∃ j ∈ S, F j z) (∑ j ∈ S, s j + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact congr (s := 1) ⟨1, .const false, by simp⟩ (by simp) (by simp)
  | insert j S hj ih => exact ((h j).or ih).congr (by simp) (by rw [sum_insert hj, add_assoc])

/-- A list of entries describes the plaintexts that read one of them. -/
theorem mem {h : ℕ} (hI : h ∈ I) (L : Finset G) : Describable I (fun z => z h ∈ L) (#L + 1) :=
  (exists_mem (s := fun _ => 1) (fun y => ⟨1, .literal hI y true, by simp⟩) L).congr (by simp) (by simp)

end Describable

/-- **A union bound over all formulas.** It is Kraft's inequality: if `x` is small against the number of possible leaves, then the
weights `x ^ n` of all formulas add up to at most `1 / 4`. -/
theorem pr_exists_formula_le [Fintype G] {Ω : Type} (μ : Law Ω) {r : ℕ} (hI : ∀ h ∈ I, h < r) {x c : ℝ} (hx : 0 ≤ x)
    (small : 16 * (1 + r * Fintype.card G) * x ≤ 1) (hc : 0 ≤ c) (bad : ((ℕ → G) → Prop) → ℕ → Ω → Prop)
    (rare : ∀ F n, HasFormula I F n → μ.pr (bad F n) ≤ c * x ^ n) :
    (μ.pr fun ω => ∃ F n, HasFormula I F n ∧ bad F n ω) ≤ c / 4 := by
  suffices bounded : ∀ d, (μ.pr fun ω => ∃ F n, n ≤ d ∧ HasFormula I F n ∧ bad F n ω) ≤ c / 4 by
    choose! F n h using fun ω (h : ∃ F n, HasFormula I F n ∧ bad F n ω) => h
    exact (μ.pr_mono_support fun ω hω hb => ⟨F ω, n ω, le_sup hω, h ω hb⟩).trans (bounded (μ.support.sup n))
  intro d
  induction d generalizing c bad with
  | zero => exact (μ.pr_eq_zero fun ω ⟨F, n, hn, hF, _⟩ => hF.pos.not_ge hn).trans_le (by positivity)
  | succ d ih =>
    have consts := μ.pr_exists_le_card_mul_const fun v => rare _ _ (.const v)
    have literals := μ.pr_exists_mem_le_card_mul (range r ×ˢ (univ : Finset (G × Bool))) (p := c * x ^ 1)
      (E := fun a ω => a.1 ∈ I ∧ bad (fun z => z a.1 = a.2.1 ↔ a.2.2) 1 ω) fun a _ => by
        by_cases mem : a.1 ∈ I
        · exact (μ.pr_mono fun _ => And.right).trans (rare _ _ (.literal mem _ _))
        · exact (μ.pr_eq_zero fun _ h => mem h.1).trans_le (by positivity)
    have gates (op : Prop → Prop → Prop)
        (closed : ∀ {F F' : (ℕ → G) → Prop} {n n'}, HasFormula I F n → HasFormula I F' n' →
          HasFormula I (fun z => op (F z) (F' z)) (n + n')) :
        (μ.pr fun ω => ∃ F n, n ≤ d ∧ HasFormula I F n ∧
          ∃ F' n', n' ≤ d ∧ HasFormula I F' n' ∧ bad (fun z => op (F z) (F' z)) (n + n') ω) ≤ c / 4 / 4 :=
      ih (by positivity) _ fun F n hF => (ih (c := c * x ^ n) (by positivity) _ fun F' n' hF' =>
        (rare _ _ (closed hF hF')).trans_eq (by ring)).trans_eq (by ring)
    refine (μ.pr_le_add ?_).trans ((add_le_add ((μ.pr_or_le _ _).trans (add_le_add consts literals))
      ((μ.pr_or_le _ _).trans (add_le_add (gates And .and) (gates Or .or)))).trans ?_)
    · rintro ω ⟨F, n, hn, hF, hb⟩
      cases hF with
      | const v => exact .inl (.inl ⟨v, hb⟩)
      | @literal h mem y v => exact .inl (.inr ⟨(h, y, v), by simpa using hI h mem, mem, hb⟩)
      | and h h' => have := h.pos; have := h'.pos; exact .inr (.inl ⟨_, _, by omega, h, _, _, by omega, h', hb⟩)
      | or h h' => have := h.pos; have := h'.pos; exact .inr (.inr ⟨_, _, by omega, h, _, _, by omega, h', hb⟩)
    · simp only [card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_bool]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left small hc]

end FeistelBeyondBirthday.ListRecovery
