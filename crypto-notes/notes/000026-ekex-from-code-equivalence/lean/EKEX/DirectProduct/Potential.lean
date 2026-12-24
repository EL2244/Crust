import EKEX.DirectProduct.Amplifies
import EKEX.DirectProduct.Experiments
import EKEX.DirectProduct.Height
import EKEX.DirectProduct.OneFlip

/-! # Classical guesses: one step of the potential

Classical queries can be listed. We count those that are right about the bits of some runs. If the bit of one more run is hidden,
asking for it as well should halve the count. A smaller decrease means that the guesses predict that bit. -/

noncomputable section
namespace EKEX
open Finset Function

section
variable {W : ℕ} (J : Finset (Fin W)) (o : Fin W) (e : ℕ) (t : Fin W → Bool) (l : List (Fin W → Bool))

/-- The number of guesses that agree with `t` on `J`, in units of what 2ᵉ blind guesses would achieve. -/
def score : ℝ := (l.countP fun y => ∀ i ∈ J, y i = t i) * (2 ^ #J / 2 ^ e)

/-- How far these guesses lean towards the bit 1 at the position `o`. -/
def leaning : ℝ := lean (matching J o t l false * (2 ^ (#J + 1) / 2 ^ e)) (matching J o t l true * (2 ^ (#J + 1) / 2 ^ e))

theorem score_nonneg : 0 ≤ score J e t l := by unfold score; positivity

theorem score_eq : score J e t l =
    (matching J o t l false * (2 ^ (#J + 1) / 2 ^ e) + matching J o t l true * (2 ^ (#J + 1) / 2 ^ e)) / 2 := by
  have : (l.countP fun y => ∀ i ∈ J, y i = t i) = matching J o t l false + matching J o t l true := by
    unfold matching
    induction l with
    | nil => rfl
    | cons y l ih =>
      simp only [List.countP_cons, ih, Bool.decide_and]
      cases decide (∀ i ∈ J, y i = t i) <;> cases y o <;> simp <;> omega
  rw [score, this]
  push_cast
  ring

theorem height_score_insert (new : o ∉ J) :
    height (score (insert o J) e t l) ≤ height (score J e t l) + (if t o then 1 else -1) * leaning J o e t l := by
  have : score (insert o J) e t l = matching J o t l (t o) * (2 ^ (#J + 1) / 2 ^ e) := by
    simp only [score, matching, card_insert_of_notMem new, forall_mem_insert, and_comm]
  rw [this, score_eq J o, leaning]
  cases t o
  · rw [ite_eq_right Bool.false_ne_true, neg_one_mul, ← lean_comm, add_comm (_ * _)]
    exact height_le_add_lean (by positivity) (by positivity)
  · rw [ite_eq_left rfl, one_mul]
    exact height_le_add_lean (by positivity) (by positivity)

theorem abs_leaning_mul_gain_le (h : ℕ) : |leaning J o (e + h) t l| * gain h ≤ height (score J e t l) := by
  refine (abs_lean_mul_gain_le (by positivity) (by positivity) h).trans_eq ?_
  rw [← score_eq, score, score, pow_add]
  congr 1
  field_simp

end

namespace Layout
variable {W : ℕ} (L : Layout W) (S : Finset (Fin W))

/-- In each half-batch, at most `M` of the runs that are not hidden have the same bit. -/
def Even (M : ℕ) (t : Fin W → Bool) : Prop := ∀ g x, #{j | L.half j = g ∧ j ∉ S ∧ t j = x} ≤ M

instance (M : ℕ) : DecidablePred (L.Even S M) := fun _ => inferInstanceAs (Decidable (∀ _ _, _))

/-- The runs `o` and `j` have different bits, and at least `k` more runs of their half-batch have that of `j`. -/
def Near (o j : Fin W) (k : ℕ) (t : Fin W → Bool) : Prop :=
  t o ≠ t j ∧ k ≤ #{i | (L.half i = L.half o ∧ i ≠ o ∧ i ≠ j) ∧ t i = t j}

instance (o j : Fin W) (k : ℕ) : DecidablePred (L.Near o j k) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

variable {L S} {F : Finset (Fin W)} {M : ℕ} {t t' : Fin W → Bool} {o j : Fin W}

theorem even_congr (same : ∀ j ∉ S, t j = t' j) : L.Even S M t ↔ L.Even S M t' :=
  forall₂_congr fun g x => by rw [filter_congr (q := fun j => L.half j = g ∧ j ∉ S ∧ t' j = x) fun j _ => by grind]

theorem Even.load_le (even : L.Even S M t) (F g x) : L.load F g t x ≤ M + #F + #(L.movable S F g t x) := by
  refine (card_le_card fun j => ?_).trans ((card_union_le _ (L.movable S F g t x)).trans
    (Nat.add_le_add_right ((card_union_le _ F).trans (Nat.add_le_add_right (even g x) _)) _))
  simp only [mem_union, mem_filter, mem_movable]
  tauto

/-- Another run has to give up its bit only near the limit, and then it is one of many. -/
theorem other_le (even : L.Even S M t) {c : ℕ} (few : #F ≤ c) (room : M + c < L.degree) :
    0 ≤ L.other S F o j t ∧ L.other S F o j t ≤ if L.Near o j (L.degree - 1 - c) t then 2 / (L.degree - M - c + 1 : ℝ) else 0 := by
  have wide : (M + c : ℝ) < L.degree := by exact_mod_cast room
  have cap : 0 ≤ 2 / (L.degree - M - c + 1 : ℝ) := div_nonneg zero_le_two (by linarith)
  unfold other
  by_cases h : t o ≠ t j ∧ L.degree ≤ L.load F (L.half o) t (t j)
  swap
  · rw [ite_eq_right h]; exact ⟨le_rfl, by split_ifs <;> simp [cap]⟩
  have near : L.Near o j (L.degree - 1 - c) t := ⟨h.1, by
    have := (card_le_card (s := {i | L.half i = L.half o ∧ (i ∈ F ∨ t i = t j)})
      (t := insert j (F ∪ {i ∈ (univ : Finset (Fin W)) | (L.half i = L.half o ∧ i ≠ o ∧ i ≠ j) ∧ t i = t j})) fun i => by
        simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and]; grind).trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
    have := h.2.trans this
    omega⟩
  have load := even.load_le F (L.half o) (t j)
  have := (L.share_mem S F (L.half o) t (t j)).1
  rw [ite_eq_left h, ite_eq_left near]
  refine ⟨by positivity, ?_⟩
  rw [share, ite_eq_left h.2]
  generalize #(L.movable S F (L.half o) t (t j)) = w at load
  have many : (L.degree : ℝ) ≤ M + c + w := by exact_mod_cast (by omega : L.degree ≤ M + c + w)
  have kept : ((L.degree + w - L.load F (L.half o) t (t j) : ℕ) : ℝ) ≤ w := Nat.cast_le.mpr (by omega)
  have pos : (0 : ℝ) < w := by linarith
  calc _ ≤ 2 * ((w : ℝ) / (w + 1)) / w := by gcongr
    _ = 2 / (w + 1 : ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)

end Layout

namespace Pattern
variable {P : Protocol} {R : RunModel P} (π : Pattern R) (guesses : P.Messages → Law (List P.String)) (M : ℕ)
  (F : Finset (Fin P.runs)) (views : Fin P.runs → R.View)

/-- Eve's guesses, given the target bits. -/
def lists (t : P.String) : Law (List P.String) :=
  (R.actual π.hidden F t).bind fun a => (π.messages ∅ F views a).bind guesses

/-- The mean of a function of the target bits and the guesses, with the weight `ω`, over the even target bits. -/
def weighted (ω : P.String → ℝ) (φ : P.String → List P.String → ℝ) : ℝ :=
  (unif P.String).ex fun t => (if R.Even π.hidden M t then ω t else 0) * (π.lists guesses F views t).ex (φ t)

def potential (J : Finset (Fin P.runs)) (e : ℕ) : ℝ := π.weighted guesses M F views 1 fun t l => height (score J e t l)

/-- By how much `φ` predicts the bit of the run `j` from its view, when the other runs are drawn around that view. -/
def advantage (j : Fin P.runs) (ω : P.String → ℝ) (φ : P.String → List P.String → ℝ) : ℝ :=
  R.realRun.ex fun z => (if z.2 then 1 else -1) * π.weighted guesses M (insert j F) (update views j z.1) ω φ

variable {π guesses M F views} {J : Finset (Fin P.runs)} {o j : Fin P.runs} {e : ℕ}

/-- The change of one actual bit is an advantage in predicting it. -/
theorem advantage_eq (hidden : j ∈ π.hidden) (free : j ∉ F) (first : #F < R.firstDegree) (spare : R.size + #F < 2 * R.degree)
    (room : M + #F < R.degree) (ω : P.String → ℝ) (φ : P.String → List P.String → ℝ) :
    2 * π.advantage guesses M F views j ω φ = (unif P.String).ex fun t => (if R.Even π.hidden M t then ω t else 0) *
      (R.actual π.hidden (insert j F) t).ex (Layout.change (fun a => ((π.messages ∅ F views a).bind guesses).ex (φ t)) j true) := by
  simp only [advantage, weighted, ← Law.ex_const_mul (unif P.String)]
  rw [Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun t => ?_
  split_ifs with even
  swap
  · simp
  simp only [mul_left_comm _ (ω t), Law.ex_const_mul R.realRun]
  simp only [lists, Law.ex_bind (R.actual _ _ _), ← Law.ex_const_mul (R.actual _ _ _) (if _ then _ else _)]
  rw [Law.ex_comm, ← Law.ex_const_mul _ 2]
  refine congrArg _ (Law.ex_congr_support _ fun a ha => ?_)
  have count := card_insert_of_notMem free
  have loads := Layout.load_actual_le (g := R.half j) (by omega)
    (fun x => by have := even.load_le (insert j F) (R.half j) x; omega) ha
  have drawn (b : Bool) : π.messages ∅ F views (update a j b) =
      ((R.hidden b).bind R.alone).bind fun v => π.messages ∅ (insert j F) (update views j v) a := by
    rw [π.messages_eq_bind free ⟨first, fun x => lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun i => by
      simp only [mem_filter, mem_insert, update_apply]; grind).mpr ⟨j, by simp⟩)) (loads x)⟩]
    simp only [draw, notMem_empty, hidden, ite_true, ite_false, update_self]
    exact Law.bind_congr _ fun v => π.messages_congr (fun _ _ => Iff.rfl) fun i hi _ => update_of_ne (by grind) ..
  simp only [Layout.change, drawn, RunModel.realRun, Law.ex_bind, Law.ex_map, ex_unif_bool, Law.ex_const_mul]
  norm_num [Law.ex_neg]
  ring

/-- **One more position** raises the potential only by advantages in predicting single bits, and not at all if the run has a fixed
view. -/
theorem potential_insert_le (hidden : o ∈ π.hidden) (new : o ∉ J) (first : #F < R.firstDegree)
    (spare : R.size + #F < 2 * R.degree) (room : M + #F < R.degree) :
    π.potential guesses M F views (insert o J) e ≤ π.potential guesses M F views J e + if o ∈ F then 0 else
      π.advantage guesses M F views o (R.own π.hidden F o) (leaning J o e) -
        ∑ j ∈ R.neighbours π.hidden F o, π.advantage guesses M F views j (R.other π.hidden F o j) (leaning J o e) := by
  let ok (t : P.String) : ℝ := if R.Even π.hidden M t then 1 else 0
  have rise : π.potential guesses M F views (insert o J) e ≤ π.potential guesses M F views J e +
      (unif P.String).ex fun t => ok t * ((if t o then 1 else -1) * (π.lists guesses F views t).ex (leaning J o e t)) := by
    simp only [potential, weighted, Pi.one_apply, ← Law.ex_add]
    refine Law.ex_mono _ fun t => ?_
    rw [← mul_add, ← Law.ex_const_mul _ (if t o then _ else _), ← Law.ex_add]
    exact mul_le_mul_of_nonneg_left (Law.ex_mono _ fun l => height_score_insert J o e t l new) (by split_ifs <;> simp)
  refine rise.trans_eq (congrArg _ ?_)
  have even (t b) : R.Even π.hidden M (update t o b) ↔ R.Even π.hidden M t :=
    Layout.even_congr fun j hj => update_of_ne (ne_of_mem_of_not_mem hidden hj).symm ..
  have blind (t : P.String) (b) : leaning J o e (update t o b) = leaning J o e t := by
    have (y : P.String) : (∀ i ∈ J, y i = update t o b i) ↔ ∀ i ∈ J, y i = t i :=
      forall₂_congr fun i hi => by rw [update_of_ne (ne_of_mem_of_not_mem hi new)]
    funext l
    simp only [leaning, matching, this]
  rw [ex_unif_update o]
  simp only [ok, even, blind, ex_unif_bool, update_self, ite_true, Bool.false_eq_true, ite_false]
  split_ifs with fixed
  · have this (t b) : π.lists guesses F views (update t o b) = π.lists guesses F views t := by
      rw [lists, Layout.actual_update fixed, Law.map_bind]
      exact Law.bind_congr _ fun a => by
        rw [π.messages_congr (a' := a) (fun _ _ => Iff.rfl) fun i hi _ => update_of_ne (ne_of_mem_of_not_mem fixed hi).symm ..]
    simp only [this]
    exact (Law.ex_congr _ fun t => by ring).trans (Law.ex_const _ 0)
  let Φ (t a : P.String) : ℝ := ((π.messages ∅ F views a).bind guesses).ex (leaning J o e t)
  have effects : 2 * (π.advantage guesses M F views o (R.own π.hidden F o) (leaning J o e) -
      ∑ j ∈ R.neighbours π.hidden F o, π.advantage guesses M F views j (R.other π.hidden F o j) (leaning J o e)) =
      (unif P.String).ex fun t => ok t * R.effects π.hidden F (Φ t) o true t := by
    rw [mul_sub, mul_sum, advantage_eq hidden fixed first spare room, sum_congr rfl fun j hj =>
      advantage_eq (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2.1 first spare room _ _, ← Law.ex_sum, ← Law.ex_sub]
    exact Law.ex_congr _ fun t => by
      by_cases h : R.Even π.hidden M t
      · simp only [ok, h, ite_true, one_mul]; rfl
      · simp [ok, h]
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [effects, ← Law.ex_const_mul]
  conv_rhs => rw [ex_unif_update o]
  refine Law.ex_congr _ fun t => ?_
  have same (b) : Φ (update t o b) = Φ t := by simp only [Φ, blind]
  simp only [ok, even, same, ex_unif_bool]
  split_ifs with h
  · have := Layout.actual_flip (t := t) spare hidden fixed (Φ t) fun b x => by
      have := ((even t b).mpr h).load_le F (R.half o) x; omega
    have unfolded (t') : (π.lists guesses F views t').ex (leaning J o e t) = (R.actual π.hidden F t').ex (Φ t) := rfl
    simp only [unfolded]
    linarith
  · simp

end Pattern
end EKEX
