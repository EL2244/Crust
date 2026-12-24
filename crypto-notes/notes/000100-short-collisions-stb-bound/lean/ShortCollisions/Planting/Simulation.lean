import ShortCollisions.Runs.Offline

/-!
# Simulating the online run

A simulation answers a repeated edge as before. It answers any other query either from the oracle, or with a uniform value that
was drawn in advance; then the query is *programmed*. As long as no offline edge is programmed, every view is at least half as
likely as in the real run. (For a function it is exactly as likely.)
-/

noncomputable section
namespace ShortCollisions
open Fintype

variable {Ω Q R V I α β : Type}

namespace Strategy
variable (A : Strategy Q R α) (reply : List R → R → R) (O : Q → R)

/-- The view before time `t`, if after the view `l` the oracle's answer `r` is replaced by `reply l r`. -/
def simulate : ℕ → List R
  | 0 => []
  | t + 1 => reply (simulate t) (O (A.next (simulate t))) :: simulate t

/-- The simulated view, as a function of the oracle's answers. -/
def retell : List R → List R
  | [] => []
  | r :: l => reply (retell l) r :: retell l

/-- The algorithm that performs the simulation. It passes on every query, and ignores the answers that it does not need. -/
def simulator (out : List R → β) : Strategy Q R β := ⟨fun l => A.next (retell reply l), fun l => out (retell reply l)⟩

theorem result_simulator (out : List R → β) (T : ℕ) : (A.simulator reply out).result O T = out (A.simulate reply O T) := by
  refine congrArg out ?_
  induction T with
  | zero => rfl
  | succ t ih => rw [simulate, ← ih]; rfl

@[simp] theorem length_simulate (t : ℕ) : (A.simulate reply O t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [simulate, ih]

theorem simulate_congr {reply reply' : List R → R → R} {t : ℕ} (h : ∀ l, l.length < t → reply' l = reply l) :
    A.simulate reply' O t = A.simulate reply O t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [simulate, simulate, ih fun l lt => h l (by omega), h _ (by simp)]

theorem drop_view {t T : ℕ} (le : t ≤ T) : (A.view O T).drop (T - t) = A.view O t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Nat.le_add_right _ _)

end Strategy

variable [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]

namespace Model
variable (M : Model Ω Q R V) (A : Strategy Q R α)

/-- The view already shows the edge of the next query, and the answer must be `r`. -/
def Recorded (l : List R) (r : R) : Prop := ∃ e ∈ A.trace l, (A.next l, r) = e ∨ (A.next l, r) = M.flip e

open Classical in
/-- The answer that a simulation gives, if the oracle's answer is `r` and `w t` was drawn for the time `t`. -/
def reply (programmed : List R → Prop) (w : ℕ → R) (l : List R) (r : R) : R :=
  if h : ∃ r', M.Recorded A l r' then h.choose else if programmed l then w l.length else r

variable {M A} {F F' : Ω} {t T : ℕ}

/-- In a real run, the view shows the right answer to a repeated edge, and no answer to a new one. -/
theorem recorded_iff {r : R} :
    M.Recorded A (A.view (M.answer F) t) r ↔ ¬M.NewAt A F t ∧ r = M.answer F (A.query (M.answer F) t) := by
  have edge (k q : Q) : (q, r) = (k, M.answer F k) ∨ (q, r) = M.flip (k, M.answer F k) ↔ M.SameEdge F k q ∧ r = M.answer F q := by
    rw [SameEdge, or_and_right, Prod.ext_iff, Prod.ext_iff]
    exact or_congr (and_congr_right fun h : q = k => by rw [h])
      (and_congr_right fun h : q = _ => by rw [h, M.answer_flip])
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨i, lt, rfl⟩ := (A.mem_trace_view _).1 he
    exact ((edge _ _).1 h).imp_left fun same new => new i lt same
  · rintro ⟨old, h⟩
    simp only [NewAt, not_forall, not_not] at old
    obtain ⟨i, lt, same⟩ := old
    exact ⟨_, (A.mem_trace_view _).2 ⟨i, lt, rfl⟩, (edge _ _).2 ⟨same, h⟩⟩

theorem exists_recorded_iff : (∃ r, M.Recorded A (A.view (M.answer F) t) r) ↔ ¬M.NewAt A F t := by simp [recorded_iff]

/-- A simulation on `F'` reproduces the run on `F` if it gets each new answer right. -/
theorem simulate_eq_view {programmed : List R → Prop} {w : ℕ → R}
    (drawn : ∀ t < T, M.NewAt A F t → programmed (A.view (M.answer F) t) → w t = M.answer F (A.query (M.answer F) t))
    (passed : ∀ t < T, M.NewAt A F t → ¬programmed (A.view (M.answer F) t) →
      M.answer F' (A.query (M.answer F) t) = M.answer F (A.query (M.answer F) t)) (le : t ≤ T) :
    A.simulate (M.reply A programmed w) (M.answer F') t = A.view (M.answer F) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Strategy.simulate, ih (Nat.le_of_succ_le le), Strategy.view_succ, reply]
    congr 1
    split_ifs with old program
    · exact (recorded_iff.1 old.choose_spec).2
    · rw [Strategy.length_view]; exact drawn t le (not_not.1 (exists_recorded_iff.not.1 old)) program
    · exact passed t le (not_not.1 (exists_recorded_iff.not.1 old)) program

end Model

/-- **The run cannot notice.** Let `P` be a set of times of online queries. The view of `F` is at most twice as likely as it would be
if the answers at those times were drawn independently. -/
theorem pr_view_le [Fintype I] {M : Model Ω Q R V} (E : Exploration M I) (A : Strategy Q R α) {T : ℕ} (hT : 1 ≤ T)
    (room : 2 * (T * (M.excluded * (card I + T))) ≤ card R) (F : Ω) (P : Finset (Fin T)) (online : ∀ t ∈ P, E.Online A F t) :
    ((E.given F).pr fun F' => A.view (M.answer F') T = A.view (M.answer F) T) ≤
      2 * (((E.given F).pr fun F' => ∀ t : Fin T, M.NewAt A F t → t ∉ P →
        M.answer F' (A.query (M.answer F) t) = M.answer F (A.query (M.answer F) t)) * (1 / card R) ^ P.card) := by
  classical
  let q (t : Fin T) : Q := A.query (M.answer F) t
  let keep (P : Finset (Fin T)) : ℝ := (unif Ω).pr fun F' =>
    E.Same F F' ∧ ∀ t : Fin T, M.NewAt A F t → t ∉ P → M.answer F' (q t) = M.answer F (q t)
  have pos : (0 : ℝ) < card R := Nat.cast_pos.2 card_pos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = M.excluded * (card I + T) / card R := ⟨_, rfl⟩
  have δ_nonneg : 0 ≤ δ := by rw [hδ]; positivity
  have δ_small : T * δ ≤ 1 / 2 := by
    have : 2 * (T * (M.excluded * (card I + T))) ≤ (card R : ℝ) := by exact_mod_cast room
    rw [hδ, ← mul_div_assoc, div_le_iff₀ pos]; linarith
  have δ_le : δ ≤ 1 := by linarith [le_mul_of_one_le_left δ_nonneg (Nat.one_le_cast.2 hT : (1 : ℝ) ≤ T)]
  -- Each answer that is dropped from the view makes it more likely by a factor of nearly `|R|`.
  have drop : (card R * (1 - δ)) ^ P.card * keep ∅ ≤ keep P := by
    induction P using Finset.induction_on with
    | empty => simp
    | insert t P fresh ih =>
      rw [Finset.forall_mem_insert] at online
      let K := Finset.univ.image (E.query F) ∪ (Finset.univ.filter fun s : Fin T => M.NewAt A F s ∧ s ∉ insert t P).image q
      have mem (p : Q → Prop) : (∀ k ∈ K, p k) ↔ (∀ i, p (E.query F i)) ∧ ∀ s : Fin T, M.NewAt A F s → s ∉ insert t P → p (q s) := by
        simp only [K, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_imp,
          forall_const]
      have few : (K.card : ℝ) ≤ card I + T := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
          (Finset.card_image_le.trans ((Finset.card_le_univ _).trans (card_fin T).le)))
      have lazy := M.lazy F K (q t) ((mem _).2 ⟨fun i same => online.1.1 ⟨i, same⟩, fun s new hs same => by
        rcases lt_or_gt_of_ne (fun e : s = t => hs (e ▸ Finset.mem_insert_self _ _)) with lt | lt
        exacts [online.1.2 s lt same, new t lt (Model.SameEdge.symm same)]⟩)
      simp only [mem] at lazy
      have factor : card R * (1 - δ) ≤ (card R : ℝ) - M.excluded * K.card := by
        rw [hδ, mul_sub, mul_one, mul_div_cancel₀ _ pos.ne']; gcongr
      have nonneg : 0 ≤ card R * (1 - δ) := mul_nonneg pos.le (sub_nonneg.2 δ_le)
      rw [Finset.card_insert_of_notMem fresh, pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ih online.2) nonneg).trans
        ((mul_le_mul factor (Law.pr_mono _ fun F' h => ?_) (Law.pr_nonneg _ _) (nonneg.trans factor)).trans lazy)
      exact ⟨h.2 t online.1.2 fresh, h.1, fun s new hs => h.2 s new (mt Finset.mem_insert_of_mem hs)⟩
  have half : 1 / 2 ≤ (1 - δ) ^ P.card := by
    have : (P.card : ℝ) * δ ≤ T * δ := by gcongr; exact (Finset.card_le_univ _).trans (card_fin T).le
    linarith [Real.one_sub_mul_le_one_sub_pow (δ_le.trans one_le_two) P.card]
  rw [Exploration.given, Law.pr_cond (E.pr_same_pos F), Law.pr_cond (E.pr_same_pos F), div_mul_eq_mul_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (E.pr_same_pos F).le
  calc _ ≤ keep ∅ := Law.pr_mono _ fun F' h => ⟨h.1, fun t _ _ => Strategy.view_eq_iff.1 h.2 t t.2⟩
    _ ≤ 2 * ((1 - δ) ^ P.card * keep ∅) := by nlinarith [show 0 ≤ keep ∅ from Law.pr_nonneg _ _]
    _ = 2 * ((card R * (1 - δ)) ^ P.card * keep ∅ * (1 / card R) ^ P.card) := by
        rw [mul_pow, one_div, inv_pow]; field_simp
    _ ≤ 2 * (keep P * (1 / card R) ^ P.card) := by gcongr

end ShortCollisions
