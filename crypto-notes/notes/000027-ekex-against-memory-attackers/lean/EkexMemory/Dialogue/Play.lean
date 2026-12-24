import EkexMemory.Definitions.Strategy
import EkexMemory.Dialogue.Ideal

/-!
# Walking down a strategy

Each dialogue uses a form of its own, so whatever is drawn for a form can be drawn when its dialogue is held. The public odds
are the true probabilities of Bob's evidence, and at a leaf his rule meets its target for both bits.
-/

noncomputable section
namespace EkexMemory
variable {D D' : Type} {q : ℚ} {n : ℕ}

/-! ## One dialogue -/

def Strategy.child (closed openAsked openUnasked : Strategy n) : Ending → Strategy n
  | .closed => closed
  | .opened true => openAsked
  | .opened false => openUnasked
  | .discard => .discard

def Odds.after (w : Odds) (q : ℚ) (Q : Topic) (ask : Evidence → Chance) : Ending → Odds
  | .closed => w.afterClosed q Q ask
  | .opened asked => w.afterOpen q Q ask asked
  | .discard => w

def Evidence.after (e : Evidence) (v asks : Bool) : Ending → Evidence
  | .closed => if asks then e.add (!v) else e
  | _ => e

namespace Strategy

@[simp] theorem ex_play_discard (talk : Fin n → Talk D) (w e φ) : (discard.play q talk w e).ex φ = φ (fun _ => none, none) := by
  rw [play]; rfl

theorem ex_play_leaf (r) (talk : Fin 0 → Talk D) (w : Odds) (e φ) : ((leaf r).play q talk w e).ex φ =
    (coin (w.keep r e)).ex fun keep => φ (fun _ => none, if keep then e.guess else none) := rfl

theorem ex_play_node (Q ask) (c o₁ o₀ : Strategy n) (talk : Fin (n + 1) → Talk D) (w : Odds) (e φ) :
    ((node Q ask c o₁ o₀).play q talk w e).ex φ = (coin (ask e).value).ex fun asks => (talk 0 Q asks).ex fun d =>
      ((child c o₁ o₀ d.2).play q (fun i => talk i.succ) (w.after q Q ask d.2) (e.after Q.v asks d.2)).ex fun r =>
        φ (Fin.cons (some d) r.1, r.2) := by
  rw [play]
  refine Law.ex_congr (coin _) fun asks => Law.ex_congr (talk 0 Q asks) ?_
  rintro ⟨d, _ | ⟨_ | _⟩ | _⟩
  exacts [rfl, rfl, rfl, by simp [child]]

/-- Independent choices for the forms can be made when they are needed. -/
theorem play_bind {Ω : Type} (S : Strategy n) (μ : Fin n → Law Ω) (talk : Fin n → Ω → Talk D) (w : Odds) (e : Evidence) :
    S.play q (fun i Q asks => (μ i).bind fun ω => talk i ω Q asks) w e =
      (Law.pi μ).bind fun ω => S.play q (fun i => talk i (ω i)) w e := by
  induction n generalizing w e with
  | zero => ext φ; cases S <;> simp [ex_play_leaf]
  | succ n ih =>
    ext φ
    cases S with
    | discard => simp
    | node Q ask c o₁ o₀ =>
      rw [Law.pi_finCons]
      simp only [ex_play_node, Law.ex_bind, Law.ex_map, Fin.cons_zero, Fin.cons_succ,
        ih _ (fun i => μ i.succ) fun i => talk i.succ]
      simp only [Law.ex_comm (Law.pi fun i : Fin n => μ i.succ) (coin _), Law.ex_comm (Law.pi fun i : Fin n => μ i.succ) (talk ..)]
      exact Law.ex_comm _ _ _

/-- The messages of each dialogue can be rewritten afterwards. -/
theorem play_map (S : Strategy n) (talk : Fin n → Talk D) (f : Fin n → D → D') (w : Odds) (e : Evidence) :
    S.play q (fun i Q asks => (talk i Q asks).map fun d => (f i d.1, d.2)) w e =
      (S.play q talk w e).map fun r => (fun i => (r.1 i).map fun d => (f i d.1, d.2), r.2) := by
  induction n generalizing w e with
  | zero => ext φ; cases S <;> simp [ex_play_leaf]
  | succ n ih =>
    ext φ
    cases S with
    | discard => simp
    | node Q ask c o₁ o₀ =>
      simp only [ex_play_node, Law.ex_map, ih _ (fun i => talk i.succ) fun i => f i.succ]
      refine Law.ex_congr _ fun asks => Law.ex_congr _ fun d => Law.ex_congr _ fun r => congrArg (fun l => φ (l, r.2)) ?_
      funext i
      cases i using Fin.cases <;> simp

end Strategy

/-! ## The odds -/

theorem Evidence.sum_eq {M : Type} [AddCommMonoid M] (f : Evidence → M) :
    ∑ e, f e = f nothing + f (once false) + f (once true) + f (often false) + f (often true) + f both := by
  rw [show Finset.univ = {nothing, once false, once true, often false, often true, both} by decide]
  simp [add_assoc]

namespace Odds
variable {w : Odds}

/-- The odds are updated as the probabilities are. -/
theorem sum_step (hq : 0 ≤ q ∧ q ≤ 1) (w : Odds) (Q : Topic) (ask : Evidence → Chance) (a : Bool) (f : Ending → Evidence → ℝ) :
    ∑ e, w a e * (coin (ask e).value).ex (fun asks => (Q.endings q a asks).ex fun d => f d (e.after Q.v asks d)) =
      ([.closed, .opened true, .opened false].map fun d => ∑ e, w.after q Q ask d a e * f d e).sum := by
  simp only [ex_coin_rat (Chance.nonneg _) (Chance.le_one _), Topic.ex_endings _ _ _ hq, Finset.sum_filter, Evidence.sum_eq, List.map,
    List.sum_cons, List.sum_nil, after, afterClosed, afterOpen, Evidence.after]
  cases Q.v <;> simp [Evidence.add] <;> ring

def Nonneg (w : Odds) : Prop := ∀ a e, 0 ≤ w a e

theorem nonneg_initial : initial.Nonneg := fun a e => by unfold initial; split <;> norm_num

theorem Nonneg.after (h : w.Nonneg) (hq : 0 ≤ q ∧ q ≤ 1) (Q : Topic) (ask : Evidence → Chance) (d : Ending) :
    (w.after q Q ask d).Nonneg := fun a e => by
  have quiet := sub_nonneg.2 (ask e).le_one
  have closed (asks) := sub_nonneg.2 (Q.opens_mem a asks hq).2
  cases d with
  | closed =>
    refine add_nonneg (mul_nonneg (mul_nonneg (h a e) quiet) (closed _)) (mul_nonneg ?_ (closed _))
    exact Finset.sum_nonneg fun e' _ => mul_nonneg (h a e') (ask e').nonneg
  | opened asked =>
    exact mul_nonneg (mul_nonneg (h a e) (by split; exacts [(ask e).nonneg, quiet])) (Q.opens_mem a asked hq).1
  | discard => exact h a e

theorem Nonneg.target_mem (h : w.Nonneg) (r : Bool → Bool) (x : Bool) :
    0 ≤ w.target r ∧ w.target r ≤ w x (.once x) + w x (.often x) := by
  have available (x) : 0 ≤ (if r x then w x (.once x) else 0) + w x (.often x) ∧
      (if r x then w x (.once x) else 0) + w x (.often x) ≤ w x (.once x) + w x (.often x) := by
    split <;> constructor <;> linarith [h x (.once x), h x (.often x)]
  refine ⟨le_min (available _).1 (available _).1, le_trans ?_ (available x).2⟩
  cases x
  exacts [min_le_left _ _, min_le_right _ _]

theorem Nonneg.keep_mem (h : w.Nonneg) (r : Bool → Bool) : ∀ e, 0 ≤ w.keep r e ∧ w.keep r e ≤ 1
  | .nothing | .both => ⟨le_rfl, zero_le_one⟩
  | .once x => ⟨div_nonneg (le_max_left _ _) (h _ _),
      div_le_one_of_le₀ (max_le (h _ _) (sub_le_iff_le_add.2 (h.target_mem r x).2)) (h _ _)⟩
  | .often x => ⟨le_min zero_le_one (div_nonneg (h.target_mem r x).1 (h _ _)), min_le_left _ _⟩

/-- **Every leaf is balanced**: it is reached and a right guess kept with the same probability for both bits. -/
theorem Nonneg.balanced (h : w.Nonneg) (r : Bool → Bool) (x : Bool) :
    w x (.once x) * w.keep r (.once x) + w x (.often x) * w.keep r (.often x) = w.target r := by
  obtain ⟨g0, g1⟩ := h.target_mem r x
  have once : w x (.once x) * w.keep r (.once x) = max 0 (w.target r - w x (.often x)) := by
    by_cases zero : w x (.once x) = 0
    · rw [zero, zero_mul, max_eq_left (by linarith)]
    · exact mul_div_cancel₀ _ zero
  have often : w x (.often x) * w.keep r (.often x) = min (w x (.often x)) (w.target r) := by
    by_cases zero : w x (.often x) = 0
    · rw [zero, zero_mul, min_eq_left g0]
    · rw [keep, mul_min_of_nonneg _ _ (h _ _), mul_one, mul_div_cancel₀ _ zero]
  rw [once, often]
  grind

end Odds
end EkexMemory
