import Vrf.Math.Named.Statement
import Vrf.Nizk.Proof.Counts
import Common.Tools.Same
/-! # The hybrid from many named secrets to one -/
noncomputable section
namespace Vrf.Named
open Classical Common Prog Function
variable {Q A S T N α : Type} {R : Q → Type} [Fintype T] [Nonempty T]

/-- The new name at place k gets a value of law ρ k. -/
def mix (ρ : ℕ → PMF T) : (c : Q ⊕ N) → List (N × T) → Prog Q R (Two R (fun _ => T) c × List (N × T))
  | .inl q, l => (·, l) <$> call q
  | .inr n, l => match l.lookup n with
    | some y => pure (y, l)
    | none => (fun y => (y, l ++ [(n, y)])) <$> sample (ρ l.length)
def place (real ν : PMF T) (i k : ℕ) : PMF T := if k < i then unif T else if k = i then ν else real
theorem after (real ν : PMF T) (i t) (p : Caller R N T α) {l} (h : i < l.length) :
    p.serve (hybrid real i t) l = p.serve (mix (place real ν i)) l := by
  induction p using Prog.induction_do generalizing l with
  | hp a => rfl
  | hs β d k ih => simp only [serve_seq, serve_sample, bind_map_left, ih _ h]
  | hc x k ih =>
    rcases x with x | x <;> simp only [serve_seq, serve_call, hybrid, mix]
    · simp only [bind_map_left, ih _ h]
    · cases l.lookup x with
      | some y => exact ih y h
      | none =>
        simp only [bind_map_left, place, if_neg h.not_gt, if_neg h.ne']
        exact bind_congr fun y => ih y (by simp; omega)
/-- The challenge may be drawn when it is used. -/
theorem late (real ν : PMF T) (i) (p : Caller R N T α) {l} (h : l.length ≤ i) :
    (sample ν >>= fun t => p.serve (hybrid real i t) l).Same (p.serve (mix (place real ν i)) l) := by
  induction p using Prog.induction_do generalizing l with
  | hp a => exact .sample_const _ _
  | hs β d k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    exact (Same.sample_swap _ _ _).trans (.right _ fun b => ih b h)
  | hc x k ih =>
    rcases x with x | x <;> simp only [serve_seq, serve_call, hybrid, mix]
    · simp only [bind_map_left]
      exact (Same.sample_comm _ _ _).trans (.right _ fun b => ih b h)
    · cases l.lookup x with
      | some y => exact ih y h
      | none =>
        rcases h.lt_or_eq with h | h
        · simp only [bind_map_left, place, if_pos h]
          exact (Same.sample_swap _ _ _).trans (.right _ fun b => ih b (by simp; omega))
        · simp only [bind_map_left, place, if_neg h.not_lt, if_pos h, map_pure, pure_bind]
          exact .right _ fun t => .of_eq (after real ν i t _ (by simp; omega))
omit [Fintype T] [Nonempty T] in
theorem mix_aside (ρ : ℕ → PMF T) (ν : PMF T) (p : Caller R N T α) {m l} (c : Law.Calls Sum.isRight p m) (h : ∀ k < l.length + m, ρ k = ν) :
    (Prod.fst <$> p.serve (mix ρ) l).Same (Prod.fst <$> p.serve (keeps fun _ => ν) fun n => l.lookup n) := by
  induction p generalizing m l with
  | ret a => exact .refl _
  | draw d k ih => exact .sample_right d fun b hb => ih b (c b hb) h
  | ask x k ih =>
    rw [ask_eq]
    rcases x with x | x <;> simp only [serve_seq, serve_call, mix, keeps, _root_.map_bind]
    · simp only [bind_map_left]; exact .right _ fun b => ih b (c.2 b) h
    · have := c.1
      cases e : l.lookup x with
      | some y => exact ih y (c.2 y) fun k hk => h k (by simp at hk; omega)
      | none =>
        simp only [bind_map_left, h l.length (by simp at this; omega)]
        refine .right _ fun y => (ih y (c.2 y) fun k hk => h k (by simp at this hk; omega)).trans (.of_eq ?_)
        congr 2; funext n
        by_cases d : n = x
        · subst d; simp [List.lookup_append, e]
        · simp [List.lookup_append, update_of_ne d, List.lookup, beq_false_of_ne d]
theorem pr_draw {B : Type} [Fintype B] [Nonempty B] (E : Env Q R) (f : B → Prog Q R Prop) :
    E.Pr (sample (unif B) >>= f) = (∑ b, E.Pr (f b)) / Fintype.card B := by
  rw [Env.Pr, Env.law_sample_seq, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun b _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by simp [Env.Pr, div_eq_inv_mul]
theorem single_holds : Single := fun Q A S T N R _ _ E pub f χ D n c => by
  refine ⟨?_, fun o h a t d i _ => Law.calls_map.2 (Nizk.calls_serve_le (fun x l => ?_) d _)⟩
  · let H (i : ℕ) := E.Pr (sample pub >>= fun a => Prod.fst <$> (D a).serve (mix fun k => if k < i then unif T else f a <$> χ) [])
    have one (ν : A → PMF T) : E.Pr (sample pub >>= fun a => sample (ν a) >>= single n f χ D a) = (∑ i : Fin (n + 1),
        E.Pr (sample pub >>= fun a => Prod.fst <$> (D a).serve (mix (place (f a <$> χ) (ν a) i)) [])) / (n + 1) := by
      rw [show (n + 1 : ℝ) = Fintype.card (Fin (n + 1)) by simp, ← pr_draw]
      refine Same.pr (.trans (.right _ fun a => (Same.sample_swap _ _ _).trans (.right _ fun i => ?_)) (Same.sample_swap _ _ _)) E
      rw [← _root_.map_bind]; exact (late _ _ _ _ (Nat.zero_le _)).map _
    have a : Common.lwe E (sample pub) f χ (single n f χ D) = (∑ i : Fin (n + 1), (H i - H (i + 1))) / (n + 1) := by
      refine (congrArg₂ (· - ·) ((Same.pr (.right _ fun a => (Same.sample_map χ (f a) _).symm) E).trans (one fun a => f a <$> χ))
        (one fun _ => unif T)).trans ?_
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 2; funext i; congr 4 <;> funext a <;> congr 3 <;> funext k <;> simp only [place] <;> split_ifs <;> first | rfl | omega
    rw [a, mul_div_cancel₀ _ (by positivity), Fin.sum_univ_eq_sum_range (fun i => H i - H (i + 1)), Finset.sum_range_sub']
    refine congrArg₂ (· - ·) (Same.pr (.right _ fun a => .symm ?_) E) (Same.pr (.right _ fun a => .symm ?_) E)
    exacts [mix_aside _ _ _ (c a) fun _ _ => if_neg (Nat.not_lt_zero _), mix_aside _ _ _ (c a) fun _ h => if_pos (by simpa using h)]
  · rcases x with x | x <;> simp only [hybrid]
    · exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
    · cases l.lookup x
      · refine Law.calls_map.2 ?_
        split_ifs
        exacts [Hop.calls_sample _, trivial, Hop.calls_sample _]
      · trivial
end Vrf.Named
