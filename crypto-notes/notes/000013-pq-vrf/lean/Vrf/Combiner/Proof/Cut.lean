import Vrf.Combiner.Proof.Fixed
import Vrf.Core.Proof.Hidden
/-! # A guess in time is the last step of some cut run -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Core.Proof Function System Finset
open Common hiding right
open Quantum (Tabled Code)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type}

section
variable {T : System Q R}
def strip (l : T.guessing.Log) : T.Log := l.filterMap fun
  | ⟨.output e, r⟩ => some ⟨.output e, r⟩ | ⟨.act (.inl a), r⟩ => some ⟨.act a, r⟩ | ⟨.act (.inr _), _⟩ => none
  | ⟨.peek p, r⟩ => some ⟨.peek p, r⟩
theorem acts_strip (l : T.guessing.Log) : acts (strip l) = (acts l).filterMap fun a => a.1.getLeft?.map (·, a.2) := by
  induction l with
  | nil => rfl
  | cons c l ih => rcases c with ⟨e | (a | a) | p, r⟩; exacts [ih, congrArg (_ :: ·) ih, ih, ih]
theorem fresh_strip {l : T.guessing.Log} {e} (h : Fresh (S := T.guessing) l e) : Fresh (strip l) e := by
  refine ⟨fun ⟨u, s, o⟩ => ?_, fun r m => ?_⟩
  · obtain ⟨w, s', rfl⟩ := List.suffix_filterMap_iff.1 (acts_strip l ▸ s); exact h.1 ⟨w, s', o⟩
  · obtain ⟨⟨e | (a | a) | p, r⟩, m, q⟩ := List.mem_filterMap.1 m <;> cases q; exact h.2 _ m
/-- The mark of guesses. -/
def guessed (T : System Q R) : Q ⊕ T.guessing.Ask → Bool := fun c => c matches .inr (.act (.inr _))
end
theorem step (d : PMF α) {f : α → ℝ≥0∞} {f' : ℕ → α → ℝ≥0∞} {c : ℝ≥0∞} {h : ℕ} (e : ∀ a ∈ d.support, f a ≤ c + ∑ i ∈ range h, f' i a) :
    mean d f ≤ c + ∑ i ∈ range h, mean d (f' i) := (mean_mono _ e).trans_eq (by rw [mean_add, mean_const, mean_sum])
variable {S : Scheme Q R} {n : ℕ}
theorem cut_le (s : Total S) (g) (pk : Fin n → S.PK) (f : Fin n → S.SK) (p : Prog _ (Two R (G S n).Reply) Unit) (h σ l) (hσ : ∀ i, (σ i).1 = f i)
    (c : Calm l) (hp : Law.Calls (guessed (owners S n)) p h) :
    mean (fixed g (p.serve (G S n).host (pk, σ, l))) (fun r => mean (fixed g (foretells _ r.1 r.2)) ind) ≤
      ind (Won (fun e => Hop.eval g (S.eval (pk e.1) (f e.1) e.2)) l) + ∑ i ∈ range h,
      mean (fixed g ((upTo i p).serve (owners S n).host (pk, σ, strip l))) fun r => mean (fixed g (predicts _ 1 r.1 r.2)) ind := by
  induction p generalizing h σ l with
  | ret a =>
    refine le_trans (le_of_eq ?_) le_self_add
    erw [mean_pure, fx_foretells g (pk, σ, l) _ (fun e => by dsimp only; rw [hσ]; exact Hop.fixed_eval _ (s ..).1) c, mean_pure]
  | draw d k ih =>
    simp only [upTo, Prog.serve, fixed, mean_bind]
    exact step d fun b hb => ih b h σ l hσ c (hp b hb)
  | ask x k ih =>
    rcases x with x | e | (a | u) | p
    · simp only [upTo]; exact ih _ h σ l hσ c (hp.2 _)
    · simp only [upTo, Prog.serve, ← Prog.bind_eq, host, fx_bind, fx_map, mean_bind, mean_map]
      exact step _ fun y _ => ih y h σ _ hσ (c.cons nofun) (hp.2 _)
    · rcases a with ⟨i, x, a⟩ | i
      · simp only [upTo, Prog.serve, ← Prog.bind_eq, host, fx_bind, fx_map, mean_bind, mean_map]
        exact step _ fun y _ => ih y.1 h _ _ (fun j => (first_keeps ..).trans (hσ j)) (c.cons nofun) (hp.2 _)
      · simp only [upTo]; exact ih none h σ _ hσ (c.cons fun _ _ e => by cases e; rfl) (hp.2 _)
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' hp.1
      refine (ih () h σ (⟨.act (.inr u), ()⟩ :: l) hσ (c.cons nofun) (hp.2 ())).trans ?_
      rw [show h + (guessed (owners S n) (.inr (.act (.inr u)))).toNat = h + 1 from rfl, sum_range_succ', add_comm (∑ _ ∈ _, _), ← add_assoc]
      refine add_le_add ((ind_or_le ..).trans ((add_comm ..).trans_le (add_le_add le_rfl ?_))) le_rfl
      erw [mean_pure]
      simp only [predicts, List.take, anyOf, List.foldr, fx_bind, fx_map, fx_pure, hσ, Hop.fixed_eval _ (s ..).1, PMF.pure_map, PMF.pure_bind, mean_pure]
      exact ind_mono fun w => .inl ⟨fresh_strip ((fresh_iff c _).2 w.1), w.2⟩
    · exact p.elim
theorem foretells_le (s : Total S) {E} (hE : Tabled E fun _ => true) (B : (G S n).Player Unit) (q : ℕ) (hB : ∀ k, Law.Calls (guessed (owners S n)) (B k) q)
    (η : PMF S.Out) (ε : ℝ) (h0 : 0 ≤ ε) (hη : Spread η ε) : (G S n).chance E (foretells _) B ≤
      ∑ i ∈ range q, (owners S n).pseudorandom E (fun _ => η) (testing B i) + q * ε := by
  have := pr_le_sum hE (((G S n).game (foretells _)).run B ()) (fun i : Fin q => ((owners S n).game (predicts _ 1)).run (fun k => upTo i (B k)) ()) fun g => by
    simp only [Code.run, game, fx_bind, fx_map, ← mean_ind_true, mean_bind, mean_map, ← mean_sum]
    refine mean_mono _ fun k _ => (cut_le s g _ (fun i => (k i).2) _ q _ [] (fun _ => rfl) calm_nil (hB _)).trans_eq ?_
    rw [Finset.sum_range]; simp only [Won, ind_false, zero_add]; rfl
  refine this.trans ((sum_le_sum fun i _ => (hiddenIsUnpredictable _ _ (owners S n) 1).1 (fun _ => η) ε E _ h0 fun _ => hη).trans_eq ?_)
  rw [sum_add_distrib, Finset.sum_range]; simp [testing]
end Vrf.Combiner
