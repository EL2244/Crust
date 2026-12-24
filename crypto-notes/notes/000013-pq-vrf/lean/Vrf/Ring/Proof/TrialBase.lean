import Vrf.Ring.Statement.AnyKey
import Common.Tools.Law
/-! # The trial game as a host on distributions -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function
open scoped ENNReal

section
variable {Q Q' α σ τ A B : Type} {R : Q → Type} {R' : Q' → Type}
/-- A host of programs whose calls leave the state below alone. -/
theorem lawWith_serve_still {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h : (x : Q) → σ → PMF (R x × σ)} {t : τ} (e : ∀ x s, lawWith g (k x s) t = (h x s).map (·, t)) (p : Prog Q R α) (s : σ) :
    lawWith g (p.serve k s) t = (lawWith h p s).map (·, t) := by
  induction p generalizing s with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw q f ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x f ih =>
    refine (lawWith_bind (k x s) _ t).trans ?_
    rw [e]; simp only [lawWith, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- One more entry in a table. -/
def put (T : A → Option B) (a : A) (b : B) : A → Option B := update T a (some b)
@[simp] theorem put_self (T : A → Option B) (a : A) (b : B) : put T a b a = some b := update_self ..
theorem put_ne {T : A → Option B} {a i : A} {b : B} (h : i ≠ a) : put T a b i = T i := update_of_ne h ..

variable [Fintype B] [Nonempty B]
/-- The law of one lookup. -/
def look (a : A) (T : A → Option B) : PMF (B × (A → Option B)) :=
  match T a with
  | some b => .pure (b, T)
  | none => (unif B).map fun b => (b, update T a (some b))
theorem look_some {a : A} {T : A → Option B} {b : B} (h : T a = some b) : look a T = .pure (b, T) := by simp [look, h]
theorem look_none {a : A} {T : A → Option B} (h : T a = none) :
    look a T = (unif B).map fun b => (b, put T a b) := by simp [look, h, put]
theorem lawWith_lookup (g : (x : Q) → τ → PMF (R x × τ)) (a : A) (T : A → Option B) (t : τ) :
    lawWith g (lookup a T) t = (look a T).map (·, t) := by
  unfold lookup look
  cases T a with
  | some b => simp [PMF.pure_map]
  | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem mem_look {a : A} {T : A → Option B} {r : B × (A → Option B)} (h : r ∈ (look a T).support) :
    r.2 = put T a r.1 ∧ ∀ b, T a = some b → r.1 = b := by
  cases e : T a with
  | some b =>
    rw [look_some e, PMF.support_pure] at h; cases h
    exact ⟨by rw [put, ← e, update_eq_self], fun _ h => by cases h; rfl⟩
  | none =>
    rw [look_none e, PMF.support_map] at h; obtain ⟨b, -, rfl⟩ := h
    exact ⟨rfl, fun _ h => by cases h⟩
end

variable {T X V Y B α τ : Type} [Fintype Y] [Nonempty Y]
/-- The law of one move. -/
def board (β : PMF B) : (c : Move T X V) → Board T X V Y B → PMF (c.Reply Y B × Board T X V Y B)
  | .try t x, s => (look (t, x) s.O).map fun r => (r.1, { s with O := r.2, events := .tried x r.1 :: s.events })
  | .show t pk, s => .pure ((), { s with names := (t, pk) :: s.names, events := .shown pk :: s.events })
  | .coin, s => β.map fun b => (b, { s with events := .coin b :: s.events })
theorem lawWith_trial (g : (x : Empty) → τ → PMF (Unit × τ)) (t : τ) (β : PMF B) (P : Player T X V Y B α) (s : Board T X V Y B) :
    lawWith g (P.serve (trialHost β) s) t = (lawWith (board β) P s).map (·, t) := by
  refine lawWith_serve_still (fun c s => ?_) P s
  cases c with
  | «try» k x => simp only [trialHost, board, lawWith_map, lawWith_lookup, PMF.map_comp]; rfl
  | «show» k pk => simp only [trialHost, board, lawWith_pure, PMF.pure_map]
  | coin => simp only [trialHost, board, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
/-- The empty board. -/
abbrev Board.empty : Board T X V Y B := ⟨fun _ => none, [], []⟩
theorem trial_eq (β : PMF B) (Φ : Goal X V Y B) (P : Player T X V Y B (List (Output X V Y))) :
    trial β Φ P = (mean (lawWith (board β) P .empty) fun r => ind (r.2.Fair r.1 ∧ Φ r.2.events r.1)).toReal := by
  rw [trial, Env.pr_eq_mean]
  congr 1
  refine (mean_pure () _).trans ?_
  refine (mean_lawWith_seq _ _ _ _ _).trans ?_
  erw [lawWith_trial, mean_map]
  exact congrArg _ (funext fun r => mean_pure _ _)

/-- The weight of a table entry for a target set: whether it hits, or the density if it is still open. -/
def hitWeight (A : Finset Y) (p : ℝ≥0∞) : Option Y → ℝ≥0∞ | some y => ind (y ∈ A) | none => p
theorem mean_hit {A : Finset Y} {p : ℝ} (h : (A.card : ℝ) ≤ p * Fintype.card Y) :
    mean (unif Y) (fun y => ind (y ∈ A)) ≤ .ofReal p := by
  have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have := mean_unif_set (α := Y) (A : Set Y) A.card (by simp)
  refine le_trans this ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hc]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hc).2 h)
theorem dens_nonneg {A : Finset Y} {p : ℝ} (h : (A.card : ℝ) ≤ p * Fintype.card Y) : 0 ≤ p := by
  have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_right (by simpa using (Nat.cast_nonneg _).trans h) hc
/-- A lookup does not raise the mean weight of any entry. -/
theorem mean_weight {I : Type} {A : Finset Y} {p : ℝ} (h : (A.card : ℝ) ≤ p * Fintype.card Y) (a i : I) (O : I → Option Y) :
    mean (look a O) (fun r => hitWeight A (.ofReal p) (r.2 i)) ≤ hitWeight A (.ofReal p) (O i) := by
  cases e : O a with
  | some b => rw [look_some e, mean_pure]
  | none =>
    rw [look_none e, mean_map]
    by_cases hi : i = a
    · subst hi; simp only [put_self, e, hitWeight]; exact mean_hit h
    · simp only [put_ne hi]; exact mean_le _ fun _ _ => le_rfl

end Vrf.Ring
