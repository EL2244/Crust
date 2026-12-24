import Vrf.Math.Ahead.Play
/-! A row of a table that is first read at one cell, which the run picks: that cell may be drawn ahead. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Ahead
open Classical Common Common.Ahead Function
open scoped ENNReal
variable {Q α σ K I C : Type} {R : Q → Type} [Finite K] [DecidableEq K] [Finite I] [DecidableEq I] [Finite C] [Nonempty C]

theorem swap_one (h : (I → C) → (x : Q) → σ → R x × σ) (g : (I → C) → α → σ → ℝ≥0∞) (mark : σ → Option I) (next : σ → Q → I) (i₀ : I)
    (keep : ∀ c x s i, mark s = some i → mark (h c x s).2 = some i)
    (new : ∀ c x s, mark s = none → mark (h c x s).2 = none ∨ mark (h c x s).2 = some (next s x))
    (blind : ∀ c c' x s, mark (h c x s).2 = none → h c' x s = h c x s) (blind' : ∀ c c' a s, mark s = none → g c' a s = g c a s)
    (p : Prog Q R α) (s : σ) (hs : mark s = none) :
    (mean (U (I → C)) fun c => val (h c) (g c) p s) ≤ mean (U (I → C)) fun c => mean (U C) fun a =>
      val (fun x s => h (update c ((mark s).getD (next s x)) a) x s) (fun r s => g (update c ((mark s).getD i₀) a) r s) p s := by
  induction p generalizing s with
  | ret r => exact mean_mono _ fun c _ => le_mean _ fun a _ => (blind' _ _ r s hs).le
  | draw p k ih =>
    refine le_trans (le_of_eq (mean_comm ..)) ((mean_mono _ fun b _ => ih b s hs).trans (le_of_eq ?_))
    rw [mean_comm]; exact mean_congr _ fun c _ => mean_comm ..
  | ask x k ih =>
    by_cases e : ∃ c, mark (h c x s).2 = none
    · obtain ⟨c, e⟩ := e
      simp only [val_ask, blind c _ x s e]; exact ih _ _ e
    · rw [← U_update (next s x)]
      refine mean_mono _ fun c _ => mean_mono _ fun a _ => ?_
      rw [val_ask, val_ask, hs, Option.getD_none]
      refine val_sim (r := fun s' t => s' = t ∧ mark s' = some (next s x)) ?_ ?_ _
        ⟨rfl, (new _ x s hs).resolve_left fun n => e ⟨_, n⟩⟩
      · rintro y t _ ⟨rfl, m⟩; rw [m]; exact ⟨rfl, rfl, keep _ _ _ _ m⟩
      · rintro y t _ ⟨rfl, m⟩; rw [m]; rfl
/-- The table T with the cell i k of each row k in S set to a k. -/
def setOn (S : Finset K) (T : K → I → C) (i : K → I) (a : K → C) (k : K) : I → C := if k ∈ S then update (T k) (i k) (a k) else T k
theorem swap [Fintype K] (h : (K → I → C) → (x : Q) → σ → R x × σ) (g : (K → I → C) → α → σ → ℝ≥0∞) (mark : σ → K → Option I)
    (next : σ → Q → I) (i₀ : I) (keep : ∀ T x s k i, mark s k = some i → mark (h T x s).2 k = some i)
    (new : ∀ T x s k, mark s k = none → mark (h T x s).2 k = none ∨ mark (h T x s).2 k = some (next s x))
    (blind : ∀ T c x s k, mark (h T x s).2 k = none → h (update T k c) x s = h T x s)
    (blind' : ∀ T c a s k, mark s k = none → g (update T k c) a s = g T a s) (p : Prog Q R α) (s : σ) (hs : ∀ k, mark s k = none) :
    (mean (U (K → I → C)) fun T => val (h T) (g T) p s) ≤ mean (U (K → C)) fun a => mean (U (K → I → C)) fun T =>
      val (fun x s => h (fun k => update (T k) ((mark s k).getD (next s x)) (a k)) x s)
        (fun r s => g (fun k => update (T k) ((mark s k).getD i₀) (a k)) r s) p s := by
  let F (S : Finset K) := mean (U (K → C)) fun a => mean (U (K → I → C)) fun T =>
    val (fun x s => h (setOn S T (fun k => (mark s k).getD (next s x)) a) x s)
      (fun r s => g (setOn S T (fun k => (mark s k).getD i₀) a) r s) p s
  have all : ∀ S, F ∅ ≤ F S := fun S => by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert k S hk ih =>
      refine ih.trans ?_
      have e1 : ∀ (T : K → I → C) c i (a : K → C), setOn S (update T k c) i a = update (setOn S T i a) k c := fun T c i a => funext fun j => by
        by_cases e : j = k
        · subst e; simp [setOn, hk]
        · simp [setOn, e]
      have e2 : ∀ (T : K → I → C) c i (a : K → C) b, setOn (insert k S) (update T k c) i (update a k b) = update (setOn S T i a) k (update c (i k) b) :=
        fun T c i a b => funext fun j => by
          by_cases e : j = k
          · subst e; simp [setOn]
          · simp [setOn, e]
      simp only [F]
      rw [← U_update k (g := fun a : K → C => mean _ fun T => val (fun x s => h (setOn (insert k S) T _ a) x s) _ p s)]
      refine mean_mono _ fun a _ => ?_
      rw [mean_comm, ← U_update k, ← U_update k (g := fun T => mean (U C) _)]
      refine mean_mono _ fun T _ => ?_
      simp only [e1, e2]
      refine swap_one (fun c x s => h (update (setOn S T (fun k => (mark s k).getD (next s x)) a) k c) x s)
        (fun c r s => g (update (setOn S T (fun k => (mark s k).getD i₀) a) k c) r s) (mark · k) next i₀
        (fun _ _ _ _ => keep _ _ _ _ _) (fun _ _ _ => new _ _ _ _) (fun c c' x s n => ?_) (fun c c' r s n => ?_) p s (hs k)
      · simpa using blind _ c' x s k n
      · rw [blind' _ _ _ _ _ n, blind' _ _ _ _ _ n]
  have e0 : ∀ (T : K → I → C) i (a : K → C), setOn ∅ T i a = T := fun T i a => funext fun k => by simp [setOn]
  have e1 : ∀ (T : K → I → C) i (a : K → C), setOn Finset.univ T i a = fun k => update (T k) (i k) (a k) :=
    fun T i a => funext fun k => by simp [setOn]
  simpa only [F, e0, e1, mean_const] using all Finset.univ
end Vrf.Ahead
