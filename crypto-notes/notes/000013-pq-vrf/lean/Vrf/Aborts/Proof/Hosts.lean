import Vrf.Aborts.Statement
import Vrf.Aborts.Proof.Meet
import Vrf.Qrom.Proof.Played.Reprogram
/-! # The games at fixed tables of the other oracles

real F ≥ reset false ≈ reset true ≥ hide true ≈ hide false = seen ≥ simulated, up to the precision. The games in the middle
draw from the common part of F and G, and stop where that part ends. -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Qrom Function
open scoped ENNReal
variable {Z X Y Req S Vd : Type} {V : Z → Type} [Fintype Y] [Nonempty Y]

/-- An attempt that may stop the game, and the reply that it then gives. -/
structure Part (Y Req S Vd : Type) where
  (start : Req → PMF (Option S)) (verdict : Req → S → Y → PMF (Option Vd)) (stop : Req → Vd)
def Part.Under (U : Part Y Req S Vd) (F : Prover Y Req S Vd) : Prop :=
  (∀ r, Low (U.start r) (F.start r)) ∧ ∀ r y a, Low (U.verdict r y a) (F.verdict r y a)
abbrev Host (V : Z → Type) (X Y Req Vd σ : Type) :=
  (c : Call Z X Req) → σ × (X → Option Y) → PMF (c.Reply V Y Vd × σ × (X → Option Y))
abbrev Points (X Y : Type) := List (X × Y)
variable (g : Table V) (point : Req → S → X) (shown : Vd → Bool) (U : Part Y Req S Vd)

def realH (F : Prover Y Req S Vd) : (c : Call Z X Req) → (X → Option Y) → PMF (c.Reply V Y Vd × (X → Option Y))
  | .other z, T => .pure (g z, T)
  | .hash x, T => readY x T
  | .attempt r, T => (F.start r).bind fun y => (readY (point r y) T).bind fun a => (F.verdict r y a.1).map (·, a.2)
/-- The state m is 0 once the game has stopped, and else m - 1 attempts are left. If b holds, an attempt's point forgets its value. -/
def resetH (b : Bool) : Host V X Y Req Vd ℕ
  | .other z, s => .pure (g z, s)
  | .hash x, s => (readY x s.2).map fun a => (a.1, s.1, a.2)
  | .attempt r, s => if s.1 < 2 then .pure (U.stop r, 0, s.2) else (U.start r).bind fun u => u.elim (.pure (U.stop r, 0, s.2)) fun y =>
      (readY (point r y) fun x => if b ∧ x ∈ [point r y] then none else s.2 x).bind fun a =>
        (U.verdict r y a.1).map fun v => v.elim (U.stop r, 0, a.2) (·, s.1 - 1, a.2)
/-- An attempt on a fresh answer. -/
def fresh (r : Req) (m : ℕ) : PMF (Option (Vd × X × Y)) := if m < 2 then .pure none else (U.start r).bind fun u =>
  u.elim (.pure none) fun y => (unif Y).bind fun a => (U.verdict r y a).map (Option.map (·, point r y, a))
def look (l : Points X Y) (x : X) (T : X → Option Y) : PMF (Y × (X → Option Y)) :=
  (l.find? (·.1 = x)).elim (readY x T) fun e => .pure (e.2, T)
/-- The reply, the shown points and the count. -/
def next (r : Req) (s : Points X Y × ℕ) (e : Option (Vd × X × Y)) : Vd × Points X Y × ℕ :=
  e.elim (U.stop r, s.1, 0) fun e => (e.1, (if shown e.1 then some e.2 else none).toList ++ s.1, s.2 - 1)
def seenH : Host V X Y Req Vd (Points X Y × ℕ)
  | .other z, s => .pure (g z, s)
  | .hash x, s => (look s.1.1 x s.2).map fun a => (a.1, s.1, a.2)
  | .attempt r, s => (fresh point U r s.1.2).map fun e => ((next shown U r s.1 e).1, (next shown U r s.1 e).2, s.2)
/-- The state also lists all points, which are programmed if b holds. -/
def hideH (b : Bool) : Host V X Y Req Vd ((Points X Y × ℕ) × Points X Y)
  | .other z, s => .pure (g z, s)
  | .hash x, s => (look (cond b s.1.2 s.1.1.1) x s.2).map fun a => (a.1, s.1, a.2)
  | .attempt r, s => (fresh point U r s.1.1.2).map fun e =>
      ((next shown U r s.1.1 e).1, ((next shown U r s.1.1 e).2, (e.map (·.2)).toList ++ s.1.2), s.2)
def simH (sim : Req → PMF (Vd × Option (X × Y))) : Host V X Y Req Vd (Points X Y × ℕ)
  | .other z, s => .pure (g z, s)
  | .hash x, s => (look s.1.1 x s.2).map fun a => (a.1, s.1, a.2)
  | .attempt r, s => (sim r).map fun e => (e.1, (e.2.toList ++ s.1.1, s.1.2 + 1), s.2)

variable {g point shown U} {α : Type} (p : Prog (Call Z X Req) (Call.Reply V Y Vd) α) (E : α → Prop)
theorem reset_le_real {F : Prover Y Req S Vd} (low : U.Under F) (m T) :
    mean (lawWith (resetH g point U false) p (m, T)) (fun r => ind (E r.1 ∧ r.2.1 ≠ 0)) ≤
      mean (lawWith (realH g point F) p T) fun r => ind (E r.1) := by
  refine run_le (·.1 = 0) (fun s T => s.2 = T) ?_ (fun a s h => ind_neg fun u => u.2 h) (fun a s t _ => ind_mono And.left) ?_ p rfl
  · rintro (z | x | r) ⟨m, T⟩ rfl <;> simp +contextual [resetH]
  · rintro (z | x | r) ⟨m, T⟩ A B _ rfl zero le <;> simp only [resetH, realH, mean_pure, mean_map, mean_bind]
    · exact le _ _ _ rfl
    · exact mean_mono _ fun _ _ => le _ _ _ rfl
    · split
      · rw [mean_pure, zero _ _ rfl]; exact zero_le
      · rw [mean_bind]
        refine (low.1 r _ ((mean_pure ..).trans (zero _ _ rfl))).trans (mean_mono _ fun y _ => ?_)
        simp only [Option.elim, Bool.false_eq_true, false_and, if_false, mean_bind, mean_map]
        exact mean_mono _ fun a _ => (low.2 r y a.1 _ (zero _ _ rfl)).trans (mean_mono _ fun v _ => le _ _ _ rfl)

theorem hide_le_reset (m) :
    mean (lawWith (hideH g point shown U true) p ((([], m), []), fun _ => none)) (fun r => ind (E r.1 ∧ r.2.1.1.2 ≠ 0)) ≤
      mean (lawWith (resetH g point U true) p (m, fun _ => none)) fun r => ind (E r.1 ∧ r.2.1 ≠ 0) := by
  refine run_le (·.1.1.2 = 0) (fun s t => s.1.1.2 = t.1 ∧ ∀ x, t.2 x = (s.1.2.find? (·.1 = x)).elim (s.2 x) (some ·.2)) ?_
    (fun a s h => ind_neg fun u => u.2 h) (fun a s t i => by rw [i.1]) ?_ p ⟨rfl, fun _ => rfl⟩
  · rintro (z | x | r) ⟨⟨⟨l, m⟩, l'⟩, T⟩ rfl <;> simp +contextual [hideH, fresh, next]
  · rintro (z | x | r) ⟨⟨⟨l, m⟩, l'⟩, T⟩ ⟨_, T'⟩ A B ⟨rfl, i⟩ zero le <;> simp only [resetH, hideH, mean_pure, mean_map, cond]
    · exact le _ _ _ ⟨rfl, i⟩
    · have j := i x
      unfold look readY
      cases e : l'.find? (·.1 = x) <;> simp only [e, Option.elim] at j ⊢ <;> simp only [j]
      · cases T x <;> simp only [mean_pure, mean_map]
        · refine mean_mono _ fun y _ => le _ _ _ ⟨rfl, fun x' => ?_⟩
          by_cases u : x' = x
          · simp [u, e]
          · simpa [update_of_ne u] using i x'
        · exact le _ _ _ ⟨rfl, i⟩
      · simpa only [mean_pure] using le _ _ _ ⟨rfl, i⟩
    · unfold fresh
      split
      · rw [mean_pure, zero _ _ rfl]; exact zero_le
      · simp only [mean_bind]
        refine mean_mono _ ?_
        rintro (_ | y) -
        · rw [Option.elim, mean_pure, zero _ _ rfl]; exact zero_le
        · simp only [Option.elim, readY, true_and, List.mem_singleton, if_true, mean_bind, mean_map]
          refine mean_mono _ fun a _ => mean_mono _ ?_
          rintro (_ | v) -
          · exact (zero _ _ rfl).trans_le zero_le
          · refine le _ _ _ ⟨rfl, fun x => ?_⟩
            by_cases u : x = point r y
            · simp [u]
            · simpa [update_of_ne u, u, Ne.symm u] using i x

theorem hide_seen (s l T) (φ : α × (Points X Y × ℕ) × (X → Option Y) → ℝ≥0∞) :
    mean (lawWith (hideH g point shown U false) p ((s, l), T)) (fun r => φ (r.1, r.2.1.1, r.2.2)) =
      mean (lawWith (seenH g point shown U) p (s, T)) φ := by
  rw [← lawWith_abs (h := hideH g point shown U false) (fun s => (s.1.1, s.2)) (h' := seenH g point shown U) ?_ p ((s, l), T), mean_map]
  rintro (z | x | r) s <;> simp only [hideH, seenH, PMF.pure_map, PMF.map_comp] <;> rfl
end Vrf.Aborts
