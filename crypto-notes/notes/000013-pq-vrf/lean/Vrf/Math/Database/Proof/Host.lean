import Vrf.Math.Database.Priced
import Quantum.Proof.Finite
import Quantum.Proof.BaseFormTop
import Quantum.Textbook.Proof.Basic
import Common.OracleGames.Proof.Law
/-! # The game as a host

seen answers the calls of a player and keeps the oracle's table, the state and the record. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Quantum.Textbook Function
open scoped ENNReal
variable {X Y K B σ ι α : Type} [Fintype Y] [Nonempty Y] (Γ : Game X Y K B σ ι)

abbrev Kept (X Y σ : Type) := (X → Option Y) × σ × Entries X Y
def seen : (c : Call X K) → Kept X Y σ → PMF (c.Reply Y B × Kept X Y σ)
  | .ask x, u => (lazyHost (V := fun _ => Y) (fun _ => unif Y) x u.1).map fun r => (r.1, r.2, u.2)
  | .look x, u => (lazyHost (V := fun _ => Y) (fun _ => unif Y) x u.1).map fun r => (r.1, r.2, u.2.1, insert (x, r.1) u.2.2)
  | .step k, u => (Γ.draw u.2.1 k).map fun b => (b, u.1, Γ.next u.2.1 k b, u.2.2)
variable {T : X → Option Y} {x : X} {y : Y} (s : σ) (D : Entries X Y) (φ : α × Kept X Y σ → ℝ≥0∞)
theorem ask_some (h : T x = some y) (k : Y → Prog (Call X K) (Call.Reply Y B) α) :
    mean (seen Γ) (.ask (.ask x) k) (T, s, D) φ = mean (seen Γ) (k y) (T, s, D) φ := by
  rw [mean_ask, seen, tsum_map_mul', lazyHost]; simp only [h]; exact tsum_pure_mul' _ _
theorem ask_none (h : T x = none) (k : Y → Prog (Call X K) (Call.Reply Y B) α) :
    mean (seen Γ) (.ask (.ask x) k) (T, s, D) φ = ∑' y, unif Y y * mean (seen Γ) (k y) (update T x (some y), s, D) φ := by
  rw [mean_ask, seen, tsum_map_mul', lazyHost]; simp only [h]; exact tsum_map_mul' _ _ _
theorem look_some (h : T x = some y) (k : Y → Prog (Call X K) (Call.Reply Y B) α) :
    mean (seen Γ) (.ask (.look x) k) (T, s, D) φ = mean (seen Γ) (k y) (T, s, insert (x, y) D) φ := by
  rw [mean_ask, seen, tsum_map_mul', lazyHost]; simp only [h]; exact tsum_pure_mul' _ _
theorem look_none (h : T x = none) (k : Y → Prog (Call X K) (Call.Reply Y B) α) :
    mean (seen Γ) (.ask (.look x) k) (T, s, D) φ =
      ∑' y, unif Y y * mean (seen Γ) (k y) (update T x (some y), s, insert (x, y) D) φ := by
  rw [mean_ask, seen, tsum_map_mul', lazyHost]; simp only [h]; exact tsum_map_mul' _ _ _
theorem step_mean (c : K) (k : B → Prog (Call X K) (Call.Reply Y B) α) :
    mean (seen Γ) (.ask (.step c) k) (T, s, D) φ = ∑' b, Γ.draw s c b * mean (seen Γ) (k b) (T, Γ.next s c b, D) φ := by
  rw [mean_ask, seen, tsum_map_mul']

theorem tie (p : Prog (Call X K) (Call.Reply Y B) α) (ψ : σ × Entries X Y → ℝ≥0∞) (T : X → Option Y) (s : σ) (D : Entries X Y) :
    ∑' a, lazy (fun _ => unif Y) (Prod.snd <$> p.serve (answer Γ) (s, D)) T a * ψ a =
      mean (seen Γ) p (T, s, D) fun r => ψ r.2.2 := by
  induction p generalizing T s D with
  | ret a => rw [mean_ret]; exact tsum_pure_mul' _ _
  | draw q k ih => rw [mean_draw]; exact (tsum_bind_mul' q _ ψ).trans (tsum_congr fun b => congrArg _ (ih b T s D))
  | ask c k ih =>
    cases c with
    | ask x =>
      change ∑' a, lazy _ (.ask x fun y => Prod.snd <$> (k y).serve (answer Γ) (s, D)) T a * ψ a = _
      cases h : T x with
      | some y => rw [lazy_ask_some _ h, ask_some Γ s D _ h, ih]
      | none => rw [lazy_ask_none _ h, ask_none Γ s D _ h, tsum_bind_mul']; exact tsum_congr fun y => congrArg _ (ih y ..)
    | look x =>
      change ∑' a, lazy _ (.ask x fun y => Prod.snd <$> (k y).serve (answer Γ) (s, insert (x, y) D)) T a * ψ a = _
      cases h : T x with
      | some y => rw [lazy_ask_some _ h, look_some Γ s D _ h, ih]
      | none => rw [lazy_ask_none _ h, look_none Γ s D _ h, tsum_bind_mul']; exact tsum_congr fun y => congrArg _ (ih y ..)
    | step c =>
      rw [step_mean]
      exact (tsum_bind_mul' (Γ.draw s c) _ ψ).trans (tsum_congr fun b => congrArg _ (ih b T _ D))
/-- The mark of the event E on the last state and the record. -/
def mark (E : σ → Entries X Y → Prop) (r : α × Kept X Y σ) : ℝ≥0∞ := if E r.2.2.1 r.2.2.2 then 1 else 0
theorem run_eq (p : σ → Prog (Call X K) (Call.Reply Y B) α) (ψ : σ × Entries X Y → ℝ≥0∞) :
    ∑' u, (random do let s ← sample Γ.start; Prod.snd <$> ((fun _ => ()) <$> p s).serve (answer Γ) (s, ∅)) u * ψ u =
      ∑' s, Γ.start s * mean (seen Γ) (p s) (fun _ => none, s, ∅) fun r => ψ r.2.2 :=
  (tsum_bind_mul' Γ.start _ _).trans (tsum_congr fun s => congrArg _ ((tie Γ _ _ _ s ∅).trans (mean_map _ _ _ _ _)))
theorem chance_eq (p : σ → Prog (Call X K) (Call.Reply Y B) α) (E : σ → Entries X Y → Prop) :
    chance Γ (fun s => (fun _ => ()) <$> p s) E = (∑' s, Γ.start s * mean (seen Γ) (p s) (fun _ => none, s, ∅) (mark E)).toReal := by
  rw [chance, pr_eq]; exact congrArg _ (run_eq Γ p _)
/-- The cost of the last state. -/
def paid (cost : σ → ℝ≥0∞) (r : α × Kept X Y σ) : ℝ≥0∞ := cost r.2.2.1
theorem spent_eq (p : σ → Prog (Call X K) (Call.Reply Y B) α) (cost : σ → ℝ≥0∞) :
    spent Γ (fun s => (fun _ => ()) <$> p s) cost = ∑' s, Γ.start s * mean (seen Γ) (p s) (fun _ => none, s, ∅) (paid cost) :=
  run_eq Γ p fun u => cost u.1
theorem tsum_const {β : Type} (p : PMF β) (c : ℝ≥0∞) : ∑' b, p b * c = c := by
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
omit [Fintype Y] [Nonempty Y] in
theorem mark_le (E : σ → Entries X Y → Prop) (r : α × Kept X Y σ) : mark E r ≤ 1 := by unfold mark; split_ifs <;> simp
/-- The mean cost does not fall along a run. -/
theorem rises_run {cost : σ → ℝ≥0∞} (hc : ∀ s k, cost s ≤ ∑' b, Γ.draw s k b * cost (Γ.next s k b))
    (p : Prog (Call X K) (Call.Reply Y B) α) (T : X → Option Y) (s : σ) (D : Entries X Y) :
    cost s ≤ mean (seen Γ) p (T, s, D) (paid cost) := by
  induction p generalizing T s D with
  | ret a => exact le_of_eq (by rw [mean_ret]; rfl)
  | draw q k ih => rw [mean_draw]; exact (tsum_const q _).ge.trans (weighted_le q fun b _ => ih b T s D)
  | ask c k ih =>
    cases c with
    | ask x => cases h : T x with
      | some y => rw [ask_some Γ s D _ h]; exact ih ..
      | none => rw [ask_none Γ s D _ h]; exact (tsum_const _ _).ge.trans (weighted_le _ fun b _ => ih ..)
    | look x => cases h : T x with
      | some y => rw [look_some Γ s D _ h]; exact ih ..
      | none => rw [look_none Γ s D _ h]; exact (tsum_const _ _).ge.trans (weighted_le _ fun b _ => ih ..)
    | step c => rw [step_mean]; exact (hc s c).trans (weighted_le _ fun b _ => ih ..)
theorem weigh {β : Type} (p : PMF β) (E : β → Prop) : ∑' b, p b * (if E b then 1 else 0) = .ofReal (pr p E) := by
  rw [pr_eq, ENNReal.ofReal_toReal (avg_ne_top p E)]; rfl
end Vrf.Database
