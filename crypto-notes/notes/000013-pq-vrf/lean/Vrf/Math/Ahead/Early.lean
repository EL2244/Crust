import Vrf.Math.Ahead.Play
import Common.OracleGames.Proof.RelayTop
import Common.Tools.Calls
/-! A random oracle on any domain, with finitely many points drawn ahead, and relays with side oracles. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Ahead
open Classical Common Common.Ahead Function
open scoped ENNReal
variable {P X Y G α σ : Type} {RG : G → Type} [Fintype Y] [Nonempty Y] (e : P ↪ X)
abbrev Tbl (X Y : Type) := X → Option Y
abbrev fresh (x : X) (T : Tbl X Y) : PMF (Y × Tbl X Y) := (Env.random fun _ : X => unif Y).answer x T
/-- The oracle that reads g at the points of e, and draws elsewhere. -/
def split (g : P → Y) (x : X) (T : Tbl X Y) : PMF (Y × Tbl X Y) := if h : ∃ p, e p = x then .pure (g h.choose, T) else fresh x T
theorem split_at (g : P → Y) (p : P) (T : Tbl X Y) : split e g (e p) T = .pure (g p, T) := by
  have h : ∃ q, e q = e p := ⟨p, rfl⟩
  rw [split, dif_pos h, e.injective h.choose_spec]
theorem early [Finite P] (p : Prog X (fun _ => Y) α) (φ : α → ℝ≥0∞) : mean ((Env.random fun _ => unif Y).law p) φ =
    mean (U (P → Y)) fun g => mean (lawWith (split e g) p fun _ => none) fun r => φ r.1 := by
  have all : ∀ T T' : Tbl X Y, (∀ x, (¬ ∃ q, e q = x) → T' x = T x) → (mean (lawWith fresh p T) fun r => φ r.1) =
      mean (U (P → Y)) fun g => mean (lawWith (split e fun q => (T (e q)).getD (g q)) p T') fun r => φ r.1 := by
    induction p with
    | ret a => intro T T' _; simp [lawWith]
    | draw p k ih => intro T T' h; simp only [lawWith, mean_bind, fun b => ih b T T' h]; exact mean_comm ..
    | ask x k ih =>
      intro T T' h
      simp only [lawWith, mean_bind]
      by_cases a : ∃ q, e q = x
      · obtain ⟨q, rfl⟩ := a
        simp only [split_at, mean_pure, fresh, Env.random]
        cases c : T (e q) with
        | some v => simp only [mean_pure]; exact ih v T T' h
        | none =>
          rw [← U_update q, mean_comm, U_eq Y, mean_map]
          refine mean_congr _ fun v _ => (ih v _ T' fun x n => (h x n).trans (update_of_ne (fun k => n ⟨q, k.symm⟩) ..).symm).trans
            (mean_congr _ fun g _ => ?_)
          rw [update_self]; congr 3; funext q'
          by_cases k : q' = q
          · subst k; simp [c]
          · rw [update_of_ne k, update_of_ne (e.injective.ne k)]
      · simp only [split, dif_neg a, fresh, Env.random, h x a]
        cases c : T x with
        | some v => simp only [mean_pure]; exact ih v T T' h
        | none =>
          simp only [mean_map]; rw [mean_comm]
          refine mean_congr _ fun v _ => (ih v _ (update T' x (some v)) fun x' n => ?_).trans (mean_congr _ fun g _ => ?_)
          · by_cases k : x' = x
            · subst k; simp
            · rw [update_of_ne k, update_of_ne k, h x' n]
          · congr 3; funext q; rw [update_of_ne fun k => a ⟨q, k⟩]
  rw [Env.mean_law]; exact (mean_pure ..).trans (all _ _ fun _ _ => rfl)
/-- A plain host beside a private random oracle. -/
def flank (h : (c : G) → σ → RG c × σ) : (c : G ⊕ X) → σ × Tbl X Y → PMF (Two RG (fun _ => Y) c × σ × Tbl X Y)
  | .inl c, u => .pure ((h c u.1).1, (h c u.1).2, u.2)
  | .inr x, u => (fresh x u.2).map fun r => (r.1, u.1, r.2)
theorem val_aside (h : (c : G) → σ → RG c × σ) (φ : α → σ → ℝ≥0∞) (q : Prog (G ⊕ X) (Two RG fun _ => Y) α) (s : σ) :
    val h φ (aside (fun _ => unif Y) q) s = mean (lawWith (flank h) q (s, fun _ => none)) fun r => φ r.1 r.2.1 := by
  have all : ∀ s (T : Tbl X Y), val h φ (Prod.fst <$> down (fun _ => unif Y) q T) s =
      mean (lawWith (flank h) q (s, T)) fun r => φ r.1 r.2.1 := by
    induction q with
    | ret a => exact fun s T => (mean_pure (a, s, T) fun r => φ r.1 r.2.1).symm
    | draw p k ih => exact fun s T => (mean_congr _ fun b _ => ih b s T).trans (mean_bind ..).symm
    | ask c k ih =>
      intro s T
      rw [lawWith, mean_bind]
      rcases c with c | x
      · exact (val_ask ..).trans ((ih ..).trans (by rw [flank, mean_pure]))
      · simp only [flank, mean_map, fresh, Env.random]
        cases c : T x with
        | some v => rw [down_some _ _ c, ih, mean_pure]
        | none => rw [down_none _ _ c, mean_map]; exact mean_congr _ fun v _ => ih v s _
  rw [aside, serve_keeps, all]
/-- Calls at points of e go to the game as f, and the others to the private oracle. -/
def route (f : P → Prog (G ⊕ X) (Two RG fun _ => Y) Y) (x : X) : Prog (G ⊕ X) (Two RG fun _ => Y) Y :=
  if h : ∃ p, e p = x then f h.choose else call (R := Two RG fun _ => Y) (Sum.inr x)
theorem route_at (f : P → Prog (G ⊕ X) (Two RG fun _ => Y) Y) (p : P) : route e f (e p) = f p := by
  have h : ∃ q, e q = e p := ⟨p, rfl⟩
  rw [route, dif_pos h, e.injective h.choose_spec]
variable {e}
theorem route_off (h : (c : G) → σ → RG c × σ) (f) (g : P → Y) {p : Prog X (fun _ => Y) α} (o : p.Calls (· ∈ Set.range e) 0) (s T)
    (φ : α × σ × Tbl X Y → ℝ≥0∞) :
    mean (lawWith (flank h) (p.via (route e f)) (s, T)) φ = mean (lawWith (split e g) p T) fun r => φ (r.1, s, r.2) := by
  induction p generalizing T with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, T) fun r => φ (r.1, s, r.2)).symm
  | draw p k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b (o b) T).trans (mean_bind ..).symm)
  | ask x k ih =>
    have n : ¬ ∃ q, e q = x := fun n => by simpa [show x ∈ Set.range e from n] using o.1
    rw [Prog.via, route, dif_neg n, lawWith, split, dif_neg n, mean_bind]
    exact (mean_bind ..).trans ((mean_map ..).trans (mean_congr _ fun r _ => ih _ ((o.2 _).mono (Nat.sub_le ..)) _))
theorem route_calls {c : G ⊕ X → Bool} (hc : ∀ x, c (.inr x) = false) {f : P → Prog (G ⊕ X) (Two RG fun _ => Y) Y}
    (hf : ∀ q, (f q).Calls c 1) {p : Prog X (fun _ => Y) α} {n} (o : p.Calls (· ∈ Set.range e) n) : (p.via (route e f)).Calls c n := by
  refine (Prog.Calls.via (k := 1) (fun x => ?_) o).mono (by simp)
  unfold route; split_ifs with h
  · simpa [show x ∈ Set.range e from h] using hf _
  · exact Prog.Calls.call_zero (hc x) _
theorem spends_of {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {k n : ℕ} {E : α → ℕ → Prop} (h : p.Calls c k)
    (hE : ∀ a m, n ≤ m → E a m) {N : ℕ} (l : k + n ≤ N) : Law.Spends c p N E := by
  induction p generalizing k N with
  | ret a => exact hE _ _ (by omega)
  | draw p f ih => exact fun b _ => ih b (h b) l
  | ask x f ih => have := h.1; exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
end Vrf.Ahead
