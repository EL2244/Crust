import Vrf.Math.Late.Main
/-! # Hiding on tables, with an event that reads the secret (after Late.core) -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_map fixed_call fixed_sample fixed_leaves)
variable {Q α σ Ω : Type} {R : Q → Type}

theorem secret (μ : PMF Ω) (s : σ) (early late : Ω → (x : Q) → σ → R x) (step : Ω → (x : Q) → σ → PMF (R x × σ))
    {a o : Q → Bool} (p : Prog Q R α) (out : Ω → α → Prop) {j q d h : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (free : ∀ ω x t, a x → ¬ o x → early ω x t = late ω x t)
    (rare : ∀ P : Prog Q R Q, mean μ (fun ω => mean (lawWith (host a (late ω) (step ω)) P s) fun r =>
      ind (a r.1 ∧ o r.1 ∧ early ω r.1 r.2 ≠ late ω r.1 r.2)) ≤ .ofReal ε) (cnt : Counted a o j q d h p) :
    let x := (mean μ fun ω => mean (lawWith (host a (early ω) (step ω)) p s) fun r => ind (out ω r.1)).toReal
    let y := (mean μ fun ω => mean (lawWith (host a (late ω) (step ω)) p s) fun r => ind (out ω r.1)).toReal
    Quantum.Textbook.Close x y (2 * √(j * q * d * ε)) (h * ε) ∧ |x - y| ≤ √(Core.work (j * q) d h * ε) := by
  intro x y
  let G : Games R (fun _ : Empty => Unit) := ⟨Ω × σ, .draw μ fun ω => .ret (ω, s), fun b x u =>
    if a x then .ret ((cond b early late) u.1 x u.2, u) else .draw (step u.1 x u.2) fun r => .ret (r.1, u.1, r.2),
    fun u x => .ret (a x ∧ early u.1 x u.2 ≠ late u.1 x u.2)⟩
  have run (b ω) {β : Type} (P : Prog Q R β) (φ : β × Ω × σ → ℝ≥0∞) : mean (fixed (fun _ => ()) (P.serve (G.host b) (ω, s))) φ =
      mean (lawWith (host a ((cond b early late) ω) (step ω)) P s) fun r => φ (r.1, ω, r.2) := by
    rw [fixed_serve]
    refine (through (ω, ·) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x t _ ψ => ?_) P φ s trivial).symm
    by_cases hx : a x <;> simp [G, host, hx, fixed]
  have pr (f : Ω × σ → Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr (G.start >>= f) =
      (mean μ fun ω => mean (fixed (fun _ => ()) (f (ω, s))) ind).toReal := by
    rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    exact congrArg _ (mean_bind ..)
  have ok : G.Ok a o := by
    refine ⟨fun b x u hx => ⟨.ret ((cond b early late) u.1 x u.2), trivial, if_pos hx⟩, fun _ _ => trivial, fun g x u e => ?_⟩
    by_cases hx : a x
    · have : early u.1 x u.2 = late u.1 x u.2 := e.elim (fun e => free _ _ _ hx e.2) fun e => by
        have e' : (a x ∧ early u.1 x u.2 ≠ late u.1 x u.2) = False :=
          (PMF.mem_support_pure_iff ..).1 (show _ ∈ (PMF.pure False).support from e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
        simpa [hx] using e'
      simp only [G, if_pos hx, cond, this]
    · simp only [G, if_neg hx]
  have hid : G.Hidden .closed a o ε := fun P => by
    refine (pr _).trans_le (ENNReal.toReal_le_of_le_ofReal hε (le_trans (mean_mono _ fun ω _ => ?_) (rare P)))
    refine (mean_fixed_bind ..).trans_le ?_
    refine le_trans (mean_mono _ fun r _ => ?_) ((mean_watch G a _ P ((ω, s), False)
      fun r => ind (a r.1 ∧ o r.1 ∧ early r.2.1 r.1 r.2.2 ≠ late r.2.1 r.1 r.2.2)).trans (run false ω P _)).le
    exact (mean_pure ..).trans_le (ind_mono fun e => ⟨e.1, e.2.1, e.2.2.2.2⟩)
  have ev : G.event .closed a p = 0 := by
    refine (pr _).trans ?_
    rw [mean_congr (g' := fun _ => 0) _ fun ω _ => ?_, mean_const, ENNReal.toReal_zero]
    refine (mean_fixed_bind ..).trans (nonpos_iff_eq_zero.1 (mean_le _ fun r hr => ?_))
    rw [fixed_serve] at hr
    refine (mean_pure ..).trans_le (ind_neg (lawWith_inv (Inv := fun u => ¬ u.2) (fun x u i r hr => ?_) p id r hr)).le
    by_cases hx : a x
    · simp [Games.watch, G, hx] at hr; simp [hr, i]
    · simp [Games.watch, G, hx] at hr; obtain ⟨_, _, -, rfl⟩ := hr; simpa using i
  have ch (b) : G.chance .closed b p (fun y u => .ret (out u.1 y)) =
      (mean μ fun ω => mean (lawWith (host a ((cond b early late) ω) (step ω)) p s) fun r => ind (out ω r.1)).toReal := by
    refine (pr _).trans (congrArg _ (congrArg _ (funext fun ω => (mean_fixed_bind ..).trans ?_)))
    simp only [mean_fixed_ret, run]
  have := (hide Q Empty α R _ G .closed p (fun y u => .ret (out u.1 y)) a o j q d h ε hε
    (stillTabled _ _ _ _ fun x => x.elim) ok hid cnt)
  rwa [ch, ch, ev, add_zero, add_zero] at this

end Vrf.Late
