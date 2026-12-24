import Vrf.Transparency.Statement.Simulator
import Common.Tools.Mean
import Common.Tools.Calls
/-! # Proof of Lemma 2 -/
noncomputable section
namespace Vrf.Transparency.Theft
open Common
open scoped ENNReal
variable {Q Z α β : Type} {R : Q → Type} {V : Z → Type}

theorem fixed_bind (g : Table R) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => simp only [Prog.draw_seq, fixed, ih, PMF.bind_bind]
  | ask x k ih => exact ih _
theorem fixed_pure (g : Table R) (a : α) : fixed g (pure a : Prog Q R α) = .pure a := rfl
theorem fixed_sample (g : Table R) (p : PMF α) : fixed g (sample p : Prog Q R α) = p := PMF.bind_pure _
theorem mean_bool (f : Bool → ℝ≥0∞) : mean (unif Bool) f = (f false + f true) / 2 := by
  simp [mean, PMF.uniformOfFintype_apply, ENNReal.div_eq_inv_mul, mul_add, add_comm]

theorem both (p p' : PMF α) (C : α → α → Prop) (a : α → Prop) (b : α → Prop) (h : ∀ k k', a k → b k' → C k k') :
    mean p (fun k => ind (a k)) + mean p' (fun k => ind (b k)) ≤ 1 + mean p fun k => mean p' fun k' => ind (C k k') := by
  calc _ = mean p fun k => mean p' fun k' => ind (a k) + ind (b k') := by simp only [mean_add, mean_const]
    _ ≤ mean p fun k => mean p' fun k' => 1 + ind (C k k') := by
      refine mean_mono _ fun k _ => mean_mono _ fun k' _ => ?_
      by_cases ha : a k <;> by_cases hb : b k'
      · simp [ha, hb, h k k' ha hb]
      all_goals simp [ha, hb]
    _ = _ := by simp only [mean_add, mean_const]

theorem lemma2 : Lemma2 := by
  intro Q Z R V S A x μ hb
  constructor
  · have key : (μ.bind fun g => (fixed g (A.play x)).map (· g)) True ≤ (1 + (μ.bind fun g => (fixed g (A.finder x)).map
        fun r => r.2.1 ≠ r.2.2 ∧ S.fits g r.2.1 r.1 ∧ S.fits g r.2.2 r.1) True) / 2 := by
      simp only [← mean_ind_true, Server.play, Server.finder, fixed_bind, fixed_pure, fixed_sample, mean_bind, mean_map,
        mean_pure, mean_bool, hb (x true) (x false)]
      rw [← mean_const μ 1, ← mean_add, ENNReal.div_eq_inv_mul, ← mean_mul]
      refine mean_mono _ fun g _ => ?_
      rw [← mean_const (fixed g (A.look x)) 1, ← mean_add, ← mean_mul]
      refine mean_mono _ fun ⟨pk, ⟨o, a, a'⟩, s⟩ _ => ?_
      rw [ENNReal.div_eq_inv_mul, ← mean_add, ← mean_const (fixed g (A.insert (x false) s)) 1, ← mean_add]
      refine mul_le_mul_right (mean_mono _ fun ⟨y, s⟩ _ => ?_) _
      refine both _ _ _ _ _ fun k k' h h' => ⟨fun e => ?_, h.2.1, h'.2.1⟩
      subst e
      exact h.1 (S.apart g pk k (h.2.2.trans h'.2.2.symm))
    have fin : ∀ p : PMF Prop, p True ≠ ⊤ := fun p => PMF.apply_ne_top _ _
    have := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, fin _⟩) two_ne_zero) key
    rw [ENNReal.toReal_div, ENNReal.toReal_add ENNReal.one_ne_top (fin _), add_div] at this
    simpa [Server.passes, twoKeys] using this
  · intro c m n hm hn
    have : A.finder x = (A.look x >>= fun r => (fun i => (r.2.1.1, i)) <$> A.insert (x false) r.2.2) >>= fun r =>
        A.steal (x false) r.2.2 >>= fun k => A.steal (x true) r.2.2 >>= fun k' => pure (r.1, k, k') := by
      simp [Server.finder, bind_assoc]
    rw [this]
    refine Prog.Calls.bind ?_ fun r => (hn _ _).bind_le (fun _ => (hn _ _).bind fun _ => .pure _ 0) (by omega)
    generalize A.look x = p at hm
    induction p generalizing m with
    | ret a => exact Prog.Calls.map hm
    | draw p k ih => exact fun b => ih b _ (hm b)
    | ask z k ih => exact ⟨hm.1, fun r => ih r _ (hm.2 r)⟩

theorem clash {X F : Type} [Fintype X] [DecidableEq X] [Field F] [Fintype F] {x x' : X} (h : x ≠ x') :
    mean (unif (X → F)) (fun u => ind (u x ≠ u x')) = 1 - 1 / Fintype.card F := by
  have e : ∀ c : F, mean (unif (X → F)) (fun u => ind (u x = u x' + c)) = mean (unif (X → F)) fun u => ind (u x = u x') := by
    intro c
    simpa [h] using mean_unif_equiv (Equiv.addRight (Pi.single x' c : X → F)) fun u => ind (u x = u x')
  have s : (Fintype.card F : ℝ≥0∞) * mean (unif (X → F)) (fun u => ind (u x = u x')) = 1 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_congr rfl fun c _ => e c, ← mean_sum,
      ← mean_const (unif (X → F)) 1]
    refine mean_congr _ fun u _ => ?_
    rw [Finset.sum_eq_single (u x - u x') (fun c _ hc => ind_neg fun e => hc (by rw [e]; ring)) (by simp), ind_pos (by ring)]
  have t : mean (unif (X → F)) (fun u => ind (u x = u x')) = 1 / Fintype.card F :=
    ENNReal.eq_div_iff (by simp) (by simp) |>.2 s
  refine ENNReal.eq_sub_of_add_eq (by simp) ?_
  rw [← t, add_comm, ← mean_add]
  simp only [ind_add_ind_not, mean_const]

theorem realPasses : RealPasses := by
  intro Q R μ K Seed X _ _ _ _ _ keys x hx
  constructor
  · intro F _ _ _ E odd
    have : (μ.bind fun g => (fixed g ((realAlternating (R := R) (Seed := Seed) E keys odd).play x)).map (· g)) True
        = 1 - 1 / Fintype.card F := by
      rw [← clash hx]
      simp only [← mean_ind_true, Server.play, Server.look, realAlternating, fixed_bind, fixed_pure, fixed_sample, mean_bind,
        mean_map, mean_pure]
      simp only [call, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, Prog.serve, fixed, mean_pure]
      have : ∀ (g : Gen K F) (u : X → F) (b : Bool), label (E) ⟨g.odd, g.k, 1, 0⟩
          (if b then g.α * u (x true) + g.β else g.α * u (x false) + g.β) = label E g (u (x b)) := by
        intro g u b; cases b <;> simp [label]
      refine (mean_congr _ fun _ _ => (mean_congr _ fun k _ => (mean_congr _ fun s _ => (mean_congr _ fun h _ =>
        (mean_congr _ fun m _ => mean_congr _ fun u _ => (mean_congr _ fun b _ => ind_congr (p' := u (x false) ≠ u (x true)) ?_).trans (mean_const _ _)).trans
        (mean_const _ _)).trans (mean_const _ _)).trans (mean_const _ _)).trans (mean_const _ _)).trans (mean_const _ _)
      have := this ⟨odd, k, (m ((odd, s), E k (h (odd, s)))).1, (m ((odd, s), E k (h (odd, s)))).2⟩ u b
      simp only at this
      simp [this]
    rw [Server.passes, this, ENNReal.toReal_sub_of_le (by simp [Nat.one_le_iff_ne_zero]) (by simp)]
    simp
  · intro B _ _ E pad r r' hp
    have : (μ.bind fun g => (fixed g ((realBlock (R := R) (Seed := Seed) E keys pad r r').play x)).map (· g)) True = 1 := by
      simp only [← mean_ind_true, Server.play, Server.look, realBlock, fixed_bind, fixed_pure, fixed_sample, mean_bind,
        mean_map, mean_pure]
      simp only [call, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind, Prog.serve, fixed, mean_pure]
      have : ∀ (k : K) (β : B) (b : Bool),
          E k (if b then pad (x true) + β else pad (x false) + β) = blockLabel E ⟨k, β⟩ (pad (x b)) := by
        intro k β b; cases b <;> rfl
      simp [this, hp.eq_iff, hx]
    rw [Server.passes, this]; rfl

end Vrf.Transparency.Theft
