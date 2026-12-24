import Vrf.Symmetric.Quantum.Proof.Real
/-! # Values with proofs, and outputs -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits Wits Plays proving)
open Qrom (Counted)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
variable {G Z α : Type} {RG : G → Type} {V : Z → Type} (γ : (c : G) → RG c) (ν : (z : Z) → PMF (V z))

theorem fixed_apart {p : World RG V α} (c : Law.Calls Sum.isRight p 0) (t t' : (z : Z) → V z) : fixed (Math.join γ t) p = fixed (Math.join γ t') p := by
  induction p with
  | ret => rfl
  | draw d k ih => exact bind_congr_support _ fun b hb => ih b (c b hb)
  | ask x k ih => cases x; exacts [ih _ (c.2 _), nomatch c.1]
theorem aside_eq {p p' : World RG V α} (h : ∀ t, fixed (Math.join γ t) p = fixed (Math.join γ t) p') : fixed γ (aside ν p) = fixed γ (aside ν p') := by
  rw [fixed_aside, fixed_aside]
  exact Qrom.Normal.mix_eq (Quantum.Lifting.tabled_random _ _) fun t => by rw [fixed_fill, fixed_fill, h]
theorem aside_sample {β : Type} (κ : PMF β) (f : β → World RG V Prop) :
    fixed γ (aside ν (sample κ >>= f)) True = mean κ fun y => fixed γ (aside ν (f y)) True := by
  simp only [← mean_ind_true]; exact mean_bind ..
theorem near {a b : ℝ≥0∞} {ε : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : |a.toReal - b.toReal| ≤ ε) : a ≤ b + .ofReal ε ∧ b ≤ a + .ofReal ε := by
  have e := (abs_nonneg _).trans h
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.1 h
  constructor <;> refine (ENNReal.toReal_le_toReal ‹_› (ENNReal.add_ne_top.2 ⟨‹_›, ENNReal.ofReal_ne_top⟩)).1 ?_ <;>
    rw [ENNReal.toReal_add ‹_› ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal e] <;> linarith
theorem values : Values := fun G Z RG V _ _ _ _ D E ν ok hE ω η => ⟨D.still ω η, fun ε B j q l h n hides c hn => by
  have hS := steady_of_tabled hE
  have gap (γ pk k d) := hides (.fixed γ) (D.wits γ k) _ j q l h n (steady_fixed γ) (D.valid γ k) (D.plays pk k d B c hn)
  let t₀ : (z : Z) → V z := fun _ => Classical.arbitrary _
  have pos : 0 ≤ ε j q l h n := by
    obtain ⟨y, -⟩ := (fixed (Math.join (fun _ => Classical.arbitrary _) t₀) D.F.keygen).support_nonempty
    exact (abs_nonneg _).trans (gap (fun _ => Classical.arbitrary _) y.1 y.2 (D.F.data (Math.join (fun _ => Classical.arbitrary _) t₀) y.1))
  have key (γ) : let a := fixed γ (aside ν (D.values.bare.run B ())) True
      let b := fixed γ (aside ν (D.F.keyed.tested.bare.run (D.teller.run B) ())) True
      let e := fixed γ (aside ν ((¬ D.good ·.2) <$> D.F.keygen)) True
      a ≤ b + e + .ofReal (ε j q l h n) ∧ b ≤ a + e + .ofReal (ε j q l h n) := by
    let κ := fixed (Math.join γ t₀) D.F.keygen
    let d (pk) := D.F.data (Math.join γ t₀) pk
    have hκ (t) : fixed (Math.join γ t) D.F.keygen = κ := fixed_apart γ ok.apart.1 ..
    have hd (t pk) : D.F.data (Math.join γ t) pk = d pk := Qrom.Normal.pure_inj
      ((D.F.fixed_read _ pk).symm.trans ((fixed_apart γ (ok.apart.2 pk) ..).trans (D.F.fixed_read _ pk)))
    let p (y : D.F.PK × D.F.Key) := (B fun _ => y.1).via (D.front y.1 y.2 (d y.1))
    let real (y : D.F.PK × D.F.Key) : World RG V Prop := sample (unif D.C) >>= fun c =>
      Prod.fst <$> (B fun _ => y.1).serve D.values.bare.host (fun _ => y.1, fun _ => (D.join y.2 c, D.join y.2 c))
    let told (y : D.F.PK × D.F.Key) : World RG V Prop := D.play (Told.opened y.2) (D.F.v (Math.join γ t₀) y.1 y.2) B y.1
    have hv (t) (y : D.F.PK × D.F.Key) : D.F.v (Math.join γ t) y.1 y.2 = D.F.v (Math.join γ t₀) y.1 y.2 := funext fun x => by rw [D.F.v_eq, D.F.v_eq]; rfl
    intro a b e
    have ea : a = mean κ fun y => fixed γ (aside ν (real y)) True := by
      refine .trans (congrArg (· True) (aside_eq γ ν fun t => ?_)) (aside_sample ..)
      have e (y : D.F.PK × D.SK) : (Fin.cons y Fin.elim0 : Fin 1 → D.F.PK × D.SK) = fun _ => y := funext fun i => by fin_cases i; rfl
      simp only [Code.run, System.bare, each_succ, fixed_seq, fixed_map, PMF.bind_map, PMF.bind_bind, ok.gen.fixed_eq, hκ, fixed_sample, fixed_pure,
        PMF.pure_bind, comp_def, real, show ∀ f : Fin 0 → World RG V (D.F.PK × D.SK), each 0 f = pure Fin.elim0 from fun _ => rfl, e]
      rfl
    have eb : b = mean κ fun y => fixed γ (aside ν (told y)) True := by
      refine .trans (congrArg (· True) (aside_eq γ ν fun t => ?_)) (aside_sample ..)
      refine (Told.tested_eq B).trans ?_
      simp only [hκ, fixed_seq, fixed_sample, hv, told]
    have ee : e = mean κ fun y => ind (¬ D.good y.2) := by
      refine .trans (congrArg (· True) (aside_eq γ ν (p' := sample κ >>= fun y => pure (¬ D.good y.2)) fun t => ?_)) ((aside_sample ..).trans
        (congrArg _ (funext fun y => by exact (mean_ind_true (.pure (¬ D.good y.2))).symm.trans (mean_pure ..))))
      rw [fixed_map, hκ, fixed_seq, fixed_sample]; rfl
    have one (y) (hy : y ∈ κ.support) : let a := fixed γ (aside ν (real y)) True; let b := fixed γ (aside ν (told y)) True
        a ≤ b + ind (¬ D.good y.2) + .ofReal (ε j q l h n) ∧ b ≤ a + ind (¬ D.good y.2) + .ofReal (ε j q l h n) := by
      intro a b
      by_cases hk : D.good y.2
      · have g := gap γ y.1 y.2 (d y.1)
        have e₁ := aside_eq γ ν (p' := real y) (p := sample (unif D.C) >>= fun c => (p y).via (proving (D.wits γ y.2) (D.prover c))) fun t => by
          simp only [real, p, fixed_seq, ← hd t, Told.real_eq B rfl ok (hκ t ▸ hy) hk]; rfl
        have e₂ := aside_eq γ ν (p' := told y) (p := (D.T.simulate D.once (p y)).via (D.wits γ y.2).answer) fun t => by
          simp only [p, told, ← hd t, ← hv t]; exact Told.told_eq B rfl ok (hκ t ▸ hy) hk
        rw [Nizk.rom_pr, Nizk.rom_pr, fixed_pr, fixed_pr, e₁, e₂] at g
        simpa only [ind_neg (not_not.2 hk), add_zero] using near (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) g
      · constructor <;> exact (PMF.coe_le_one ..).trans (le_add_right (le_add_left (ind_pos hk).ge))
    rw [ea, eb, ee, ← mean_add, ← mean_add, ← mean_add_const, ← mean_add_const]
    exact ⟨mean_mono _ fun y hy => (one y hy).1, mean_mono _ fun y hy => (one y hy).2⟩
  have h₁ := hS.pr_le_add pos fun γ => (key γ).1
  have h₂ := hS.pr_le_add pos fun γ => (key γ).2
  have h₃ : (rom E ν).Pr (((D.sim ω).game fun _ => η).run B ()) = (rom E ν).Pr (((D.F.keyed.blank ω).game fun _ => η).run (D.teller.run B) ()) := by
    rw [(Via.rom ν).pr, (Via.rom ν).pr, via_self, via_self]
    exact (steady_of_tabled (Qrom.Normal.tabled_beside hE ν)).eq (D.sim_eq B ω η)
  rw [← Nizk.rom_pr, ← Nizk.rom_pr, ← Nizk.rom_pr] at h₁ h₂
  unfold System.Sim.delta Keyed.telling System.Sim.delta System.real Told.bad
  rw [h₃, abs_le]
  constructor <;> linarith [le_abs_self ((rom E ν).Pr (D.F.keyed.tested.bare.run (D.teller.run B) ()) -
    (rom E ν).Pr (((D.F.keyed.blank ω).game fun _ => η).run (D.teller.run B) ())), neg_abs_le ((rom E ν).Pr
    (D.F.keyed.tested.bare.run (D.teller.run B) ()) - (rom E ν).Pr (((D.F.keyed.blank ω).game fun _ => η).run (D.teller.run B) ()))]⟩
theorem tabled_rom {E : Env G RG} (hE : Tabled E Qrom.all) : Tabled (rom E ν) Qrom.all := by
  have : rom E ν = Core.beside E (.random ν) := by
    unfold rom Core.beside; congr 1
    exacts [(PMF.bind_pure_comp ..).symm.trans (congrArg _ (funext fun _ => (PMF.pure_map ..).symm)), funext fun c => by cases c <;> rfl]
  exact this ▸ Qrom.Normal.tabled_beside hE ν
theorem still_recoded {Q : Type} {R : Q → Type} (S : System Q R) {start act done peek} (h₁ : start = S.start) (h₂ : act = S.act)
    (h₃ : done = S.done) (h₄ : peek = S.peek) {M : S.Sim} {μ k} (c) (h : M.Still μ k) :
    System.Sim.Still (S := { S with start, act, done, peek }) { M with keeps := c } μ k := by subst h₁ h₂ h₃ h₄; exact h
theorem still_toScheme {Q Y : Type} {R : Q → Type} {S : Scheme Q R} {U : S.Users} {M μ k} (h : System.Sim.Still M μ k) :
    (Qrom.Normal.toScheme (S := S) (Y := Y) (U := U) M).Still μ k :=
  still_recoded (Qrom.Normal.hashed (S.system U) Y id Qrom.Normal.named) (start := ((S.hashed Y).system U).start)
    (act := ((S.hashed Y).system U).act) (done := ((S.hashed Y).system U).done) (peek := ((S.hashed Y).system U).peek)
    (by simp only [left, via_map, via_each]) (by funext k a s; cases a <;> simp only [left, via_map, via_pure])
    (by funext a r; cases a <;> rfl) (by funext k p; exact p.elim) _ h
theorem outputs : Outputs := fun G Z RG V _ _ _ _ D E ν ok hE Y μ ω η ρ hρ sp => by
  refine ⟨still_toScheme (Qrom.Normal.outerHash.1 _ _ Y _ _ D.values id Qrom.Normal.named μ (D.sim ω) _ 1 (D.still ω η)).1,
    fun ε A j j' q d h h' n hides c c' hn => ?_⟩
  have a := Qrom.Normal.outerHash.2.2.1 _ Y _ D.scheme D.user (rom E ν) μ (D.sim ω) (fun _ => η) 1 ρ A j' q d h' (D.still ω η)
    (tabled_rom ν hE) hρ (fun _ => sp) c'
  obtain ⟨s, u⟩ := holderLifts G Z RG V D E ν ok hE Y μ A n hn
  have b := (values G Z RG V D E ν ok hE ω η).2 ε _ j q d h n hides (u onZ j q d h (fun _ => rfl) c) s
  have z : (rom E ν).Pr (((D.sim ω).game fun _ => η).run (fun k => pure (¬ Injective k)) ()) = 0 :=
    Nizk.pr_zero _ (Nizk.leaves_map_iff.2 (Nizk.leaves_served (A := Not) (Hop.leaves_bind (Hop.leaves_true _) fun y _ => by
      exact not_not.2 fun _ _ _ => Subsingleton.elim (α := Fin 1) ..) _ _))
  unfold Told.simulator Told.reduce
  linarith
end Vrf.Symmetric
