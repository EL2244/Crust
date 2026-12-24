import Vrf.Symmetric.ManyQuantum.Proof.Lift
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
variable {G Z α β : Type} {RG : G → Type} {V : Z → Type} {m : ℕ}

theorem mem_each_support {q : Fin m → PMF α} {v} (h : v ∈ (each m q).support) (i) : v i ∈ (q i).support := by
  rw [PMF.mem_support_iff, each_apply] at h; exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
theorem unif_some [Fintype α] [Nonempty α] : (unif (Option (Fin m) → α)).map (· ∘ some) = unif (Fin m → α) := ext_mean fun φ => by
  rw [mean_map, ← PMF.map_id (unif (Option (Fin m) → α)), ← Equiv.symm_comp_self Equiv.piOptionEquivProd, ← PMF.map_comp, unif_map_equiv, mean_map,
    mean_unif_prod]
  exact mean_const (unif α) (mean _ φ)
/-- Two of m draws are equal. -/
theorem twins_le (ω : PMF α) {ρ : ℝ} (h : Spread ω ρ) : mean (each m fun _ => ω) (fun k => ind (¬ Injective k)) ≤ m.choose 2 * .ofReal ρ := by
  induction m with
  | zero => exact mean_le _ fun k _ => (ind_neg (not_not.2 fun i => i.elim0)).trans_le zero_le
  | succ m ih =>
    have e : (each (m + 1) fun _ => ω) = (each m fun _ => ω).bind fun k => ω.map (Fin.cons · k) := by
      rw [each_succ]; exact PMF.bind_comm ..
    rw [e, mean_bind, Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add, add_mul, add_comm (_ * _)]
    refine le_trans (mean_mono _ fun k _ => ?_) ((mean_add_const _ _ (m * .ofReal ρ)).trans_le (add_le_add ih le_rfl))
    rw [mean_map]
    refine (mean_mono _ fun a _ => (ind_mono fun n => ?_).trans ((ind_or_le (¬ Injective k) _).trans
      (add_le_add le_rfl (ind_exists_mem_le Finset.univ fun i => a = k i)))).trans ?_
    · rw [Fin.cons_injective_iff, not_and_or, not_not] at n
      exact n.symm.imp_right fun ⟨i, e⟩ => ⟨i, Finset.mem_univ _, e.symm⟩
    rw [mean_add, mean_const, mean_sum]
    refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ (.ofReal ρ) fun i _ => ?_).trans (by simp))
    rw [mean_ind_eq]; exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (ENNReal.toReal_nonneg.trans (h (k i)))).2 (h _)
namespace Told
variable {D : Told RG V} (ok : D.Ok) (g : (c : G ⊕ Z) → Two RG V c)
abbrev joined (k : Fin m → D.F.Key) (c : Option (Fin m) → D.C) (i : Fin m) : D.SK × D.SK := (D.join (k i) (c (some i)), D.join (k i) (c (some i)))
include ok in
theorem fixed_gens : fixed g (each m fun _ => D.gen) = (fixed g (D.F.keyed.crowd m).keygen).bind fun y =>
    (unif (Option (Fin m) → D.C)).map fun c i => (y.1 i, D.join (y.2 i) (c (some i))) := by
  have e : fixed g D.gen = (fixed g D.F.keygen).bind fun y => (unif D.C).map fun c => (y.1, D.join y.2 c) := by
    rw [ok.gen.fixed_eq, fixed_seq]; rfl
  rw [fixed_map, PMF.bind_map, fixed_each, fixed_each, e, ← each_bind_law]
  refine congrArg _ (funext fun y => ?_)
  rw [← each_map_law, each_unif_law, ← unif_some, PMF.map_comp]; rfl
theorem crowd_apart (ok : D.Ok) : Law.Calls Sum.isRight (D.F.keyed.crowd m).keygen 0 :=
  Law.calls_map.2 (Law.calls_mono (calls_each_mul fun _ => ok.apart.1) (Nat.mul_zero m).le)
theorem sound_of {y} (hy : y ∈ (fixed g (D.F.keyed.crowd m).keygen).support) (h : ¬ ((∃ i, ¬ D.good (y.2 i)) ∨ ¬ Injective y.1)) :
    Sound g y.1 y.2 := by
  rw [fixed_map, fixed_each] at hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  push Not at h
  exact ⟨mem_each_support hv, h.1, h.2⟩
variable (γ : (c : G) → RG c) (t t' : (z : Z) → V z)
include ok in
theorem datas_apart (pk : Fin m → D.F.PK) : datas (Math.join γ t) pk = datas (Math.join γ t') pk := funext fun i => Qrom.Normal.pure_inj
  ((D.F.fixed_read _ _).symm.trans ((fixed_apart γ (ok.apart.2 _) ..).trans (D.F.fixed_read _ _)))
theorem value_apart (pk : Fin m → D.F.PK) (k) : valueAny (Math.join γ t) pk k = valueAny (Math.join γ t') pk k :=
  funext fun x => by rw [valueAny, valueAny, D.F.v_eq, D.F.v_eq]; rfl
end Told
namespace Many
open Told
theorem values : Values := fun G Z RG V _ _ _ _ D E ν ok hE X m x ω η => ⟨x.still ω η, fun ε B j q l h n hides c hn => by
  have hS := steady_of_tabled hE
  have gap (γ pk k d) := hides _ (whose pk) (.fixed γ) (witsAny γ pk k) _ j q l h n (steady_fixed γ) (validAny γ pk k) (playsAny pk k d c hn)
  let t₀ : (z : Z) → V z := fun _ => Classical.arbitrary _
  let bad (y : (Fin m → D.F.PK) × (Fin m → D.F.Key)) := (∃ i, ¬ D.good (y.2 i)) ∨ ¬ Injective y.1
  have pos : 0 ≤ ε j q l h n := by
    obtain ⟨y, -⟩ := (fixed (Math.join (fun _ => Classical.arbitrary _) t₀) (D.F.keyed.crowd m).keygen).support_nonempty
    exact (abs_nonneg _).trans (gap (fun _ => Classical.arbitrary _) y.1 y.2 (datas (Math.join (fun _ => Classical.arbitrary _) t₀) y.1))
  have key (γ) : let a := fixed γ (aside ν ((D.crowd m).bare.run B ())) True
      let b := fixed γ (aside ν ((D.F.keyed.testedAny m).bare.run ((X.teller m).run B) ())) True
      let e := fixed γ (aside ν (bad <$> (D.F.keyed.crowd m).keygen)) True
      a ≤ b + e + .ofReal (ε j q l h n) ∧ b ≤ a + e + .ofReal (ε j q l h n) := by
    let κ := fixed (Math.join γ t₀) (D.F.keyed.crowd m).keygen
    let d (pk : Fin m → D.F.PK) := datas (Math.join γ t₀) pk
    have hκ (t) : fixed (Math.join γ t) (D.F.keyed.crowd m).keygen = κ := fixed_apart γ (crowd_apart ok) ..
    let real (y : (Fin m → D.F.PK) × (Fin m → D.F.Key)) : World RG V Prop := sample (unif (Option (Fin m) → D.C)) >>= fun c =>
      Prod.fst <$> (B y.1).serve (D.crowd m).bare.host (y.1, joined y.2 c)
    let told (y : (Fin m → D.F.PK) × (Fin m → D.F.Key)) : World RG V Prop := X.play (openedAny y.2) (valueAny (Math.join γ t₀) y.1 y.2) B y.1 (d y.1)
    intro a b e
    have ea : a = mean κ fun y => fixed γ (aside ν (real y)) True := by
      refine .trans (congrArg (· True) (aside_eq γ ν fun t => ?_)) (aside_sample ..)
      simp only [Code.run, System.bare, fixed_seq, fixed_map, PMF.bind_map, PMF.bind_bind, fixed_gens ok, hκ, fixed_sample, comp_def, real]
      rfl
    have eb : b = mean κ fun y => fixed γ (aside ν (told y)) True := by
      refine .trans (congrArg (· True) (aside_eq γ ν fun t => ?_)) (aside_sample ..)
      refine (X.tested_eq B).trans ?_
      simp only [hκ, fixed_seq, fixed_sample, value_apart γ t t₀, datas_apart ok γ t t₀, told, d]
    have ee : e = mean κ fun y => ind (bad y) := by
      refine .trans (congrArg (· True) (aside_eq γ ν (p' := sample κ >>= fun y => pure (bad y)) fun t => ?_)) ((aside_sample ..).trans
        (congrArg _ (funext fun y => by exact (mean_ind_true (.pure (bad y))).symm.trans (mean_pure ..))))
      rw [fixed_map, hκ, fixed_seq, fixed_sample]; rfl
    have one (y) (hy : y ∈ κ.support) : let a := fixed γ (aside ν (real y)) True; let b := fixed γ (aside ν (told y)) True
        a ≤ b + ind (bad y) + .ofReal (ε j q l h n) ∧ b ≤ a + ind (bad y) + .ofReal (ε j q l h n) := by
      intro a b
      by_cases hk : bad y
      · constructor <;> exact (PMF.coe_le_one ..).trans (le_add_right (le_add_left (ind_pos hk).ge))
      have g := gap γ y.1 y.2 (d y.1)
      have u (t) := sound_of (Math.join γ t) (hκ t ▸ hy) hk
      have e₁ := aside_eq γ ν (p' := real y) (p := sample (unif (Option (Fin m) → D.C)) >>= fun c => ((B y.1).via (fronts y.1 y.2 (d y.1))).via
          (proving (witsAny γ y.1 y.2) fun x => D.prover (c (whose y.1 x.1)) x)) fun t => by
        simp only [real, d, fixed_seq, datas_apart ok γ t₀ t]
        exact congrArg _ (funext fun c => (real_any rfl ok (u t) _ c).symm)
      have e₂ := aside_eq γ ν (p' := told y) (p := (X.run ((B y.1).via (fronts y.1 y.2 (d y.1)))).via (witsAny γ y.1 y.2).answer) fun t => by
        simp only [told, d, datas_apart ok γ t₀ t, value_apart γ t₀ t]; exact X.told_eq rfl ok (u t) x B
      rw [Nizk.rom_pr, Nizk.rom_pr, fixed_pr, fixed_pr, e₂] at g
      simpa only [ind_neg hk, add_zero] using near (a := a) (b := b) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (by
        simp only [a, ← e₁]; convert g)
    rw [ea, eb, ee, ← mean_add, ← mean_add, ← mean_add_const, ← mean_add_const]
    exact ⟨mean_mono _ fun y hy => (one y hy).1, mean_mono _ fun y hy => (one y hy).2⟩
  have h₁ := hS.pr_le_add pos fun γ => (key γ).1
  have h₂ := hS.pr_le_add pos fun γ => (key γ).2
  have h₃ := (steady_of_tabled (tabled_rom ν hE)).eq (X.sim_eq B ω η)
  rw [← Nizk.rom_pr, ← Nizk.rom_pr, ← Nizk.rom_pr] at h₁ h₂
  unfold System.Sim.delta Keyed.tellingAny System.Sim.delta System.real Keyed.flawed
  rw [h₃]
  exact (abs_sub_le _ ((rom E ν).Pr ((D.F.keyed.testedAny m).bare.run ((X.teller m).run B) ())) _).trans
    (add_le_add (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) le_rfl)⟩
/-- Ideal public keys are equal with chance C(m, 2) ρ. -/
theorem clash_le {Q : Type} {R : Q → Type} {E : Env Q R} (hE : Tabled E Qrom.all) {S : Scheme Q R} {c a} (M : (S.system (S.lasting m c a)).Sim) (η)
    {ω : PMF S.PK} {ρ} (h : Spread ω ρ) {f : (Fin m → S.PK) → _} (e : M.start = sample (each m fun _ => ω) >>= f) (hf : ∀ k, Leaves (·.1 = k) (f k)) :
    E.Pr ((M.game η).run (fun k => pure (¬ Injective k)) ()) ≤ m.choose 2 * ρ := by
  have ρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg.trans (h ω.support_nonempty.some)
  refine Qrom.Normal.pr_le_const hE (by positivity) fun g => ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← mean_ind_true]
  refine le_trans ?_ (twins_le ω h)
  have : (M.game η).run (fun k => pure (¬ Injective k)) () = sample (each m fun _ => ω) >>= fun k =>
      aside (M.game η).ν ((fun y => ¬ Injective y.1) <$> M.under [] (f k)) := by
    show aside _ (((fun y => (y.1, y.2, [])) <$> M.under [] M.start) >>= _) = _
    rw [e]
    exact congrArg (Prog.draw _) (funext fun k => congrArg (aside _) (Law.bind_assoc (M.under [] (f k)) _ _))
  rw [this, fixed_seq, fixed_sample, mean_bind]
  refine mean_mono _ fun k _ => mean_le _ fun r hr => le_of_eq (congrArg _ ?_)
  exact fixed_leaves g (P := (· = ¬ Injective k)) (Nizk.leaves_map_iff.2 (Nizk.leaves_served (A := (· = ¬ Injective k))
    (Nizk.leaves_map_iff.2 (Nizk.leaves_via (Nizk.leaves_mono (hf k) fun _ e => by rw [e]) _)) _ _)) r hr
theorem outputs : Outputs := fun G Z RG V _ _ _ _ D E ν ok hE X m x Y μ ω η ρ ρ' hρ sp sp' => by
  refine ⟨still_toScheme (Qrom.Normal.outerHash.1 _ _ Y _ _ (D.crowd m) id Qrom.Normal.named μ (X.sim m ω) _ 1 (x.still ω η)).1,
    fun ε A j j' q d h h' n hides c c' hn => ?_⟩
  have a := Qrom.Normal.outerHash.2.2.1 _ Y _ D.scheme (D.users m) (rom E ν) μ (X.sim m ω) (fun _ => η) 1 ρ A j' q d h' (x.still ω η)
    (tabled_rom ν hE) hρ (fun _ => sp) c'
  obtain ⟨s, u⟩ := holder_counts D.Γ D.gen D.key D.prove μ A n hn
  have b := (values G Z RG V D E ν ok hE X m x ω η).2 ε _ j q d h n hides (u onZ j q d h (fun _ => rfl) c) s
  have z := clash_le (tabled_rom ν hE) (X.sim m ω) (fun _ => η) sp' rfl fun _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
  unfold Mimic.simulator Mimic.reduce
  linarith
end Many
end Vrf.Symmetric
