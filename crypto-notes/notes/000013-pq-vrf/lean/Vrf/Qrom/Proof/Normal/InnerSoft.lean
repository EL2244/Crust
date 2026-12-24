import Vrf.Qrom.Proof.Normal.InnerTarget
import Common.Tools.GaussVec
/-! # The loss for a drawn target is real -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Q In Aux Out Proof Leak SK α U V : Type} {R : Q → Type} {n r : ℕ}

theorem hit_stays (ρ : Rules n In Aux Out Proof Leak SK) (g : (x : Q) → R x) (e) (c) (s : Desk n In SK) (h : Hit s.2.2 e) :
    ∀ y ∈ (ρ.host g c s).support, Hit y.2.2.2 e := by
  rcases c with x | e | (⟨i, x, a⟩ | i) | (p | e) | c <;> try exact p.elim
  all_goals simp only [Rules.host, Rules.answer, PMF.mem_support_pure_iff, PMF.mem_support_map_iff]
  · rintro _ rfl; exact h
  · rintro _ rfl; exact hit_cons.2 (.inr h)
  · rintro _ ⟨_, -, rfl⟩; exact hit_note.2 (.inr h)
  · rintro _ rfl; exact hit_note.2 (.inr h)
  · rintro _ rfl; exact h
  · rintro _ rfl; exact h
theorem hit_loses (ρ : Rules n In Aux Out Proof Leak SK) (g : (x : Q) → R x) (e) (p) (s : Desk n In SK) (h : Hit s.2.2 e) :
    mean (lawWith (ρ.host g) p s) (fun y => ind (ρ.Wins y ∧ y.1.map (·.1) = some e)) = 0 := by
  refine (mean_ind_eq_zero ..).2 fun y hy ⟨⟨c, hc, u, _⟩, v⟩ => u ?_
  rw [Option.mem_def.1 hc] at v
  obtain rfl : c.1 = e := Option.some.inj v
  exact lawWith_inv (Inv := fun s => Hit s.2.2 c.1) (hit_stays ρ g _) p h y hy
variable [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] (T : Set U) (v₀ : V)
abbrev softRules := rules (n := 1) (soft U V T v₀) false false (fun _ => ()) fun _ => ()
theorem soft_blind (i : Fin 1) {u : U} (hu : u ∉ T) (f : U → V) (p : Prog _ (Two Nothing (Handed V V Unit (U → V))) (Option ((Fin 1 × U) × V)))
    (hp : Law.Calls (· matches .inr (.peek (.inr _))) p 0) (o l) :
    mean (unif V) (fun w => mean (lawWith ((softRules T v₀).host fun _ => ()) p (fun _ => (update f u w, update f u w), o, l))
      fun y => ind ((softRules T v₀).Wins y ∧ y.1.map (·.1) = some (i, u))) ≤ (Fintype.card V : ℝ≥0∞)⁻¹ := by
  induction p generalizing o l with
  | ret a =>
    simp only [lawWith, mean_pure]
    refine (mean_ind_mono _ (E' := fun w => w = (a.map (·.2)).getD v₀) ?_).trans ((mean_ind_eq ..).trans_le (unif_apply _).le)
    rintro w - ⟨⟨⟨e, v⟩, rfl, -, h⟩, e⟩
    obtain rfl := Option.some.inj e
    simpa [Rules.at, rules, hu] using h
  | draw d k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_le _ fun b hb => ih b (hp b hb) o l
  | ask c k ih =>
    have next (y) := ih y (by simpa using hp.2 y)
    rcases c with x | ⟨j, x⟩ | (⟨j, x, a⟩ | j) | (p | e) | c
    · exact x.elim
    · simp only [lawWith, Rules.host, Rules.answer, PMF.pure_bind]
      by_cases e : x = u
      · simp only [fun p κ => hit_loses (softRules T v₀) (fun _ => ()) (i, u) p (κ, o, (j, some x) :: l)
          (hit_cons.2 (.inl (.inl (by rw [e, Subsingleton.elim i j])))), mean_const, zero_le]
      · simp only [Rules.at, rules, Hop.eval_pure, update_of_ne e]; exact next _ _ _
    · simp only [lawWith, Rules.host, Rules.answer, rules, fixed_pure, PMF.pure_map, PMF.pure_bind, update_eq_self_iff.2 rfl, Option.isSome_some,
        Bool.true_or, note, if_true]
      by_cases e : x = u
      · exact mean_le _ fun w _ => (hit_loses (softRules T v₀) (fun _ => ()) (i, u) _ (_, _, (j, some x) :: l)
          (hit_cons.2 (.inl (.inl (by rw [e, Subsingleton.elim i j]))))).trans_le zero_le
      · simp only [update_of_ne e]; exact next _ _ _
    · simp only [lawWith, Rules.host, Rules.answer, PMF.pure_bind]; exact next _ _ _
    · exact p.elim
    · simp only [lawWith, Rules.host, Rules.answer, PMF.pure_bind]; exact next _ _ _
    · exact absurd hp.1 (by simp)
theorem mass_eq (p : PMF α) (T : Set α) : Core.mass p T = (mean p fun a => ind (a ∈ T)).toReal := by rw [mean_ind]; rfl
theorem soft_keys : fixed (fun _ => ()) (each 1 fun _ => (soft U V T v₀).keygen) = (unif (U → V)).map fun f _ => ((), f) := by
  simp only [each_succ, each_zero, fixed_seq, fixed_map, fixed_sample, fixed_pure, PMF.pure_bind, PMF.bind_map]
  refine congrArg _ (funext fun f => congrArg PMF.pure (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rfl
theorem soft_target (B) (hB : ∀ e k, Law.Calls (· matches .inr (.peek (.inr _))) (B e k) 0) :
    target (soft U V T v₀) 1 (fun _ _ _ => trivial) false false .closed B ≤ Core.mass (unif U) T + 1 / Fintype.card V := by
  unfold target
  rw [Env.closed, fixed_pr, ← mean_ind_true, fixed_seq, fixed_sample, mean_bind,
    mean_congr _ fun a _ => mean_game (S := soft U V T v₀) _ (fun b => b.map (·.1) = some a) _, soft_keys, mass_eq]
  refine (toReal_le_add (mean_ind_ne_top (unif U) (· ∈ T)) (e := (Fintype.card V : ℝ≥0∞)⁻¹) (by simp) ?_).trans_eq (by simp)
  rw [mean_unif_prod]
  refine mean_le _ fun i _ => ?_
  rw [add_comm, ← mean_const (unif U) (Fintype.card V : ℝ≥0∞)⁻¹]
  refine mean_le_add_bad _ (fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) fun u _ hu => ?_
  have (Φ : (U → V) → ℝ≥0∞) : mean (unif (U → V)) Φ = mean (unif (U → V)) fun f => mean (unif V) fun w => Φ (update f u w) :=
    (mean_lens (fun f : U → V => f u) (fun f w => update f u w) (by simp) (by simp) fun _ => Φ).symm.trans (mean_comm ..)
  rw [mean_map, this]
  exact mean_le _ fun f _ => soft_blind T v₀ i hu f _ (hB (i, u) fun _ => ()) [] []
theorem soft_pool (r : ℕ) : let W := poolValues (soft U V T v₀) 1 r (fun _ _ _ => trivial) false false
    (probed W true).chance .closed (guesses W true) (fun k => pure (if h : ∃ j, (k 0).2 j ∈ T then some ((0, (k 0).2 h.choose), v₀)
      else none)) = 1 - (1 - Core.mass (unif U) T) ^ r := by
  intro W
  rw [System.chance, Env.closed, fixed_pr, ← mean_ind_true]
  refine (congrArg ENNReal.toReal (mean_game' (S := pooled (soft U V T v₀) r) _ _)).trans ?_
  rw [keys_pooled, mean_bind, mean_congr (g' := fun _ => mean (unif (Fin r → U)) fun u => ind (¬ ∀ j, u j ∉ T)) _ fun k _ => ?_, mean_const]
  · have a := mean_ind_add_not (unif (Fin r → U)) fun u => ∀ j, u j ∉ T
    have b := mean_ind_add_not (unif U) (· ∈ T)
    have c : mean (unif (Fin r → U)) (fun u => ind (∀ j, u j ∉ T)) = mean (unif U) (fun u => ind (u ∉ T)) ^ r := by
      have (u : Fin r → U) : ind (∀ j, u j ∉ T) = ∏ j, ind (u j ∉ T) := by
        by_cases h : ∀ j, u j ∉ T
        · simp [ind_pos h, ind_pos (h _)]
        · obtain ⟨j, hj⟩ := not_forall.1 h
          exact (ind_neg h).trans (Finset.prod_eq_zero (Finset.mem_univ j) (ind_neg hj)).symm
      simp only [this]
      rw [unif_pi, Gauss.mean_each_prod _ fun _ u => ind (u ∉ T)]; simp
    replace a := congrArg ENNReal.toReal a
    replace b := congrArg ENNReal.toReal b
    rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at a b
    rw [c, ENNReal.toReal_pow] at a
    rw [mass_eq, eq_sub_of_add_eq' a, eq_sub_of_add_eq' b]
  · rw [mean_map, ← mean_unif_congr (Equiv.funUnique (Fin 1) (Fin r → U))]
    refine mean_congr _ fun u _ => ?_
    simp only [lawWith_pure, mean_pure, rules_pooled]
    refine ind_congr ?_
    by_cases h : ∃ j, u 0 j ∈ T
    · simp [Rules.Wins, h, opening, Hit, Rules.at, Rules.within, rules, h.choose_spec]
    · simp [Rules.Wins, h]
end Vrf.Qrom.Normal.Rows
namespace Vrf.Qrom.Normal
theorem targets : Targets := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ B hE => Rows.hidden hE B,
  fun _ _ _ _ _ _ T v₀ r => ⟨Rows.soft_target T v₀, Rows.soft_pool T v₀ r⟩⟩
theorem sizes : Sizes := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (2 : ℝ) ^ 262 = 64 * (2 ^ 128) ^ 2 by rw [← pow_mul, pow_add 2 6 256]; norm_num]; gcongr; norm_num
  · rw [show (2 : ℝ) ^ 263 = 128 * (2 ^ 128) ^ 2 by rw [← pow_mul, pow_add 2 7 256]; norm_num]; gcongr; norm_num
end Vrf.Qrom.Normal
