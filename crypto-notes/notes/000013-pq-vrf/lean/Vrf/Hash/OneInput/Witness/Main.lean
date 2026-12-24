import Vrf.Hash.OneInput.Witness.Query
/-! # The witnesses and controls hold -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Common.Ahead Vrf.Core Vrf.View Function Matrix
open Quantum hiding mean mean_bind mean_map mean_mul mean_mono mean_const
open scoped ENNReal
variable {Msg X α β : Type} {s : Shape Msg} (e : s.Pt ↪ X) {n : ℕ} (χ : PMF (Fin n → Half)) (b : Bool)

theorem unbound_wins : Unbound := fun _ X _ _ s e ok hn ⟨c, m⟩ => by
  have off {g g' : s.Pt → Node} (o : Off g g') : Off (g ∘ drop s) (g' ∘ drop s) := fun p hp => o _ (by cases p <;> simp_all [drop])
  have off' {g g' : s.Pt → Node} (o : Off g g') : Off (bump s (M := Id) g) (bump s (M := Id) g') := fun p hp => by
    cases p <;> first | exact o _ hp | exact congrArg (· + 1) (o _ hp)
  have key (g : s.Pt → Node) : keyI s (bump s (M := Id) (g ∘ drop s)) 0 0 = keyI s (g ∘ drop s) 0 0 := by
    rw [key_eq, key_eq, show leafI s (bump s (M := Id) (g ∘ drop s)) 0 0 = leafI s (g ∘ drop s) 0 0 from
      funext fun c => by rw [leaf_eq, leaf_eq]; rfl]; rfl
  let lost (τ : (s.Pt → Node) → s.Pt → Node) (H : X → Node) :=
    pickI s (H ∘ e) (keyI s ((H ∘ e) ∘ drop s) 0 0) c (randI s (τ ((H ∘ e) ∘ drop s)) 0 c) m = none
  have rare (τ) (hτ : ∀ {g g'}, Off g g' → Off (τ g) (τ g')) : mean (unif (X → Node)) (fun H => ind (lost τ H)) = .ofReal (miss s) := by
    have := mean_rows' e ok (Z := Unit) (fun g _ => keyI s (g ∘ drop s) 0 0) (fun g _ => randI s (τ (g ∘ drop s)) 0 c)
      (fun _ _ _ o => ⟨(off o).key .., (hτ (off o)).rand ..⟩) c (fun t => (m, t)) (fun _ _ h => (Prod.ext_iff.1 h).2)
      fun r => ind (chooseI s r m = none)
    rw [mean_none ok, mean_unif_prod] at this
    simp only [mean_const] at this; exact this
  have one (H : X → Node) (a : ¬ lost id H) (b : ¬ lost (bump s (M := Id)) H) : fixed H (do
      let (c, p) ← chooses s e (c, m) (); let v ← (unbound s e).verify c.1 c.2.1 c.2.2; let w ← (unbound s e).verify c.1 c.2.1 p
      pure (v ≠ none ∧ w ≠ none ∧ c.2.2 ≠ p)) = .pure True := by
    let g := (H ∘ e) ∘ drop s
    have h (x) : (Sim.fixed H).rel ((oracle e ∘ drop s) x) (g x) := rfl
    have h' (x) : (Sim.fixed H).rel (bump s (oracle e ∘ drop s) x) (bump s (M := Id) g x) := by cases x <;> rfl
    have k : fixed H _ = _ := sim_key s _ h 0 0
    have p (pk) : fixed H _ = _ := sim_prove s _ h 0 pk c m
    have p' (pk) : fixed H _ = _ := sim_prove s _ h' 0 pk c m
    have v (pk π) : fixed H _ = _ := sim_verify s _ h pk c m π
    obtain ⟨z, a⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨z', b⟩ := Option.ne_none_iff_exists'.1 b
    obtain ⟨π, u, r⟩ : ∃ π, proveI s g 0 (keyI s g 0 0) c m = some π ∧ π.1 = randI s g 0 c :=
      ⟨_, (prove_eq ..).trans (congrArg (Option.map _) a), rfl⟩
    obtain ⟨π', u', r'⟩ : ∃ π, proveI s (bump s (M := Id) g) 0 (keyI s g 0 0) c m = some π ∧ π.1 = randI s (bump s (M := Id) g) 0 c :=
      ⟨_, (prove_eq ..).trans (congrArg (Option.map _) b), rfl⟩
    have w := (verify_prove s g 0 0 c m π u).2
    have w' := (verify_prove s _ 0 0 c m π' (key _ ▸ u')).2
    rw [key] at w'
    rw [eval_eq] at w w'
    have pu (α : Type) (a : α) : fixed H (pure a : Prog X (Nodes X) α) = .pure a := rfl
    replace u : prove s (M := Id) g 0 (OneInput.key s (M := Id) g 0 0) c m = some π := u
    replace u' : prove s (M := Id) (bump s (M := Id) g) 0 (OneInput.key s (M := Id) g 0 0) c m = some π' := u'
    simp only [chooses, fixed_bind, k, p, p', v, PMF.pure_bind, pu, u, u', Option.getD_some]
    refine congrArg PMF.pure (eq_true ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩)
    · cases (congrArg (Option.map _) a).symm.trans (w.symm.trans n)
    · cases (congrArg (Option.map _) b).symm.trans (w'.symm.trans n)
    · have := congrFun (r.symm.trans ((congrArg Prod.fst n).trans r')) ⟨0, hn⟩
      exact absurd (left_eq_add.1 (show randI s g 0 c ⟨0, hn⟩ = randI s g 0 c ⟨0, hn⟩ + 1 from this)) one_ne_zero
  rw [twice, pr_rom]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ ind_le_one)).1 (le_trans ?_
    (mean_mono (unif (X → Node)) (g := fun H => ind (¬ (lost id H ∨ lost (bump s (M := Id)) H))) fun H _ => ?_))
  swap
  · by_cases k : lost id H ∨ lost (bump s (M := Id)) H
    · exact (ind_neg (not_not.2 k)).trans_le zero_le
    · exact (ind_le_one _).trans
          (((congrArg (mean · ind) (one H (fun a => k (.inl a)) fun a => k (.inr a))).trans (mean_pure ..)).trans ind_true).ge
  · have t := mean_ind_or_le (unif (X → Node)) (lost id) (lost (bump s (M := Id)))
    rw [rare id id, rare _ off', ← ENNReal.ofReal_add (miss_nonneg s) (miss_nonneg s), ← two_mul] at t
    rw [ENNReal.ofReal_sub _ (mul_nonneg two_pos.le (miss_nonneg s)), ENNReal.ofReal_one,
        tsub_le_iff_left, ← mean_ind_add_not (unif (X → Node))]
    exact add_le_add t le_rfl
theorem sizes : Sizes := fun Msg => by
  have v : calls (page Msg 20) = 135174 := by norm_num [calls]
  simp only [v]
  refine ⟨trivial, ?_, (div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans_lt ?_, ?_, ?_⟩
  · norm_num [Hash.birthday]
  · have : √(2 * 2 ^ 64 * 2 ^ 64 : ℝ) ≤ 1.5 * 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    refine lt_of_le_of_lt (by gcongr) (?_ : (2 * (1.5 * 2 ^ 64) + _) ^ 2 * _ / _ < (_ : ℝ))
    norm_num
  all_goals norm_num
theorem lives : Lives := fun Msg _ _ _ => ⟨⟨page Msg 0⟩, ⟨.rand 0⟩, ⟨.seed⟩, inferInstance, inferInstance, fun _ => finite_point⟩
theorem wraps : Wraps := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, fun Msg _ _ _ _ e e' =>
  have a := ((numbers Msg 20).1 (by decide)).1; have b := ((numbers Msg 10).1 (by decide)).2
  ⟨fun _ h => ⟨h _ _ _ e a, h _ _ _ e' b⟩, fun _ h _ _ _ => ⟨h _ _ _ e a rfl .., h _ _ _ e' b rfl ..⟩⟩⟩
theorem witnesses : Claim := ⟨strings, spelled, pins, wraps, honest, secondProof, noSimulator,
    superposed, budgets, unbound_wins, sizes, lives⟩
end Vrf.Hash.OneInput.Witness
