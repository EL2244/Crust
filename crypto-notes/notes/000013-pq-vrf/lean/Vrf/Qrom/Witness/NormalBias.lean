import Vrf.Qrom.Witness.NormalNeeds
/-! # Witnesses and broken cases for unbiasability -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
section
variable (X : Type)
/-- Keys are bits and there is one value, so the value is pinned. -/
@[reducible] def pinned : Verifier Empty Nothing := ⟨Bool, X, Unit, Unit, fun _ _ _ => pure (some ())⟩
def truth : (pinned X).Truth := ⟨fun _ _ => pure (some ()), fun _ _ => trivial⟩
/-- One key, and each bit is accepted as the value. -/
@[reducible] def loose : Verifier Empty Nothing := ⟨Unit, X, Bool, Bool, fun _ _ v => pure (some v)⟩
variable {X}
/-- The output true is wanted. -/
def want {F : Type} (_ : F) (y : Fin 1 → Option Bool) : Prop := y 0 = some true
/-- It bets on the input x, and chooses its key by one call of H′. -/
def picker (x : X) : ((pinned X).hashed Bool).Owner 1 Unit := fun _ => do
  let y ← left (right (call (R := fun _ => Bool) ((true, x), ())))
  (fun _ _ => some ()) <$> right (call (R := fun _ => Fin 1 → X) (fun _ => y, ()))
/-- It waits for the input, and chooses the value by one call of H′. -/
def steerer : ((loose X).hashed Bool).Owner 1 Unit := fun _ => do
  let x ← right (call (R := fun _ => Fin 1 → X) (fun _ => (), ()))
  (fun y _ => some y) <$> left (right (call (R := fun _ => Bool) (((), x 0), true)))
end
/-- The root term of (f) is needed. Under a pinned value one call gains a quarter of the chance of the input, so 1/4 at a known input. -/
def Picks : Prop := ∀ (X : Type) (x : X) χ, let V := (pinned X).hashed Bool; let E := world .closed _ (unif Bool)
  (∀ A, (pinned X).wrong .closed (truth X) A = 0) ∧ Counted Sum.isLeft onHash 0 0 0 1 (picker x ()) ∧
  Attacker.Caps ⟨bare, fun _ => 1, fun _ : Unit => Quantum.after (picker x ()) .ret⟩ Sum.isLeft 1 0 0 1 ∧
  V.allowed E χ want (picker x) (unif Bool) = 1 / 2 ∧ V.steers E χ want (picker x) = 1 / 2 + mass χ {xs | xs 0 = x} / 4
/-- With 64 inputs the premise of (f) holds at 1/64, and the bound is 5/8. -/
def Inputs : Prop := (∀ x, mass (unif (Fin 1 → Fin 64)) {xs | ∃ i, xs i = x} ≤ 1 / 64) ∧ 1 / 2 + 0 + √(work (0 * 0) 0 1 * (1 / 64)) = 5 / 8
/-- The error of pinning is needed in (f): with a free value one call gains 1/4 for each law of inputs. Against the true value false, the
listed claim is wrong with chance 1/2. -/
def Steers : Prop := ∀ (X : Type) χ, let V := (loose X).hashed Bool; let E := world .closed _ (unif Bool)
  Counted Sum.isLeft onHash 0 0 0 1 (steerer (X := X) ()) ∧ V.allowed E χ want steerer (unif Bool) = 1 / 2 ∧ V.steers E χ want steerer = 3 / 4 ∧
  (loose X).wrong .closed ⟨fun _ _ => pure (some false), fun _ _ => trivial⟩ ((toClaims (S := loose X) (unif Bool) χ).run steerer) = 1 / 2
/-- For a target of chance p, no call hits with chance p, so the verifier's call counts in (g), and one call with 2 p - p². -/
def Hits : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (x : X) (y₀ : Y), let p : ℝ := 1 / Fintype.card Y
  let hits := ((pinned X).hashed Y).hits (world .closed _ (unif Y)) fun _ _ => {y₀}
  mass (unif Y) {y₀} = p ∧ hits (fun _ => pure (true, x, ())) = p ∧
  hits (fun _ => (fun y => (decide (y = y₀), x, ())) <$> right (call (R := fun _ => Y) ((true, x), ()))) = 2 * p - p ^ 2
/-- A pinned value has no fork. A fork of values is one of outputs unless H′ collides. -/
def Forked : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (x : X), (∀ A, (pinned X).forks .closed A = 0) ∧
  (loose X).forks .closed ((holding (S := loose X) (unif Y) id).run fun _ => pure (((), x, true), false)) = 1 ∧
  ((loose X).hashed Y).forks (world .closed _ (unif Y)) (fun _ => pure (((), x, true), false)) = 1 - 1 / Fintype.card Y
def BiasClaim : Prop := Picks ∧ Inputs ∧ Steers ∧ Hits ∧ Forked

section
variable {P Y β : Type} {μ : PMF Y} {T : P → Option Y}
/-- The chance of a program on H′ alone, from the table T. -/
def lz (μ : PMF Y) (p : Prog P (fun _ => Y) Prop) (T : P → Option Y) : ℝ≥0∞ := mean (lazy (fun _ => μ) p T) ind
theorem pr_lz (p : Prog _ (Hash Nothing P Y) Prop) : (world .closed P μ).Pr p = (lz μ (p.via (Math.fill fun _ => ())) fun _ => none).toReal := by
  rw [world_pr, Env.Pr, Env.closed, Env.law_fixed, fixed_aside, Env.law_random, ← mean_ind_true]; rfl
theorem lz_draw {d : PMF β} {k} : lz μ (.draw d k) T = mean d fun b => lz μ (k b) T := mean_bind ..
theorem lz_new {z k} (e : T z = none) : lz μ (.ask z k) T = mean μ fun v => lz μ (k v) (update T z (some v)) :=
  (congrArg (mean · ind) (lazy_ask_none (ν := fun _ => μ) k e)).trans (mean_bind ..)
theorem lz_old {z k v} (e : T z = some v) : lz μ (.ask z k) T = lz μ (k v) T := congrArg (mean · ind) (lazy_ask_some (ν := fun _ => μ) k e)
theorem lz_end {a : Prop} : lz μ (.ret a) T = ind a := mean_pure ..
theorem pr_late {S : Verifier _ (Hash Nothing P Y)} {N : Type} (χ last) (A : S.Owner 1 N) :
    (world .closed P μ).Pr ((S.late χ last).run A ()) = (lz μ (((A ()).serve (S.late χ last).host none >>= fun r =>
      Option.elim r.2 (pure False) fun f => last f r.1).via (Math.fill fun _ => ())) fun _ => none).toReal :=
  .trans (congrArg (world .closed P μ).Pr (congrArg (Prog.bind ((A ()).serve (S.late χ last).host none)) (funext fun r =>
    congrArg (Option.elim r.2 (pure False)) (funext fun _ => if_pos fun _ _ _ => Subsingleton.elim ..)))) (pr_lz _)
theorem half (b : Bool) : mean (unif Bool) (fun u => ind (u = b)) = 2⁻¹ := by rw [mean_ind_eq]; simp
theorem half_allowed : mean (each 1 fun _ => unif Bool) (fun y => ind (∃ s : Set (Fin 1), want () fun i => if i ∈ s then some (y i) else none)) = 2⁻¹ := by
  refine (mean_bind ..).trans ((congrArg _ (funext fun u => ?_)).trans (half true))
  simp only [each, mean_bind', mean_pure']
  refine ind_congr ⟨fun ⟨s, h⟩ => ?_, fun h => ⟨.univ, by simpa [want] using h⟩⟩
  simp only [want] at h; split_ifs at h; exact Option.some.inj h
theorem half_real : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by simp
end
theorem mass_eq {α : Type} (p : PMF α) (E : α → Prop) : mass p {a | E a} = (mean p fun a => ind (E a)).toReal := by rw [mean_ind]; rfl
theorem picks : Picks := fun X x χ => by
  refine ⟨fun A => zero_of _ (lv_all fun l => Proof.Lone.leaves_anyOf l fun _ h => h.2 rfl), .classical ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨mass_bare, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    (pr_late ..).trans ((congrArg _ ((lz_new rfl).trans (mean_all fun y => lz_draw.trans (mean_all fun xs => ?_)))).trans half_real),
    (pr_late ..).trans ((congrArg _ ((lz_new rfl).trans (congrArg _ (funext fun y => lz_draw.trans (congrArg _ (funext fun xs =>
      (?_ : _ = 2⁻¹ + ind (y = true) * (ind (xs 0 = x) * 2⁻¹)))))))).trans ?_)⟩
  · exact lz_draw.trans ((congrArg _ (funext fun _ => lz_end)).trans half_allowed)
  · by_cases h : y = true ∧ xs 0 = x
    · exact (lz_old (v := y) (by simp [h.1, h.2])).trans (lz_end.trans (by simp [want, h.1, h.2, ENNReal.inv_two_add_inv_two]))
    · refine (lz_new (by simpa [update_apply] using h)).trans ((congrArg _ (funext fun u => lz_end.trans (ind_congr Option.some_inj))).trans ?_)
      rw [half, ← mul_assoc, ← ind_and, ind_neg h, zero_mul, add_zero]
  · simp only [mean_add, mean_const, mean_mul, mean_mul_const, half]
    rw [mass_eq, ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (mean_ind_ne_top _ _) (by simp)))]
    simp; ring
theorem inputs : Inputs := by
  refine ⟨fun x => ?_, by rw [Real.sqrt_eq_iff_mul_self_eq (y := 1 / 8) (by simp [work]) (by norm_num) |>.2 (by norm_num [work])]; norm_num⟩
  rw [mass_eq, ← mean_unif_congr (Equiv.funUnique (Fin 1) (Fin 64)).symm]
  simpa using (real_one x).le
theorem steers : Steers := fun X χ => by
  refine ⟨.classical ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    (pr_late ..).trans ((congrArg _ (lz_draw.trans (mean_all fun xs => (lz_new rfl).trans (mean_all fun y => ?_)))).trans half_real),
    (pr_late ..).trans ((congrArg _ (lz_draw.trans (mean_all fun xs => (lz_new rfl).trans (congrArg _ (funext fun y =>
      (?_ : _ = 2⁻¹ + ind (y = true) * 2⁻¹)))))).trans ?_), ?_⟩
  · exact lz_draw.trans ((congrArg _ (funext fun _ => lz_end)).trans half_allowed)
  · cases y
    · exact (lz_new (by simp)).trans ((congrArg _ (funext fun u => lz_end.trans (ind_congr Option.some_inj))).trans (by simp [half]))
    · exact (lz_old (v := true) (by simp)).trans (lz_end.trans (by simp [want, ENNReal.inv_two_add_inv_two]))
  · simp only [mean_add, mean_const, mean_mul_const, half]
    rw [ENNReal.toReal_add (by simp) (by simp [ENNReal.mul_eq_top])]; norm_num
  · rw [Verifier.wrong, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    refine (congrArg _ ((mean_bind ..).trans (mean_all fun xs => (mean_bind ..).trans ((congrArg _ (funext fun y =>
      (mean_pure ..).trans (ind_congr ?_))).trans (half true))))).trans (by simp)
    simp
theorem hits : Hits := fun X Y _ _ x y₀ => by
  have one (k : Bool) (T) (h : T ((k, x), ()) = none) : lz (unif Y) (.ask ((k, x), ()) fun u => .ret (∃ y ∈ some u, y ∈ ({y₀} : Set Y))) T =
      mean (unif Y) fun u => ind (u = y₀) := (lz_new h).trans (congrArg _ (funext fun u => lz_end.trans (ind_congr (by simp))))
  refine ⟨(mass_eq _ (· = y₀)).trans (real_one _), (pr_lz _).trans ((congrArg _ (one true _ rfl)).trans (real_one _)),
    (pr_lz _).trans ((congrArg _ ((lz_new rfl).trans (congrArg _ (funext fun y =>
      (?_ : _ = ind (y = y₀) + ind (¬ some y₀ = some y) * mean (unif Y) fun u => ind (u = y₀)))))).trans ?_)⟩
  · by_cases h : y = y₀
    · exact (lz_old (v := y) (by simp [h])).trans (lz_end.trans (by simp [h]))
    · exact (one _ _ (by simp [h])).trans (by simp [h, Ne.symm h])
  · rw [mean_add, mean_mul_const, other, ENNReal.toReal_add (mean_ind_ne_top _ _) (ENNReal.mul_ne_top (by simp) (mean_ind_ne_top _ _)),
      ENNReal.toReal_mul, real_one, ENNReal.toReal_ofReal share_le]
    ring
theorem forked : Forked := fun X Y _ _ x =>
  ⟨fun A => zero_of _ (lv_all fun _ h => h.2.2 rfl), one_of _ ⟨nofun, nofun, nofun⟩,
    (pr_lz _).trans ((congrArg _ ((lz_new rfl).trans (mean_all fun y => (lz_new (by simp)).trans
      ((congrArg _ (funext fun u => lz_end.trans (ind_congr (by simp)))).trans (other y))))).trans (ENNReal.toReal_ofReal share_le))⟩
theorem biasClaim : BiasClaim := ⟨picks, inputs, steers, hits, forked⟩
end Vrf.Qrom.Normal.Witness
