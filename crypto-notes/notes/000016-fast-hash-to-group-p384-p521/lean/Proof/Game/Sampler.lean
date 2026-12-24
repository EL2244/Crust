import Spec.Game

/-! # A map with a good sampler is indifferentiable -/
namespace HashToGroup.Game
open Function Finset
open scoped Classical
set_option linter.unusedSectionVars false

/-- The probability of true. -/
noncomputable def pr (p : PMF Bool) : ℝ := (p true).toReal

theorem pr_nonneg (p) : 0 ≤ pr p := ENNReal.toReal_nonneg
theorem pr_le_one (p) : pr p ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one true)
  simpa [pr] using this

theorem pr_bind_le {α} (p : PMF α) (u v : α → PMF Bool) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ a, pr (u a) ≤ pr (v a) + e) : pr (p.bind u) ≤ pr (p.bind v) + e := by
  have h' (a) : u a true ≤ v a true + ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_toReal ((u a).apply_ne_top true), ← ENNReal.ofReal_toReal ((v a).apply_ne_top true),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg he]
    exact ENNReal.ofReal_le_ofReal (h a)
  have : (p.bind u) true ≤ (p.bind v) true + ENNReal.ofReal e := by
    rw [PMF.bind_apply, PMF.bind_apply]
    calc _ ≤ ∑' a, (p a * v a true + p a * ENNReal.ofReal e) :=
          ENNReal.tsum_le_tsum fun a => by rw [← mul_add]; gcongr; exact h' a
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(p.bind v).apply_ne_top true, ENNReal.ofReal_ne_top⟩) this
  rwa [ENNReal.toReal_add ((p.bind v).apply_ne_top true) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at h2

theorem pr_bind_close {α} (p : PMF α) (u v : α → PMF Bool) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ a, |pr (u a) - pr (v a)| ≤ e) : |pr (p.bind u) - pr (p.bind v)| ≤ e := by
  have h1 := pr_bind_le p u v he fun a => by have := (abs_le.1 (h a)).2; linarith
  have h2 := pr_bind_le p v u he fun a => by have := (abs_le.1 (h a)).1; linarith
  rw [abs_le]; constructor <;> linarith

theorem pr_bind_uniform {α} [Fintype α] [Nonempty α] (u : α → PMF Bool) :
    pr ((PMF.uniformOfFintype α).bind u) = (∑ a, pr (u a)) / Fintype.card α := by
  unfold pr
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum, sum_div]
  · refine sum_congr rfl fun a _ => ?_
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  · exact fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- The law of the result alone. -/
noncomputable def Prog.out {Q A α σ} (D : Prog Q A α) (O : Oracle Q A σ) (s : σ) : PMF α :=
  (D.run O s).map Prod.fst

theorem out_ret {Q A α σ} (a : α) (O : Oracle Q A σ) (s) : (Prog.ret a).out O s = PMF.pure a := by
  simp [Prog.out, Prog.run, PMF.pure_map]
theorem out_ask {Q A α σ} (q) (k : A q → Prog Q A α) (O : Oracle Q A σ) (s) :
    (Prog.ask q k).out O s = (O q s).bind fun r => (k r.1).out O r.2 := by
  simp only [Prog.out, Prog.run, PMF.map_bind]
theorem out_rand {Q A α σ Ω} (p : PMF Ω) (k : Ω → Prog Q A α) (O : Oracle Q A σ) (s) :
    (Prog.rand p k).out O s = p.bind fun ω => (k ω).out O s := by
  simp only [Prog.out, Prog.run, PMF.map_bind]

variable {M X Y Ω : Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Ω] [Nonempty Ω]

theorem jointDist_nonneg (f : X → Y) (S : Y → Ω → X) : 0 ≤ jointDist f S := by
  unfold jointDist; positivity

theorem joint_test (f : X → Y) (S : Y → Ω → X) (G : X → Y → ℝ) (h0 : ∀ x y, 0 ≤ G x y) (h1 : ∀ x y, G x y ≤ 1) :
    |(∑ x, G x (f x)) / Fintype.card X - (∑ y, (∑ ω, G (S y ω) y) / Fintype.card Ω) / Fintype.card Y|
      ≤ jointDist f S := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set d : X → Y → ℝ := fun x y => (if f x = y then 1 else 0 : ℝ) / Fintype.card X
    - (univ.filter fun ω => S y ω = x).card / (Fintype.card Y * Fintype.card Ω) with hd
  have key (H : X → Y → ℝ) : ∑ x, ∑ y, d x y * H x y
      = (∑ x, H x (f x)) / Fintype.card X - (∑ y, (∑ ω, H (S y ω) y) / Fintype.card Ω) / Fintype.card Y := by
    simp only [hd, sub_mul, sum_sub_distrib]
    congr 1
    · rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (f x) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp [div_eq_inv_mul]
    · rw [sum_comm, sum_div]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_fiberwise (s := univ) (g := S y) (f := fun ω => H (S y ω) y), sum_div, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_congr rfl (g := fun _ => H x y) fun ω hω => by rw [(mem_filter.1 hω).2], sum_const, nsmul_eq_mul]
      field_simp
  have z := key fun _ _ => 1 / 2
  have z' : ∑ x, ∑ y, d x y * (1 / 2) = 0 := by
    rw [z]; simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  rw [← key G, ← sub_zero (∑ x, ∑ y, d x y * G x y), ← z', ← sum_sub_distrib, jointDist, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm]
  have : |G x y - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [h0 x y, h1 x y]
  exact mul_le_mul this (le_of_eq (by simp only [hd])) (abs_nonneg _) (by norm_num)

theorem ro_some {m : M} {T : M → Option X} {x} (h : T m = some x) : randomOracle m T = PMF.pure (x, T) := by
  simp [randomOracle, h]
theorem ro_none {m : M} {T : M → Option X} (h : T m = none) :
    randomOracle m T = (PMF.uniformOfFintype X).bind fun x => PMF.pure (x, update T m (some x)) := by
  simp only [randomOracle, h]; rfl

variable (S : Y → Ω → X)

/-- The ideal world with the simulator of a sampler. -/
noncomputable def I : Oracle (M ⊕ M) (Answer M X Y) ((M → Option X) × (M → Option Y)) :=
  idealWorld (samplerSim S)

theorem I_inr (m : M) (s T) : I S (.inr m) (s, T) = (randomOracle m T).bind fun r => PMF.pure (r.1, s, r.2) := rfl

theorem I_inl_some {m : M} {s : M → Option X} {x} (h : s m = some x) (T) :
    I S (.inl m) (s, T) = PMF.pure (x, s, T) := by
  simp [I, idealWorld, samplerSim, h, Prog.run, PMF.pure_map]

theorem I_inl_none {m : M} {s : M → Option X} (h : s m = none) (T) :
    I S (.inl m) (s, T) = (randomOracle m T).bind fun r => (PMF.uniformOfFintype Ω).bind fun ω =>
      PMF.pure (S r.1 ω, update s m (some (S r.1 ω)), r.2) := by
  simp only [I, idealWorld, samplerSim, h, Prog.run, PMF.map_bind, PMF.pure_map]

/-- The simulator's coins for a message already asked of F may be drawn at once. -/
theorem early {α} (D : Prog (M ⊕ M) (Answer M X Y) α) (m : M) (y : Y) :
    ∀ (s : M → Option X) (T : M → Option Y), s m = none → T m = some y →
      D.out (I S) (s, T)
        = (PMF.uniformOfFintype Ω).bind fun ω => D.out (I S) (update s m (some (S y ω)), T) := by
  induction D with
  | ret a => intro s T _ _; simp [out_ret]
  | rand p k ih =>
    intro s T hs hT
    simp only [out_rand]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun ω => ih ω s T hs hT)
  | ask q k ih =>
    intro s T hs hT
    have keep (m' : M) (hm : T m' = none) (y') : update T m' (some y') m = some y := by
      rw [update_of_ne, hT]; rintro rfl; simp [hT] at hm
    cases q with
    | inr m' =>
      simp only [out_ask, I_inr, PMF.bind_bind, PMF.pure_bind]
      cases e : T m' with
      | some y' => simp only [ro_some e, PMF.pure_bind]; exact ih y' s T hs hT
      | none =>
        simp only [ro_none e, PMF.bind_bind, PMF.pure_bind]
        rw [PMF.bind_comm]
        exact congrArg _ (funext fun y' => ih y' s _ hs (keep m' e y'))
    | inl m' =>
      simp only [out_ask]
      by_cases hm : m' = m
      · subst hm
        rw [I_inl_none S hs, ro_some hT]
        simp only [PMF.bind_bind, PMF.pure_bind]
        refine congrArg _ (funext fun ω => ?_)
        rw [I_inl_some S (update_self ..), PMF.pure_bind]
      · cases e : s m' with
        | some x =>
          have this (ω : Ω) : update s m (some (S y ω)) m' = some x := by rw [update_of_ne hm, e]
          simp only [I_inl_some S e, I_inl_some S (this _), PMF.pure_bind]
          exact ih x s T hs hT
        | none =>
          have this (ω : Ω) : update s m (some (S y ω)) m' = none := by rw [update_of_ne hm, e]
          have hs' (x) : update s m' (some x) m = none := by rw [update_of_ne (Ne.symm hm), hs]
          simp only [I_inl_none S e, I_inl_none S (this _), PMF.bind_bind, PMF.pure_bind]
          cases e' : T m' with
          | some y' =>
            simp only [ro_some e', PMF.pure_bind]
            rw [PMF.bind_comm]
            refine congrArg _ (funext fun ω' => ?_)
            rw [ih _ _ T (hs' _) hT]
            simp only [update_comm hm]
          | none =>
            simp only [ro_none e', PMF.bind_bind, PMF.pure_bind]
            symm
            rw [PMF.bind_comm]
            refine congrArg _ (funext fun y' => ?_)
            rw [PMF.bind_comm]
            refine congrArg _ (funext fun ω' => ?_)
            rw [ih _ _ _ (hs' _) (keep m' e' y')]
            simp only [update_comm hm]

theorem hybrid (f : X → Y) (D : Distinguisher M X Y) :
    ∀ (q : ℕ) (h : M → Option X), D.Asks q →
      |pr (D.out (realWorld f) h) - pr (D.out (I S) (h, fun m => (h m).map f))| ≤ q * jointDist f S := by
  have hε := jointDist_nonneg f S
  induction D with
  | ret a => intro q h _; simp only [out_ret, sub_self, abs_zero]; positivity
  | rand p k ih =>
    intro q h hq
    simp only [out_rand]
    exact pr_bind_close _ _ _ (by positivity) fun ω => ih ω q h (by cases q <;> exact hq ω)
  | ask qu k ih =>
    intro q h hq
    cases q with
    | zero => exact hq.elim
    | succ q =>
    have hq : ∀ a, (k a).Asks q := hq
    have up (m x) : (fun m' => (update h m (some x) m').map f) = update (fun m' => (h m').map f) m (some (f x)) := by
      funext m'; by_cases e : m' = m
      · subst e; simp
      · simp [update_of_ne e]
    have mono {a : ℝ} (ha : a ≤ q * jointDist f S) : a ≤ ((q + 1 : ℕ) : ℝ) * jointDist f S := by
      push_cast; linarith
    have fresh (u : X → PMF Bool) (G : X → Y → PMF Bool) (hu : ∀ x, |pr (u x) - pr (G x (f x))| ≤ q * jointDist f S) :
        |pr ((PMF.uniformOfFintype X).bind u) - pr ((PMF.uniformOfFintype Y).bind fun y =>
          (PMF.uniformOfFintype Ω).bind fun ω => G (S y ω) y)| ≤ ((q + 1 : ℕ) : ℝ) * jointDist f S := by
      have a := pr_bind_close (PMF.uniformOfFintype X) u (fun x => G x (f x)) (by positivity) hu
      have b := joint_test f S (fun x y => pr (G x y)) (fun _ _ => pr_nonneg _) (fun _ _ => pr_le_one _)
      rw [← pr_bind_uniform] at b
      simp only [← pr_bind_uniform] at b
      have := abs_sub_le (pr ((PMF.uniformOfFintype X).bind u)) (pr ((PMF.uniformOfFintype X).bind fun x => G x (f x)))
        (pr ((PMF.uniformOfFintype Y).bind fun y => (PMF.uniformOfFintype Ω).bind fun ω => G (S y ω) y))
      push_cast; linarith
    cases qu with
    | inl m =>
      simp only [out_ask, realWorld]
      cases e : h m with
      | some x =>
        simp only [ro_some e, I_inl_some S e, PMF.pure_bind]
        exact mono (ih x q h (hq x))
      | none =>
        have e' : (fun m => (h m).map f) m = none := by simp [e]
        simp only [ro_none e, I_inl_none S e, PMF.bind_bind, PMF.pure_bind]
        rw [ro_none (T := fun m => (h m).map f) e']
        simp only [PMF.bind_bind, PMF.pure_bind]
        refine fresh _ (fun x y => (k x).out (I S) (update h m (some x), update (fun m => (h m).map f) m (some y))) fun x => ?_
        rw [← up]; exact ih x q _ (hq x)
    | inr m =>
      simp only [out_ask, realWorld, I_inr, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
      cases e : h m with
      | some x =>
        have e' : (fun m => (h m).map f) m = some (f x) := by simp [e]
        rw [ro_some (T := fun m => (h m).map f) e']
        simp only [ro_some e, PMF.pure_bind, comp]
        exact mono (ih (f x) q h (hq _))
      | none =>
        have e' : (fun m => (h m).map f) m = none := by simp [e]
        rw [ro_none (T := fun m => (h m).map f) e']
        simp only [ro_none e, PMF.bind_bind, PMF.pure_bind, comp]
        rw [show (fun y => (k y).out (I S) (h, update (fun m => (h m).map f) m (some y))) = _ from
          funext fun y => early S (k y) m y h _ e (update_self ..)]
        refine fresh _ (fun x y => (k y).out (I S) (update h m (some x), update (fun m => (h m).map f) m (some y))) fun x => ?_
        rw [← up]; exact ih (f x) q _ (hq _)

/-- A map is indifferentiable with the simulator of any sampler, the error being the distance of the
joint laws. -/
theorem indifferentiable_of_sampler (f : X → Y) {ε : ℝ} (h : jointDist f S ≤ ε) :
    Indifferentiable (M := M) f (samplerSim S) ε := fun q D hq =>
  (hybrid S f D q (fun _ => none) hq).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q))

end HashToGroup.Game
