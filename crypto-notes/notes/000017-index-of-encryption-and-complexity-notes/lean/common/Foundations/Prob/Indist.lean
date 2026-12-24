import Mathlib
import Foundations.Circuit.Boolean
import Foundations.Prob.Part

/-! Comparing laws: statistical distance and computational indistinguishability. -/

noncomputable section

namespace Pke

variable {α β Ω Ω' Ξ : Type}

/-- The two laws are within statistical distance `ε`. -/
def Close (ε : ℝ) (μ ν : Law α) : Prop := ∀ E : α → Prop, |μ.pr E - ν.pr E| ≤ ε

section Close
variable {ε δ : ℝ} {μ ν π : Law α}
theorem Close.refl (μ : Law α) : Close 0 μ μ :=
  fun _ => by simp
theorem Close.symm (h : Close ε μ ν) : Close ε ν μ :=
  fun E => abs_sub_comm (μ.pr E) _ ▸ h E
theorem Close.trans (h : Close ε μ ν) (h' : Close δ ν π) : Close (ε + δ) μ π :=
  fun E => (abs_sub_le _ _ _).trans (add_le_add (h E) (h' E))
theorem close_one (μ ν : Law α) : Close 1 μ ν := fun E =>
  abs_sub_le_iff.2 ⟨by linarith [μ.pr_le_one E, ν.pr_nonneg E], by linarith [ν.pr_le_one E, μ.pr_nonneg E]⟩
theorem Close.mono (h : Close ε μ ν) (he : ε ≤ δ) : Close δ μ ν :=
  fun E => (h E).trans he
theorem Close.map (h : Close ε μ ν) (f : α → β) : Close ε (μ.map f) (ν.map f) :=
  fun E => h fun a => E (f a)
theorem Close.bind_ex (ρ : Law Ξ) {f g : Ξ → Law α} {e : Ξ → ℝ} (h : ∀ ξ, Close (e ξ) (f ξ) (g ξ)) :
    Close (ρ.ex e) (ρ.bind f) (ρ.bind g) :=
  fun E => ρ.abs_ex_sub_le fun ξ => h ξ E
theorem Close.bind (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ, Close ε (f ξ) (g ξ)) : Close ε (ρ.bind f) (ρ.bind g) :=
  ρ.ex_const ε ▸ Close.bind_ex ρ h
/-- Two experiments that agree outside a bad event are within the probability of that event in statistical
distance. -/
theorem Close.of_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (h : ∀ ξ, ¬bad ξ → f ξ = g ξ) :
    Close (ρ.pr bad) (ρ.bind f) (ρ.bind g) := by
  classical
  rw [Law.pr_eq]
  refine Close.bind_ex ρ fun ξ => ?_
  split_ifs with hb
  · exact close_one _ _
  · exact h ξ hb ▸ Close.refl _
theorem close_of_sum_abs [Fintype α] (h : ∑ a, |μ.pr (· = a) - ν.pr (· = a)| ≤ 2 * ε) : Close ε μ ν := by
  classical
  intro E
  have key : 2 * (μ.pr E - ν.pr E) = ∑ a, (μ.pr (· = a) - ν.pr (· = a)) * (2 * (if E a then 1 else 0) - 1) := by
    rw [← Law.ex_sub_ex, Law.ex_sub, Law.ex_sub, Law.ex_const_mul, Law.ex_const_mul, Law.ex_const, Law.ex_const,
      Law.pr_eq, Law.pr_eq]
    ring
  have bound : |2 * (μ.pr E - ν.pr E)| ≤ 2 * ε := by
    rw [key]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun a _ => ?_) h)
    rw [abs_mul]
    split_ifs <;> norm_num
  rw [abs_mul, abs_two] at bound
  linarith
end Close

variable [Bits α] [Bits β]

/-- Every circuit of size `s` distinguishes the two laws with advantage at most `ε`. -/
def Indist (s : ℕ) (ε : ℝ) (μ ν : Law α) : Prop :=
  ∀ D : α → F2, HasCirc D s → |(μ.pr fun a => D a = 1) - ν.pr fun a => D a = 1| ≤ ε

@[inherit_doc] notation:50 μ:51 " ≈[" s ", " ε "] " ν:51 => Indist s ε μ ν

variable {s s' t : ℕ} {ε δ : ℝ} {μ ν π : Law α}

theorem Indist.refl (μ : Law α) : μ ≈[s, 0] μ :=
  fun _ _ => by simp
theorem Indist.of_eq (h : μ = ν) : μ ≈[s, 0] ν :=
  h ▸ Indist.refl μ
theorem Indist.nonneg (h : μ ≈[s, ε] ν) : 0 ≤ ε :=
  (abs_nonneg _).trans (h (fun _ => 0) (IsProj.const 0).hasCirc)
theorem Indist.symm (h : μ ≈[s, ε] ν) : ν ≈[s, ε] μ :=
  fun D hD => (abs_sub_comm _ _).trans_le (h D hD)
theorem Indist.trans (h : μ ≈[s, ε] ν) (h' : ν ≈[s, δ] π) : μ ≈[s, ε + δ] π :=
  fun D hD => (abs_sub_le _ _ _).trans (add_le_add (h D hD) (h' D hD))
theorem Indist.mono (h : μ ≈[s, ε] ν) (hs : s' ≤ s) (he : ε ≤ δ) : μ ≈[s', δ] ν :=
  fun D hD => (h D (hD.mono hs)).trans he
theorem Close.indist (h : Close ε μ ν) : μ ≈[s, ε] ν :=
  fun _ _ => h _
/-- Either output value of the test can be taken as the accepting one. -/
theorem Indist.accept (h : μ ≈[s, ε] ν) {D : α → F2} (hD : HasCirc D s) (c : F2) :
    |(μ.pr fun a => D a = c) - ν.pr fun a => D a = c| ≤ ε := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · have flip (a : α) : D a = 0 ↔ ¬D a = 1 := by rcases F2.eq_zero_or_one (D a) with h | h <;> simp [h]
    simp only [flip, Law.pr_not]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h D hD
  · exact h D hD

/-- The hybrid argument along a sequence of laws. -/
theorem Indist.chain {H : ℕ → Law α} {n : ℕ} (h : ∀ i < n, H i ≈[s, ε] H (i + 1)) : H 0 ≈[s, n * ε] H n := by
  induction n with
  | zero => simpa using Indist.refl (H 0)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h n n.lt_succ_self)
/-- The hybrid argument for laws indexed by a set that grows one index at a time, in order of rank. -/
theorem Indist.chain_insert {ι : Type} [DecidableEq ι] (rk : ι → ℕ) {H : Finset ι → Law α} {e : ι → ℝ}
    (step : ∀ a U, a ∉ U → (∀ j ∈ U, rk j ≤ rk a) → H (insert a U) ≈[s, e a] H U) (U : Finset ι) :
    H U ≈[s, ∑ i ∈ U, e i] H ∅ := by
  induction U using Finset.induction_on_max_value rk with
  | empty => simpa using Indist.refl _
  | insert a U ha hmax ih => simpa [Finset.sum_insert ha] using (step a U ha hmax).trans ih
/-- Post-processing by a circuit. -/
theorem Indist.map (h : μ ≈[s, ε] ν) {f : α → β} (hf : HasCirc f t) (hs : s' + t ≤ s) :
    μ.map f ≈[s', ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) ((hD.comp hf).mono hs)
theorem Indist.map_proj (h : μ ≈[s, ε] ν) {f : α → β} (hf : IsProj f) : μ.map f ≈[s, ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) (hD.comp_proj hf)
/-- Post-processing in which each output bit is computed separately: the cost is independent of the output
length. -/
theorem Indist.map_local (h : μ ≈[s, ε] ν) {f : α → β} (hf : LocalCirc f t) (hs : s' + (2 * s' + 1) * t ≤ s) :
    μ.map f ≈[s', ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) ((hD.comp_local hf).mono hs)
/-- Post-processing by a shift is free, since negations are absorbed into the gates and the test may accept on
either output value. -/
theorem Indist.map_shift (h : μ ≈[s, ε] ν) {f : α → β} (hf : IsShift f) : μ.map f ≈[s, ε] ν.map f := fun D hD => by
  obtain ⟨u, c, hu, e⟩ := hD.exists_comp_shift hf
  simpa only [Law.pr_map, e, ← eq_sub_iff_add_eq] using h.accept hu (1 - c)
theorem Indist.add_const [AddCommGroup α] [LinearBits α] (h : μ ≈[s + 1, ε] ν) (c : α) :
    (μ.map fun a => a + c) ≈[s, ε] ν.map fun a => a + c := (h.map_shift (by fun_prop)).mono s.le_succ le_rfl
/-- The relation is preserved by averaging over advice. -/
theorem Indist.bind_ex (ρ : Law Ξ) {f g : Ξ → Law α} {e : Ξ → ℝ} (h : ∀ ξ, f ξ ≈[s, e ξ] g ξ) :
    ρ.bind f ≈[s, ρ.ex e] ρ.bind g :=
  fun D hD => ρ.abs_ex_sub_le fun ξ => h ξ D hD
theorem Indist.bind (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ, f ξ ≈[s, ε] g ξ) : ρ.bind f ≈[s, ε] ρ.bind g :=
  ρ.ex_const ε ▸ Indist.bind_ex ρ h
theorem Indist.bind_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (h0 : 0 ≤ ε)
    (h : ∀ ξ, ¬bad ξ → f ξ ≈[s, ε] g ξ) : ρ.bind f ≈[s, ε + ρ.pr bad] ρ.bind g := by
  classical
  rw [Law.pr_eq, ← ρ.ex_const ε, ← Law.ex_add]
  refine Indist.bind_ex ρ fun ξ => ?_
  split_ifs with hb
  · exact (close_one _ _).indist.mono le_rfl (le_add_of_nonneg_left h0)
  · exact (h ξ hb).mono le_rfl (add_zero ε).ge

section Coins
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

theorem Indist.law_prod {X : Ξ × Ω → α} {Y : Ξ × Ω' → α}
    (h : ∀ ξ, (law fun ω => X (ξ, ω)) ≈[s, ε] law fun ω => Y (ξ, ω)) : law X ≈[s, ε] law Y := by
  rw [Pke.law_prod X, Pke.law_prod Y]
  exact Indist.bind _ h
theorem Indist.law_prod' {X : Ω × Ξ → α} {Y : Ω' × Ξ → α}
    (h : ∀ ξ, (law fun ω => X (ω, ξ)) ≈[s, ε] law fun ω => Y (ω, ξ)) : law X ≈[s, ε] law Y := by
  rw [Pke.law_prod' X, Pke.law_prod' Y]
  exact Indist.bind _ h
/-- Indistinguishability for each fixed advice outside a bad event. -/
theorem Indist.law_prod_bad {X : Ξ × Ω → α} {Y : Ξ × Ω' → α} {bad : Ξ → Prop} (h0 : 0 ≤ ε)
    (rare : (unif Ξ).pr bad ≤ δ) (h : ∀ ξ, ¬bad ξ → (law fun ω => X (ξ, ω)) ≈[s, ε] law fun ω => Y (ξ, ω)) :
    law X ≈[s, ε + δ] law Y := by
  rw [Pke.law_prod X, Pke.law_prod Y]
  exact (Indist.bind_bad _ h0 h).mono le_rfl (add_le_add le_rfl rare)
/-- A shift of the sample that depends on advice. -/
theorem Indist.shift_advice {X : Ω → α} {Y : Ω' → α} (h : law X ≈[s, ε] law Y) {Φ : Ξ → α → β}
    (hΦ : ∀ ξ, IsShift (Φ ξ)) : (law fun p : Ξ × Ω => Φ p.1 (X p.2)) ≈[s, ε] law fun p : Ξ × Ω' => Φ p.1 (Y p.2) :=
  Indist.law_prod fun ξ => by simpa using h.map_shift (hΦ ξ)
/-- It suffices to compare the laws with all coins outside one part fixed. -/
theorem IsPart.indist {get : Ω → Ξ} {set : Ω → Ξ → Ω} (h : IsPart get set) {X Y : Ω → α}
    (H : ∀ ω, (law fun a => X (set ω a)) ≈[s, ε] law fun a => Y (set ω a)) : law X ≈[s, ε] law Y := by
  rw [h.law_eq X, h.law_eq Y]
  exact Indist.bind _ H
/-- Coins drawn at a later stage may be fixed at the start. -/
theorem Indist.bind_unif {A A' : Type} {μ : Law A} {ν : Law A'} {f : A → Ω → Law α} {g : A' → Ω → Law α}
    (h : ∀ ω, (μ.bind fun a => f a ω) ≈[s, ε] ν.bind fun a => g a ω) :
    (μ.bind fun a => (unif Ω).bind (f a)) ≈[s, ε] ν.bind fun a => (unif Ω).bind (g a) := by
  rw [← (unif Ω).bind_comm μ fun ω a => f a ω, ← (unif Ω).bind_comm ν fun ω a => g a ω]
  exact Indist.bind _ h
/-- Suppose the first component is close to its simulation and, for fixed coins of the first component, the
second is close to a small function of the first component and fresh coins. Then the pair is close to its
simulation. -/
theorem Indist.pair_adaptive {Ξ' : Type} [Finite Ξ'] [Nonempty Ξ'] {X : Ω → α} {X' : Ω' → α} {Y : Ω → Ξ → β}
    {Y' : α → Ξ' → β} (first : law X ≈[s + t, ε] law X') (second : ∀ ω, law (Y ω) ≈[s, δ] law (Y' (X ω)))
    (circ : ∀ ξ, HasCirc (fun a => Y' a ξ) t) :
    (law fun p : Ω × Ξ => (X p.1, Y p.1 p.2)) ≈[s, ε + δ] law fun p : Ω' × Ξ' => (X' p.1, Y' (X' p.1) p.2) := by
  have h₂ : (law fun p : Ω × Ξ => (X p.1, Y p.1 p.2)) ≈[s, δ] law fun p : Ω × Ξ' => (X p.1, Y' (X p.1) p.2) :=
    Indist.law_prod fun ω => (second ω).map_proj (f := fun b => (X ω, b)) (by fun_prop)
  have h₁ : (law fun p : Ω × Ξ' => (X p.1, Y' (X p.1) p.2)) ≈[s, ε]
      law fun p : Ω' × Ξ' => (X' p.1, Y' (X' p.1) p.2) :=
    Indist.law_prod' fun ξ => first.map ((IsProj.id.hasCirc (s := 0)).prodMk (circ ξ)) (by omega)
  exact add_comm δ ε ▸ h₂.trans h₁
end Coins

/-- The bound on the advantage also holds for probabilistic circuits. -/
theorem Indist.prob (h : μ ≈[s, ε] ν) (ρ : Law Ξ) {D : Ξ → α → F2} (hD : ∀ ξ, HasCirc (D ξ) s) :
    |(ρ.ex fun ξ => μ.pr fun a => D ξ a = 1) - ρ.ex fun ξ => ν.pr fun a => D ξ a = 1| ≤ ε :=
  ρ.abs_ex_sub_le_const fun ξ => h _ (hD ξ)
/-- A pair whose first component is hidden and whose second is hidden for fixed coins of the first. -/
theorem Indist.pair [Finite β] (ρ : Law Ξ) {X : Ξ → α} {f : Ξ → Law β} {ν' : Law β} (h1 : ρ.map X ≈[s, ε] ν)
    (h2 : ∀ ξ, f ξ ≈[s, δ] ν') :
    (ρ.bind fun ξ => (f ξ).map fun b => (X ξ, b)) ≈[s, ε + δ] ν.prod ν' := by
  have e1 : (ρ.bind fun ξ => ν'.map fun b => (X ξ, b)) = ν'.bind fun b => (ρ.map X).map fun a => (a, b) :=
    (ν'.bind_comm ρ fun b ξ => .pure (X ξ, b)).symm
  have e2 : ν.prod ν' = ν'.bind fun b => ν.map fun a => (a, b) :=
    (ν'.bind_comm ν fun b a => .pure (a, b)).symm
  have second : (ρ.bind fun ξ => (f ξ).map fun b => (X ξ, b)) ≈[s, δ] ρ.bind fun ξ => ν'.map fun b => (X ξ, b) :=
    Indist.bind ρ fun ξ => (h2 ξ).map_proj (by fun_prop)
  rw [add_comm, e2]
  exact second.trans (e1 ▸ Indist.bind ν' fun b => h1.map_proj (by fun_prop))
theorem Indist.prod [Finite β] {μ' ν' : Law β} (h : μ ≈[s, ε] ν) (h' : μ' ≈[s, δ] ν') :
    μ.prod μ' ≈[s, ε + δ] ν.prod ν' :=
  Indist.pair μ (X := fun a => a) h fun _ => h'
theorem Indist.prod_right (μ : Law α) {μ' ν' : Law β} (h : μ' ≈[s, δ] ν') : μ.prod μ' ≈[s, δ] μ.prod ν' :=
  Indist.bind μ fun _ => h.map_proj (by fun_prop)
/-- When a pair is indistinguishable from an independent pair, one may resample its second component. -/
theorem Indist.prod_map_fst [Finite β] {ν : Law β} {π : Law (α × β)} (h : π ≈[s, ε] μ.prod ν) :
    π ≈[s, ε + ε] (π.map Prod.fst).prod ν := by
  have first : μ ≈[s, ε] π.map Prod.fst := μ.prod_map_fst ν ▸ h.symm.map_proj (f := Prod.fst) (by fun_prop)
  simpa using h.trans (first.prod (.refl ν))

/-- Two local functions of a sample can be compared by switching to an indistinguishable sample and then
switching back. -/
theorem Indist.of_ideal {Ω Ω' Z α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Z] [Nonempty Z]
    [Bits α] [Bits β] {R : Ω → α} {R' : Ω' → α} (h : law R ≈[s, ε] law R') {Φ Φ' : Z → α → β} {t : ℕ}
    (hΦ : ∀ z, LocalCirc (Φ z) t) (hΦ' : ∀ z, LocalCirc (Φ' z) t) (hs : s' + (2 * s' + 1) * t ≤ s) {δ : ℝ}
    (H : (law fun p : Ω' × Z => Φ p.2 (R' p.1)) ≈[s', δ] law fun p : Ω' × Z => Φ' p.2 (R' p.1)) :
    (law fun p : Ω × Z => Φ p.2 (R p.1)) ≈[s', ε + δ + ε] law fun p : Ω × Z => Φ' p.2 (R p.1) := by
  have pass {Φ : Z → α → β} (hΦ : ∀ z, LocalCirc (Φ z) t) :
      (law fun p : Ω × Z => Φ p.2 (R p.1)) ≈[s', ε] law fun p : Ω' × Z => Φ p.2 (R' p.1) :=
    Indist.law_prod' fun z => h.map_local (hΦ z) hs
  exact ((pass hΦ).trans H).trans (pass hΦ').symm

/-- A random circuit run on an input close to a mixture of laws, where it accepts each law of the mixture with
probability `p ± η`. -/
theorem abs_pr_sub_le_of_mixture {Ω Ξ A : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] {D : Ω → α → F2}
    (hD : ∀ ω, HasCirc (D ω) s) {X : Ξ → α} {ρ : Law A} {Z : Type} [Finite Z] [Nonempty Z] {Y : A → Z → α} {p η : ℝ}
    (hX : law X ≈[s, δ] ρ.bind fun a => law (Y a))
    (hY : ∀ a, |((unif (Ω × Z)).pr fun q => D q.1 (Y a q.2) = 1) - p| ≤ η) :
    |((unif (Ω × Ξ)).pr fun q => D q.1 (X q.2) = 1) - p| ≤ η + δ := by
  have near := hX.prob (unif Ω) hD
  have swap := congrArg (fun μ : Law F2 => μ.pr (· = 1)) ((unif Ω).bind_comm ρ fun ω a => law fun z => D ω (Y a z))
  have mean := ρ.abs_ex_sub_const_le hY
  simp only [unif_prod (Ξ := Ω)] at mean ⊢
  refine (abs_sub_le _ _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ near))
  exact (congrArg (|· - p|) swap).trans_le mean

/-- Let a probabilistic circuit accept `(h, y)` with probability `p₁` or `p₀`, depending on `β h y`. Then `p₁`
and `p₀` are close, provided `β` holds with probability `a` on pseudorandom strings and rarely on uniform
strings. -/
theorem mul_gap_le {Ky Y H Ω : Type} [Finite Ky] [Nonempty Ky] [Finite Y] [Nonempty Y] [Bits Y] [Finite H] [Nonempty H]
    [Finite Ω] [Nonempty Ω] {G : Ky → Y} (hG : law G ≈[s, ε] unif Y) {D : H → Ω → Y → F2}
    (hD : ∀ h ω, HasCirc (D h ω) s) {β : H → Y → Prop} [∀ h, DecidablePred (β h)] {p₁ p₀ η a : ℝ}
    (acc : ∀ h y, |((unif Ω).pr fun ω => D h ω y = 1) - if β h y then p₁ else p₀| ≤ η)
    (hp₀ : ∀ x, 0 ≤ x → x ≤ 1 → |x - p₀| ≤ η + 1) (real : ∀ k, a ≤ (unif H).pr fun h => β h (G k))
    (ideal : ∀ h, (unif Y).pr (β h) ≤ δ) : a * |p₁ - p₀| ≤ 2 * η + ε + δ := by
  let A (h : H) (y : Y) : ℝ := (unif Ω).pr fun ω => D h ω y = 1
  have swap (μ : Law Y) : ((unif (H × Ω)).ex fun ξ => μ.pr fun y => D ξ.1 ξ.2 y = 1) =
      (unif H).ex fun h => μ.ex (A h) := by
    rw [unif_prod]
    exact congrArg (unif H).ex (funext fun h => Law.ex_comm _ _ _)
  have close := hG.prob (unif (H × Ω)) (D := fun ξ => D ξ.1 ξ.2) fun ξ => hD _ _
  rw [swap, swap] at close
  have hreal : |((unif H).ex fun h => (law G).ex (A h)) -
      (p₀ + (p₁ - p₀) * (unif H).ex fun h => (law G).pr (β h))| ≤ η := by
    rw [← (unif H).ex_const p₀, ← Law.ex_const_mul, ← Law.ex_add, ← (unif H).ex_const η, Law.ex_const _ p₀]
    refine Law.abs_ex_sub_le _ fun h => ?_
    rw [Law.pr_eq, ← (law G).ex_const p₀, ← Law.ex_const_mul, ← Law.ex_add, ← (law G).ex_const η, Law.ex_const _ p₀]
    refine Law.abs_ex_sub_le _ fun y => ?_
    convert acc h y using 3
    split_ifs <;> ring
  have hideal : |((unif H).ex fun h => (unif Y).ex (A h)) - p₀| ≤ η + δ := by
    refine Law.abs_ex_sub_const_le _ fun h => le_trans ?_ (add_le_add_right (ideal h) η)
    rw [Law.pr_eq, ← (unif Y).ex_const p₀, ← (unif Y).ex_const η, ← Law.ex_add]
    refine Law.abs_ex_sub_le _ fun y => ?_
    split_ifs with hy
    · exact hp₀ _ (Law.pr_nonneg _ _) (Law.pr_le_one _ _)
    · simpa [hy] using acc h y
  have often : a ≤ (unif H).ex fun h => (law G).pr (β h) := by
    refine le_trans ?_ (Law.ex_comm (unif Ky) (unif H) _).le
    exact ((unif Ky).ex_const a).ge.trans ((unif Ky).ex_mono real)
  generalize ((unif H).ex fun h => (law G).pr (β h)) = b at hreal often
  have hb : |(p₁ - p₀) * b| ≤ 2 * η + ε + δ := by
    rw [abs_le] at close hreal hideal ⊢
    constructor <;> linarith [close.1, close.2, hreal.1, hreal.2, hideal.1, hideal.2]
  rw [abs_mul, mul_comm] at hb
  exact (mul_le_mul_of_nonneg_right (often.trans (le_abs_self b)) (abs_nonneg _)).trans hb

end Pke
