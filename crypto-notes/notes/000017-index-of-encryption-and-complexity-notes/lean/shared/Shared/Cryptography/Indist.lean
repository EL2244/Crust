import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic
import Shared.Cryptography.Definitions.Attackers

/-! # Indistinguishability at one length

The triangle inequality, hybrid arguments, post-processing by circuits, and averaging over advice. -/

noncomputable section
namespace Cryptography
open Complexity

variable {α β Ω Ω' Ξ : Type} [Bits α] [Bits β]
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
theorem _root_.Close.indist (h : Close ε μ ν) : μ ≈[s, ε] ν :=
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
  rw [_root_.law_prod X, _root_.law_prod Y]
  exact Indist.bind _ h
theorem Indist.law_prod' {X : Ω × Ξ → α} {Y : Ω' × Ξ → α}
    (h : ∀ ξ, (law fun ω => X (ω, ξ)) ≈[s, ε] law fun ω => Y (ω, ξ)) : law X ≈[s, ε] law Y := by
  rw [_root_.law_prod' X, _root_.law_prod' Y]
  exact Indist.bind _ h
/-- Indistinguishability for each fixed advice outside a bad event. -/
theorem Indist.law_prod_bad {X : Ξ × Ω → α} {Y : Ξ × Ω' → α} {bad : Ξ → Prop} (h0 : 0 ≤ ε)
    (rare : (unif Ξ).pr bad ≤ δ) (h : ∀ ξ, ¬bad ξ → (law fun ω => X (ξ, ω)) ≈[s, ε] law fun ω => Y (ξ, ω)) :
    law X ≈[s, ε + δ] law Y := by
  rw [_root_.law_prod X, _root_.law_prod Y]
  exact (Indist.bind_bad _ h0 h).mono le_rfl (add_le_add le_rfl rare)
/-- A shift of the sample that depends on advice. -/
theorem Indist.shift_advice {X : Ω → α} {Y : Ω' → α} (h : law X ≈[s, ε] law Y) {Φ : Ξ → α → β}
    (hΦ : ∀ ξ, IsShift (Φ ξ)) : (law fun p : Ξ × Ω => Φ p.1 (X p.2)) ≈[s, ε] law fun p : Ξ × Ω' => Φ p.1 (Y p.2) :=
  Indist.law_prod fun ξ => by simpa using h.map_shift (hΦ ξ)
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
theorem Indist.pair (ρ : Law Ξ) {X : Ξ → α} {f : Ξ → Law β} {ν' : Law β} (h1 : ρ.map X ≈[s, ε] ν)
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
theorem Indist.prod {μ' ν' : Law β} (h : μ ≈[s, ε] ν) (h' : μ' ≈[s, δ] ν') :
    μ.prod μ' ≈[s, ε + δ] ν.prod ν' :=
  Indist.pair μ (X := fun a => a) h fun _ => h'
theorem Indist.prod_right (μ : Law α) {μ' ν' : Law β} (h : μ' ≈[s, δ] ν') : μ.prod μ' ≈[s, δ] μ.prod ν' :=
  Indist.bind μ fun _ => h.map_proj (by fun_prop)
/-- When a pair is indistinguishable from an independent pair, one may resample its second component. -/
theorem Indist.prod_map_fst {ν : Law β} {π : Law (α × β)} (h : π ≈[s, ε] μ.prod ν) :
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

/-- Independent samples are replaced one at a time. -/
theorem Indist.pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Bits (α i)] {μ ν : ∀ i, Law (α i)} {e : ι → ℝ}
    (h : ∀ i, μ i ≈[s, e i] ν i) : Law.pi μ ≈[s, ∑ i, e i] Law.pi ν := by
  classical
  have hybrid := Indist.chain_insert (s := s) (e := e) (fun _ => 0)
    (H := fun U => Law.pi fun i => if i ∈ U then μ i else ν i) (fun a U ha _ => ?_) Finset.univ
  · simpa using hybrid
  let rest (i : ι) := if i ∈ U then μ i else ν i
  have before : (fun i => if i ∈ insert a U then μ i else ν i) = Function.update rest a (μ a) := funext fun i => by
    rcases eq_or_ne i a with rfl | ne <;> simp [rest, *]
  have after : rest = Function.update rest a (ν a) := funext fun i => by
    rcases eq_or_ne i a with rfl | ne <;> simp [rest, *]
  have step : Law.pi (Function.update rest a (μ a)) ≈[s, e a] Law.pi (Function.update rest a (ν a)) := by
    rw [Law.pi_update, Law.pi_update]
    refine Indist.bind _ fun x => (h a).map_proj (IsProj.pi fun i => ?_)
    rcases eq_or_ne i a with rfl | ne
    · simpa using IsProj.id
    · simpa [ne] using IsProj.const (x i)
  rwa [← before, ← after] at step
theorem Indist.iid (h : μ ≈[s, ε] ν) (ι : Type) [Fintype ι] : μ.iid ι ≈[s, Fintype.card ι * ε] ν.iid ι := by
  simpa using Indist.pi fun _ : ι => h

/-! ## Prediction, and pseudorandomness given a view -/

theorem Unpredictable.mono {μ : Law (α × β)} (h : Unpredictable μ s ε) (hs : s' ≤ s) (he : ε ≤ δ) :
    Unpredictable μ s' δ := fun A hA => (h A (hA.mono hs)).trans he

variable [Finite β] [Nonempty β]

theorem PseudorandomGiven.mono {μ : Law (α × β)} (h : PseudorandomGiven μ s ε) (hs : s' ≤ s) (he : ε ≤ δ) :
    PseudorandomGiven μ s' δ := Indist.mono h hs he

/-- It suffices to reach any hybrid in which the value is uniform and independent of the view. -/
theorem Indist.pseudorandomGiven {π : Law (α × β)} (h : π ≈[s, ε] μ.prod (unif β)) : PseudorandomGiven π s (ε + ε) :=
  h.prod_map_fst

end Cryptography
