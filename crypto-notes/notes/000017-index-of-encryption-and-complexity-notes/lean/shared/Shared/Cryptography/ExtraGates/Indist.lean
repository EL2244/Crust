import Shared.Cryptography.ExtraGates.Rules
import Shared.Probability.Basic

/-! # Indistinguishability against circuits with extra gates

The rules are those of `Shared.Cryptography.Indist`, under the same names. -/

noncomputable section
namespace Cryptography
open Complexity

variable {G : GateSet} {α β Ξ : Type} [Bits α] [Bits β] {s s' t : ℕ} {ε δ : ℝ} {μ ν π : Law α}

@[simp] theorem indistWith_noGates : μ ≈[noGates; s, ε] ν ↔ μ ≈[s, ε] ν := by
  simp only [IndistWith, Indist, hasCircWith_noGates]

theorem IndistWith.refl (μ : Law α) : μ ≈[G; s, 0] μ :=
  fun _ _ => by simp
theorem IndistWith.of_eq (h : μ = ν) : μ ≈[G; s, 0] ν :=
  h ▸ IndistWith.refl μ
theorem IndistWith.nonneg (h : μ ≈[G; s, ε] ν) : 0 ≤ ε :=
  (abs_nonneg _).trans (h (fun _ => 0) (IsProj.const 0).with)
theorem IndistWith.symm (h : μ ≈[G; s, ε] ν) : ν ≈[G; s, ε] μ :=
  fun D hD => (abs_sub_comm _ _).trans_le (h D hD)
theorem IndistWith.trans (h : μ ≈[G; s, ε] ν) (h' : ν ≈[G; s, δ] π) : μ ≈[G; s, ε + δ] π :=
  fun D hD => (abs_sub_le _ _ _).trans (add_le_add (h D hD) (h' D hD))
theorem IndistWith.mono (h : μ ≈[G; s, ε] ν) (hs : s' ≤ s) (he : ε ≤ δ) : μ ≈[G; s', δ] ν :=
  fun D hD => (h D (hD.mono hs)).trans he
theorem _root_.Close.indistWith (h : Close ε μ ν) : μ ≈[G; s, ε] ν :=
  fun _ _ => h _
/-- Either output value of the test can be taken as the accepting one. -/
theorem IndistWith.accept (h : μ ≈[G; s, ε] ν) {D : α → F2} (hD : HasCircWith G D s) (c : F2) :
    |(μ.pr fun a => D a = c) - ν.pr fun a => D a = c| ≤ ε := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · have flip (a : α) : D a = 0 ↔ ¬D a = 1 := by rcases F2.eq_zero_or_one (D a) with h | h <;> simp [h]
    simp only [flip, Law.pr_not]
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h D hD
  · exact h D hD

/-- The hybrid argument along a sequence of laws. -/
theorem IndistWith.chain {H : ℕ → Law α} {n : ℕ} (h : ∀ i < n, H i ≈[G; s, ε] H (i + 1)) : H 0 ≈[G; s, n * ε] H n := by
  induction n with
  | zero => simpa using IndistWith.refl (H 0)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h n n.lt_succ_self)
/-- The hybrid argument for laws indexed by a set that grows one index at a time, in order of rank. -/
theorem IndistWith.chain_insert {ι : Type} [DecidableEq ι] (rk : ι → ℕ) {H : Finset ι → Law α} {e : ι → ℝ}
    (step : ∀ a U, a ∉ U → (∀ j ∈ U, rk j ≤ rk a) → H (insert a U) ≈[G; s, e a] H U) (U : Finset ι) :
    H U ≈[G; s, ∑ i ∈ U, e i] H ∅ := by
  induction U using Finset.induction_on_max_value rk with
  | empty => simpa using IndistWith.refl _
  | insert a U ha hmax ih => simpa [Finset.sum_insert ha] using (step a U ha hmax).trans ih
/-- Post-processing by a circuit. -/
theorem IndistWith.map (h : μ ≈[G; s, ε] ν) {f : α → β} (hf : HasCirc f t) (hs : s' + t ≤ s) :
    μ.map f ≈[G; s', ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) ((hD.comp hf.with).mono hs)
/-- Post-processing by a circuit that may itself use the extra gates. -/
theorem IndistWith.map_with (h : μ ≈[G; s, ε] ν) {f : α → β} (hf : HasCircWith G f t) (hs : s' + t ≤ s) :
    μ.map f ≈[G; s', ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) ((hD.comp hf).mono hs)
theorem IndistWith.map_proj (h : μ ≈[G; s, ε] ν) {f : α → β} (hf : IsProj f) : μ.map f ≈[G; s, ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) (hD.comp_proj hf)
/-- Post-processing in which each output bit is computed separately: the cost is independent of the output
length. -/
theorem IndistWith.map_local (h : μ ≈[G; s, ε] ν) {f : α → β} (hf : LocalCirc f t) (hs : s' + (2 * s' + 1) * t ≤ s) :
    μ.map f ≈[G; s', ε] ν.map f :=
  fun D hD => h (fun a => D (f a)) ((hD.comp_local hf).mono hs)
/-- Post-processing by a shift is free, since negations are absorbed into the gates and the test may accept on
either output value. -/
theorem IndistWith.map_shift (h : μ ≈[G; s, ε] ν) {f : α → β} (hf : IsShift f) : μ.map f ≈[G; s, ε] ν.map f := fun D hD => by
  obtain ⟨u, c, hu, e⟩ := hD.exists_comp_shift hf
  simpa only [Law.pr_map, e, ← eq_sub_iff_add_eq] using h.accept hu (1 - c)
theorem IndistWith.add_const [AddCommGroup α] [LinearBits α] (h : μ ≈[G; s + 1, ε] ν) (c : α) :
    (μ.map fun a => a + c) ≈[G; s, ε] ν.map fun a => a + c := (h.map_shift (by fun_prop)).mono s.le_succ le_rfl
/-- The relation is preserved by averaging over advice. -/
theorem IndistWith.bind_ex (ρ : Law Ξ) {f g : Ξ → Law α} {e : Ξ → ℝ} (h : ∀ ξ, f ξ ≈[G; s, e ξ] g ξ) :
    ρ.bind f ≈[G; s, ρ.ex e] ρ.bind g :=
  fun D hD => ρ.abs_ex_sub_le fun ξ => h ξ D hD
theorem IndistWith.bind (ρ : Law Ξ) {f g : Ξ → Law α} (h : ∀ ξ, f ξ ≈[G; s, ε] g ξ) : ρ.bind f ≈[G; s, ε] ρ.bind g :=
  ρ.ex_const ε ▸ IndistWith.bind_ex ρ h
theorem IndistWith.bind_bad (ρ : Law Ξ) {f g : Ξ → Law α} {bad : Ξ → Prop} (h0 : 0 ≤ ε)
    (h : ∀ ξ, ¬bad ξ → f ξ ≈[G; s, ε] g ξ) : ρ.bind f ≈[G; s, ε + ρ.pr bad] ρ.bind g := by
  classical
  rw [Law.pr_eq, ← ρ.ex_const ε, ← Law.ex_add]
  refine IndistWith.bind_ex ρ fun ξ => ?_
  split_ifs with hb
  · exact (close_one _ _).indistWith.mono le_rfl (le_add_of_nonneg_left h0)
  · exact (h ξ hb).mono le_rfl (add_zero ε).ge

/-- The bound on the advantage also holds for probabilistic circuits. -/
theorem IndistWith.prob (h : μ ≈[G; s, ε] ν) (ρ : Law Ξ) {D : Ξ → α → F2} (hD : ∀ ξ, HasCircWith G (D ξ) s) :
    |(ρ.ex fun ξ => μ.pr fun a => D ξ a = 1) - ρ.ex fun ξ => ν.pr fun a => D ξ a = 1| ≤ ε :=
  ρ.abs_ex_sub_le_const fun ξ => h _ (hD ξ)
/-- A pair whose first component is hidden and whose second is hidden for fixed coins of the first. -/
theorem IndistWith.pair (ρ : Law Ξ) {X : Ξ → α} {f : Ξ → Law β} {ν' : Law β} (h1 : ρ.map X ≈[G; s, ε] ν)
    (h2 : ∀ ξ, f ξ ≈[G; s, δ] ν') :
    (ρ.bind fun ξ => (f ξ).map fun b => (X ξ, b)) ≈[G; s, ε + δ] ν.prod ν' := by
  have e1 : (ρ.bind fun ξ => ν'.map fun b => (X ξ, b)) = ν'.bind fun b => (ρ.map X).map fun a => (a, b) :=
    (ν'.bind_comm ρ fun b ξ => .pure (X ξ, b)).symm
  have e2 : ν.prod ν' = ν'.bind fun b => ν.map fun a => (a, b) :=
    (ν'.bind_comm ν fun b a => .pure (a, b)).symm
  have second : (ρ.bind fun ξ => (f ξ).map fun b => (X ξ, b)) ≈[G; s, δ] ρ.bind fun ξ => ν'.map fun b => (X ξ, b) :=
    IndistWith.bind ρ fun ξ => (h2 ξ).map_proj (by fun_prop)
  rw [add_comm, e2]
  exact second.trans (e1 ▸ IndistWith.bind ν' fun b => h1.map_proj (by fun_prop))
theorem IndistWith.prod {μ' ν' : Law β} (h : μ ≈[G; s, ε] ν) (h' : μ' ≈[G; s, δ] ν') :
    μ.prod μ' ≈[G; s, ε + δ] ν.prod ν' :=
  IndistWith.pair μ (X := fun a => a) h fun _ => h'
theorem IndistWith.prod_right (μ : Law α) {μ' ν' : Law β} (h : μ' ≈[G; s, δ] ν') : μ.prod μ' ≈[G; s, δ] μ.prod ν' :=
  IndistWith.bind μ fun _ => h.map_proj (by fun_prop)
/-- When a pair is indistinguishable from an independent pair, one may resample its second component. -/
theorem IndistWith.prod_map_fst {ν : Law β} {π : Law (α × β)} (h : π ≈[G; s, ε] μ.prod ν) :
    π ≈[G; s, ε + ε] (π.map Prod.fst).prod ν := by
  have first : μ ≈[G; s, ε] π.map Prod.fst := μ.prod_map_fst ν ▸ h.symm.map_proj (f := Prod.fst) (by fun_prop)
  simpa using h.trans (first.prod (.refl ν))

/-- Independent samples are replaced one at a time. -/
theorem IndistWith.pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Bits (α i)] {μ ν : ∀ i, Law (α i)} {e : ι → ℝ}
    (h : ∀ i, μ i ≈[G; s, e i] ν i) : Law.pi μ ≈[G; s, ∑ i, e i] Law.pi ν := by
  classical
  have hybrid := IndistWith.chain_insert (G := G) (s := s) (e := e) (fun _ => 0)
    (H := fun U => Law.pi fun i => if i ∈ U then μ i else ν i) (fun a U ha _ => ?_) Finset.univ
  · simpa using hybrid
  let rest (i : ι) := if i ∈ U then μ i else ν i
  have before : (fun i => if i ∈ insert a U then μ i else ν i) = Function.update rest a (μ a) := funext fun i => by
    rcases eq_or_ne i a with rfl | ne <;> simp [rest, *]
  have after : rest = Function.update rest a (ν a) := funext fun i => by
    rcases eq_or_ne i a with rfl | ne <;> simp [rest, *]
  have step : Law.pi (Function.update rest a (μ a)) ≈[G; s, e a] Law.pi (Function.update rest a (ν a)) := by
    rw [Law.pi_update, Law.pi_update]
    refine IndistWith.bind _ fun x => (h a).map_proj (IsProj.pi fun i => ?_)
    rcases eq_or_ne i a with rfl | ne
    · simpa using IsProj.id
    · simpa [ne] using IsProj.const (x i)
  rwa [← before, ← after] at step
theorem IndistWith.iid (h : μ ≈[G; s, ε] ν) (ι : Type) [Fintype ι] : μ.iid ι ≈[G; s, Fintype.card ι * ε] ν.iid ι := by
  simpa using IndistWith.pi fun _ : ι => h

end Cryptography
