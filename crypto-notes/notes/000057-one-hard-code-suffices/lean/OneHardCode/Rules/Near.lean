import OneHardCode.Rules.AndGates
import Shared.Probability.Basic

/-!
# Indistinguishability as one number

`μ ∼[ε] ν` says that each AND gate of a circuit buys it an advantage of at most `ε`. So hardness `S` corresponds to `ε = 1 / S`, up to
a power, and the size of the attacker never has to be tracked. The least such `ε` is a distance, and affine maps do not increase it.
-/

noncomputable section
namespace OneHardCode
open Complexity

variable {Ω V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- A circuit with `n` AND gates tells `μ` from `ν` with advantage at most `(n + 1) ε`. -/
def Near (ε : ℝ) (μ ν : Law V) : Prop :=
  ∀ (n : ℕ) (D : V → F2), Ands D n → |(μ.pr fun x => D x = 1) - ν.pr fun x => D x = 1| ≤ (n + 1) * ε

@[inherit_doc] scoped notation:50 μ:51 " ∼[" ε "] " ν:51 => Near ε μ ν

namespace Near
variable {ε ε' : ℝ} {μ ν ρ : Law V} {n : ℕ}

theorem nonneg (h : μ ∼[ε] ν) : 0 ≤ ε := by
  simpa using (abs_nonneg _).trans (h 0 (fun _ => 0) (.of_affine (.const 0)))

theorem of_close (h : Close ε μ ν) : μ ∼[ε] ν :=
  fun n _ _ => (h _).trans (le_mul_of_one_le_left h.nonneg (by simp))

theorem refl (μ : Law V) : μ ∼[0] μ := of_close (.refl μ)

theorem of_eq (hε : 0 ≤ ε) (h : μ = ν) : μ ∼[ε] ν := of_close (.of_eq h hε)

theorem symm (h : μ ∼[ε] ν) : ν ∼[ε] μ := fun n D hD => (abs_sub_comm _ _).trans_le (h n D hD)

theorem mono (h : μ ∼[ε] ν) (le : ε ≤ ε') : μ ∼[ε'] ν := fun n D hD => (h n D hD).trans (by gcongr)

theorem congr {μ' ν' : Law V} (h : μ ∼[ε] ν) (hμ : μ = μ') (hν : ν = ν') : μ' ∼[ε] ν' := hμ ▸ hν ▸ h

/-- The rule (Hybrid). -/
theorem trans (h : μ ∼[ε] ν) (h' : ν ∼[ε'] ρ) : μ ∼[ε + ε'] ρ := fun n D hD =>
  (abs_sub_le _ _ _).trans ((add_le_add (h n D hD) (h' n D hD)).trans_eq (mul_add _ _ _).symm)

instance : Trans (Near (V := V) ε) (Near ε') (Near (ε + ε')) := ⟨trans⟩

/-- The rule (Post-processing), for an affine map. -/
theorem map (h : μ ∼[ε] ν) (f : V → W) (hf : Affine f := by affine) : μ.map f ∼[ε] ν.map f :=
  fun n _ hD => h n _ (hD.pre f hf)

/-- The rule (Post-processing), for a circuit. -/
theorem map_ands (h : μ ∼[ε] ν) {f : V → W} (hf : Ands f n) : μ.map f ∼[(n + 1) * ε] ν.map f := fun m D hD =>
  (h _ _ (hD.comp hf)).trans <| by
    have := h.nonneg
    have : (0 : ℝ) ≤ m * n * ε := by positivity
    push_cast
    linarith

/-- Coins can be fixed, and the bounds are averaged. -/
theorem bind_ex (coins : Law Ω) {μ ν : Ω → Law V} {e : Ω → ℝ} (h : ∀ ω ∈ coins.support, μ ω ∼[e ω] ν ω) :
    coins.bind μ ∼[coins.ex e] coins.bind ν := fun n D hD => by
  rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub, ← Law.ex_const_mul]
  exact (coins.abs_ex_le _).trans (coins.ex_mono_support fun ω hω => h ω hω n D hD)

/-- Coins can be fixed. -/
theorem bind (coins : Law Ω) {μ ν : Ω → Law V} (h : ∀ ω ∈ coins.support, μ ω ∼[ε] ν ω) :
    coins.bind μ ∼[ε] coins.bind ν := (bind_ex coins h).mono (coins.ex_const ε).le

/-- The same, if some rare coins are excluded. -/
theorem bind_unless (coins : Law Ω) {μ ν : Ω → Law V} {good : Ω → Prop} (rare : (coins.pr fun ω => ¬good ω) ≤ ε') (hε : 0 ≤ ε)
    (h : ∀ ω ∈ coins.support, good ω → μ ω ∼[ε] ν ω) : coins.bind μ ∼[ε + ε'] coins.bind ν := by
  classical
  refine (bind_ex coins (e := fun ω => ε + if ¬good ω then 1 else 0) fun ω hω => ?_).mono ?_
  · by_cases g : good ω
    · exact (h ω hω g).mono (by simp [g])
    · exact (of_close (close_one _ _)).mono (by simp [g, hε])
  · rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
    linarith

/-- The rule (Post-processing), with coins. -/
theorem process (h : μ ∼[ε] ν) (coins : Law Ω) (f : Ω → V → W) (hf : ∀ ω, Affine (f ω) := by affine) :
    (coins.bind fun ω => μ.map (f ω)) ∼[ε] coins.bind fun ω => ν.map (f ω) :=
  bind coins fun ω _ => h.map _ (hf ω)

/-- The same, with the coins drawn after the sample. -/
theorem process' (h : μ ∼[ε] ν) (coins : Law Ω) (f : V → Ω → W) (hf : ∀ ω, Affine fun x => f x ω := by affine) :
    (μ.bind fun x => coins.map (f x)) ∼[ε] ν.bind fun x => coins.map (f x) :=
  (h.process coins _ hf).congr (Law.bind_comm _ _ _) (Law.bind_comm _ _ _)

/-- Random variables that almost always agree. -/
theorem of_agree {P : Law Ω} {X Y : Ω → V} (h : (P.pr fun ω => X ω ≠ Y ω) ≤ ε) : P.map X ∼[ε] P.map Y :=
  of_close ((close_map_map P X Y).mono h)

theorem prod {μ' ν' : Law W} (h : μ ∼[ε] ν) (h' : μ' ∼[ε'] ν') : μ.prod μ' ∼[ε + ε'] ν.prod ν' :=
  (h.process' μ' fun x y => (x, y)).trans (h'.process ν fun x y => (x, y))

/-- Independent samples can be replaced one at a time. -/
theorem pi {ι : Type} [Fintype ι] {μ ν : ι → Law V} (h : ∀ i, μ i ∼[ε] ν i) :
    Law.pi μ ∼[Fintype.card ι * ε] Law.pi ν := by
  classical
  suffices ∀ S : Finset ι, Near (S.card * ε) (Law.pi μ) (Law.pi fun i => if i ∈ S then ν i else μ i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact of_eq (by simp) (by simp)
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul]
    have step := (h i).process (Law.pi fun i => if i ∈ S then ν i else μ i) (fun x => Function.update x i) fun x =>
      .pi fun j => by simp only [Function.update_apply]; affine
    rw [← Law.pi_update, ← Law.pi_update] at step
    refine ih.trans (step.congr ?_ ?_) <;> congr 1 <;> funext j <;> by_cases e : j = i <;> simp [e, hi]

end Near
end OneHardCode
