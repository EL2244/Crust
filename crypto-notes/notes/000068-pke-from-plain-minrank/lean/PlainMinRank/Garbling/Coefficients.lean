import PlainMinRank.Garbling.Wiring

/-!
# What each wire carries

Each input sample and each gate sample adds a few terms to the coefficients of the wires. This file proves the two facts that
make garbling work: the weighted sum of the coefficients is a codeword plus fresh noise (`weighted_sum`), and the coefficients
look uniform to someone who knows that noise (`coefficients_pseudorandom`).
-/

noncomputable section
namespace PlainMinRank.Garbling
open Complexity Cryptography

/-- The random variables of an input distribution and a gate distribution. The sample `x : Ω₀` is the common public part. -/
structure Samples (Ω₀ Ωi Ωg K' V V₁ V₂ : Type) [AddCommGroup V] [AddCommGroup V₁] [AddCommGroup V₂] (k : ℕ) where
  B : V₁ →+ V₂ →+ V
  Z : Ω₀ → Ωi → Fin k → V
  (Z₀ E : Ω₀ → Ωi → V)
  ψ : Ωi → Str k
  Ξ : Ωg → K' → V
  Y : Ω₀ → Ωg → V
  α : Ω₀ → Ωg → V₁
  β : Ω₀ → Ωg → V₂

theorem sum_update {ι Ω V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] (T : ι → Ω → V) (x : ι → Ω) (i : ι) (ω : Ω) :
    ∑ j, T j (Function.update x i ω j) = T i ω + ∑ j ∈ Finset.univ.erase i, T j (x j) := by
  simp only [Function.apply_update T, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.erase_eq]

/-- A term that is added along a form contributes to the weighted sum with the value of the form. -/
theorem codeword_along {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F2 V] (φ x : ι → F2) (y : V) :
    ∑ w, x w • φ w • y = (φ ⬝ᵥ x) • y := by
  simp only [dotProduct, Finset.sum_smul, smul_smul, mul_comm]

namespace Samples
variable {Ω₀ Ωi Ωg A K K' V V₁ V₂ : Type} [AddCommGroup A] [AddCommGroup V] [Module F2 V] [AddCommGroup V₁] [AddCommGroup V₂]
  {M G k : ℕ} {τ : F2} (D : Samples Ω₀ Ωi Ωg K' V V₁ V₂ k)

/-- The terms of the input sample for the literal `p`, whose secret is moved by `shift`. -/
def inputTerm (W : Wiring M G k) (x : Ω₀) (p : Fin M × F2) (ω : Ωi) (shift : Str k) (w : Wire M G) : V :=
  literal p w • (D.Z₀ x ω + codeword (D.Z x ω) shift) + ∑ e, W.2.2.2 p e w • D.Z x ω e

/-- The four terms of the gate `v` (Figure 3), with the masks `f`. -/
def gateTerm (W : Wiring M G k) (x : Ω₀) (v : Fin G) (ω : Ωg) (f : V₁ × V₂) (w : Wire M G) : V :=
  (Pi.single (some (.inr v)) 1 : Wire M G → F2) w • D.Y x ω + W.1 v w • D.B (D.α x ω) f.2 + W.2.1 v w • D.B f.1 (D.β x ω) +
    (Pi.single none 1 : Wire M G → F2) w • D.B f.1 f.2

/-- The coefficients of the wires, as the reduction computes them from the circuit and its labels. -/
def coefficient (W : Wiring M G k) (L : Fin M × F2 → Str k) (x : Ω₀) (I : Fin M × F2 → Ωi) (J : Fin G → Ωg)
    (f : Fin G → V₁ × V₂) (z : V) (w : Wire M G) : V :=
  ∑ p, D.inputTerm W x p (I p) (D.ψ (I p) + L p) w + ∑ v, D.gateTerm W x v (J v) (f v) w + W.2.2.1 w • z

variable [Module F2 V₁] [Module F2 V₂] (C : Evaluated M G k τ)

/-- The same coefficients, after a change of coins. The coins are now the two factors `g` of each gate's fresh noise, and the
shifts `ψ'` of the inactive secrets. -/
def derived (ψ' : Fin M × F2 → Str k) (g : Fin G → V₁ × V₂) (z : V) (x : Ω₀) (I : Fin M × F2 → Ωi) (J : Fin G → Ωg) :
    Wire M G → V :=
  D.coefficient C.wiring (C.labels (ψ' + fun p => D.ψ (I p))) x I J
    (g + fun v => ((C.left v ⬝ᵥ C.value) • D.α x (J v), (C.right v ⬝ᵥ C.value) • D.β x (J v))) z

/-- The noise of the garbled instance. -/
def noise (g : Fin G → V₁ × V₂) (x : Ω₀) (I : Fin M × F2 → Ωi) : V :=
  ∑ i, D.E x (I (i, C.input i)) + ∑ v, D.B (g v).1 (g v).2

/-- The terms of one input sample, after the change of coins. -/
def derivedInput (ψ' : Fin M × F2 → Str k) (x : Ω₀) (w : Wire M G) (p : Fin M × F2) (ω : Ωi) : V :=
  D.inputTerm C.wiring x p ω (if p.2 = C.input p.1 then D.ψ ω + fun e => C.select p e ⬝ᵥ C.value else ψ' p) w

/-- The terms of one gate, after the change of coins. -/
def derivedGate (g : Fin G → V₁ × V₂) (x : Ω₀) (w : Wire M G) (v : Fin G) (ω : Ωg) : V :=
  D.gateTerm C.wiring x v ω (g v + ((C.left v ⬝ᵥ C.value) • D.α x ω, (C.right v ⬝ᵥ C.value) • D.β x ω)) w

theorem derived_eq (ψ' g z x I J w) : D.derived C ψ' g z x I J w =
    ∑ p, D.derivedInput C ψ' x w p (I p) + ∑ v, D.derivedGate C g x w v (J v) + C.hidden w • z := by
  refine congrArg (· + _ + _) (Finset.sum_congr rfl fun p _ => congrArg (D.inputTerm _ _ _ _ · w) ?_)
  simp only [Evaluated.labels, Pi.add_apply]
  split_ifs
  · rfl
  · cancel_pairs

omit [Module F2 V₁] [Module F2 V₂] in
/-- Weighted by the values of the wires, the terms of an active input sample add up to its secret combination, and those of an
inactive one to zero. -/
theorem input_sum (ψ' x p ω) : ∑ w, C.value w • D.derivedInput C ψ' x w p ω =
    if p.2 = C.input p.1 then D.Z₀ x ω + codeword (D.Z x ω) (D.ψ ω) else 0 := by
  simp only [derivedInput, inputTerm, smul_add (C.value _), Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [codeword_along, literal_dotProduct p C.one, Evaluated.wiring]
  by_cases active : p.2 = C.input p.1
  · rw [ite_eq_left active, ite_eq_left active, ite_eq_left (by exact active), one_smul, codeword_add, ← add_assoc]
    exact add_add_cancel_right _ _
  · rw [ite_eq_right active, ite_eq_right active, ite_eq_right (by exact active)]
    simp [C.inactive p _ active]

/-- **The gate.** Weighted by the values of the wires, its four terms add up to the product of the fresh factors `g v`, apart from
the gate's own codeword. This is the identity `PQ + a LQ + b PR + ab LR = (P + aL)(Q + bR)`. -/
theorem gate_sum (g x v ω) : ∑ w, C.value w • D.derivedGate C g x w v ω =
    C.value (some (.inr v)) • (D.Y x ω + D.B (D.α x ω) (D.β x ω)) + D.B (g v).1 (g v).2 := by
  simp only [derivedGate, gateTerm, smul_add (C.value _), Finset.sum_add_distrib, codeword_along, single_dotProduct,
    Evaluated.wiring, C.one, C.product]
  rcases F2.eq_zero_or_one (C.left v ⬝ᵥ C.value) with a | a <;> rcases F2.eq_zero_or_one (C.right v ⬝ᵥ C.value) with b | b <;>
    simp only [a, b, zero_smul, one_smul, mul_zero, mul_one, Prod.fst_add, Prod.snd_add, add_zero, zero_add, map_add,
      AddMonoidHom.add_apply] <;> cancel_pairs

/-- **Step 2.** Up to codewords, the weighted sum of the coefficients is the noise, plus `z` if the hidden bit is 1. -/
theorem weighted_sum (S : Submodule F2 V) (ψ' g z x I J)
    (input : ∀ ω, D.Z₀ x ω + codeword (D.Z x ω) (D.ψ ω) + D.E x ω ∈ S)
    (gate : ∀ v, D.Y x (J v) + D.B (D.α x (J v)) (D.β x (J v)) ∈ S) :
    codeword (D.derived C ψ' g z x I J) C.value + (D.noise C g x I + τ • z) ∈ S := by
  convert S.add_mem (S.sum_mem fun i (_ : i ∈ Finset.univ) => input (I (i, C.input i)))
    (S.sum_mem fun v (_ : v ∈ Finset.univ) => S.smul_mem (C.value (some (.inr v))) (gate v)) using 1
  rw [codeword]
  simp only [derived_eq, smul_add (C.value _), Finset.sum_add_distrib, Finset.smul_sum, codeword_along, C.hides]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w v => C.value w • D.derivedGate C g x w v (J v))]
  simp only [input_sum, gate_sum, noise, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_add,
    Finset.sum_add_distrib]
  cancel_pairs

/-- **Step 3.** Randomness spreads from wire to wire. An input is masked by its inactive sample, and a gate by its own noisy
codeword, whose factors occur only on earlier wires. -/
theorem coefficients_pseudorandom [Finite V] {𝒟 : Tests} {ε : ℝ} {μ₀ : Law Ω₀} {μi : Law Ωi} {μg : Law Ωg} {σ : Ω₀ → A}
    (input_affine : ∀ ω, AffineIn σ fun x => (D.Z x ω, D.Z₀ x ω, D.E x ω))
    (gate_affine : ∀ ω, AffineIn σ fun x => (D.Y x ω, D.α x ω, D.β x ω, D.B (D.α x ω) (D.β x ω)))
    (input : 𝒟.Pseudorandom ε (μ₀.prod μi) (fun p => (σ p.1, D.Z p.1 p.2)) fun p => D.Z₀ p.1 p.2)
    (gate : 𝒟.Pseudorandom ε (μ₀.prod μg) (fun p => (σ p.1, D.Ξ p.2)) fun p => D.Y p.1 p.2) (ψ' g z) :
    𝒟.Pseudorandom (Fintype.card (Fin M ⊕ Fin G) * ε) (μ₀.prod ((μi.iid (Fin M × F2)).prod (μg.iid (Fin G))))
      (fun p => (σ p.1, fun v => D.Ξ (p.2.2 v), D.noise C g p.1 p.2.1))
      fun p w => D.derived C ψ' g z p.1 p.2.1 p.2.2 (some w) := by
  have hE (ω) : AffineIn σ fun x => D.E x ω := (input_affine ω).snd.snd
  have hinput (w p ω) : AffineIn σ fun x => D.derivedInput C ψ' x w p ω :=
    (input_affine ω).trans (by unfold derivedInput inputTerm; affine)
  have hgate (w v ω) : AffineIn σ fun x => D.derivedGate C g x w v ω := (gate_affine ω).trans <| by
    simp only [derivedGate, gateTerm, Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply, ZMod.map_smul,
      AddMonoidHom.smul_apply]
    affine
  clear input_affine gate_affine
  let level : Fin M ⊕ Fin G → ℕ := Sum.elim 0 fun v => C.level v + 1
  refine .chain level fun w => ?_
  rcases w with i | v
  · let p₀ : Fin M × F2 := (i, C.input i + 1)
    have inactive (j) : (j, C.input j) ≠ p₀ := by simp +contextual [p₀]
    rw [Law.iid, ← Law.pi_resample_one _ p₀, ← Law.bind_prod_left]
    refine .bind_right _ fun I _ => ?_
    rw [← Law.prod_map_swap (μg.iid _)]
    refine .bind_right (μg.iid _) (μ' := fun J => μi.map fun ω => (Function.update I p₀ ω, J)) fun J _ => ?_
    refine input.link (σ' := fun p => (σ p.1, fun v => D.Ξ (J v), D.noise C g p.1 (Function.update I p₀ p.2)))
      (fun p w => D.derived C ψ' g z p.1 (Function.update I p₀ p.2) J (some w)) level (.inl i)
      (fun p w => literal (G := G) p₀ (some w) • codeword (D.Z p.1 p.2) (ψ' p₀) + ∑ e, C.select p₀ e (some w) • D.Z p.1 p.2 e +
        ∑ q ∈ Finset.univ.erase p₀, D.derivedInput C ψ' p.1 (some w) q (I q) + ∑ v, D.derivedGate C g p.1 (some w) v (J v) +
          C.hidden (some w) • z) (fun p w _ => ?_) (by affine) ?_
    · have : literal (G := G) p₀ (some w) • D.Z₀ p.1 p.2 = if w = .inl i then D.Z₀ p.1 p.2 else 0 := by
        simp [literal, Pi.single_apply, p₀]
      rw [derived_eq, sum_update (D.derivedInput C ψ' p.1 _), derivedInput, inputTerm, ite_eq_right (by simp [p₀]), smul_add, this]
      simp only [add_assoc, Evaluated.wiring]
    · simp only [noise, Function.update_of_ne (inactive _)]
      affine
  · refine .bind_right (μi.iid _) (μ' := fun I => (μg.iid _).map fun J => (I, J)) fun I _ => ?_
    rw [Law.iid, ← Law.pi_resample_one _ v, Law.bind_map]
    refine .bind_right _ fun J _ => ?_
    refine gate.link (σ' := fun p => (σ p.1, fun w => D.Ξ (Function.update J v p.2 w), D.noise C g p.1 I))
      (fun p w => D.derived C ψ' g z p.1 I (Function.update J v p.2) (some w)) level (.inr v)
      (fun p w => ∑ q, D.derivedInput C ψ' p.1 (some w) q (I q) +
        ∑ v' ∈ Finset.univ.erase v, D.derivedGate C g p.1 (some w) v' (J v') + C.hidden (some w) • z)
      (fun p w later => ?_) (by affine) ?_
    · rcases w with i | w
      · simp [level] at later
      obtain ⟨left, right⟩ := C.earlier v w (by simpa [level] using later)
      have : D.derivedGate C g p.1 (some (.inr w)) v p.2 = if (.inr w : Fin M ⊕ Fin G) = .inr v then D.Y p.1 p.2 else 0 := by
        simp [derivedGate, gateTerm, Evaluated.wiring, left, right, Pi.single_apply]
      rw [derived_eq, sum_update (D.derivedGate C g p.1 _), this]
      abel
    · simp only [noise, Function.update_apply, apply_ite D.Ξ]
      affine

end Samples
end PlainMinRank.Garbling
