import Majority.Approximation.Hardy
import Majority.Approximation.Readers
import Majority.Background.Cube

/-!
# Networks that compute a function

Step 4 of the proof of Theorem 3.2. A gadget is a network together with a projection that reads the input. It has the
value 1 if a unit of current can pass through the edges that the input keeps, and the value 0 if a unit of voltage can
be held by the others. Such a current or voltage is a witness. The cost of the gadget is the product of the largest
squared lengths of the witnesses for the two values.

A variable costs 1, and costs add up at a gate. Detaching a gadget, which we must do to one input of every gate, adds 2
to the square root of its cost.
-/

namespace Majority.Approximation
open Finset Matrix

variable {ι V V' : Type} [Fintype V] [Fintype V'] {b : Bool} {z : ι → Bool} {u : V → ℝ} {v : V' → ℝ}

/-! ## Witnesses -/

/-- For `b = true`, the vector `u` is a current between the terminals, and for `b = false` it is a voltage. -/
def Network.Carries (N : Network V) (b : Bool) (u : V → ℝ) : Prop := N.R *ᵥ u = sign b • (u - (N.flow ⬝ᵥ u) • N.flow)

/-- For `b = true`, the input `z` keeps the vector `u`, and for `b = false` it removes it. -/
def Reader.Allows (P : Reader ι V) (z : ι → Bool) (b : Bool) (u : V → ℝ) : Prop := P.proj z *ᵥ u = if b then u else 0

namespace Network
variable {N : Network V} {M : Network V'}

theorem carries_zero : N.Carries b 0 := by simp [Carries]

theorem edge_carries (u : Unit → ℝ) : edge.Carries b u := by funext i; simp [edge, dotProduct]

theorem Carries.smul (h : N.Carries b u) (k : ℝ) : N.Carries b (k • u) := by
  rw [Carries, mulVec_smul, h, dotProduct_smul]
  funext i; simp; ring

/-- Currents in parallel and voltages in series are arbitrary. Currents in series and voltages in parallel must
match. -/
theorem Carries.connect (hu : N.Carries b u) (hv : M.Carries b v) {θ : Angle} {parallel : Bool}
    (h : b = parallel ∨ θ.s * (N.flow ⬝ᵥ u) = θ.c * (M.flow ⬝ᵥ v)) : (N.connect M θ parallel).Carries b (Sum.elim u v) := by
  unfold Carries at *
  simp only [Network.connect, connectMatrix_mulVec, hu, hv, sumElim_dotProduct_sumElim, smul_dotProduct]
  have unit := θ.unit
  funext i
  rcases h with rfl | h <;> cases i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> grind only

end Network

namespace Reader
variable {P : Reader ι V} {Q : Reader ι V'}

theorem allows_zero : P.Allows z b 0 := by simp [Allows]

theorem Allows.smul (h : P.Allows z b u) (k : ℝ) : P.Allows z b (k • u) := by
  rw [Allows, mulVec_smul, h]; cases b <;> simp

theorem Allows.sum (hu : P.Allows z b u) (hv : Q.Allows z b v) : (P.sum Q).Allows z b (Sum.elim u v) := by
  rw [Allows, sum_mulVec, hu, hv]
  funext i; cases b <;> cases i <;> rfl

end Reader

/-- On each input `z` there is a witness of one unit for the value `f z`, of squared length at most `size (f z)`. -/
structure Witnessed (N : Network V) (P : Reader ι V) (f : BoolFn ι) (size : Bool → ℝ) : Prop where
  pos : ∀ b, 0 < size b
  witness : ∀ z, ∃ u, N.Carries (f z) u ∧ P.Allows z (f z) u ∧ N.flow ⬝ᵥ u = 1 ∧ u ⬝ᵥ u ≤ size (f z)

theorem smul_dot_smul (k : ℝ) (u : V → ℝ) : k • u ⬝ᵥ k • u = k ^ 2 * (u ⬝ᵥ u) := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

variable {N : Network V} {M : Network V'} {P : Reader ι V} {Q : Reader ι V'} {f g : BoolFn ι} {size size' : Bool → ℝ}

/-- If one input decides the gate, then its witness is enough. Otherwise we combine the two witnesses. -/
theorem Witnessed.connect (hf : Witnessed N P f size) (hg : Witnessed M Q g size') (c : Bool) {θ : Angle}
    (hc : θ.c ^ 2 = size c / (size c + size' c)) (hs : θ.s ^ 2 = size' c / (size c + size' c)) :
    Witnessed (N.connect M θ c) (P.sum Q) (gate c f g)
      fun b => if b = c then size c + size' c else θ.c ^ 2 * size b + θ.s ^ 2 * size' b := by
  have := θ.c_pos; have := θ.s_pos; have := hf.pos c; have := hg.pos c
  refine ⟨fun b => by have := hf.pos b; have := hg.pos b; split_ifs <;> positivity, fun z => ?_⟩
  obtain ⟨u, uN, uP, u1, uS⟩ := hf.witness z
  obtain ⟨v, vM, vQ, v1, vS⟩ := hg.witness z
  have flow (x : V → ℝ) (y : V' → ℝ) : (N.connect M θ c).flow ⬝ᵥ Sum.elim x y = θ.c * (N.flow ⬝ᵥ x) + θ.s * (M.flow ⬝ᵥ y) := by
    simp only [Network.connect, sumElim_dotProduct_sumElim, smul_dotProduct, smul_eq_mul]
  by_cases first : f z = c
  · rw [show gate c f g z = c from ite_eq_left first, ite_eq_left rfl]
    rw [first] at uN uP uS
    refine ⟨Sum.elim (θ.c⁻¹ • u) 0, (uN.smul _).connect Network.carries_zero (.inl rfl), (uP.smul _).sum Reader.allows_zero,
      by simp [flow, u1, θ.c_pos.ne'], ?_⟩
    rw [sumElim_dotProduct_sumElim, smul_dot_smul, dotProduct_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left uS (sq_nonneg _)).trans_eq (by rw [inv_pow, hc]; field_simp)
  rw [show gate c f g z = g z from ite_eq_right first]
  by_cases second : g z = c
  · rw [ite_eq_left second]
    refine ⟨Sum.elim 0 (θ.s⁻¹ • v), Network.carries_zero.connect (vM.smul _) (.inl second), Reader.allows_zero.sum (vQ.smul _),
      by simp [flow, v1, θ.s_pos.ne'], ?_⟩
    rw [sumElim_dotProduct_sumElim, smul_dot_smul, dotProduct_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left vS (sq_nonneg _)).trans_eq (by rw [inv_pow, hs, second]; field_simp)
  · rw [ite_eq_right second]
    rw [(Bool.eq_not_of_ne first).trans (Bool.eq_not_of_ne second).symm] at uN uP uS
    refine ⟨Sum.elim (θ.c • u) (θ.s • v), (uN.smul _).connect (vM.smul _) (.inr (by simp [u1, v1, mul_comm])),
      (uP.smul _).sum (vQ.smul _), by simp [flow, u1, v1, ← sq, θ.unit], ?_⟩
    rw [sumElim_dotProduct_sumElim, smul_dot_smul, smul_dot_smul]
    gcongr

/-- With a return edge, a witness becomes a circulation or a tension. The resistance of that edge lets us trade the
sizes of the two kinds of witness against each other. -/
theorem Witnessed.loop (hf : Witnessed N P f size) (pos : 0 < size' true)
    (cost : size true * size false ≤ size' true * size' false) :
    ∃ θ, ∀ z, ∃ u, P.Allows z (f z) u ∧ u ⬝ᵥ u ≤ size' (f z) ∧
      N.loop θ *ᵥ Sum.elim u (fun _ => sign (f z)) = sign (f z) • Sum.elim u fun _ => sign (f z) := by
  obtain ⟨θ, hc, hs⟩ := exists_angle pos (hf.pos true)
  have := θ.c_pos; have := θ.s_pos; have := hf.pos true
  refine ⟨θ, fun z => ?_⟩
  obtain ⟨u, uN, uP, u1, uS⟩ := hf.witness z
  have edge (r : ℝ) : Network.edge.flow ⬝ᵥ (fun _ => r) = r := by simp [Network.edge, dotProduct]
  generalize f z = b at *
  refine ⟨(if b then θ.c / θ.s else θ.s / θ.c) • u, uP.smul _, ?_, ?_⟩
  · rw [smul_dot_smul]
    refine (mul_le_mul_of_nonneg_left uS (sq_nonneg _)).trans ?_
    cases b
    · refine le_trans (le_of_eq ?_) ((div_le_iff₀' pos).2 cost)
      rw [ite_eq_right Bool.false_ne_true, div_pow, hc, hs]; field_simp
    · exact le_of_eq (by rw [ite_eq_left rfl, div_pow, hc, hs]; field_simp)
  · rw [Network.loop, Network.load_one_mulVec]
    cases b
    · have none : (N.connect .edge θ false).flow ⬝ᵥ Sum.elim ((θ.s / θ.c) • u) (fun _ => sign false) = 0 := by
        simp only [Network.connect, sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          u1, edge, sign_false]
        field_simp; ring
      rw [ite_eq_right Bool.false_ne_true, (uN.smul _).connect (Network.edge_carries _) (.inl rfl), none,
        zero_smul, sub_zero, add_zero]
    · rw [ite_eq_left rfl, (uN.smul _).connect (Network.edge_carries _) (.inr ?_), sign_true, one_smul, one_smul, sub_add_cancel]
      rw [dotProduct_smul, u1, edge, sign_true, smul_eq_mul]; field_simp

/-! ## The three rules -/

/-- `f` has a gadget of cost at most `σ` whose network has the margin `κ`. -/
def HasGadget (κ : ℝ) (f : BoolFn ι) (σ : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (N : Network V) (P : Reader ι V) (size : Bool → ℝ),
    N.HasMargin κ ∧ Witnessed N P f size ∧ size true * size false ≤ σ

namespace HasGadget
variable {κ σ σ' W : ℝ}

theorem mono (h : HasGadget κ f σ) (hσ : σ ≤ σ') : HasGadget κ f σ' :=
  let ⟨V, _, N, P, size, margin, witnessed, cost⟩ := h
  ⟨V, _, N, P, size, margin, witnessed, cost.trans hσ⟩

theorem bit (i : ι) : HasGadget 2 (fun z => z i) 1 := by
  refine ⟨Unit, _, .edge, .bit i, fun _ => 1, Network.edge_hasMargin.mono (by norm_num),
    ⟨fun _ => one_pos, fun z => ⟨Network.edge.flow, Network.edge_carries _, ?_, Network.edge.flow_unit,
      Network.edge.flow_unit.le⟩⟩, (one_mul _).le⟩
  funext j
  cases h : z i <;> simp [Reader.bit, mulVec, dotProduct, h]

theorem gate (hf : HasGadget 2 f σ) (hg : HasGadget 8 g σ') (c : Bool) : HasGadget 2 (gate c f g) (σ + σ') := by
  obtain ⟨V, _, N, P, size, margin, hf, cost⟩ := hf
  obtain ⟨V', _, M, Q, size', margin', hg, cost'⟩ := hg
  obtain ⟨θ, hc, hs⟩ := exists_angle (hf.pos c) (hg.pos c)
  refine ⟨_, _, _, _, _, margin.connect margin' θ c, hf.connect hg c hc hs, le_trans (le_of_eq ?_) (add_le_add cost cost')⟩
  have := hf.pos c; have := hg.pos c
  cases c <;> simp only [hc, hs, reduceCtorEq, ite_true, ite_false] <;> field_simp

theorem detach (h : HasGadget 2 f (W ^ 2)) (hW : 0 < W) : HasGadget 8 f ((W + 2) ^ 2) := by
  obtain ⟨V, _, N, P, size, margin, hf, cost⟩ := h
  obtain ⟨θ, witness⟩ := hf.loop (size' := fun _ => W) hW (cost.trans_eq (sq W))
  refine ⟨_, _, N.detach θ, P.link, fun _ => W + 2, margin.detach θ, ⟨fun _ => by positivity, fun z => ?_⟩, (sq _).ge⟩
  obtain ⟨u, uP, uS, uN⟩ := witness z
  generalize f z = b at *
  have flow (x : V ⊕ Unit → ℝ) : (N.detach θ).flow ⬝ᵥ Sum.elim x 1 = 1 := by
    simp [Network.detach, dotProduct, Fintype.sum_sum_type]
  refine ⟨Sum.elim (Sum.elim u fun _ => sign b) 1, ?_, ?_, flow _, ?_⟩
  · rw [Network.Carries, flow]
    funext i
    cases i <;> simp [Network.detach, fromBlocks_mulVec, uN]
  · unfold Reader.Allows at uP ⊢
    simp only [Reader.link, Reader.linkMatrix_mulVec, Sum.elim_inl, uP]
    funext i
    cases b <;> rcases i with (i | i) | i <;> simp
  · simp only [sumElim_dotProduct_sumElim]
    generalize u ⬝ᵥ u = s at uS
    cases b <;> simp [dotProduct] <;> linarith

end HasGadget
end Majority.Approximation
