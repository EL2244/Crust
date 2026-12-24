import LossyFunctions.OneShot.Circuits.Gates

/-!
# Circuits side by side

Each of `t` circuits gets a *lane*: every `t`th qubit, starting from its own number. So the first `m * t` qubits are the
first `m` qubits of each circuit.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix Shared.Quantum

variable {q m t : ℕ} {α : Type}

/-- The places that belong to the circuit `c`. -/
def lane (c : Fin t) : Fin m ↪ Fin (m * t) := (Embedding.sectL _ c).trans finProdFinEquiv.toEmbedding

/-- What a string holds in the lane `c`. -/
def inLane (x : Fin (m * t) → α) (c : Fin t) : Fin m → α := fun j => x (finProdFinEquiv (j, c))

theorem inLane_bijective : Bijective (inLane : (Fin (m * t) → α) → Fin t → Fin m → α) :=
  (((finProdFinEquiv.symm.trans (.prodComm _ _)).arrowCongr (.refl α)).trans (.curry _ _ _)).bijective

theorem sum_prod_inLane [Fintype α] (f : Fin t → (Fin m → α) → ℝ) :
    ∑ x : Fin (m * t) → α, ∏ c, f c (inLane x c) = ∏ c, ∑ x, f c x :=
  (inLane_bijective.sum_comp fun v => ∏ c, f c (v c)).trans (Fintype.prod_sum f).symm

theorem lane_div (c : Fin t) (j : ℕ) : (c + t * j) / t = j := by
  rw [Nat.add_mul_div_left _ _ c.pos, Nat.div_eq_of_lt c.2, Nat.zero_add]

theorem inLane_firstBits (z : Fin (q * t) → Bool) (c : Fin t) :
    inLane (firstBits (m * t) z) c = firstBits m (inLane z c) := by
  funext j
  have inside : c + t * j < q * t ↔ j < q := by rw [← Nat.div_lt_iff_lt_mul c.pos, lane_div]
  exact dite_congr (propext inside) (fun _ => rfl) fun _ => rfl

/-! ## Product states -/

/-- The tensor product of one vector in each lane. -/
def interleave (ψ : Fin t → Ket (Fin q → Bool)) : Ket (Fin (q * t) → Bool) := fun z => ∏ c, ψ c (inLane z c)

theorem interleave_zeros : interleave (fun _ : Fin t => (zeros : Ket (Fin q → Bool))) = zeros := by
  funext z
  simp only [interleave, zeros, ket_apply, Fintype.prod_boole]
  have blank : (∀ c, inLane z c = fun _ => false) ↔ z = fun _ => false :=
    funext_iff.symm.trans (inLane_bijective.1.eq_iff (b := fun _ => false))
  simp only [blank]

theorem proj_interleave (E : Fin t → (Fin q → Bool) → Prop) (ψ : Fin t → Ket (Fin q → Bool)) :
    proj (fun z => ∀ c, E c (inLane z c)) *ᵥ interleave ψ = interleave fun c => proj (E c) *ᵥ ψ c := by
  classical
  funext z
  conv_rhs => simp only [interleave, proj_mulVec, Fintype.prod_ite_zero]
  rw [proj_mulVec]
  split_ifs <;> rfl

theorem outcomeProb_interleave (E : Fin t → (Fin q → Bool) → Prop) (ψ : Fin t → Ket (Fin q → Bool)) :
    outcomeProb (interleave ψ) (fun z => ∀ c, E c (inLane z c)) = ∏ c, outcomeProb (ψ c) (E c) := by
  simp only [outcomeProb_eq_normSq, proj_interleave]
  simp only [normSq, ← sum_prod_inLane, interleave, norm_prod, Finset.prod_pow]

theorem onWires_interleave (c : Fin t) (U : Op (Fin q → Bool)) (ψ : Fin t → Ket (Fin q → Bool)) :
    onWires (lane c) U *ᵥ interleave ψ = interleave (update ψ c (U *ᵥ ψ c)) := by
  have split (φ) :
      interleave (update ψ c φ) = fun z => φ (z ∘ lane c) * ∏ d ∈ Finset.univ.erase c, ψ d (z ∘ lane d) := by
    funext z
    rw [interleave, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun d mem => by rw [update_of_ne (Finset.ne_of_mem_erase mem)]; rfl)
  conv_lhs => rw [← update_eq_self c ψ]
  rw [split, split]
  refine onWires_mulVec_mul (lane c) U (ψ c) fun v z => Finset.prod_congr rfl fun d mem => congrArg _ ?_
  exact overwrite_comp_of_disjoint _ _ _ fun _ _ e =>
    Finset.ne_of_mem_erase mem (congrArg Prod.snd (finProdFinEquiv.injective e)).symm

/-! ## Circuits -/

/-- A circuit, moved into the lane `c`. -/
def toLane (c : Fin t) (code : QuantumCode) : QuantumCode := code.map fun g => (g.1, g.2.map fun j => c.val + t * j)

/-- Each circuit in its own lane. -/
def parallel (code : Fin t → QuantumCode) : QuantumCode := (List.finRange t).flatMap fun c => toLane c (code c)

theorem gateAt_lane (c : Fin t) (g : QGate) (wires : List ℕ) :
    gateAt (q * t) g (wires.map fun j => c.val + t * j) = onWires (lane c) (gateAt q g wires) := by
  by_cases placed : ∃ w : Fin g.arity ↪ Fin q, wires = List.ofFn fun j => (w j).val
  · obtain ⟨w, rfl⟩ := placed
    rw [gateAt_ofFn, onWires_onWires, ← gateAt_ofFn, List.map_ofFn]
    rfl
  -- A gate on qubits that do not exist, or are not distinct, does nothing in either circuit.
  rw [gateAt, gateAt, dite_eq_right placed, onWires_one]
  refine dite_eq_right fun ⟨w, e⟩ => placed ?_
  have back : wires = List.ofFn fun j => (w j).val / t := by
    simpa [comp_def, lane_div] using congrArg (List.map (· / t)) e
  have distinct : wires.Nodup := .of_map _ (e ▸ List.nodup_ofFn.2 (Fin.val_injective.comp w.injective))
  rw [back, List.nodup_ofFn] at distinct
  exact ⟨⟨fun j => ⟨w j / t, (Nat.div_lt_iff_lt_mul c.pos).2 (w j).2⟩,
    fun _ _ h => distinct (Fin.mk.inj h)⟩, back⟩

theorem act_toLane (c : Fin t) (code : QuantumCode) : act (q * t) (toLane c code) = onWires (lane c) (act q code) := by
  induction code with
  | nil => exact (onWires_one _).symm
  | cons g code ih => exact (congrArg₂ _ ih (gateAt_lane c _ _)).trans (onWires_mul _ _ _).symm

theorem act_parallel (code : Fin t → QuantumCode) (ψ : Fin t → Ket (Fin q → Bool)) :
    act (q * t) (parallel code) *ᵥ interleave ψ = interleave fun c => act q (code c) *ᵥ ψ c := by
  have := act_flatMap (code := fun c => toLane c (code c))
    (fun done => interleave fun c : Fin t => if c.val < done then act q (code c) *ᵥ ψ c else ψ c) fun c => by
      rw [act_toLane, onWires_interleave]
      refine congrArg _ (funext fun d => ?_)
      rcases eq_or_ne d c with rfl | ne
      · simp
      · simp only [update_of_ne ne, show d.val < c + 1 ↔ d.val < c by omega]
  simpa [parallel] using this

end LossyFunctions.OneShot
