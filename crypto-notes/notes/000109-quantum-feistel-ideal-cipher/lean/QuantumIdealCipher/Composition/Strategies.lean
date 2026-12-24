import QuantumIdealCipher.Background.MeasuredRuns

/-! # Building distinguishers who measure their interfaces

Fix a family of worlds, each with a first interface `S k` and a second interface `O k`. A distinguisher is built from
her last step backwards. She can apply isometries, measure and go on in different ways, and query either interface.
The rules of this file hide how she keeps all this in one workspace. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {K : Type*} {Q R W W' : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-! ## A workspace in two parts -/

/-- One unitary applies `U` in the first part and `U'` in the second. -/
theorem exists_inBlocks {U : Op (Q × W)} {U' : Op (Q × W')} (hU : IsUnitary U) (hU' : IsUnitary U') :
    ∃ V : Op (Q × (W ⊕ W')), IsUnitary V ∧ ActsOn V (Prod.map id .inl) U ∧ ActsOn V (Prod.map id .inr) U' :=
  have renamed := ActsOn.reindex (either U U') (Equiv.prodSumDistrib Q W W')
  ⟨_, isUnitary_reindex (hU.either hU') (Equiv.prodSumDistrib Q W W'), (renamed.trans (.inl U U')).congr fun _ => rfl,
    (renamed.trans (.inr U U')).congr fun _ => rfl⟩

/-- One unitary moves the first part into the second by means of a given isometry. -/
theorem exists_dilation {V : Matrix (Q × W') (Q × W) ℂ} (hV : IsIsometry V) :
    ∃ U : Op (Q × (W ⊕ W')), IsUnitary U ∧ ∀ φ, (∀ x w, φ (x, .inr w) = 0) →
      (∀ p, (U *ᵥ φ) (Prod.map id .inl p) = 0) ∧
      ∀ p, (U *ᵥ φ) (Prod.map id .inr p) = (V *ᵥ fun p => φ (p.1, .inl p.2)) p := by
  have cancel : Vᴴ * (V * Vᴴ) = Vᴴ := by rw [← Matrix.mul_assoc, hV.conjTranspose_mul, Matrix.one_mul]
  have unitary : IsUnitary (fromBlocks 0 Vᴴ V (1 - V * Vᴴ)) := by
    simp [IsIsometry, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      hV.conjTranspose_mul, cancel]
  refine ⟨_, isUnitary_reindex unitary (Equiv.prodSumDistrib Q W W'), fun φ empty => ?_⟩
  simp only [submatrix_mulVec_equiv]
  constructor <;> rintro ⟨x, w⟩ <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, empty]

/-! ## The rules -/

/-- One distinguisher, who holds the register `W` after `j` calls to the first interface and has `r` or more queries
left, accepts with probability `v k ψ` from each joint state `ψ` in each world `k`. -/
def Playable (S : K → StatefulOracle Q) (O : K → Op R) (r j : ℕ) (v : ∀ k, Ket (W × (S k).Memory) → ℝ) : Prop :=
  ∀ r' ≥ r, ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work) (V : Matrix ((Q ⊕ R) × Work) W ℂ)
    (step : ℕ → Op ((Q ⊕ R) × Work)) (E : (Q ⊕ R) × Work → Prop), IsIsometry V ∧ (∀ i, IsUnitary (step i)) ∧
      ∀ k ψ, v k ψ = measuredFrom (S k) (O k) step E r' j fun p => (V *ᵥ fun w => ψ (w, p.2)) p.1

namespace Playable
variable {S : K → StatefulOracle Q} {O : K → Op R} {r j : ℕ} {v : ∀ k, Ket (W × (S k).Memory) → ℝ}

theorem mono (h : Playable S O r j v) {r' : ℕ} (le : r ≤ r') : Playable S O r' j v := fun _ le' => h _ (le.trans le')

theorem congr {v' : ∀ k, Ket (W × (S k).Memory) → ℝ} (h : Playable S O r j v) (same : ∀ k ψ, v k ψ = v' k ψ) :
    Playable S O r j v' :=
  funext₂ same ▸ h

/-- She first applies an isometry. -/
theorem isometry (h : Playable S O r j v) {U : Matrix W W' ℂ} (hU : IsIsometry U) :
    Playable S O r j fun k ψ => v k fun p => (U *ᵥ fun w => ψ (w, p.2)) p.1 := fun r' le => by
  obtain ⟨Work, _, _, V, step, E, hV, unitary, plays⟩ := h r' le
  exact ⟨Work, _, _, V * U, step, E, hV.mul hU, unitary, fun k ψ => by simp only [plays, ← mulVec_mulVec]⟩

theorem rename (h : Playable S O r j v) (e : W ≃ W') : Playable S O r j fun k ψ => v k fun p => ψ (e p.1, p.2) :=
  (h.isometry (isIsometry_basisMap e.symm.injective)).congr fun k ψ => by simp only [basisMap_equiv_mulVec]; rfl

/-- She first makes a measurement with two outcomes. -/
theorem sum {v' : ∀ k, Ket (W' × (S k).Memory) → ℝ} (h : Playable S O r j v) (h' : Playable S O r j v') :
    Playable S O r j fun k (ψ : Ket ((W ⊕ W') × _)) =>
      v k (fun p => ψ (.inl p.1, p.2)) + v' k fun p => ψ (.inr p.1, p.2) := fun r' le => by
  obtain ⟨Work, _, _, V, step, E, hV, unitary, plays⟩ := h r' le
  obtain ⟨Work', _, _, V', step', E', hV', unitary', plays'⟩ := h' r' le
  choose both isUnitary blocks using fun i => exists_inBlocks (unitary i) (unitary' i)
  refine ⟨Work ⊕ Work', inferInstance, inferInstance, (fromBlocks V 0 0 V').submatrix (Equiv.prodSumDistrib ..) id,
    both, fun x => Sum.elim E E' (Equiv.prodSumDistrib _ _ _ x), ?_, isUnitary, fun k ψ => ?_⟩
  · rw [IsIsometry, conjTranspose_submatrix, submatrix_mul_equiv]
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hV.conjTranspose_mul, hV'.conjTranspose_mul]
  · rw [measuredFrom_sum step step' fun i _ => blocks i]
    refine congrArg₂ (· + ·) ((plays ..).trans (congrArg _ ?_)) ((plays' ..).trans (congrArg _ ?_))
    all_goals ext ⟨⟨x, w⟩, m⟩; simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- She starts in the state `φ`. -/
theorem exists_distinguisher (h : Playable S O r 0 v) {φ : Ket W} (state : IsState φ) :
    ∃ D : QueryAlgorithm (Q ⊕ R) Bool, D.queries = r ∧
      ∀ k, measuredAcceptance D (S k) (O k) = v k (tensor φ (S k).start) := by
  obtain ⟨Work, _, _, V, step, E, hV, unitary, plays⟩ := h r le_rfl
  refine ⟨⟨Work, r, V *ᵥ φ, hV.isState_mulVec state, fun t => step (r - (t + 1)), fun _ => unitary _,
    open Classical in fun x => E x⟩, rfl, fun k => ?_⟩
  rw [measuredAcceptance_eq_measuredFrom _ step fun t i (h : _ = r) => congrArg step (by omega), plays,
    ← funext (kronecker_one_mulVec V _), kronecker_mulVec_tensor, one_mulVec]
  simp only [decide_eq_true_eq]

variable [Nonempty Q]

/-- She spends her remaining queries to no purpose, and then accepts if `E` holds. -/
theorem idle (E : Prop)
    (value : ∀ r' k χ ψ, normSq χ = normSq ψ → measuredFrom (W := W) (S k) (O k) 1 (fun _ => E) r' j χ = v k ψ) :
    Playable S O r j v := fun r' _ => by
  have hV := isIsometry_basisMap (f := fun w : W => ((.inl (Classical.arbitrary Q) : Q ⊕ R), w))
    fun _ _ h => congrArg Prod.snd h
  refine ⟨W, _, _, _, 1, fun _ => E, hV, fun _ => isUnitary_one, fun k ψ => (value _ _ _ _ ?_).symm⟩
  rw [← funext (kronecker_one_mulVec _ ψ), (hV.kronecker isUnitary_one).normSq_mulVec]

/-- She rejects unless the state lies in the range of `ι`. -/
theorem restrict (h : Playable S O r j v) {ι : W → W'} (injective : ι.Injective) :
    Playable S O r j fun k ψ => v k fun p => ψ (ι p.1, p.2) := by
  classical
  have reject : Playable S O r j fun k (_ : Ket ({w // w ∉ Set.range ι} × _)) => 0 :=
    idle False fun _ _ _ _ _ => measuredFrom_false _
  let e := ((Equiv.ofInjective ι injective).sumCongr (.refl _)).trans (Equiv.sumCompl (· ∈ Set.range ι))
  exact ((h.sum reject).rename e).congr fun _ _ => add_zero _

/-- She measures her register, and accepts if the outcome is in `E`. -/
theorem stop (valid : ∀ k, (S k).IsValid) (unitary : ∀ k, IsUnitary (O k)) (E : W → Prop) :
    Playable S O r j fun _ ψ => outcomeProb ψ (E ·.1) := by
  classical
  have accept : Playable S O r j fun k (ψ : Ket ({w // E w} × _)) => normSq ψ :=
    idle True fun _ k _ _ same => (measuredFrom_true (valid k) (unitary k) (fun _ => isUnitary_one) _).trans same
  refine (accept.restrict Subtype.val_injective).congr fun k ψ => ?_
  simp only [normSq, outcomeProb, Fintype.sum_prod_type]
  rw [← Finset.sum_subtype (Finset.univ.filter E) (by simp) fun w => ∑ m, ‖ψ (w, m)‖ ^ 2, Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-- She first makes one query, on the side `b` of the query register. -/
theorem query {v : ∀ k, Ket ((W × W') × (S k).Memory) → ℝ} {b : Bool} (h : Playable S O r (j + b.toNat) v)
    {ι : W → Q ⊕ R} (injective : ι.Injective) (side : ∀ w, (ι w).isLeft = b) {T : ∀ k, Op (W × (S k).Memory)}
    (acts : ∀ k, ActsOn (((S k).beside (O k)).call j) (fun p => (ι p.1, p.2)) (T k)) :
    Playable S O (r + 1) j fun k ψ => v k fun p => (T k *ᵥ workSlice p.1.2 ψ) (p.1.1, p.2) := fun r' le => by
  obtain ⟨r', rfl⟩ : ∃ i, r' = i + 1 := ⟨r' - 1, by omega⟩
  obtain ⟨Work, _, _, V, step, E, hV, unitary, plays⟩ :=
    h.restrict (injective.prodMap Function.injective_id) r' (by omega)
  -- She makes the query in the first part of her workspace, moves to the second, and plays on there.
  obtain ⟨move, isUnitary_move, moves⟩ := exists_dilation hV
  choose later isUnitary_later blocks using fun i => exists_inBlocks (isUnitary_one (ι := (Q ⊕ R) × W')) (unitary i)
  have into : Function.Injective (Prod.map ι (Sum.inl : W' → W' ⊕ Work)) := injective.prodMap Sum.inl_injective
  refine ⟨W' ⊕ Work, inferInstance, inferInstance, _, fun i => if i = r' then move else later i,
    fun x => x.2.elim (fun _ => False) fun w => E (x.1, w), isIsometry_basisMap into,
    fun i => by dsimp only; split_ifs; exacts [isUnitary_move, isUnitary_later i], fun k ψ => ?_⟩
  set χ : Ket (((Q ⊕ R) × (W' ⊕ Work)) × (S k).Memory) :=
    fun p => (basisMap (Prod.map ι Sum.inl) *ᵥ fun w => ψ (w, p.2)) p.1
  have certain (p) (other : p.1.1.isLeft ≠ b) : χ p = 0 :=
    Finset.sum_eq_zero fun w _ => mul_eq_zero_of_left (ite_eq_right fun same : p.1 = _ => other (same ▸ side _)) _
  have first (p : W × W') (m) : (onOuter (((S k).beside (O k)).call j) *ᵥ χ) ((ι p.1, .inl p.2), m) =
      (T k *ᵥ workSlice p.2 ψ) (p.1, m) := by
    refine ((ActsOn.onOuter _ _).trans (acts k) χ (p.1, m)).trans (congrFun (congrArg _ ?_) _)
    exact funext fun x : W × _ => basisMap_mulVec_image into (fun w => ψ (w, x.2)) (x.1, p.2)
  have second (m x w) : (onOuter (((S k).beside (O k)).call j) *ᵥ χ) ((x, .inr w), m) = 0 :=
    (ActsOn.onOuter _ _ χ (x, m)).trans <| Finset.sum_eq_zero fun p _ => by
      simp [χ, mulVec, dotProduct, basisMap_apply, Prod.ext_iff]
  rw [measuredFrom_succ_of_certain certain, ite_eq_left rfl,
    measuredFrom_sum 1 step fun i lt => by rw [ite_eq_right lt.ne]; exact blocks i]
  generalize onOuter (((S k).beside (O k)).call j) *ᵥ χ = ω at first second
  have moved (m) := moves (fun x => ω (x, m)) (second m)
  simp only [kronecker_one_mulVec, (moved _).1, (moved _).2, ← first]
  exact (zero_add _).symm.trans
    (congrArg₂ (· + ·) measuredFrom_zero.symm (plays k fun p => ω ((p.1.1, .inl p.1.2), p.2)))

end Playable
end QuantumIdealCipher
