import QuantumIdealCipher.Composition.Strategies

/-! # A distinguisher can run a simulator or a construction herself

Let each interface of one world be implemented by a bounded number of queries to another world. Then every
distinguisher for the first gives one for the second. Her choice of interface stays classical, because each
implementation makes its queries in an order that is fixed in advance. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {K : Type*} {Q R W W' W'' : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype W''] [DecidableEq W'']

/-- With `n` queries, which take the number of calls from `j` to `j'`, a distinguisher can apply `T k` to some of her
registers and the memory of `S k`. -/
def Performs (S : K → StatefulOracle Q) (O : K → Op R) (n j j' : ℕ) (T : ∀ k, Op (W × (S k).Memory)) : Prop :=
  ∀ (W' : Type) [Fintype W'] [DecidableEq W'] (r : ℕ) (v : ∀ k, Ket ((W × W') × (S k).Memory) → ℝ),
    Playable S O r j' v → Playable S O (r + n) j fun k ψ => v k fun p => (T k *ᵥ workSlice p.1.2 ψ) (p.1.1, p.2)

variable {S : K → StatefulOracle Q} {O : K → Op R} {n n' j j' j'' : ℕ}

namespace Performs
variable {T T' : ∀ k, Op (W × (S k).Memory)}

theorem mono (h : Performs S O n j j' T) (le : n ≤ n') : Performs S O n' j j' T :=
  fun W' _ _ r v rest => (h W' r v rest).mono (by omega)

theorem const {V : Op W} (hV : IsUnitary V) : Performs S O 0 j j fun _ => V ⊗ₖ 1 := fun W' _ _ r v rest =>
  (rest.isometry (hV.kronecker isUnitary_one)).congr fun k ψ => by simp only [kronecker_one_mulVec]; rfl

theorem one : Performs S O 0 j j fun _ => (1 : Op (W × _)) := by
  simpa only [one_kronecker_one] using const (S := S) (isUnitary_one (ι := W))

theorem mul (h' : Performs S O n' j' j'' T') (h : Performs S O n j j' T) :
    Performs S O (n' + n) j j'' fun k => T' k * T k := fun W' _ _ r v rest =>
  ((h W' _ _ (h' W' r v rest)).mono (add_assoc ..).le).congr fun k ψ => by simp only [← mulVec_mulVec]; rfl

/-- The same operator beside more of her registers. -/
theorem place (h : Performs S O n j j' T) (e : W × W' ≃ W'') {T' : ∀ k, Op (W'' × (S k).Memory)}
    (acts : ∀ k w, ActsOn (T' k) (fun p => (e (p.1, w), p.2)) (T k)) : Performs S O n j j' T' := by
  intro F _ _ r v rest
  let g : W × W' × F ≃ W'' × F := (Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl F))
  refine ((h _ r _ (rest.rename g.symm)).rename g).congr fun k ψ => congrArg (v k) (funext fun ⟨x, m⟩ => ?_)
  obtain ⟨x, rfl⟩ := g.surjective x
  simp only [g.symm_apply_apply]
  exact (acts k x.2.1 (workSlice x.2.2 ψ) (x.1, m)).symm

variable [Nonempty Q]

/-- Ancillas that start and end clean. -/
theorem clean (h : Performs S O n j j' T) {ι : W' → W} (injective : ι.Injective) {T' : ∀ k, Op (W' × (S k).Memory)}
    (acts : ∀ k, ActsOn (T k) (Prod.map ι id) (T' k)) : Performs S O n j j' T' := by
  intro F _ _ r v rest
  have into := injective.prodMap (Function.injective_id (α := F))
  refine ((h F r _ (rest.restrict into)).isometry (isIsometry_basisMap into)).congr fun k ψ =>
    congrArg (v k) (funext fun p => ?_)
  refine (acts k _ (p.1.1, p.2)).trans (congrArg (fun φ => (T' k *ᵥ φ) (p.1.1, p.2)) ?_)
  exact funext fun x : W' × _ => basisMap_mulVec_image into (fun w => ψ (w, x.2)) (x.1, p.1.2)

/-- A query to the first interface. -/
theorem call : Performs S O 1 j (j + 1) fun k => (S k).call j := fun _ _ _ _ _ rest =>
  rest.query (b := true) Sum.inl_injective (fun _ => rfl) fun k => actsOn_beside_left (S k) (O k) j

/-- A query to the second interface. -/
theorem ask : Performs S O 1 j j fun k => O k ⊗ₖ 1 := fun _ _ _ _ _ rest =>
  rest.query (b := false) Sum.inr_injective (fun _ => rfl) fun k ψ p =>
    (actsOn_beside_right (S k) (O k) j p.2 ψ p.1).trans (kronecker_one_mulVec (O k) (fun p => ψ (.inr p.1, p.2)) p).symm

end Performs

/-- An oracle whose calls act on a memory of its own and on the memory of `S`. -/
@[reducible] def layered (S : StatefulOracle Q) (start : Ket W') (call : ℕ → Op ((W × W') × S.Memory)) :
    StatefulOracle W where
  Memory := W' × S.Memory
  start := tensor start S.start
  call j := (call j).submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm

theorem isValid_layered {S : StatefulOracle Q} (valid : S.IsValid) {start : Ket W'} (state : IsState start)
    {call : ℕ → Op ((W × W') × S.Memory)} (unitary : ∀ j, IsUnitary (call j)) : (layered S start call).IsValid :=
  ⟨state.tensor valid.start_isState, fun j => isUnitary_reindex (unitary j) _⟩

/-- The distinguisher `D` together with the implementations of her two interfaces is a distinguisher. Call number `j`
to her first interface begins after `before j` calls to `S k`. -/
theorem exists_inlined [Nonempty Q] (valid : ∀ k, (S k).IsValid) (unitary : ∀ k, IsUnitary (O k))
    (D : QueryAlgorithm (W ⊕ W'') Bool) {start : Ket W'} (state : IsState start)
    (call : ∀ k, ℕ → Op ((W × W') × (S k).Memory)) (O' : K → Op W'') (before : ℕ → ℕ) (first : before 0 = 0)
    (left : ∀ j < D.queries, Performs S O n (before j) (before (j + 1)) (call · j))
    (right : ∀ j, Performs S O n j j fun k => O' k ⊗ₖ 1) :
    ∃ D' : QueryAlgorithm (Q ⊕ R) Bool, D'.queries = D.queries * n ∧
      ∀ k, measuredAcceptance D' (S k) (O k) = measuredAcceptance D (layered (S k) start (call k)) (O' k) := by
  let step (r : ℕ) := D.step (D.queries - (r + 1))
  -- She can play the last `r` queries of `D`.
  suffices play : ∀ r j, j + r ≤ D.queries → Playable S O (r * n) (before j)
      fun k (ψ : Ket ((((W ⊕ W'') × D.Work) × W') × _)) => measuredFrom (layered (S k) start (call k)) (O' k) step
        (D.output · = true) r j fun p => ψ ((p.1, p.2.1), p.2.2) by
    obtain ⟨D', queries, plays⟩ :=
      (first ▸ play D.queries 0 (zero_add _).le).exists_distinguisher (D.start_isState.tensor state)
    refine ⟨D', queries, fun k => (plays k).trans ?_⟩
    rw [measuredAcceptance_eq_measuredFrom D step fun t r h => congrArg D.step (by omega)]
    exact congrArg _ (funext fun _ => mul_assoc ..)
  intro r
  induction r with
  | zero =>
    exact fun j _ => (Playable.stop valid unitary (D.output ·.1 = true)).congr fun k ψ =>
      (outcomeProb_comp_equiv ψ _ (Equiv.prodAssoc ..).symm).symm
  | succ r ih =>
    intro j le
    -- She measures the interface, runs its implementation, takes the next step of `D`, and plays on.
    let parts : (W × W') × D.Work ⊕ W'' × D.Work × W' ≃ ((W ⊕ W'') × D.Work) × W' :=
      ⟨Sum.elim (fun p => ((.inl p.1.1, p.2), p.1.2)) fun p => ((.inr p.1, p.2.1), p.2.2),
        fun p => p.1.1.map (fun x => ((x, p.2), p.1.2)) (·, p.1.2, p.2), by rintro (_ | _) <;> rfl,
        by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl⟩
    have into₁ := parts.injective.comp Sum.inl_injective
    have into₂ := parts.injective.comp Sum.inr_injective
    have next (j le) :=
      (ih j le).isometry ((D.step_isUnitary (D.queries - (r + 1))).kronecker (isUnitary_one (ι := W')))
    have calls := left j (by omega) D.Work _ _ ((next (j + 1) (by omega)).isometry (isIsometry_basisMap into₁))
    have asks := right (before j) (D.Work × W') _ _ ((next j (by omega)).isometry (isIsometry_basisMap into₂))
    refine (((calls.sum asks).rename parts).mono (add_one_mul r n).ge).congr fun k ψ => ?_
    rw [measuredFrom, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (congrArg _ (funext fun p => ?_)) (congrArg _ (funext fun p => ?_))
    all_goals
      simp only [kronecker_one_mulVec]
      refine congrFun (congrArg _ (funext ?_)) _
      rintro ⟨x | x, w⟩
    · refine (basisMap_mulVec_image into₁ _ ((x, p.2.1), w)).trans (.trans ?_ (answerTo_inl ..).symm)
      exact ActsOn.submatrix (call k j) (Equiv.prodAssoc ..).symm _ (x, p.2)
    · exact (Finset.sum_eq_zero fun y _ => by simp [parts, basisMap_apply]).trans (answerTo_inr _ true ..).symm
    · exact (Finset.sum_eq_zero fun y _ => by simp [parts, basisMap_apply]).trans (answerTo_inl _ false ..).symm
    · refine (basisMap_mulVec_image into₂ _ (x, w, p.2.1)).trans (.trans ?_ (answerTo_inr ..).symm)
      rfl

end QuantumIdealCipher
