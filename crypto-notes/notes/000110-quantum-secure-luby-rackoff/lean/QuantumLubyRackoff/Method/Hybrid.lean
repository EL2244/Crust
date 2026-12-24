import QuantumLubyRackoff.Method.Purified

/-! # One query at a time

A translation Γ writes the states of a purified world in terms of databases. If it nearly commutes with each query, then
the run with databases stays close to the translation of the purified run. This is the hybrid argument of Section 3, in the
form (11.10) that all three proofs use. -/

noncomputable section
namespace QuantumLubyRackoff
open Matrix Finset Shared.Quantum
variable {X Y K M M' Ω : Type} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] [Fintype Ω]

variable (X Y M) in
/-- An oracle whose memory holds a database. To answer `x`, it decompresses the database at `x`, looks up the answer, and
compresses again. -/
structure DatabaseOracle where
  empty : M
  decompress : X → Op M
  isUnitary : ∀ x, IsUnitary (decompress x)
  lookup : M → X → Option Y

/-- A map Γ from the memory of the purified world `O` to the databases of `S`, together with maps Γ_x into the databases
that hold the right answer to `x`. -/
structure Translation (O : Ω → X → Y) (S : DatabaseOracle X Y M) where
  map : Matrix M Ω ℂ
  mapAt : X → Matrix M Ω ℂ
  map_start : map *ᵥ uniformKet Ω = ket S.empty
  lookup_mapAt : ∀ x D ω, mapAt x D ω ≠ 0 → S.lookup D x = some (O ω x)

/-- A map from the databases of `S` to those of `S'` that keeps the empty database and all recorded answers. -/
structure KeepsAnswers (S : DatabaseOracle X Y M) (S' : DatabaseOracle X Y M') (Ψ : Matrix M' M ℂ) : Prop where
  empty : Ψ *ᵥ ket S.empty = ket S'.empty
  lookup : ∀ D I, Ψ D I ≠ 0 → ∀ x y, S.lookup I x = some y → S'.lookup D x = some y

namespace Translation
variable {O : Ω → X → Y} {S : DatabaseOracle X Y M} {S' : DatabaseOracle X Y M'}

/-- A translation is exact if decompressing at `x` turns Γ into Γ_x. This is the difference. -/
def error (Γ : Translation O S) (x : X) : Matrix M Ω ℂ := S.decompress x * Γ.map - Γ.mapAt x

/-- An embedding is an isometric translation whose error is at most `δ` up to the degree `q`. -/
structure IsEmbedding [DecidableEq Y] [DecidableEq Ω] (W : Translation O S) (q : ℕ) (δ : ℝ) : Prop where
  isIsometry : IsIsometry W.map
  nonneg : 0 ≤ δ
  error_le : ∀ x ψ, DegreeLE O q ψ → ‖W.error x *ᵥ ψ‖₂ ≤ δ * ‖ψ‖₂

/-- A translation `W`, followed by a map `Ψ` between databases. -/
def followedBy (W : Translation O S) (Ψ : Matrix M' M ℂ) (keeps : KeepsAnswers S S' Ψ) : Translation O S' where
  map := Ψ * W.map
  mapAt x := Ψ * W.mapAt x
  map_start := by rw [← mulVec_mulVec, W.map_start, keeps.empty]
  lookup_mapAt x D ω h := by
    obtain ⟨I, -, hI⟩ := exists_ne_zero_of_sum_ne_zero h
    exact keeps.lookup D I (left_ne_zero_of_mul hI) x _ (W.lookup_mapAt x I ω (right_ne_zero_of_mul hI))

/-- Its error is that of `W`, plus the failure of `Ψ` to intertwine the two decompressions. -/
theorem error_followedBy (W : Translation O S) (Ψ : Matrix M' M ℂ) (keeps : KeepsAnswers S S' Ψ) (x : X) (ψ : Ket Ω) :
    (W.followedBy Ψ keeps).error x *ᵥ ψ =
      (S'.decompress x *ᵥ Ψ *ᵥ W.map *ᵥ ψ - Ψ *ᵥ S.decompress x *ᵥ W.map *ᵥ ψ) + Ψ *ᵥ W.error x *ᵥ ψ := by
  simp only [error, followedBy, sub_mulVec, mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel]

end Translation

/-! ## Changing the question and the answer

An oracle can be wrapped: the query `x` is passed on as `pre x`, and the answer `y` is returned as `post x y`. The outer
rounds of a Feistel network do this to the inner ones. The databases stay the same. -/

section Wrap
variable {X' Y' : Type} {O : Ω → X → Y} {S : DatabaseOracle X Y M}

@[simps] def DatabaseOracle.wrap (S : DatabaseOracle X Y M) (pre : X' → X) (post : X' → Y → Y') : DatabaseOracle X' Y' M where
  empty := S.empty
  decompress x := S.decompress (pre x)
  isUnitary _ := S.isUnitary _
  lookup D x := (S.lookup D (pre x)).map (post x)

@[simps] def Translation.wrap (Γ : Translation O S) (pre : X' → X) (post : X' → Y → Y') :
    Translation (fun ω x => post x (O ω (pre x))) (S.wrap pre post) where
  map := Γ.map
  mapAt x := Γ.mapAt (pre x)
  map_start := Γ.map_start
  lookup_mapAt x D ω h := congrArg (Option.map (post x)) (Γ.lookup_mapAt _ D ω h)

theorem Translation.IsEmbedding.wrap [Fintype Y] [DecidableEq Y] [DecidableEq Y'] [DecidableEq Ω] {W : Translation O S} {q : ℕ}
    {δ : ℝ} (h : W.IsEmbedding q δ) (pre : X' → X) (post : X' → Y → Y') : (W.wrap pre post).IsEmbedding q δ :=
  ⟨h.isIsometry, h.nonneg, fun x ψ degree => h.error_le (pre x) ψ degree.of_wrap⟩

end Wrap

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [DecidableEq Ω] {O : Ω → X → Y}

section OneQuery
variable {W : Type} [Fintype W] [DecidableEq W] {S : DatabaseOracle X Y M}

def DatabaseOracle.query (S : DatabaseOracle X Y M) : Op (Joint X Y W M) :=
  (atQuery S.decompress)ᴴ * (answer (fun D x => (S.lookup D x).getD 0) * atQuery S.decompress)

/-- The joint state after `t` queries, when `S` answers them. -/
def DatabaseOracle.run (S : DatabaseOracle X Y M) (A : Attacker X Y) : ℕ → Ket (Joint X Y A.Work M)
  | 0 => tensor A.start (ket S.empty)
  | t + 1 => onAttacker (A.step t) *ᵥ S.query *ᵥ S.run A t

/-- A query adds to the distance the error of Γ on the state before it and on the state after it. -/
theorem Translation.query_le (Γ : Translation O S) (φ : Ket (Joint X Y W M)) (ζ : Ket (Joint X Y W Ω)) :
    ‖S.query *ᵥ φ - onMemory Γ.map *ᵥ answer O *ᵥ ζ‖₂ ≤
      ‖atQuery S.decompress *ᵥ (φ - onMemory Γ.map *ᵥ ζ) + atQuery Γ.error *ᵥ ζ‖₂ + ‖atQuery Γ.error *ᵥ answer O *ᵥ ζ‖₂ := by
  have hG : IsUnitary (atQuery (Y := Y) (W := W) S.decompress) := isIsometry_atQuery S.isUnitary
  have error (ξ : Ket (Joint X Y W Ω)) :
      atQuery Γ.error *ᵥ ξ = atQuery S.decompress *ᵥ onMemory Γ.map *ᵥ ξ - atQuery Γ.mapAt *ᵥ ξ := by
    rw [atQuery_atQuery, ← atQuery_sub]
    rfl
  -- After decompression, both worlds read the same answer.
  have same := answer_atQuery (read := O) (read' := fun D x => (S.lookup D x).getD 0) (T := Γ.mapAt)
    (fun x D ω h => by rw [Γ.lookup_mapAt x D ω h, Option.getD_some]) ζ
  rw [← hG.norm₂_mulVec, ← (isUnitary_answer fun D x => (S.lookup D x).getD 0).norm₂_mulVec (_ + _)]
  refine le_of_eq_of_le (congrArg _ ?_) (norm₂_sub_le _ _)
  rw [mulVec_sub, DatabaseOracle.query, mulVec_mulVec φ, ← Matrix.mul_assoc, hG.mul_conjTranspose, Matrix.one_mul]
  simp only [error, mulVec_add, mulVec_sub, same, ← mulVec_mulVec]
  abel

end OneQuery

/-! ## Draw the key last

The oracle `S k` and the translation `Γ k` depend on a key, but the purified world does not. So in the hypothesis of the hybrid
argument, the state `ζ` is fixed before the key is drawn. -/

variable {keys : Law K} {S : K → DatabaseOracle X Y M} {Γ : ∀ k, Translation O (S k)} {q : ℕ} {η : ℕ → ℝ}

/-- On every state that can be reached with `t ≤ q` queries, the error has root mean square at most `η t`. -/
def ErrorAtMost (keys : Law K) (Γ : ∀ k, Translation O (S k)) (q : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], ∀ t ≤ q, ∀ ζ : Ket (Joint X Y W Ω), Reachable O t ζ →
    (rms keys fun k => atQuery (Γ k).error *ᵥ ζ) ≤ η t

/-- Each of `q` queries contributes the error before it and the error after it. -/
def totalError (η : ℕ → ℝ) (q : ℕ) : ℝ := ∑ t ∈ range q, (η t + η (t + 1))

/-- **The hybrid argument.** -/
theorem ErrorAtMost.run_close (h : ErrorAtMost keys Γ q η) (A : Attacker X Y) :
    ∀ t ≤ q, (rms keys fun k => (S k).run A t - onMemory (Γ k).map *ᵥ purified A O t) ≤ totalError η t
  | 0, _ => rms_le_of_forall fun k => by
    rw [purified_zero, onMemory, atQuery, controlled_const, kronecker_mulVec_tensor, (Γ k).map_start]
    simp [DatabaseOracle.run, totalError]
  | t + 1, le => by
    have earlier := h.run_close A t (by omega)
    have before := h _ t (by omega) _ (reachable_purified A O t)
    have after := h _ (t + 1) le _ (reachable_purified A O t).query
    rw [totalError, sum_range_succ, ← add_assoc]
    rw [← rms_congr fun k => (isIsometry_atQuery (S k).isUnitary).norm₂_mulVec _] at earlier
    refine (rms_le_add fun k => ?_).trans (add_le_add ((rms_add_le _ _).trans (add_le_add earlier before)) after)
    rw [DatabaseOracle.run, purified_succ, ← onAttacker_onMemory, ← mulVec_sub,
      (isUnitary_onAttacker (A.step_isUnitary t)).norm₂_mulVec]
    exact (Γ k).query_le _ _

variable [Nonempty Ω]

/-- It is enough to bound the error at one query point, on the vectors of low degree. -/
theorem ErrorAtMost.of_degree (nonneg : ∀ t, 0 ≤ η t)
    (h : ∀ t ≤ q, ∀ x ψ, DegreeLE O t ψ → (rms keys fun k => (Γ k).error x *ᵥ ψ) ≤ η t * ‖ψ‖₂) :
    ErrorAtMost keys Γ q η := fun _ _ _ t le ζ reachable =>
  (rms_controlled_le (nonneg t) fun w => h t le _ _ (reachable.degreeLE w)).trans_eq
    (by rw [reachable.isState.norm₂_eq, mul_one])

/-- For an embedding followed by a contraction Ψ, it is enough that Ψ nearly intertwines the two decompressions. -/
theorem ErrorAtMost.of_intertwines {T : DatabaseOracle X Y M'} {W : Translation O T} {δ : ℝ} (hW : W.IsEmbedding q δ)
    {Ψ : K → Matrix M M' ℂ} {keeps : ∀ k, KeepsAnswers T (S k) (Ψ k)} (contraction : ∀ k, (Ψ k).opNorm ≤ 1)
    (nonneg : ∀ t, 0 ≤ η t) (h : ∀ t ≤ q, ∀ x ψ, DegreeLE O t ψ →
      (rms keys fun k => (S k).decompress x *ᵥ Ψ k *ᵥ W.map *ᵥ ψ - Ψ k *ᵥ T.decompress x *ᵥ W.map *ᵥ ψ) ≤
        η t * ‖W.map *ᵥ ψ‖₂) :
    ErrorAtMost keys (fun k => W.followedBy (Ψ k) (keeps k)) q fun t => η t + δ := by
  refine .of_degree (fun t => add_nonneg (nonneg t) hW.nonneg) fun t le x ψ degree => ?_
  simp only [Translation.error_followedBy, add_mul]
  refine (rms_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [hW.isIsometry.norm₂_mulVec] using h t le x ψ degree
  · exact rms_le_of_forall fun k => (opNorm_le_one_iff.1 (contraction k) _).trans (hW.error_le x ψ (degree.mono le))

/-- An embedding is sound: the run with databases is close to the image of the true run. -/
theorem Translation.IsEmbedding.run_close {S : DatabaseOracle X Y M} {W : Translation O S} {δ : ℝ} (hW : W.IsEmbedding q δ)
    (A : Attacker X Y) : ‖S.run A q - onMemory W.map *ᵥ purified A O q‖₂ ≤ 2 * q * δ := by
  have error : ErrorAtMost (Law.pure ()) (fun _ => W) q fun _ => δ :=
    .of_degree (fun _ => hW.nonneg) fun t le x ψ degree => rms_le_of_forall fun _ => hW.error_le x ψ (degree.mono le)
  have close := error.run_close A q le_rfl
  simp only [rms_const, totalError, sum_const, card_range, nsmul_eq_mul] at close
  linarith

end QuantumLubyRackoff
