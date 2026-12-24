import QuantumIdealCipher.Chains.Freeness.Model

/-! # Everything beyond a database is fresh

This takes the place of Lemma 10.8 (a) to (c), on the structure of extensions. The paper chooses the new words to be
independent, and here that is proved. Let a cycle have a known vertex. Then the database holds one chain of it, and the
known coordinates are those on the chain. The answers of the entries next to chains, and the coordinates beyond them on
all such cycles, are linearly independent: each has a functional that detects it and nothing else. These functionals are
the coefficients of the variables in `Freeness/Model`. -/

noncomputable section
namespace QuantumIdealCipher
open Classical LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {Z Z' : Cycle F} {j : Fin net.r} {c : ℕ} {f : V →ₗ[F2] F2} {w : net.Round V} {back : Bool}

/-! ## Functionals that detect one coordinate -/

/-- On the cycle `Z`, the functional detects the coordinate `c` and nothing else. -/
structure Cycle.Marks (Z : Cycle F) (f : V →ₗ[F2] F2) (c : ℕ) : Prop where
  mask : f Z.mask = 0
  one : f (Z.x c) = 1
  zero : ∀ c', c' ≠ c → f (Z.x c') = 0

namespace Cycle.Marks

theorem x (h : Z.Marks f c) (c' : ℕ) : f (Z.x c') = if c' = c then 1 else 0 := by
  split_ifs with same
  exacts [same ▸ h.one, h.zero c' same]

/-- The words that play no part are zero, so the others are enough. -/
theorem of_values (lt : c < net.r + net.d) (mask : net.d = 1 → f Z.mask = 0)
    (x : ∀ c' < net.r + net.d, f (Z.x c') = if c' = c then 1 else 0) : Z.Marks f c where
  mask := net.d_eq.elim mask fun d => by rw [Z.mask_eq d, map_zero]
  one := (x c lt).trans (ite_eq_left rfl)
  zero c' ne := by
    obtain inside | beyond := Nat.lt_or_ge c' (net.r + net.d)
    · exact (x c' inside).trans (ite_eq_right ne)
    · rw [Z.x_eq c' beyond, map_zero]

theorem vertexIn (h : Z.Marks f c) {i : ℕ} (off : c < i ∨ i + net.d ≤ c) : Z.VertexIn (ker f) i :=
  ⟨h.mask, fun c' _ _ => h.zero c' (by omega)⟩

theorem round_in (h : Z.Marks f c) (off : c < j ∨ j + net.d < c) : (Z.round j).In (ker f) :=
  Cycle.round_in h.mask fun c' _ _ => h.zero c' (by omega)

theorem cipher_in (h : Z.Marks f c) (low : net.d ≤ c) (high : c < net.r) : Z.cipher.In (ker f) :=
  cipher_in_iff.2 ⟨h.vertexIn (by omega), h.vertexIn (.inl high)⟩

/-- The coordinate that a query determines is not in the vertex from which the query is made. -/
theorem near (h : Z.Marks f (net.far back j)) : Z.VertexIn (ker f) (Network.near back j) :=
  h.vertexIn (by cases back <;> simp [Network.near, Network.far])

/-- A coordinate at either end of a round occurs in its answer. -/
theorem answer (h : Z.Marks f (net.far back j)) (l : Fin 1) : f ((Z.round j).answer back l) = 1 := by
  rw [Trace.round_answer, map_add, h.one, mem_ker.1 h.near.offset, add_zero]

theorem not_in (h : Z.Marks f (net.far back j)) : ¬ (Z.round j).In (ker f) :=
  fun zero => zero_ne_one ((mem_ker.1 (zero _)).symm.trans (h.answer 0))

end Cycle.Marks

/-- The coefficient of an interior variable. It detects one coordinate of `Z`, and vanishes on `U` and on every other
cycle with a vertex in `U`. -/
structure Cycle.Isolates (Z : Cycle F) (U : Submodule F2 V) (f : V →ₗ[F2] F2) (c : ℕ) : Prop extends Z.Marks f c where
  space : U ≤ ker f
  others : ∀ Z' : Cycle F, Z'.Touches U → Z' ≠ Z → Z'.In (ker f)

/-- The coefficient of the boundary variable of `w`. On each cycle with a known vertex it detects the coordinate that
`w` determines if `w` is next to the chain, and nothing otherwise. -/
structure Database.Detects (A : Database net V) (F : Oracle net.roundShape V) (f : V →ₗ[F2] F2) (w : net.Round V) :
    Prop where
  space : A.space ≤ ker f
  marks : ∀ Z : Cycle F, Z.Touches A.space → ∀ (j : Fin net.r) c, Z.round j = w → (A.chain Z).Boundary j c → Z.Marks f c
  zero : ∀ Z : Cycle F, Z.Touches A.space →
    ∀ c, (∀ j : Fin net.r, Z.round j = w → ¬ (A.chain Z).Boundary j c) → f (Z.x c) = 0

/-- The first and the last coordinate of a round are those that it determines, backwards and forwards. -/
theorem Network.exists_far {P : ℕ → Prop} {j : ℕ} (h : P j ∨ P (j + net.d)) : ∃ back, P (net.far back j) :=
  h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩

namespace Database.Admissible

/-! ## The variables are independent -/

/-- Interior coordinates are fresh. -/
theorem exists_isolates (h : A.Admissible F) (hZ : Z.Touches A.space) (interior : (A.chain Z).Interior c) :
    ∃ f, Z.Isolates A.space f c := by
  obtain ⟨Φ, known, coefficients⟩ := h.exists_coefficients
  let f : V →ₗ[F2] F2 := (LinearMap.proj (Sum.inr (Z, c))).comp Φ
  have space : A.space ≤ ker f := fun v hv => congrFun (known v hv) _
  have value {Z' : Cycle F} (hZ' : Z'.Touches A.space) (c') : f (Z'.x c') = A.variableAt Z' c' (.inr (Z, c)) :=
    congrFun (coefficients Z' hZ' c') _
  have zero {Z' : Cycle F} (hZ' : Z'.Touches A.space) {c'} (other : (Z', c') ≠ (Z, c)) : f (Z'.x c') = 0 :=
    (value hZ' c').trans (ite_eq_right fun involves => other involves.1.symm)
  exact ⟨f, {
    mask := space hZ.mask
    one := (value hZ c).trans (ite_eq_left ⟨rfl, interior⟩)
    zero _ ne := zero hZ fun same => ne (congrArg Prod.snd same)
    space
    others _ hZ' ne := ⟨space hZ'.mask, fun _ => zero hZ' fun same => ne (congrArg Prod.fst same)⟩ }⟩

/-- The answer of an entry next to a chain is fresh. -/
theorem exists_detects (h : A.Admissible F) (w : net.Round V) : ∃ f, A.Detects F f w := by
  obtain ⟨Φ, known, coefficients⟩ := h.exists_coefficients
  let f : V →ₗ[F2] F2 := (LinearMap.proj (Sum.inl w)).comp Φ
  have space : A.space ≤ ker f := fun v hv => congrFun (known v hv) _
  have value {Z : Cycle F} (hZ : Z.Touches A.space) (c) : f (Z.x c) = A.variableAt Z c (.inl w) :=
    congrFun (coefficients Z hZ c) _
  refine ⟨f, space, ?_, fun Z hZ c no => (value hZ c).trans (ite_eq_right fun involves => no _ involves.1 involves.2)⟩
  rintro Z hZ j c rfl boundary
  refine ⟨space hZ.mask, (value hZ c).trans (ite_eq_left ⟨rfl, boundary⟩), fun c' ne => (value hZ c').trans (ite_eq_right ?_)⟩
  -- A chain is too short to have the same round next to both its ends.
  rintro ⟨-, (boundary' : (A.chain Z).Boundary j c')⟩
  have := net.bounds
  have := (h.isChain hZ).short
  omega

/-- The coefficient of one boundary variable vanishes on every other entry that is on a chain or next to one. -/
theorem near_in_ker (h : A.Admissible F) (hf : A.Detects F f w) (hZ : Z.Touches A.space)
    (near : (A.chain Z).NearRound j) (other : Z.round j ≠ w) : (Z.round j).In (ker f) := by
  have := net.bounds
  have := (h.isChain hZ).short
  refine Cycle.round_in (hf.space hZ.mask) fun c _ _ => hf.zero Z hZ c fun j' same _ => ?_
  obtain rfl : j = j' := Fin.ext (by omega)
  exact other same

/-! ## Only the chain is known -/

/-- The known coordinates are on the chain. -/
theorem has_of_mem (h : A.Admissible F) (hZ : Z.Touches A.space) (lt : c < net.r + net.d) (mem : Z.x c ∈ A.space) :
    (A.chain Z).Has c := by
  obtain ⟨Φ, known, coefficients⟩ := h.exists_coefficients
  exact has_of_variableAt lt ((coefficients Z hZ c).symm.trans (known _ mem))

/-- An entry with a known point is on the chain or next to it. -/
theorem near_of_point (h : A.Admissible F) (hZ : Z.Touches A.space) (point : ((Z.round j).point back).In A.space) :
    (A.chain Z).NearRound j := by
  have := net.bounds
  have := askedCoordinate_eq net back j
  have known : Z.x (askedCoordinate net back j) ∈ A.space := by
    rcases net.d_eq with d | d <;> cases back <;>
      simpa [round_point_in_iff, Trace.side, askedCoordinate, d, A.space.add_mem_iff_left hZ.mask] using point
  have onChain := h.has_of_mem hZ (by omega) known
  omega

/-- An entry whose words are known is on the chain. -/
theorem hasRound_of_in (h : A.Admissible F) (hZ : Z.Touches A.space) (known : (Z.round j).In A.space) :
    (A.chain Z).HasRound j := by
  have := net.bounds
  have chain := h.isChain hZ
  have := chain.short
  -- One of its vertices is on the chain, and it leads from there to the other.
  have before : Z.VertexIn A.space j := by
    have near := h.near_of_point hZ (known.point false)
    by_cases left : j + 1 = (A.chain Z).first.val
    · exact (Cycle.vertexIn_succ_iff known).1 ⟨hZ.mask, fun c _ _ => chain.x c (by omega)⟩
    · exact ⟨hZ.mask, fun c _ _ => chain.x c (by omega)⟩
  have after : Z.VertexIn A.space (j + 1) := (Cycle.vertexIn_succ_iff known).2 before
  have first : (A.chain Z).Has j := h.has_of_mem hZ (by omega) (before.x _ le_rfl (by omega))
  have last : (A.chain Z).Has (j + net.d) := h.has_of_mem hZ (by omega) (after.x _ (by omega) (by omega))
  omega

/-- The entries of a cycle in the database are those of its chain. -/
theorem round_mem_iff (h : A.Admissible F) (hZ : Z.Touches A.space) : Z.round j ∈ A.rounds ↔ (A.chain Z).HasRound j :=
  ⟨fun mem => h.hasRound_of_in hZ (h.rounds_in _ mem), (h.isChain hZ).round j⟩

/-- An entry whose words are known is in the database. -/
theorem mem_rounds (h : A.Admissible F) (hw : w ∈ F.entries) (known : w.In A.space) : w ∈ A.rounds := by
  obtain ⟨Z, hZ, j, rfl⟩ := mem_roundsOf_touching hw (known.point false)
  exact (h.round_mem_iff hZ).2 (h.hasRound_of_in hZ known)

/-- An entry that is not next to the chain lies on no other cycle with a known vertex. -/
theorem interior_private (h : A.Admissible F) (hZ : Z.Touches A.space) (hZ' : Z'.Touches A.space)
    (far : ¬ (A.chain Z).NearRound j) (same : Z'.round j = Z.round j) : Z' = Z := by
  have := net.bounds
  have := (h.isChain hZ).short
  obtain ⟨back, interior⟩ := net.exists_far (P := (A.chain Z).Interior) (j := j) (by omega)
  obtain ⟨f, isolates⟩ := h.exists_isolates hZ interior
  by_contra other
  exact isolates.not_in (same ▸ (isolates.others Z' hZ' other).round j)

end Database.Admissible
end QuantumIdealCipher
