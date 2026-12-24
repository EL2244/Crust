import QuantumIdealCipher.Chains.Freeness.Chains
import QuantumIdealCipher.Oracles.Extension

/-! # Completing all the chains with new variables

This is the largest free extension of Definition 10.7. We adjoin a variable for the answer of each round entry next to a
chain, and one for each coordinate beyond these entries.

The entries of all the completed chains are consistent, so they are true of some round functions (`exists_model`). Since
the database is a presentation, some linear map takes the actual coordinates to the new ones (`exists_coefficients`). So
the actual coordinates are as independent as the variables. -/

noncomputable section
namespace QuantumIdealCipher
open Classical LinearMap
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {A : Database net V}
  {Z Z' : Cycle F} {j : Fin net.r} {c : ℕ}

/-- The boundary variables and the interior variables. -/
abbrev Variable (F : Oracle net.roundShape V) : Type := net.Round V ⊕ Cycle F × ℕ

namespace Database

/-- The variable that the coordinate `c` of `Z` receives. -/
def Involves (A : Database net V) (Z : Cycle F) (c : ℕ) : Variable F → Prop
  | .inl w => Z.round w.tag.1 = w ∧ (A.chain Z).Boundary w.tag.1 c
  | .inr p => p = (Z, c) ∧ (A.chain Z).Interior c

/-- That variable as a formal sum, or zero if the coordinate receives none. -/
def variableAt (A : Database net V) (Z : Cycle F) (c : ℕ) : Variable F → F2 :=
  fun v => if A.Involves Z c v then 1 else 0

/-- The cycle, with a new variable added to each coordinate off its chain. -/
def completion (A : Database net V) (Z : Cycle F) : Trace net (V × (Variable F → F2)) :=
  ⟨Z.key, (Z.mask, 0), fun c => (Z.x c, A.variableAt Z c)⟩

/-- The new variables in a word of round `j`. -/
def variablesIn (A : Database net V) (Z : Cycle F) (j : ℕ) (b : Bool) : Variable F → F2 :=
  (Trace.mk Z.key 0 (A.variableAt Z)).side j b

theorem completion_side (j : ℕ) (b : Bool) : (A.completion Z).side j b = (Z.side j b, A.variablesIn Z j b) := by
  cases b <;> simp only [Trace.side, variablesIn, completion] <;> split_ifs <;> rfl

/-- The coordinate in the query to round `j`. -/
def askedCoordinate (net : Network) (back : Bool) (j : ℕ) : ℕ := if net.d = 1 ∧ back = false then j else j + 1

theorem askedCoordinate_eq (net : Network) (back : Bool) (j : ℕ) :
    askedCoordinate net back j = j + 1 ∨ net.d = 1 ∧ askedCoordinate net back j = j := by
  unfold askedCoordinate
  split_ifs with h
  exacts [.inr ⟨h.1, rfl⟩, .inl rfl]

theorem variablesIn_asked (j : ℕ) (back : Bool) :
    A.variablesIn Z j (back && decide (net.d = 1)) = A.variableAt Z (askedCoordinate net back j) := by
  rcases net.d_eq with d | d <;> cases back <;> simp [variablesIn, Trace.side, askedCoordinate, d]

/-- Every coordinate off the chain has a variable. -/
theorem has_of_variableAt (lt : c < net.r + net.d) (zero : A.variableAt Z c = 0) : (A.chain Z).Has c := by
  have none (v) : ¬ A.Involves Z c v := fun hv => by simpa [variableAt, hv] using congrFun zero v
  by_contra off
  obtain interior | ⟨j, boundary⟩ := Arc.interior_or_boundary lt off
  · exact none (.inr (Z, c)) ⟨rfl, interior⟩
  · exact none (.inl (Z.round j)) ⟨rfl, boundary⟩

namespace Admissible

/-! ## Where the variables occur -/

/-- No coordinate on the chain has a variable. -/
theorem variableAt_eq_zero (h : A.Admissible F) (hZ : Z.Touches A.space)
    (hc : (A.chain Z).Has c ∨ net.r + net.d ≤ c) : A.variableAt Z c = 0 := by
  have := net.bounds
  have := (h.isChain hZ).short
  refine funext fun v => ite_eq_right fun involves => ?_
  cases v <;> have := involves.2 <;> omega

/-- An entry on the chain or next to it involves no variable but its own. -/
theorem involves_near (h : A.Admissible F) (hZ : Z.Touches A.space) (near : (A.chain Z).NearRound j) (low : j ≤ c)
    (high : c ≤ j + net.d) (v : Variable F) : A.Involves Z c v ↔ v = .inl (Z.round j) ∧ (A.chain Z).Boundary j c := by
  have := net.bounds
  have := (h.isChain hZ).short
  refine ⟨fun involves => ?_, fun ⟨e, boundary⟩ => e ▸ ⟨rfl, boundary⟩⟩
  rcases v with w | p
  · obtain ⟨e, boundary⟩ := involves
    obtain rfl : w.tag.1 = j := Fin.ext (by omega)
    exact ⟨by rw [e], boundary⟩
  · have interior := involves.2
    omega

/-- The query to any other entry involves a variable that identifies the cycle. -/
theorem eq_of_far (h : A.Admissible F) (hZ : Z.Touches A.space) (far : ¬ (A.chain Z).NearRound j)
    (same : Z.round j = Z'.round j) {back : Bool}
    (asked : A.variableAt Z (askedCoordinate net back j) = A.variableAt Z' (askedCoordinate net back j)) : Z = Z' := by
  have := net.bounds
  have := (h.isChain hZ).short
  have hc := askedCoordinate_eq net back j
  generalize askedCoordinate net back j = c at hc asked
  have shared (v) (hv : A.Involves Z c v) : A.Involves Z' c v := by
    by_contra no
    simpa [variableAt, hv, no] using congrFun asked v
  obtain interior | ⟨i, boundary⟩ := (A.chain Z).interior_or_boundary (c := c) (by omega) (by omega)
  · exact congrArg Prod.fst (shared (.inr (Z, c)) ⟨rfl, interior⟩).1
  · -- The cycles share the boundary entry as well, and it is adjacent to round `j`.
    exact Cycle.eq_of_rounds (i := i) (by omega) (shared (.inl (Z.round i)) ⟨rfl, boundary⟩).1.symm same

theorem hasRound_iff_of_near (h : A.Admissible F) (hZ : Z.Touches A.space) (near : (A.chain Z).NearRound j) :
    (A.chain Z).HasRound j ↔ Z.round j ∈ A.rounds :=
  ⟨(h.isChain hZ).round j, fun mem => near.resolve_right fun side => (h.isChain hZ).stops j side mem⟩

/-- Next to the chain an entry has its variable in exactly one word, and on the chain in none. -/
theorem variablesIn_near (h : A.Admissible F) (hZ : Z.Touches A.space) (near : (A.chain Z).NearRound j) :
    A.variablesIn Z j false + A.variablesIn Z j true =
      fun v => if v = .inl (Z.round j) ∧ Z.round j ∉ A.rounds then 1 else 0 := by
  have := net.bounds
  have := (h.isChain hZ).short
  funext v
  have value (c) (low : j.val ≤ c) (high : c ≤ j + net.d) :
      A.variableAt Z c v = if v = .inl (Z.round j) then if (A.chain Z).Boundary j c then 1 else 0 else 0 := by
    simp only [variableAt, h.involves_near hZ near low high, ite_and]
  simp only [← h.hasRound_iff_of_near hZ near, ite_and, variablesIn, Trace.side]
  by_cases d : net.d = 2
  · simp only [ite_eq_left d, Pi.add_apply]
    rw [value j le_rfl (by omega), value (j + 1) (by omega) (by omega), value (j + 2) (by omega) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [ite_eq_right d, Pi.add_apply, Pi.zero_apply]
    rw [value j le_rfl (by omega), value (j + 1) (by omega) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)

/-! ## The completions are consistent -/

/-- The vertices on the chain stay as they were. -/
theorem completion_agreeAt (h : A.Admissible F) (hZ : Z.Touches A.space) {i : ℕ}
    (has : ∀ c, i ≤ c → c < i + net.d → (A.chain Z).Has c) :
    (A.completion Z).AgreeAt (Z.map (inl F2 V (Variable F → F2))) i :=
  ⟨rfl, fun _ => rfl, fun c low high => Prod.ext rfl (h.variableAt_eq_zero hZ (.inl (has c low high)))⟩

/-- Two completions that make the same query get the same answer. -/
theorem completions_consistent (h : A.Admissible F) (hZ : Z.Touches A.space) (hZ' : Z'.Touches A.space) {j' : Fin net.r}
    {back : Bool} (point : ((A.completion Z).round j).point back = ((A.completion Z').round j').point back) :
    (A.completion Z).round j = (A.completion Z').round j' := by
  have tag : (j, Z.key) = (j', Z'.key) := congrArg Point.tag point
  obtain rfl : j = j' := congrArg Prod.fst tag
  -- The actual entries are equal, and so are the variables in their queries.
  have same : Z.round j = Z'.round j := by
    refine Oracle.eq_of_same_point (b := back) (Z.round_mem j) (Z'.round_mem j) ?_
    have := congrArg (Point.map (fst F2 V (Variable F → F2))) point
    rwa [Entry.map_point, Entry.map_point, Trace.map_round, Trace.map_round] at this
  have asked : A.variablesIn Z j (back && decide (net.d = 1)) = A.variablesIn Z' j (back && decide (net.d = 1)) := by
    have : (A.completion Z).side j _ = (A.completion Z').side j _ := congrFun (congrArg Point.word point) (.inr 0)
    rw [completion_side, completion_side] at this
    exact congrArg Prod.snd this
  by_cases near : (A.chain Z).NearRound j ∧ (A.chain Z').NearRound j
  · -- The two words together have the same variables on both cycles. Hence so do the answers.
    have total := h.variablesIn_near hZ near.1
    rw [same, ← h.variablesIn_near hZ' near.2] at total
    have sides (b) : (A.completion Z).side j b = (A.completion Z').side j b := by
      rw [completion_side, completion_side]
      refine Prod.ext (congrArg (Entry.sideWord · b) same) ?_
      generalize (back && decide (net.d = 1)) = b' at asked
      cases b <;> cases b'
      exacts [asked, add_right_cancel (asked ▸ total), add_left_cancel (asked ▸ total), asked]
    exact round_ext_iff.2 ⟨tag, sides false, sides true⟩
  · -- Otherwise the two cycles are one.
    rw [variablesIn_asked, variablesIn_asked] at asked
    rcases not_and_or.1 near with far | far
    · rw [h.eq_of_far hZ far same asked]
    · rw [h.eq_of_far hZ' far same.symm asked.symm]

/-- A completion that makes a query of the database gets its answer. -/
theorem completion_consistent (h : A.Admissible F) (hZ : Z.Touches A.space) {w : net.Round V} (hw : w ∈ A.rounds)
    {back : Bool} (point : ((A.completion Z).round j).point back = (w.map (inl F2 V (Variable F → F2))).point back) :
    (A.completion Z).round j = w.map (inl F2 V (Variable F → F2)) := by
  have := net.bounds
  obtain rfl : Z.round j = w := by
    refine Oracle.eq_of_same_point (b := back) (Z.round_mem j) (h.rounds_mem hw) ?_
    have := congrArg (Point.map (fst F2 V (Variable F → F2))) point
    rwa [Entry.map_point, Trace.map_round] at this
  -- The query has no variable, so it is made from the chain, and the entry is on the chain.
  have asked : A.variableAt Z (askedCoordinate net back j) = 0 := by
    have : (A.completion Z).side j _ = _ := congrFun (congrArg Point.word point) (.inr 0)
    rw [completion_side] at this
    exact (variablesIn_asked j back).symm.trans (congrArg Prod.snd this)
  have onChain : (A.chain Z).HasRound j := by
    have := askedCoordinate_eq net back j
    have := has_of_variableAt (by omega) asked
    exact (h.hasRound_iff_of_near hZ (by omega)).2 hw
  rw [Trace.map_round]
  exact Trace.round_congr (h.completion_agreeAt hZ (by omega)) (h.completion_agreeAt hZ (by omega))

/-- The database and all the completions are true of some round functions on the larger space. -/
theorem exists_model (h : A.Admissible F) : ∃ F' : Oracle net.roundShape (V × (Variable F → F2)),
    A.TrueOf F' (inl F2 V _) ∧ ∀ Z : Cycle F, Z.Touches A.space → ∀ j, (A.completion Z).round j ∈ F'.entries := by
  have old : (Entry.map (inl F2 V (Variable F → F2)) '' A.rounds).Finite :=
    ((finite_in h.fg).subset h.rounds_in).image _
  have new : ((fun q : Cycle F × Fin net.r => (A.completion q.1).round q.2) '' touching F A.space ×ˢ Set.univ).Finite :=
    ((touching_finite h.fg).prod Set.finite_univ).image _
  obtain ⟨F', sub⟩ := Oracle.exists_extension (old.union new) <| by
    rintro _ (⟨w, hw, rfl⟩ | ⟨⟨Z, j⟩, ⟨hZ, -⟩, rfl⟩) _ (⟨w', hw', rfl⟩ | ⟨⟨Z', j'⟩, ⟨hZ', -⟩, rfl⟩) back point
    · have point : w.point back = w'.point back := congrArg (Point.map Prod.fst) point
      rw [Oracle.eq_of_same_point (h.rounds_mem hw) (h.rounds_mem hw') point]
    · exact (h.completion_consistent hZ' hw point.symm).symm
    · exact h.completion_consistent hZ hw' point
    · exact h.completions_consistent hZ hZ' point
  have follows (Z : Cycle F) (hZ : Z.Touches A.space) (j) : (A.completion Z).round j ∈ F'.entries :=
    sub (.inr ⟨(Z, j), ⟨hZ, trivial⟩, rfl⟩)
  refine ⟨F', ⟨fun w hw => sub (.inl ⟨w, hw, rfl⟩), fun e he => ?_⟩, follows⟩
  -- A cipher entry is true because both its ends are on the chain, which has been completed.
  obtain ⟨Z, rfl⟩ := Cycle.exists_of_cipher (h.ciphers_mem he)
  have hZ := Cycle.touches_of_cipher_point ((h.ciphers_in _ he).point false)
  have ends := (h.isChain hZ).cipher he
  have plaintext := h.completion_agreeAt hZ (i := 0) (by omega)
  have ciphertext := h.completion_agreeAt hZ (i := net.r) (by omega)
  rw [Trace.map_cipher, ← Trace.cipher_eq_iff.2 ⟨plaintext, ciphertext⟩]
  exact Trace.cipher_mem (follows Z hZ)

/-- Modulo the known words, the coordinates off the chains are as independent as the new variables. -/
theorem exists_coefficients (h : A.Admissible F) : ∃ Φ : V →ₗ[F2] Variable F → F2, (∀ v ∈ A.space, Φ v = 0) ∧
    ∀ Z : Cycle F, Z.Touches A.space → ∀ c, Φ (Z.x c) = A.variableAt Z c := by
  obtain ⟨F', holds, follows⟩ := h.exists_model
  obtain ⟨ψ, same, all⟩ := h.universal _ F' _ holds
  refine ⟨(snd F2 V _).comp ψ, fun v hv => congrArg Prod.snd (same v hv), fun Z hZ c => ?_⟩
  -- The image of `Z` is an encryption under `F'` that shares a vertex with the completion. So it is the completion.
  have unmoved : (Z.map ψ).AgreeAt (Z.map (inl F2 V (Variable F → F2))) (A.chain Z).first :=
    ⟨rfl, fun _ => same _ hZ.mask, fun c _ _ => same _ ((h.isChain hZ).x c (by omega))⟩
  have start : (Z.map ψ).AgreeAt (A.completion Z) (A.chain Z).first :=
    unmoved.trans (h.completion_agreeAt hZ (by omega)).symm
  have image (j) : (Z.map ψ).round j ∈ F'.entries := Z.map_round ψ j ▸ all _ (Z.round_mem j)
  obtain inside | beyond := Nat.lt_or_ge c (net.r + net.d)
  · obtain ⟨i, hi, low, high⟩ := net.exists_level inside
    exact congrArg Prod.snd ((start.everywhere image (follows Z hZ) (by omega) hi).x c low high)
  · rw [Z.x_eq c beyond, map_zero, h.variableAt_eq_zero hZ (.inr beyond)]

end Admissible
end Database
end QuantumIdealCipher
