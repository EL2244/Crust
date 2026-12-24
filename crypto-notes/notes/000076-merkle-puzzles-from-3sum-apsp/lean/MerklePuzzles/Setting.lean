import MerklePuzzles.Merkle
import MerklePuzzles.Method.FunctionCost
import MerklePuzzles.Models.Messages

/-!
# The function Φ is fit for Merkle's protocol

With the parameters of `Hypergraph.protocol`, the function is nearly injective and the lists are long enough for the
birthday paradox. If a table has `n ^ a` positions and at most `n ^ (2 a)` hyperedges, then an index and a list both
cost `n ^ (a + o(1))`.
-/

noncomputable section
namespace MerklePuzzles
open Filter

variable [Scale] {J P : ℕ → Type} {C : Type}
  [∀ N, AddCommGroup (J N)] [∀ N, Fintype (J N)] [∀ N, Numbered (J N)] [∀ N, AddCommGroup (P N)] [∀ N, Fintype (P N)]
  [Fintype C] [Inhabited C] (H : ∀ N, Hypergraph (J N) C (P N)) (q : ℕ → ℕ) [∀ N, Fact (q N).Prime]

/-! ## The parameters -/

variable (J) in
/-- Each party draws about `√X` of the `X` hyperedges. -/
def listLength (N : ℕ) : ℕ := approxSqrt (count (J N))

variable (J) in
/-- The function has a little more than `λ² X` possible values. -/
def valueLength (N : ℕ) : ℕ := digitCount (q N) (repetitions N ^ 2 * count (J N))

instance (N : ℕ) : NeZero (listLength J N) := inferInstanceAs (NeZero (approxSqrt _))

instance (N : ℕ) : NeZero (valueLength J q N) := inferInstanceAs (NeZero (digitCount ..))

/-- The function `Φ` with these parameters. -/
abbrev publicFunction (N : ℕ) := (H N).Φ (ZMod (q N)) (repetitions N) (valueLength J q N)

/-- Lemma 10.2 gives the hypotheses of Corollary 9.5. -/
theorem suitable : Suitable (publicFunction H q) (listLength J) where
  injective := .of_forall fun N => (H N).almostInjective <| by
    have : (0 : ℝ) < repetitions N := Nat.cast_pos.2 (repetitions_pos N)
    rw [natCard_eq_count, ZMod.card, one_div, le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast (lt_pow_digitCount (Fact.out : (q N).Prime).two_le _).le
  long := .of_forall fun N => by
    have := approxSqrt_bounds (number (0 : J N)).pos
    rw [card_eq_count, listLength]
    omega
  short := .of_forall fun N => by
    have := approxSqrt_bounds (number (0 : J N)).pos
    rw [card_eq_count, listLength]
    omega

/-! ## The costs -/

variable [∀ N, Stored (J N)] [∀ N, Written (J N)] [∀ N, Stored (P N)] [∀ N, Numbered (P N)] [Stored C] [Numbered C]

/-- In the model at hand, one can compute with the hypergraph and the field. -/
structure Hypergraph.Computable [Model] : Prop where
  hyperedges : Index J := by infer_instance
  places : Index P := by infer_instance
  classes : Index fun _ => C := by infer_instance
  field : Param q := by infer_instance
  short : Sized J 0 := by exact .infer
  written : Readable J 0 := by exact .infer
  isLocal : Hypergraph.IsLocal H

/-- The tables of `H` have `n ^ a` positions and `n ^ j` hyperedges, with `j ≤ 2 a`, and are easy to compute with. -/
structure Affordable (a j : ℝ) : Prop where
  positions : Count P a
  hyperedges : Count J j
  birthday : j ≤ 2 * a
  field : Small q
  computable : ∀ _ : Model, Hypergraph.Computable H q

/-- All that the bounds on the costs need. Taking this structure apart makes its fields known to instance search. -/
structure Ready [Model] (a j : ℝ) : Prop where
  nonneg : 0 ≤ a
  [positions : Count P a]
  [hyperedges : Count J j]
  [numberedHyperedges : Index J]
  [numberedPlaces : Index P]
  [numberedClasses : Index fun _ => C]
  [short : Sized J 0]
  [written : Readable J 0]
  [knownField : Param q]
  [smallField : Small q]
  [knownList : Param (listLength J)]
  [shortList : Grows (listLength J) a]
  [knownValue : Param (valueLength J q)]
  [smallValue : Small (valueLength J q)]
  [shortValue : Sized (fun N => Fin (valueLength J q N) → ZMod (q N)) 0]
  [values : Grows (fun N => q N ^ valueLength J q N) j]
  [index : Drawable (fun N => Table C (P N) (Entry (ZMod (q N)) (repetitions N) (valueLength J q N))) a]
  function : Local fun N (p : _ × J N) => publicFunction H q N p.1 p.2

variable {H q} in
set_option synthInstance.maxSize 2000 in
theorem Affordable.ready {a j : ℝ} (h : Affordable H q a j) (model : Model) : Ready H q a j := by
  obtain ⟨_, hyperedges, _, _, computable⟩ := h
  obtain ⟨_, _, _, _, _, _, isLocal⟩ := computable model
  have nonneg := Count.nonneg P
  have nonempty (N : ℕ) : 0 < count (J N) := (number (0 : J N)).pos
  have values : Grows (fun N => repetitions N ^ 2 * count (J N)) j := .infer
  have : Small (valueLength J q) := inferInstanceAs (Small fun N => digitCount (q N) _)
  have : Param (valueLength J q) := param_digitCount q _ fun N => (Fact.out : (q N).Prime).two_le
  exact {
    nonneg
    knownList := param_approxSqrt _ nonempty
    shortList := grows_approxSqrt hyperedges.grows.mono nonempty
    shortValue := .infer
    values := values.round_up q
    index := ⟨.unif⟩
    function := isLocal.function q repetitions _ }

end MerklePuzzles
