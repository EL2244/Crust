import CircuitBounds.Generators.FieldMultiplication
import CircuitBounds.Generators.GeometricSeries
import Shared.Algebra.Fields.Defs
import Shared.LinearAlgebra.Logb
/-!
# A small-bias generator of nearly linear size (Lemma 13.1)

The key is a pair `ν, μ` in a field whose elements have O(N) bits, and the output on `α` consists of `N` symbols of
`μ (1 + ν α + (ν α)² + ⋯)`. The series has about `N` terms, so it takes O(log N) multiplications of O(N log N log log N)
gates each.

The paper uses `μ / (ν + α)`, which is an infinite series of this kind and has small bias on all inputs together. The
finite series has small bias on any `N` inputs, which is all that the lower bound needs, and it can be computed in a
field with any modulus.
-/
noncomputable section
namespace CircuitBounds

/-- For a uniform key, every nonzero linear form in the outputs on at most `N` inputs is nearly uniform. -/
def HasSmallBias {Key : Type} [Fintype Key] [Nonempty Key] {n N p : ℕ} (G : Key → Input n → Fin N → ZMod p) : Prop :=
  ∀ (S : Finset (Input n)) (c : Input n → Fin N → ZMod p), S.card ≤ N → (∃ α ∈ S, c α ≠ 0) →
    ∀ v, |((unif Key).pr fun key => ∑ α ∈ S, c α ⬝ᵥ G key α = v) - 1 / p| ≤ 1 / p ^ N

namespace Generators
open Finset
variable {K L : Type} [Field K] [Field L] [Algebra K L] (pb : PowerBasis K L) {n m N l d cost : ℕ}

/-! ## The generator -/

def ofCoords (c : Fin m → K) : L := ∑ j, c j • pb.gen ^ j.val

theorem coord_ofCoords (fits : m ≤ pb.dim) (c : Fin m → K) (i : ℕ) :
    coord pb i (ofCoords pb c) = if lt : i < m then c ⟨i, lt⟩ else 0 := by
  simp only [ofCoords, map_sum, map_smul, fun j : Fin m => coord_pow pb (j.isLt.trans_le fits)]
  split
  next lt => exact (sum_eq_single ⟨i, lt⟩ (fun j _ ne => by rw [ite_eq_right fun e => ne (Fin.ext e.symm), smul_zero])
    (by simp)).trans (by simp)
  next => exact sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), smul_zero]

theorem ofCoords_injective (fits : m ≤ pb.dim) : Function.Injective (ofCoords pb (m := m)) :=
  fun c c' e => funext fun j => by simpa [coord_ofCoords pb fits] using congrArg (coord pb j) e

/-- An input is the field element whose first coordinates are its bits. -/
def point (α : Input n) : L := ofCoords pb fun j => if α j then 1 else 0

theorem point_injective (fits : n ≤ pb.dim) : Function.Injective (point pb (n := n)) :=
  fun α β e => funext fun j => by
    have bit : (if α j then (1 : K) else 0) = if β j then 1 else 0 := congrFun (ofCoords_injective pb fits e) j
    revert bit
    cases α j <;> cases β j <;> simp

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (π : K →ₗ[ZMod p] ZMod p)

/-- The output takes one symbol from each of the first `N` dual coordinates of the series. -/
def generator (n N l : ℕ) (key : L × L) (α : Input n) (j : Fin N) : ZMod p :=
  π (dual pb (key.2 * ∑ r ∈ range (2 ^ l), (key.1 * point pb α) ^ r) j)

/-! ## Its bias -/

/-- A linear form in the dual coordinates of `z` is the top coordinate of a multiple of `z`. -/
theorem test_eq (c : Fin N → ZMod p) (z : L) :
    (c ⬝ᵥ fun j => π (dual pb z j)) =
      π (coord pb (pb.dim - 1) (z * ofCoords pb fun j => algebraMap (ZMod p) K (c j))) := by
  simp only [ofCoords, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]
  rfl

theorem generator_hasSmallBias [Fintype L] (onto : Function.Surjective π) (pos : 0 < pb.dim) (inputs : n ≤ N)
    (fits : N ≤ pb.dim) (long : N ≤ 2 ^ l) (large : 2 ^ l * p ^ N ≤ Fintype.card L) :
    HasSmallBias (generator pb π n N l) := by
  intro S c few ⟨α, mem, nonzero⟩ v
  let τ : L →+ ZMod p := AddMonoidHom.mk' (fun z => π (coord pb (pb.dim - 1) z)) (by simp)
  let weight (α : Input n) := ofCoords pb fun j => algebraMap (ZMod p) K (c α j)
  have τ_onto : Function.Surjective τ := onto.forall.2 fun k =>
    ⟨k • pb.gen ^ (pb.dim - 1), congrArg π (by rw [map_smul, coord_pow pb (by omega)]; simp)⟩
  have weight_ne : weight α ≠ 0 := fun zero => nonzero <| funext fun j => (algebraMap (ZMod p) K).injective <| by
    simpa [weight, coord_ofCoords pb fits] using congrArg (coord pb j) zero
  have bias := geometric_bias_le (c := weight) τ τ_onto (point_injective pb (inputs.trans fits)) (few.trans long)
    ⟨α, mem, weight_ne⟩ v
  have test (key : L × L) : ∑ α ∈ S, c α ⬝ᵥ generator pb π n N l key α =
      τ (key.2 * ∑ α ∈ S, weight α * ∑ r ∈ range (2 ^ l), (key.1 * point pb α) ^ r) := by
    rw [mul_sum, map_sum]
    exact sum_congr rfl fun α _ => (test_eq pb π _ _).trans (congrArg τ (by rw [mul_assoc, mul_comm (weight α)]))
  rw [ZMod.card] at bias
  simp only [test]
  have := (Fact.out : p.Prime).pos
  refine le_trans bias ((div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity)).2 ?_)
  rw [one_mul]
  exact_mod_cast large

/-! ## Its circuit -/

/-- The circuit starts from the coordinates of `α`, `ν` and `μ`. -/
def source (n : ℕ) : Option Bool × Fin pb.dim → (L × L) × Input n → K
  | (none, i) => fun ω => coord pb i (point pb ω.2)
  | (some b, i) => fun ω => coord pb i (cond b ω.1.1 ω.1.2)

theorem source_isSource (fits : n ≤ pb.dim) : ∀ i, IsSource (source pb n i)
  | (some b, i) => .inl ⟨fun key => coord pb i (cond b key.1 key.2), fun _ => rfl⟩
  | (none, i) => by
    by_cases lt : i.val < n
    · exact .inr ⟨⟨i, lt⟩, fun b => if b then 1 else 0, fun _ => (coord_ofCoords pb fits _ _).trans (dite_eq_left lt)⟩
    · exact .inl ⟨fun _ => 0, fun _ => (coord_ofCoords pb fits _ _).trans (dite_eq_right lt)⟩

theorem build_generator (fast : MultipliesHankel K d pb.dim cost) (fanIn : 2 ≤ d) (fits : N ≤ pb.dim) :
    Builds (Gate d) (Set.range (source pb n)) (4 * cost + (l * (8 * cost + pb.dim) + (cost + N)))
      (Set.range fun j ω => algebraMap (ZMod p) K (generator pb π n N l ω.1 ω.2 j)) := by
  have hα : coords pb (fun ω : (L × L) × Input n => point pb ω.2) ⊆ Set.range (source pb n) :=
    Set.range_subset_iff.2 fun i => ⟨(none, i), by simp only [source]⟩
  have hkey (b : Bool) : coords pb (fun ω : (L × L) × Input n => cond b ω.1.1 ω.1.2) ⊆ Set.range (source pb n) :=
    Set.range_subset_iff.2 fun i => ⟨(some b, i), by simp only [source]⟩
  refine (fast.mul (hkey true) hα).bind fun _ old ratio => ?_
  refine (fast.geometric fanIn ((hkey false).trans old) ratio l).bind fun _ _ series => ?_
  refine (fast.to_duals series).bind fun _ _ symbols => ?_
  refine (Builds.range (a := 1) fun j : Fin N => ?_).le (by simp)
  have symbol := Reads.entry symbols (j.isLt.trans_le fits)
  refine (symbol.map (fun k => algebraMap (ZMod p) K (π k)) fun _ => ?_).build (by omega)
  simp only [generator, Bool.cond_true, Bool.cond_false]

/-! ## The parameters -/

variable (K) in
theorem exists_field [Finite K] (ne : m ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra K L) (pb : PowerBasis K L), pb.dim = m :=
  ⟨FiniteField.ExtensionOfDegree K m, inferInstance, inferInstance, inferInstance, Field.powerBasisOfFiniteOfSeparable K _,
    (PowerBasis.finrank _).symm.trans (FiniteField.finrank_extensionOfDegree K ne)⟩

/-- The generator over a field `K` with at least `p²` elements and a primitive `q`th root of unity. The numbers
`l` and `h` stand for `log N` and `log log N`. -/
theorem exists_generator [Fintype K] (onto : Function.Surjective π) (large : p ^ 2 ≤ Fintype.card K) {q : ℕ} {ζ : K}
    (radix : 3 ≤ q) (root : IsPrimitiveRoot ζ q) :
    ∃ C : ℕ, ∀ n N l h : ℕ, n ≤ N → N ≤ 2 ^ l → 0 < l → l ≤ N → l ≤ 2 ^ h →
      ∃ (Key : Type) (_ : Fintype Key) (_ : Nonempty Key) (G : Key → Input n → Fin N → ZMod p), HasSmallBias G ∧
        HasSeededCircuit (Set.range fun (o : Fin N × ZMod p) key α => decide (G key α o.1 = o.2))
          (C * N * (l * 2 ^ h * (h + 1))) := by
  classical
  obtain ⟨C, boolean⟩ := exists_boolean_overhead K (2 * q)
  refine ⟨C * 18 * 21 * q, fun n N l h inputs long pos short levels => ?_⟩
  -- The degree of the field is the least power of q that reaches N.
  obtain ⟨k, few, fits, tight⟩ : ∃ k ≤ l, N ≤ q ^ k ∧ q ^ k ≤ q * N :=
    ⟨Nat.clog q N, Nat.clog_le_of_le_pow (long.trans (Nat.pow_le_pow_left (by omega) l)), Nat.le_pow_clog (by omega) N,
      (Nat.pow_clog_lt_mul (by omega) (by omega)).le⟩
  obtain ⟨L, _, _, _, pb, degree⟩ := exists_field K (m := q ^ k) (by omega)
  have fast := multipliesHankel radix root (few.trans levels)
  rw [← degree] at fast fits tight
  refine ⟨L × L, inferInstance, inferInstance, generator pb π n N l,
    generator_hasSmallBias pb π onto (by omega) inputs fits long ?_, ?_⟩
  · rw [Module.card_eq_pow_finrank (K := K) (V := L), pb.finrank]
    have two := (Fact.out : p.Prime).two_le
    calc 2 ^ l * p ^ N ≤ p ^ N * p ^ N :=
          Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right two_pos short).trans (Nat.pow_le_pow_left two N))
      _ = (p ^ 2) ^ N := by ring
      _ ≤ _ := (Nat.pow_le_pow_left large N).trans (Nat.pow_le_pow_right Fintype.card_pos fits)
  refine (boolean (source_isSource pb (inputs.trans fits))
    (build_generator (l := l) pb π fast (by omega) fits)).mono subset_rfl ?_ ?_
  · have linear : pb.dim ≤ 21 * pb.dim * 2 ^ h * (h + 1) := by
      linarith [Nat.le_mul_of_pos_right pb.dim (show 0 < 21 * 2 ^ h * (h + 1) by positivity)]
    calc _ ≤ C * (18 * l * (21 * pb.dim * 2 ^ h * (h + 1))) := Nat.mul_le_mul_left C <| by
          generalize 21 * pb.dim * 2 ^ h * (h + 1) = cost at linear ⊢
          simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
          linarith [Nat.mul_le_mul_left l linear, Nat.le_mul_of_pos_left cost pos]
      _ ≤ C * (18 * l * (21 * (q * N) * 2 ^ h * (h + 1))) := by gcongr
      _ = _ := by ring
  · rintro _ ⟨⟨j, v⟩, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, algebraMap _ K v, by simp only [(algebraMap (ZMod p) K).injective.eq_iff]⟩

/-- The two logarithms, rounded up. -/
theorem exists_logs (large : 4 ≤ N) :
    ∃ l h : ℕ, N ≤ 2 ^ l ∧ 0 < l ∧ l ≤ N ∧ l ≤ 2 ^ h ∧ (l * 2 ^ h * (h + 1) : ℝ) ≤ 32 * Λ N := by
  let l := Nat.log 2 N + 1
  refine ⟨l, Nat.log 2 l + 1, (Nat.lt_pow_succ_log_self one_lt_two N).le, Nat.succ_pos _,
    Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega)), (Nat.lt_pow_succ_log_self one_lt_two l).le, ?_⟩
  have two : (2 : ℕ) ≤ Real.logb 2 N := (Real.le_logb_iff_pow_le one_lt_two (by positivity)).2 (by exact_mod_cast large)
  push_cast at two
  have one := Real.one_le_logb one_lt_two two
  have first : (l : ℝ) ≤ 2 * Real.logb 2 N := by
    simp only [l, Nat.cast_succ]
    linarith [Real.natLog_two_le_logb N]
  have power : (2 : ℝ) ^ Nat.log 2 l ≤ l := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have second := (Real.natLog_two_le_logb l).trans
    (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (Nat.succ_pos _)) first)
  rw [Real.logb_mul two_ne_zero (by linarith), Real.logb_two_two] at second
  calc _ ≤ 2 * Real.logb 2 N * (4 * Real.logb 2 N) * (4 * Real.logb 2 (Real.logb 2 N)) := by
        gcongr ?_ * ?_ * ?_
        · rw [pow_succ]; linarith
        · push_cast; linarith
    _ = 32 * Λ N := by rw [Λ]; ring

end Generators

open Generators in
/-- **Lemma 13.1.** A symbol is given by `p` wires, one for each of its values. -/
theorem exists_small_bias (p : ℕ) [Fact p.Prime] : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, n ≤ N → 4 ≤ N →
    ∃ (Key : Type) (_ : Fintype Key) (_ : Nonempty Key) (G : Key → Input n → Fin N → ZMod p) (size : ℕ),
      HasSmallBias G ∧ size ≤ C * N * Λ N ∧
      HasSeededCircuit (Set.range fun (o : Fin N × ZMod p) key α => decide (G key α o.1 = o.2)) size := by
  -- The field with p² elements has a root of unity of order p² - 1 ≥ 3.
  have card := GaloisField.fintype_card p 2 two_ne_zero
  have four := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
  obtain ⟨ζ, root⟩ := FiniteField.exists_isPrimitiveRoot (K := GaloisField p 2) dvd_rfl
  let basis := Module.finBasisOfFinrankEq (ZMod p) _ (GaloisField.finrank p two_ne_zero)
  obtain ⟨C, generator⟩ := exists_generator (basis.coord 0) (fun v => ⟨v • basis 0, by simp⟩) card.ge (by omega) root
  refine ⟨32 * (C + 1), by positivity, fun n N inputs large => ?_⟩
  obtain ⟨l, h, long, pos, short, levels, logs⟩ := exists_logs large
  obtain ⟨Key, finite, nonempty, G, bias, circuit⟩ := generator n N l h inputs long pos short levels
  refine ⟨Key, finite, nonempty, G, _, bias, ?_, circuit⟩
  push_cast
  calc _ ≤ (C + 1) * N * (32 * Λ N) := by gcongr ?_ * _ * ?_; linarith
    _ = _ := by ring

end CircuitBounds
