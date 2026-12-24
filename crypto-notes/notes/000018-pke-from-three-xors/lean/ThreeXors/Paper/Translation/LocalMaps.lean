import ThreeXors.Paper.Translation.Attackers
import ThreeXors.Paper.Translation.Levels
import Bridges.ThreeXors.Circuits
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.Growth
import Shared.Probability.Part

/-! # Local generators in the form that the proof uses

The proof wants the positions as indicator vectors, and its quantum part wants a short public index. A small circuit
reads only a few bits of the index, and the others can be dropped. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography Shared

/-! ## A small circuit reads few bits -/

section Reading
variable {p s : ℕ}

/-- The gates read at most 2s input bits between them, and any other wire is one more input bit. -/
theorem exists_read_by_gates {W : Set (Str p → F2)} (h : AddGates (inputs (Str p)) s W) :
    ∃ T : Finset (Fin p), T.card ≤ 2 * s ∧ ∀ w ∈ W, ∃ U : Finset (Fin p), U.card ≤ 1 ∧ DependsOn w ↑(T ∪ U) := by
  induction h with
  | start =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨{i.1}, le_rfl, fun x y same => same i.1 (by simp)⟩, ⟨∅, Nat.zero_le _, fun _ _ _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨T, few, reads⟩ := ih
    obtain ⟨A, one, left⟩ := reads _ ha
    obtain ⟨B, one', right⟩ := reads _ hb
    refine ⟨T ∪ A ∪ B, by grind [Finset.card_union_le], ?_⟩
    rintro w (rfl | hw)
    · exact ⟨∅, Nat.zero_le _, fun x y same => congrArg₂ op (left (by grind)) (right (by grind))⟩
    · exact (reads w hw).imp fun U hU => ⟨hU.1, hU.2.mono (by grind)⟩

theorem exists_read {Y : Type} [Complexity.Bits Y] [Faithful Y] {f : Str p → Y} (h : HasCirc f s) :
    ∃ q ≤ 2 * s + len Y, ∃ read : Fin q → Fin p, read.Injective ∧ ∀ w, f (Function.extend read (w ∘ read) 0) = f w := by
  obtain ⟨gates, small, W, circuit, wires⟩ := h
  obtain ⟨T, few, reads⟩ := exists_read_by_gates circuit
  choose U one depends using fun j => reads _ (wires j)
  let R := T ∪ Finset.univ.biUnion U
  have outputs : (Finset.univ.biUnion U).card ≤ len Y := by
    simpa [card_idx] using Finset.card_biUnion_le_card_mul .univ U 1 fun j _ => one j
  refine ⟨R.card, (Finset.card_union_le ..).trans (by omega), _, (R.orderEmbOfFin rfl).injective, fun w =>
    Faithful.inj (funext fun j => depends j fun i hi => ?_)⟩
  obtain ⟨a, rfl⟩ : i ∈ Set.range (R.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    grind
  exact (R.orderEmbOfFin rfl).injective.extend_apply ..

end Reading

/-! ## The index map -/

/-- The positions and the predicates, as two maps. -/
def toLocalMaps {k p n m : ℕ} (F : Str p → LocalMap k n m) : InFull.LocalMaps k p n m :=
  ⟨fun w i => (F w i).1, fun w i => (F w i).2⟩

theorem len_fin_le (n : ℕ) : len (Fin n) ≤ n := by
  rw [len_fin]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem len_localMap_le (k n m : ℕ) : len (LocalMap k n m) ≤ m * (k * n + 2 ^ k) := by
  simp only [len_fun, len_prod, len_F2, Fintype.card_fin, Fintype.card_fun, ZMod.card, mul_one]
  gcongr
  exact len_fin_le n

theorem hasCircuit_indexMap {k p n m s : ℕ} {F : Str p → LocalMap k n m} (h : HasCirc F s) :
    HasCircuit (toLocalMaps F).indexMap (m * (k * n + 2 ^ k) * (n + s)) := by
  let indexMap : Str p → Fin m × (Fin k × Fin n ⊕ Str k) → F2 := (toLocalMaps F).indexMap
  have each : ∀ q, HasCirc (indexMap · q) (n + s)
    | (i, .inl (a, x)) => ((hasCirc_eq_const x).mono (len_fin_le n)).comp (((IsProj.apply a).comp (IsProj.apply i).fst).comp_circ h)
    | (i, .inr z) => (((IsProj.apply z).comp (IsProj.apply i).snd).comp_circ h).mono (by omega)
  exact (Bridges.hasCircuit_iff indexMap).2 ((HasCirc.pi_const each).mono (by simp))

/-! ## Generators -/

/-- `V.LocalGeneratorsExist` for a given c, with a short index and an index map that writes indicator vectors. -/
theorem exists_short_index {V : Attackers} (natural : V.IsNatural) (k d c : ℕ) : ∃ c', ∀ {ε allowed},
    (AtPowersOfTwo (Above allowed) fun n _ S =>
      ∃ (p : ℕ) (F : Str p → LocalMap k n (outputs d n)), HasCirc F (n ^ c) ∧ V.Pseudorandom (fun w => (F w).run) S ε) →
    ∃ N, ∀ u ≥ N, ∃ p ≤ 2 ^ (c' * u), ∃ F : InFull.LocalMaps k p (2 ^ u) (2 ^ (u + u / d)),
      HasCircuit F.indexMap (2 ^ (c' * u)) ∧ ∀ j, allowed u j → V.Pseudorandom (K := Str p) F.run (2 ^ j) ε := by
  obtain ⟨c', bound⟩ := PolyBounded.exists_le_pow
    (f := fun n => 2 * n ^ c + n ^ 2 * (k * n + 2 ^ k) + n ^ 2 * (k * n + 2 ^ k) * (n + n ^ c)) (by fun_prop)
  refine ⟨c', fun h => eventually_atTop.1 ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with u ⟨S, _, generator, above⟩ pos
  obtain ⟨p, F, circuit, secure⟩ := generator u rfl
  obtain ⟨q, few, read, distinct, same⟩ := exists_read circuit
  have bound := bound (2 ^ u) (Nat.le_self_pow (by omega) 2)
  have width := Nat.mul_le_mul_right (k * 2 ^ u + 2 ^ k) (outputs_le_sq d u)
  have size := Nat.mul_le_mul_right (2 ^ u + (2 ^ u) ^ c) width
  have length := len_localMap_le k (2 ^ u) (outputs d (2 ^ u))
  obtain ⟨s, small, computes⟩ := hasCircuit_indexMap (circuit.comp_proj (IsProj.extend read .id (.const 0)))
  rw [← outputs_two_pow, pow_mul']
  exact ⟨q, by omega, _, ⟨s, by omega, computes⟩, fun j allowed =>
    secure.reindex natural (by fun_prop) (law_restrict distinct) (fun w => congrArg LocalMap.run (same w)) (above j allowed)⟩

end ThreeXors.Paper
