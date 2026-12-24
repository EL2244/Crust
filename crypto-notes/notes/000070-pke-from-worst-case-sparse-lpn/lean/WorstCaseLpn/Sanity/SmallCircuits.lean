import WorstCaseLpn.Definitions
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic

/-! # Very small circuits fail

At any noise rate, circuits with fewer than about `N / 2` gates fail. Such a circuit reads fewer than `N` right sides, and some
matrix gives each of them an unknown of its own. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

variable {N m k S : ℕ} {μ : ℝ}

/-- A circuit with `S` gates reads at most `2 S + 1` bits. -/
theorem reads_few {X : Type} [Bits X] {g : X → F2} (small : HasCirc g S) :
    ∃ read : List (Idx X), read.length ≤ 2 * S + 1 ∧ ∀ x y, (∀ i ∈ read, bit i x = bit i y) → g x = g y := by
  obtain ⟨n, le, wires, gates, output⟩ := hasCirc_F2.1 small
  -- The gates together read `2 n` bits, and a wire that is not a gate reads one.
  suffices ∃ read : List (Idx X), read.length ≤ 2 * n ∧ ∀ w ∈ wires, ∃ own : List (Idx X), own.length ≤ 1 ∧
      ∀ x y, (∀ i ∈ own ++ read, bit i x = bit i y) → w x = w y by
    obtain ⟨read, short, all⟩ := this
    obtain ⟨own, one, determined⟩ := all g output
    exact ⟨own ++ read, by rw [List.length_append]; omega, determined⟩
  clear le output
  induction gates with
  | start =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨[i], le_rfl, fun x y same => same i (by simp)⟩, ⟨[], Nat.zero_le _, fun _ _ _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨read, short, all⟩ := ih
    obtain ⟨a, _, left⟩ := all _ ha
    obtain ⟨b, _, right⟩ := all _ hb
    refine ⟨a ++ (b ++ read), by simp only [List.length_append]; omega, ?_⟩
    simp only [List.forall_mem_append] at all left right ⊢
    rintro w (rfl | old)
    · exact ⟨[], Nat.zero_le _, fun x y ⟨_, ha, hb, rest⟩ => congrArg₂ op (left x y ⟨ha, rest⟩) (right x y ⟨hb, rest⟩)⟩
    · obtain ⟨own, one, determined⟩ := all w old
      exact ⟨own, one, fun x y ⟨same, _, _, rest⟩ => determined x y ⟨same, rest⟩⟩

theorem small_circuits_fail {D : Test N m (k + 1)} (circuit : HasRandomCirc D S) (small : 2 * S + 1 < N) :
    ¬IsWorstCaseDistinguisher μ D := fun solves => by
  obtain ⟨r, -, g, circuit, computes⟩ := circuit
  obtain ⟨read, short, determined⟩ := reads_few circuit
  let side (i : Fin m) : Idx ((Tuples N m (k + 1) × Str m) × Str r) := Sum.inl (Sum.inr ⟨i, ()⟩)
  have place (i : Fin m) : ∃ v : Fin N, side i ∈ read → read[v.val]? = some (side i) := by
    by_cases mem : side i ∈ read
    · obtain ⟨v, lt, found⟩ := List.getElem_of_mem mem
      exact ⟨⟨v, by omega⟩, fun _ => (List.getElem?_eq_getElem lt).trans (congrArg some found)⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h mem⟩
  choose own found using place
  -- The other terms of each row are a spare unknown, which is set to 0.
  let spare : Fin N := ⟨read.length, by omega⟩
  let A : Tuples N m (k + 1) := fun i => Fin.cons (own i) fun _ => spare
  have accepts_all (y : Str m) : 3 / 4 ≤ (bernoulliBits (Fin m) μ).ex fun e => (D (A, y + e)).pr (· = 1) := by
    let x : Str N := fun v => (read[v.val]?.map fun i => bit i ((A, y), (0 : Str r))).getD 0
    have same (e : Str m) : D (A, fun i => ∑ j, x (A i j) + e i) = D (A, y + e) := by
      rw [computes, computes]
      refine congrArg law (funext fun coins => determined _ _ ?_)
      rintro ((i | ⟨i, ⟨⟩⟩) | i) mem
      · rfl
      · have first : x (own i) = y i :=
          congrArg (fun o => (Option.map (fun i => bit i ((A, y), (0 : Str r))) o).getD 0) (found i mem)
        have rest : x spare = 0 := by simp [x, spare]
        change ∑ j, x (A i j) + e i = y i + e i
        simp only [Fin.sum_univ_succ, A, Fin.cons_zero, Fin.cons_succ, first, rest, Finset.sum_const_zero, add_zero]
      · rfl
    exact ((solves A).2 x).trans_eq ((bernoulliBits (Fin m) μ).ex_congr fun e => congrArg (Law.pr · (· = 1)) (same e))
  have uniform (e : Str m) : ((unif (Str m)).ex fun y => (D (A, y + e)).pr (· = 1)) = acceptance D A (unif _) :=
    congrArg (acceptance D A) (law_add_right e)
  have accepts := (unif (Str m)).const_le_ex accepts_all
  rw [Law.ex_comm] at accepts
  simp only [uniform, Law.ex_const] at accepts
  linarith [(solves A).1]

open Matrix in
/-- The same for matrices with a fixed number of ones in each row. -/
theorem small_circuits_fail_on_matrices {P : SparseLPN} (terms : P.k = k + 1) (small : 2 * S + 1 + k ≤ N) :
    P.HardOnMatrices N S := by
  rintro ⟨D, ⟨r, -, g, circuit, computes⟩, solves⟩
  let m := ⌊(N : ℝ) ^ P.σ⌋₊
  obtain ⟨read, short, determined⟩ := reads_few circuit
  let side (i : Fin m) : Idx ((Matrix (Fin m) (Fin N) F2 × Str m) × Str r) := Sum.inl (Sum.inr ⟨i, ()⟩)
  have place (i : Fin m) : ∃ v : Fin N, v.val < 2 * S + 1 ∧ (side i ∈ read → read[v.val]? = some (side i)) := by
    by_cases mem : side i ∈ read
    · obtain ⟨v, lt, found⟩ := List.getElem_of_mem mem
      exact ⟨⟨v, by omega⟩, lt.trans_le short, fun _ => (List.getElem?_eq_getElem lt).trans (congrArg some found)⟩
    · exact ⟨⟨0, by omega⟩, Nat.succ_pos _, fun h => absurd h mem⟩
  choose own early found using place
  -- The other ones of each row are at `k` spare unknowns, which are set to 0.
  let spare : Fin k ↪ Fin N := ⟨fun j => ⟨2 * S + 1 + j, by omega⟩, fun _ _ same => Fin.ext (by simpa using same)⟩
  have new (i : Fin m) : own i ∉ Finset.univ.map spare := fun mem => by
    obtain ⟨j, -, same⟩ := Finset.mem_map.1 mem
    have : 2 * S + 1 + j = own i := congrArg Fin.val same
    have := early i
    omega
  let A : Matrix (Fin m) (Fin N) F2 := .of fun i v => if v ∈ (Finset.univ.map spare).cons (own i) (new i) then 1 else 0
  obtain ⟨rejects, accepts⟩ := solves A fun i => by
    refine Eq.trans (congrArg Finset.card (?_ : _ = (Finset.univ.map spare).cons (own i) (new i)))
      (by rw [Finset.card_cons, Finset.card_map, Finset.card_fin, terms])
    ext v
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  have accepts_all (y : Str m) : 3 / 4 ≤ (bernoulliBits (Fin m) (P.rate N)).ex fun e => (D (A, y + e)).pr (· = 1) := by
    let x : Str N := fun v => (read[v.val]?.map fun i => bit i ((A, y), (0 : Str r))).getD 0
    have same (e : Str m) : D (A, A *ᵥ x + e) = D (A, y + e) := by
      rw [computes, computes]
      refine congrArg law (funext fun coins => determined _ _ ?_)
      rintro ((i | ⟨i, ⟨⟩⟩) | i) mem
      · rfl
      · have first : x (own i) = y i :=
          congrArg (fun o => (Option.map (fun i => bit i ((A, y), (0 : Str r))) o).getD 0) (found i mem)
        have rest (j : Fin k) : x (spare j) = 0 := by
          have : read[(spare j).val]? = none := List.getElem?_eq_none (short.trans (Nat.le_add_right _ j))
          simp only [x, this, Option.map_none, Option.getD_none]
        change (∑ v, A i v * x v) + e i = y i + e i
        simp only [A, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_cons, Finset.sum_map,
          first, rest, Finset.sum_const_zero, add_zero]
      · rfl
    exact (accepts x).trans_eq ((bernoulliBits (Fin m) (P.rate N)).ex_congr fun e => congrArg (Law.pr · (· = 1)) (same e))
  have uniform (e : Str m) : ((unif (Str m)).ex fun y => (D (A, y + e)).pr (· = 1)) = ((unif _).bind fun y => D (A, y)).pr (· = 1) :=
    congrArg (fun Y : Law (Str m) => (Y.bind fun y => D (A, y)).pr (· = 1)) (law_add_right e)
  have accepts := (unif (Str m)).const_le_ex accepts_all
  rw [Law.ex_comm] at accepts
  simp only [uniform, Law.ex_const] at accepts
  linarith

end WorstCaseLpn
