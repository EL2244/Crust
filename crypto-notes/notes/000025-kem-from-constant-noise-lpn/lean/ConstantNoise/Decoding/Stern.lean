import ConstantNoise.Decoding.Arrays
import ConstantNoise.Decoding.Collision

/-!
# One iteration of information-set decoding

An iteration looks for a solution that consists of any rows of a set T and of one row from each of four lists. Modulo
the span of T, the first two of the four rows and the sum y must add up to the same as the other two, so the two
lists of pairs have a common key.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] {N M : ℕ}

/-- The residue of `z` modulo the rows `T` of `H`. -/
def modulo (H : Fin N → Str M) (T : ι → Fin N) (z : Str M) : Str M :=
  residue (fun i => H (T i)) (pseudoInverse fun i => H (T i)) z

/-- For each row of the list `u` and each of the list `v`, the residue of their sum plus `y`, and their indices. -/
def pairList (H : Fin N → Str M) (T : ι → Fin N) (y : Str M) (u : τ → Fin N) (v : κ → Fin N) :
    τ × κ → Str M × Fin N × Fin N :=
  fun p => (modulo H T (y + H (u p.1)) + modulo H T (H (v p.2)), u p.1, v p.2)

/-- The indices of four rows. -/
abbrev Four (N : ℕ) : Type := (Fin N × Fin N) × Fin N × Fin N

/-- The vector that marks them. -/
def Four.vector (q : Four N) : Str N := Pi.single q.1.1 1 + Pi.single q.1.2 1 + (Pi.single q.2.1 1 + Pi.single q.2.2 1)

/-- The four rows together with some rows of `T`. -/
def solutionWith (T : ι → Fin N) (q : Four N) (some : ι → F2) : Str N := q.vector + combine some fun i => Pi.single (T i) 1

/-- Given the four rows, elimination finds the others. -/
def completed (H : Fin N → Str M) (T : ι → Fin N) (y : Str M) (q : Four N) : Str N :=
  solutionWith T q (combine (y + combine q.vector H) (pseudoInverse fun i => H (T i)))

omit [DecidableEq ι] in
theorem solutionWith_combine (T : ι → Fin N) (q : Four N) (some : ι → F2) (H : Fin N → Str M) :
    combine (solutionWith T q some) H = combine q.vector H + combine some fun i => H (T i) := by
  simp only [solutionWith, add_combine, combine_combine, single_combine]

/-- Two pairs have the same key exactly if their four rows can be completed to a solution. -/
theorem keys_eq_iff (H : Fin N → Str M) (T : ι → Fin N) (y : Str M) (q : Four N) :
    modulo H T (y + H q.1.1) + modulo H T (H q.1.2) = modulo H T (0 + H q.2.1) + modulo H T (H q.2.2) ↔
      combine (completed H T y q) H = y := by
  have sum : y + H q.1.1 + H q.1.2 + (0 + H q.2.1 + H q.2.2) = y + combine q.vector H := by
    simp only [Four.vector, add_combine, single_combine]; abel
  rw [← LinearBits.add_eq_zero, eq_comm (b := y), ← LinearBits.add_eq_zero (x := y), completed, solutionWith_combine]
  simp only [modulo, ← residue_add]
  rw [sum, residue, add_assoc]

theorem completed_solves {H : Fin N → Str M} {T : ι → Fin N} {y : Str M} {q : Four N} {some : ι → F2}
    (h : combine (solutionWith T q some) H = y) : combine (completed H T y q) H = y := by
  rw [← h, completed, solutionWith_combine, solutionWith_combine, LinearBits.add_add_cancel_middle, combine_pseudoInverse]

/-! ## An iteration -/

/-- The set T and the four lists. -/
abbrev Lists (ι τ κ : Type) (N : ℕ) : Type := (ι → Fin N) × (τ → Fin N) × (Fin 3 → κ → Fin N)

/-- One row from each list. -/
def Lists.four (l : Lists ι τ κ N) (j : (τ × κ) × κ × κ) : Four N :=
  ((l.2.1 j.1.1, l.2.2 0 j.1.2), l.2.2 1 j.2.1, l.2.2 2 j.2.2)

/-- The vectors among which an iteration searches. -/
def Lists.vector (l : Lists ι τ κ N) (p : ((τ × κ) × κ × κ) × (ι → F2)) : Str N := solutionWith l.1 (l.four p.1) p.2

/-- An iteration, if `find` looks for a common key in two lists. -/
def iteration (find : (τ × κ → Str M × Fin N × Fin N) × (κ × κ → Str M × Fin N × Fin N) → Four N) (H : Fin N → Str M)
    (y : Str M) (l : Lists ι τ κ N) : Str N :=
  completed H l.1 y (find (pairList H l.1 y l.2.1 (l.2.2 0), pairList H l.1 0 (l.2.2 1) (l.2.2 2)))

/-- **An iteration** finds a solution among its vectors if there is one. -/
theorem iteration_solves {find : (τ × κ → Str M × Fin N × Fin N) × (κ × κ → Str M × Fin N × Fin N) → Four N}
    (finds : FindsCollision find) {H : Fin N → Str M} {y : Str M} {l : Lists ι τ κ N} (h : ∃ p, combine (l.vector p) H = y) :
    ∃ p, iteration find H y l = l.vector p ∧ combine (l.vector p) H = y := by
  obtain ⟨p, solves⟩ := h
  obtain ⟨i, j, same, found⟩ := finds (pairList H l.1 y l.2.1 (l.2.2 0)) (pairList H l.1 0 (l.2.2 1) (l.2.2 2))
    ⟨p.1.1, p.1.2, (keys_eq_iff H l.1 y (l.four p.1)).2 (completed_solves (some := p.2) solves)⟩
  refine ⟨((i, j), combine (y + combine (l.four (i, j)).vector H) (pseudoInverse fun i => H (l.1 i))), ?_, ?_⟩
  · rw [iteration, found]
    rfl
  · exact (keys_eq_iff H l.1 y (l.four (i, j))).1 same

/-! ## The cost -/

variable [Fintype τ] [Fintype κ] {α : Type} [Bits α]

theorem hasCirc_single (small : N ≤ 2 ^ 21) (i : α → Fin N) (hi : IsProj i := by is_proj) :
    HasCirc (fun a => (Pi.single (i a) 1 : Str N)) (N * 21) := by
  have entry (j : Fin N) : HasCirc (fun a => (Pi.single (i a) 1 : Str N) j) 21 :=
    (((hasCirc_eq_const j).comp_proj hi).congr fun a => by simp only [Pi.single_apply, eq_comm]).mono (len_fin_le small)
  simpa only [Fintype.card_fin] using HasCirc.pi_const entry

variable (hN : N = 1368000) (hM : M = 4520) (hι : Fintype.card ι = 4449)
include hN hM hι

theorem computes_basis : Computes (fun p : (Fin N → Str M) × (ι → Fin N) =>
    ((fun i => p.1 (p.2 i)), pseudoInverse fun i => p.1 (p.2 i))) (10 ^ 12) := by
  refine (((wires fun A : ι → Str M => A).prodMk hasCirc_pseudoInverse).computes.comp
    (computes_gather (n := N) (by omega) Prod.fst Prod.snd)).mono ?_
  simp only [len_bits, Fintype.card_fin, hN, hM, hι]
  norm_num

theorem computes_pairList (hκ : Fintype.card κ = 4128) :
    Computes (fun p : ((Fin N → Str M) × (ι → Fin N)) × Str M × (τ → Fin N) × (κ → Fin N) =>
      pairList p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) (Fintype.card τ * 10 ^ 8 + 136 * 10 ^ 10) := by
  let X := ((Fin N → Str M) × (ι → Fin N)) × Str M × (τ → Fin N) × (κ → Fin N)
  have fetched := ((computes_basis hN hM hι).comp_proj (g := fun p : X => p.1) (by is_proj)).prodMk
    ((computes_gather (by omega) (fun p : X => p.1.1) fun p : X => p.2.2.1).prodMk
      (computes_gather (by omega) (fun p : X => p.1.1) fun p : X => p.2.2.2))
  let Y := X × ((ι → Str M) × (Fin M → ι → F2)) × (τ → Str M) × (κ → Str M)
  have reduce : HasCirc (fun p : Y × Str M => residue p.1.2.1.1 p.1.2.1.2 p.2) _ :=
    hasCirc_residue (by is_proj) (by is_proj) (by is_proj)
  have left : HasCirc (fun (p : Y) j => residue p.2.1.1 p.2.1.2 (p.1.2.1 + p.2.2.1 j)) _ :=
    HasCirc.pi_const fun j => ((wires fun p : Y => p.1.2.1).add (wires fun p : Y => p.2.2.1 j)).share reduce
  have right : HasCirc (fun (p : Y) j => residue p.2.1.1 p.2.1.2 (p.2.2.2 j)) _ :=
    HasCirc.pi_const fun j => (wires fun p : Y => p.2.2.2 j).share reduce
  let Z := Y × (τ → Str M) × (κ → Str M)
  have pairs : HasCirc (fun (p : Z) (j : τ × κ) => (p.2.1 j.1 + p.2.2 j.2, p.1.1.2.2.1 j.1, p.1.1.2.2.2 j.2)) _ :=
    HasCirc.pi_const fun j => ((wires fun p : Z => p.2.1 j.1).add (wires fun p : Z => p.2.2 j.2)).prodMk
      (wires fun p : Z => (p.1.1.2.2.1 j.1, p.1.1.2.2.2 j.2))
  refine (fetched.share ((left.prodMk right).share pairs).computes).mono ?_
  simp only [len_bits, Fintype.card_fin, Fintype.card_prod, hN, hM, hι, hκ]
  omega

theorem computes_completed : Computes (fun p : ((Fin N → Str M) × (ι → Fin N)) × Str M × Four N =>
    completed p.1.1 p.1.2 p.2.1 p.2.2) (116 * 10 ^ 10) := by
  have small : N ≤ 2 ^ 21 := by omega
  let X := ((Fin N → Str M) × (ι → Fin N)) × Str M × Four N
  let Y := X × (ι → Str M) × (Fin M → ι → F2)
  have four := ((hasCirc_single small fun p : Y => p.1.2.2.1.1).add (hasCirc_single small fun p : Y => p.1.2.2.1.2)).add
    ((hasCirc_single small fun p : Y => p.1.2.2.2.1).add (hasCirc_single small fun p : Y => p.1.2.2.2.2))
  have some := hasCirc_combine ((wires fun p : Y => p.1.2.1).add (hasCirc_combine four (wires fun p : Y => p.1.1.1)))
    (wires fun p : Y => p.2.2)
  have units : HasCirc (fun (p : Y) i => (Pi.single (p.1.1.2 i) 1 : Str N)) _ :=
    HasCirc.pi_const fun i => hasCirc_single small fun p : Y => p.1.1.2 i
  refine (((computes_basis hN hM hι).comp_proj (g := fun p : X => p.1) (by is_proj)).share
    (four.add (hasCirc_combine some units)).computes).mono ?_
  simp only [len_bits, Fintype.card_fin, hN, hM, hι]
  norm_num

/-- An iteration costs 7.4 · 10^12, most of it for the two lists of pairs. -/
theorem computes_iteration (hτ : Fintype.card τ ≤ 20736) (hκ : Fintype.card κ = 4128) : ∃ find, FindsCollision find ∧
    Computes (fun p : ((Fin N → Str M) × Str M) × Lists ι τ κ N => iteration find p.1.1 p.1.2 p.2) (74 * 10 ^ 11) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨find, finds, finding⟩ := exists_collision (τ × κ) (κ × κ) (Str M) (Fin N × Fin N)
  let X := ((Fin N → Str M) × Str M) × Lists ι τ κ N
  have left := (computes_pairList (τ := τ) hN hM hι hκ).comp_proj
    (g := fun p : X => ((p.1.1, p.2.1), p.1.2, p.2.2.1, p.2.2.2 0)) (by is_proj)
  have right := (computes_pairList (τ := κ) hN hM hι hκ).comp_proj
    (g := fun p : X => ((p.1.1, p.2.1), 0, p.2.2.2 1, p.2.2.2 2)) (by is_proj)
  have last := (computes_completed hN hM hι).comp_proj (g := fun p : X × Four N => ((p.1.1.1, p.1.2.1), p.1.1.2, p.2))
    (by is_proj)
  have all := (finding.comp (left.prodMk right)).share last
  refine ⟨find, finds, all.mono ?_⟩
  have short : len (Fin N) ≤ 21 := len_fin_le (by omega)
  simp only [len_bits, len_prod, Fintype.card_fin, Fintype.card_prod, hM, hκ]
  calc _ ≤ (20736 * 10 ^ 8 + 136 * 10 ^ 10 + (4128 * 10 ^ 8 + 136 * 10 ^ 10)) +
        ((20736 * 4128 + 4128 * 4128) * (2 * 4520 + 7 * (21 + 21) + 3) + 1) + 116 * 10 ^ 10 := by gcongr
    _ ≤ _ := by norm_num

end ConstantNoise.Decoding
