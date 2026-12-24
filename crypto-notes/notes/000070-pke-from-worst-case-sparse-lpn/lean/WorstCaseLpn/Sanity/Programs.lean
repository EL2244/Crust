import WorstCaseLpn.Votes.Gates
import WorstCaseLpn.Votes.Program
import Shared.Cryptography.Spaces

/-! # Programs and votes are not free

A small program has a small circuit. Sums alone do not compute an AND, and neither do votes without dissent. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Votes
open Submodule (span subset_span)

private theorem hasCirc_states {X : Type} [Bits X] {Λ Ω s : ℕ} (start : Fin Ω) (step : Fin Λ → Fin Ω → F2 → Fin Ω)
    {read : Fin Λ → X → F2} (small : ∀ j, HasCirc (read j) s) :
    HasCirc (fun x => Fin.foldl Λ (fun state j => step j state (read j x)) start) (Λ * (s + 8 * Ω ^ 2)) := by
  have digits : len (Fin Ω) ≤ Ω := len_fin.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  induction Λ with
  | zero => exact ((IsProj.const start).hasCirc).congr fun _ => Fin.foldl_zero ..
  | succ Λ ih =>
    have last := (HasCirc.table fun p : Fin Ω × F2 => step (Fin.last Λ) p.1 p.2).comp
      ((ih (fun j => step j.castSucc) fun j => small j.castSucc).prodMk (small (Fin.last Λ)))
    refine (last.congr fun _ => Fin.foldl_succ_last ..).mono ?_
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, len_prod, len_F2]
    nlinarith [start.pos]

/-- A program of size `n` has a circuit of size `16 n²`. -/
theorem HasProgram.hasCirc {X : Type} [Bits X] {f : X → F2} {n : ℕ} (program : HasProgram f n) : HasCirc f (16 * n ^ 2) := by
  suffices (n = 0 → ∀ x y, f x = f y) ∧ HasCirc f (16 * n ^ 2) from this.2
  have constant {g : X → F2} (s : ℕ) (same : ∀ x y, g x = g y) : HasCirc g s := by
    rcases isEmpty_or_nonempty X with _ | ⟨⟨y⟩⟩
    · exact (IsProj.const 0).hasCirc.congr fun x => isEmptyElim x
    · exact (IsProj.const (g y)).hasCirc.congr fun x => same x y
  induction program with
  | bit i => exact ⟨fun h => absurd h one_ne_zero, (IsProj.id.bit i).hasCirc⟩
  | @run Λ Ω n size start step accept read _ le ih =>
    have idle (h : Λ = 0 ∨ Ω ≤ 1 ∨ n = 0) (x y : X) :
        accept (Fin.foldl Λ (fun state j => step j state (read j x)) start) =
          accept (Fin.foldl Λ (fun state j => step j state (read j y)) start) := by
      rcases h with rfl | one | none
      · simp
      · exact congrArg accept (Fin.ext (by omega))
      · simp only [fun j => (ih j).1 none x y]
    refine ⟨fun zero => idle ?_, ?_⟩
    · have := start.pos
      rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 (zero ▸ le)) with h | h
      · rcases Nat.mul_eq_zero.1 h with h | h <;> omega
      · omega
    by_cases h : Λ = 0 ∨ Ω ≤ 1 ∨ n = 0
    · exact constant _ (idle h)
    have digits : len (Fin Ω) ≤ Ω := len_fin.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    refine ((HasCirc.table accept).comp (hasCirc_states start step fun j => (ih j).2)).mono ?_
    simp only [Fintype.card_fin, len_F2]
    have steps : Λ ≤ Λ ^ 2 := Nat.le_self_pow two_ne_zero Λ
    have states : 4 ≤ Ω ^ 2 := by nlinarith [show 2 ≤ Ω by omega]
    have reads : 1 ≤ n ^ 2 := Nat.pow_pos (by omega)
    calc _ ≤ 3 * (1 * Ω ^ 2 * 1) + (4 * (Λ * 4 * n ^ 2) + 8 * (Λ * Ω ^ 2 * 1)) := by nlinarith [show 2 ≤ Ω by omega]
      _ ≤ 3 * (Λ ^ 2 * Ω ^ 2 * n ^ 2) + (4 * (Λ ^ 2 * Ω ^ 2 * n ^ 2) + 8 * (Λ ^ 2 * Ω ^ 2 * n ^ 2)) := by
        gcongr
        omega
      _ ≤ 16 * (Λ * Ω * n) ^ 2 := by rw [mul_pow, mul_pow]; omega
      _ ≤ _ := by gcongr

/-- Without a public string, only a vote with dissent leads beyond sums. -/
theorem Votes.Yields.subset_span {W K : Type} [Fintype K] [Nonempty K] {r n : ℕ} {S U : Set (Unit × W → F2)}
    (h : Yields K r S n U) (none : n = 0 ∨ r ≤ 1) : U ⊆ span F2 S := by
  induction h with
  | sums free => exact free
  | @vote S result switch voter _ known few =>
    obtain ⟨t⟩ := ‹Nonempty K›
    have agree : result = switch () • voter t := funext fun x => by
      by_contra dissent
      have some : t ∈ ({t | switch x.1 * voter t x ≠ result x} : Finset K) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ t, fun same => dissent (Eq.symm same)⟩
      have := Nat.lt_of_le_of_lt (Finset.card_pos.2 ⟨t, some⟩) (few x)
      omega
    exact Set.singleton_subset_iff.2 (agree ▸ Submodule.smul_mem _ _ (Submodule.subset_span (known t)))
  | trans _ _ first second => exact (second (by omega)).trans (Submodule.span_le.2 (first (by omega)))
  | union _ _ first second => exact Set.union_subset (first (by omega)) (second (by omega))

/-- So the AND gate of Section 2.2 needs its vote and its dissenter. -/
theorem and_needs_dissent {r n : ℕ} (none : n = 0 ∨ r ≤ 1) :
    ¬Yields (Fin 4) r {fun x : Unit × F2 × F2 => x.2.1, fun x => x.2.2, 1} n {(fun x => x.2.1) * fun x => x.2.2} := fun h => by
  let total : (Unit × F2 × F2 → F2) →ₗ[F2] F2 := ∑ x, LinearMap.proj x
  have even := Submodule.span_le (p := LinearMap.ker total).2 (by
    rintro f (rfl | rfl | rfl) <;> simp only [total, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply] <;>
      decide) (h.subset_span none rfl)
  simp only [total, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply] at even
  revert even
  decide

end WorstCaseLpn
