import Mathlib

/-!
# Cross terms, and encrypting them (Sections 4 and 4.2)

Merging products creates cross terms (`prod_sum_eq`). To remove them from the noise we write their tables into the cells of the next
pad, and spread that pad over the positions. This trades the cross terms for the noise of the pad (`Pads.encrypt`). Tables that are
small enough go into the slice that has no noise, and disappear (`Pads.encrypt_tiny`).
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset

variable {R B S Pos ι : Type} [CommRing R] {g r : ℕ}

/-- All entries of the tuple are equal. -/
def Constant (w : Fin g → ι) : Prop := ∃ a, ∀ u, w u = a

open Classical in
/-- **Equation (4.1).** The product of the sums is the sum of the products, plus cross terms. -/
theorem prod_sum_eq [NeZero g] [Fintype ι] (f : ι → Fin g → R) :
    ∏ u, ∑ i, f i u = ∑ i, ∏ u, f i u + ∑ w : Fin g → ι, if Constant w then 0 else ∏ u, f (w u) u := by
  have diagonal : ∑ i, ∏ u, f i u = ∑ w : Fin g → ι, if Constant w then ∏ u, f (w u) u else 0 := by
    rw [← sum_filter]
    exact sum_bij (fun i _ _ => i) (fun i _ => mem_filter.2 ⟨mem_univ _, i, fun _ => rfl⟩) (fun _ _ _ _ h => congrFun h 0)
      (fun w hw => (mem_filter.1 hw).2.elim fun a h => ⟨a, mem_univ _, (funext h).symm⟩) fun _ _ => rfl
  rw [Fintype.prod_sum, diagonal, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by split_ifs <;> simp

/-- A sequence of pads, of which only the factors matter here. Before the `s`-th pad, we may use the sums `factors s u` of entries of
earlier `u`-th factors, and the sums `forms s` of products of these. -/
structure Pads (R : Type) [CommRing R] (g r : ℕ) (B S : Type) where
  entry : ℕ → Fin g → Fin r → B → S → R
  const : Fin g → R
  factors : ℕ → Fin g → AddSubgroup R
  forms : ℕ → AddSubgroup R
  factors_mono {s t : ℕ} {u : Fin g} : s ≤ t → factors s u ≤ factors t u
  entry_mem {s u i a ℓ} : entry s u i a ℓ ∈ factors (s + 1) u
  prod_mem {s : ℕ} {x : Fin g → R} : (∀ u, x u = const u ∨ x u ∈ factors s u) → ∏ u, x u ∈ forms s

namespace Pads

/-- The noise of the `s`-th pad, in one cell. -/
def noise (p : Pads R g r B S) (s : ℕ) (c : (Fin g → B) × Option S) : R :=
  c.2.elim 0 fun ℓ => ∑ i, ∏ u, p.entry s u i (c.1 u) ℓ

variable [Fintype B] [Fintype S]

/-- The pads `s, …, t - 1` can change the noise by `v`. Each of them encrypts a table `x` that depends only on earlier pads. -/
inductive Adds (p : Pads R g r B S) (s : ℕ) : ℕ → (Pos → R) → Prop
  | zero : Adds p s s fun _ => 0
  | step {t : ℕ} {v : Pos → R} (spread : Pos → (Fin g → B) × Option S → ℕ) (x : (Fin g → B) × Option S → R) :
      Adds p s t v → (∀ c, x c ∈ p.forms t) →
      Adds p s (t + 1) fun ω => v ω + ∑ c, spread ω c • (p.noise t c + x c)

variable {p : Pads R g r B S} {s t t' : ℕ} {v v' : Pos → R}

theorem Adds.congr (h : p.Adds s t v) (time : t = t') (eq : ∀ ω, v ω = v' ω) : p.Adds s t' v' := time ▸ funext eq ▸ h

theorem Adds.le (h : p.Adds s t v) : s ≤ t := by induction h <;> omega

theorem Adds.trans (h : p.Adds s t v) (h' : p.Adds t t' v') : p.Adds s t' fun ω => v ω + v' ω := by
  induction h' with
  | zero => exact h.congr rfl fun _ => (add_zero _).symm
  | step spread x _ mem ih => exact (ih.step spread x mem).congr rfl fun _ => add_assoc _ _ _

variable [Fintype ι] {x : ι → Pos → R}

/-- One pad encrypts many cross terms, if no two of their entries compete for a cell. -/
theorem encrypt (mem : ∀ P ω, x P ω ∈ p.forms s) (cell : ι → Pos → (Fin g → B) × Option S)
    (fits : ∀ P P' ω ω', cell P ω = cell P' ω' → x P ω = x P' ω') :
    p.Adds s (s + 1) fun ω => ∑ P, (p.noise s (cell P ω) - x P ω) := by
  classical
  have table (c) : ∃ y ∈ p.forms s, ∀ P ω, cell P ω = c → x P ω = y := by
    by_cases used : ∃ P ω, cell P ω = c
    · obtain ⟨P, ω, rfl⟩ := used
      exact ⟨_, mem P ω, fun _ _ => fits _ _ _ _⟩
    · exact ⟨0, zero_mem _, fun P ω h => (used ⟨P, ω, h⟩).elim⟩
  choose y hy eq using table
  refine (Adds.zero.step (fun ω c => ∑ P, if cell P ω = c then 1 else 0) (fun c => -y c)
    fun c => neg_mem (hy c)).congr rfl fun ω => ?_
  simp only [zero_add, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_eq_single (cell P ω) (fun c _ ne => by rw [ite_eq_right ne.symm, zero_smul]) (by simp), ite_eq_left rfl, one_smul,
    eq _ P ω rfl, sub_eq_add_neg]

/-- Cross terms whose entries fit in one slice become unknowns, and leave no noise. -/
theorem encrypt_tiny (mem : ∀ P ω, x P ω ∈ p.forms s) (a : ι → Pos → Fin g → B)
    (fits : ∀ P P' ω ω', a P ω = a P' ω' → x P ω = x P' ω') :
    p.Adds s (s + 1) fun ω => -∑ P, x P ω :=
  (encrypt mem (fun P ω => (a P ω, none)) fun P P' ω ω' h => fits P P' ω ω' (Prod.mk.inj h).1).congr rfl fun ω => by simp [noise]

end Pads
end MinRankToLPN.Merging
