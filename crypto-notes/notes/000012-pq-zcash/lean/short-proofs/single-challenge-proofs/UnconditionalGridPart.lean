import Mathlib
import GridCountingCore
open Finset Polynomial Polynomial.Bivariate
namespace GridDivision
variable {K : Type*} [Field K]

open Classical in
/-- **Grid part, unconditional.**  Components j (the s components of the check, with V at j0) with own degree bounds kj ≤ k-1,
dj ≤ d-1 (V at its true degree), and the quotient test Q whose rows are built from P_V. -/
theorem grid_unconditional {R Cl S : Type*} [Fintype R] [Fintype Cl] (k d dP eX eY : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (x : S → Cl → K) (y : R → K) (hx : ∀ j, Function.Injective (x j)) (hy : Function.Injective y)
    (kj dj : S → ℕ) (hkj : ∀ j, kj j ≤ k - 1) (hdj : ∀ j, dj j ≤ d - 1)
    (row : S → R → K[X]) (col : S → Cl → K[X]) (dr : ∀ j r, (row j r).natDegree ≤ kj j) (dc : ∀ j c, (col j c).natDegree ≤ dj j)
    (fail : R → Cl → Prop) (pass : ∀ j r c, ¬ fail r c → (row j r).eval (x j c) = (col j c).eval (y r))
    (j0 : S) (rowQ : K[X][X] → R → K[X]) (colQ : Cl → K[X])
    (dq : ∀ P r, (swap P).natDegree ≤ kj j0 → (rowQ P r).natDegree ≤ k - 1) (dq' : ∀ c, (colQ c).natDegree ≤ d - 1)
    (passQ : ∀ P r c, ¬ fail r c → col j0 c = ev (x j0 c) P → (rowQ P r).eval (x j0 c) = (colQ c).eval (y r))
    (F : ℕ) (hF : F = ∑ c, (univ.filter fun r => fail r c).card)
    (i : F < (eX+1)*(eY+1)) (ii : (k-1+eX) * Fintype.card R + (d-1+eY) * Fintype.card Cl < Fintype.card R * Fintype.card Cl)
    (iii : dP + F / (Fintype.card Cl + 1 - min eX (F / (Fintype.card R + 1 - eY - d)) - k) ≤ Fintype.card R)
    (L : Finset Cl) (hL : L.card = k)
    (least : ∀ c ∈ L, ∀ c' ∉ L, (univ.filter fun r => fail r c).card ≤ (univ.filter fun r => fail r c').card) :
    ∃ (P : S → K[X][X]) (PQ : K[X][X]), (∀ j, (swap (P j)).natDegree ≤ kj j ∧ (P j).natDegree ≤ dj j) ∧
      (swap PQ).natDegree ≤ k - 1 ∧ PQ.natDegree ≤ d - 1 ∧ (∀ c ∈ L, ∀ j, col j c = ev (x j c) (P j)) ∧
      dP ≤ (univ.filter fun r => (∀ j, row j r = ev (y r) (swap (P j))) ∧ rowQ (P j0) r = ev (y r) (swap PQ)).card := by
  have cF : Fintype.card (Σ c, {r // fail r c}) = F := by simp [hF, Fintype.card_subtype]
  choose A A0 a1 a2 a3 using fun j => loc eX eY (T := Σ c, {r // fail r c}) (fun t => x j t.1) (fun t => y t.2.1) (cF ▸ i)
  have ii' : ∀ u v, u ≤ k - 1 → v ≤ d - 1 →
      (eX + u) * Fintype.card R + (eY + v) * Fintype.card Cl < Fintype.card Cl * Fintype.card R := fun u v hu hv => by
    rw [mul_comm (Fintype.card Cl)]
    exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))) ii
  choose P p1 p2 p3 p4 using fun j => component (x j) y (hx j) hy _ _ eX eY (row j) (col j) (dr j) (dc j) (A j) (A0 j) (a1 j) (a2 j)
    (fun r c => (_root_.em (fail r c)).imp (fun f => a3 j ⟨c, r, f⟩) (pass j r c)) (ii' _ _ (hkj j) (hdj j))
  obtain ⟨PQ, q1, q2, q3, q4⟩ := component (x j0) y (hx j0) hy _ _ eX eY (rowQ (P j0)) colQ (fun r => dq _ r (p1 j0)) dq'
    (A j0) (A0 j0) (a1 j0) (a2 j0) (fun r c => by
      by_cases f : fail r c
      · exact Or.inl (a3 j0 ⟨c, r, f⟩)
      by_cases z : ev (x j0 c) (A j0) = 0
      · left; rw [z, eval_zero]
      · exact Or.inr (passQ _ r c f (p3 j0 c z))) (ii' _ _ le_rfl le_rfl)
  have dg : ∀ (p : K[X]) (n : ℕ), 2 ≤ n → p.natDegree ≤ n - 1 → p.degree < n := fun p n h1 h2 =>
    degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : p.natDegree < n))
  have s0 : ∀ j, swap (A j) ≠ 0 := fun j => by simpa using A0 j
  obtain ⟨g1, g2⟩ := GridLocatorCount.grid_count (S := Option S) k d dP eX eY hk hd (fun j => x (j.getD j0)) y (fun j => hx _) hy
    (fun j => j.elim (rowQ (P j0)) row) (fun j r => ev (y r) (swap (j.elim PQ P)))
    (fun j => j.elim colQ col) (fun j c => ev (x (j.getD j0) c) (j.elim PQ P))
    (fun j c => j = none → col j0 c = ev (x j0 c) (P j0)) fail
    (fun j r => by
      cases j with
      | none => exact ⟨dg _ _ hk (dq _ r (p1 j0)), dg _ _ hk (natDegree_map_le.trans q1)⟩
      | some j => exact ⟨dg _ _ hk ((dr j r).trans (hkj j)), dg _ _ hk (natDegree_map_le.trans ((p1 j).trans (hkj j)))⟩)
    (fun j c => by
      cases j with
      | none => exact ⟨dg _ _ hd (dq' c), dg _ _ hd (natDegree_map_le.trans q2)⟩
      | some j => exact ⟨dg _ _ hd ((dc j c).trans (hdj j)), dg _ _ hd (natDegree_map_le.trans ((p2 j).trans (hdj j)))⟩)
    (fun j r c => ev_swap _ _ _)
    (fun j r c f p => by
      cases j with
      | none => exact passQ _ r c f (p rfl)
      | some j => exact pass j r c f)
    (fun j c h => ⟨some j0, fun e => by simp at e, fun e => h fun _ => e⟩)
    (fun j => by
      refine few' y hy _ (s0 (j.getD j0)) _ _ (by rw [swap_swap_apply]; exact a2 _) fun r h => ?_
      by_contra z
      cases j with
      | none => exact h (q4 r z)
      | some j => exact h (p4 j r z))
    (fun j => by
      refine few' _ (hx (j.getD j0)) _ (A0 (j.getD j0)) _ _ (a1 _) fun c h => ?_
      by_contra z
      cases j with
      | none => exact h.elim (fun h => h fun _ => p3 j0 c z) fun h => h (q3 c z)
      | some j => exact h.elim (fun h => h fun e => by simp at e) fun h => h (p3 j c z))
    F hF i ii iii L hL least
  refine ⟨P, PQ, fun j => ⟨p1 j, p2 j⟩, q1, q2, fun c hc j => (g1 c hc (some j)).2, g2.trans (card_le_card fun r hr => ?_)⟩
  have := (mem_filter.1 hr).2
  exact mem_filter.2 ⟨mem_univ _, fun j => this (some j), this none⟩
end GridDivision
#print axioms GridDivision.grid_unconditional
