import Vrf.Transparency.Quantum.Proof.TreeHash
/-! # Pins and a witness for the hashes of trees and entries -/
noncomputable section
namespace Vrf.Transparency.Post.Hashing
open Classical Common Vrf.Core Vrf.Vole Merkle
/-- Pin: on each hash the routines give the points of the client's path, the true path and the root's subtree. -/
theorem routines {Pk Y D N : Type} (zero : N) (bits : List (Y → Bool)) (g : Point Pk Y D N → N) (pk : Pk) (π : Path Y D N) (l : List (Y × D)) :
    let T : Merkle.Tree Pk Y D N := ⟨g, zero, bits⟩
    val g (pointsBy zero bits pk π) = (T.points pk π).map (fun x => (x, g x)) ∧ val g (pathBy zero π.y bits l) = T.path π.y bits l ∧
    val g (nodeBy zero bits l) = T.node bits l :=
  ⟨(points zero bits pk π).2.2 g, (path zero bits _ _ l).2.2 g, (node zero bits _ l).2.2 g⟩
/-- Pin: the finder prints the default if the values differ and none is empty, two points with one value, and a point with the empty value. -/
theorem pairs : pair 0 9 [(1, 1), (2, 2)] = (9, 9) ∧ pair 0 9 [(1, 3), (2, 3)] ∈ [(1, 2), (2, 1)] ∧ (pair 0 9 [(1, 0), (2, 2)]).1 = 1 := by
  have key (l : List ℕ) (g : ℕ → ℕ) (h : ∃ x : (ℕ × ℕ) × ℕ × ℕ, x.1 ∈ valued g l ∧ x.2 ∈ valued g l ∧ (x.1.1 ≠ x.2.1 ∧ x.1.2 = x.2.2 ∨ x.1.2 = 0)) :
      (pair 0 9 (valued g l)).1 ∈ l ∧ (pair 0 9 (valued g l)).2 ∈ l := by
    obtain ⟨u, v, -⟩ := h.choose_spec
    obtain ⟨_, a, b⟩ := List.mem_map.1 u; obtain ⟨_, c, d⟩ := List.mem_map.1 v
    simp only [pair, dif_pos h]; rw [← b, ← d]; exact ⟨a, c⟩
  refine ⟨dif_neg (by simp), ?_, ?_⟩
  · have a := key [1, 2] (fun _ => 3) ⟨((1, 3), 2, 3), by simp [valued]⟩
    have b := paired 0 (g := fun _ => 3) (L := [1, 2]) (u := 1) (v := 2) (by simp) (by simp) (by simp) 9
    change (pair 0 9 (valued (fun _ => 3) [1, 2])) ∈ _
    generalize pair 0 9 _ = x at *
    obtain ⟨x, y⟩ := x
    simp at a b ⊢; omega
  · let g (n : ℕ) := if n = 1 then 0 else 2
    have a := key [1, 2] g ⟨((1, 0), 1, 0), by simp [valued, g]⟩
    have b := paired 0 (g := g) (L := [1, 2]) (u := 1) (v := 1) (by simp) (by simp) (by simp [g]) 9
    change (pair 0 9 (valued g [1, 2])).1 = 1
    generalize pair 0 9 _ = x at *
    obtain ⟨x, y⟩ := x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [g]
/-- Pin: the mean is over all hashes. With values of one bit a fixed point takes the empty value half of the time. -/
theorem half {X : Type} [Fintype X] (x : X) : overHashes (fun g : X → Bool => if g x = false then 1 else 0) = 1 / 2 ∧
    overHashes (fun _ : X → Bool => 1) = 1 := by
  have one : overHashes (fun _ : X → Bool => 1) = 1 := by simp [overHashes]
  refine ⟨?_, one⟩
  let e : (X → Bool) ≃ (X → Bool) := Function.Involutive.toPerm (fun g y => !g y) fun g => by simp
  have a : overHashes (fun g : X → Bool => if g x = false then 1 else 0) = overHashes fun g : X → Bool => if g x = false then 0 else 1 := by
    rw [overHashes, ← e.sum_comp]
    exact Finset.sum_congr rfl fun g _ => by
      rw [show e g x = !g x from rfl]; cases h : g x <;> simp [h]
  have b : overHashes (fun g : X → Bool => if g x = false then 1 else 0) + overHashes (fun g : X → Bool => if g x = false then 0 else 1) = 1 := by
    rw [← one, overHashes, overHashes, overHashes, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by split <;> simp
  linarith
end Vrf.Transparency.Post.Hashing
