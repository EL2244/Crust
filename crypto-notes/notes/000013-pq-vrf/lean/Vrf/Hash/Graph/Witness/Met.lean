import Vrf.Hash.Graph.Main
import Vrf.Hash.ChainTree.Witness.Met
/-! # Premises that hold together -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core
theorem chained_order (C L : ℕ) : IsPartialOrder (Fin C × Fin L) chained where
  refl _ := ⟨rfl, le_rfl⟩
  trans _ _ _ a b := ⟨a.1.trans b.1, a.2.trans b.2⟩
  antisymm _ _ a b := Prod.ext a.1 (a.2.antisymm b.2)
/-- 1,024 roots over chains of length 1,024. -/
abbrev roots := chains e 1024 0 1024
/-- This graph meets the premises on the prover and on key generation together, in a system where the spy loses. -/
theorem working : roots.Valid ∧ roots.Sized 1024 1 1024 ∧ IsPartialOrder (Fin (1024 * 2 ^ 0) × Fin 1024) chained ∧
    Nonempty (roots.Prover 1025 1024) ∧ (∃ made, roots.Generates made) ∧
    ∃ O : Opens roots (played roots (fun p => .link p.1 (p.2 + 1)) roots.pub roots.proof fun j i => chained i j) chained, ¬ O.Broken :=
  let ⟨_, a, b, c, ⟨m, d, _⟩, o⟩ := near 1024 1024; ⟨a, b, chained_order .., c, ⟨m, d⟩, o⟩
/-- The 2^20 slots in order on the chain tree of 352 B meet the premises of `Fewest`, `WithinTwo` and `LeastProofs`, and the spy loses. -/
theorem inOrder : ∃ (G : Sited (Fin (2 ^ 20))) (S : System Bytes Answers) (O : Opens G S (· ≤ ·)), G.Valid ∧ G.Sized 1 11 1034 ∧ ¬ O.Broken ∧
    1 * 2 ^ 10 * 1024 ≤ Fintype.card (Fin (2 ^ 20)) ∧ Width (ι := Fin (2 ^ 20)) (· ≤ ·) 1 ∧
    IsLeast {n | 1 + Fintype.card (Fin (2 ^ 20)) / 1024 ≤ 1 * 2 ^ n} 11 ∧ (1024, 1, 352) ∈ least := by
  obtain ⟨⟨f, a, b, O, -, c⟩, -⟩ := secure serves
  refine ⟨_, _, O, a, b, c, by simp, min_eq_left (Nat.one_le_two_pow (n := 20)) ▸ (rows (2 ^ 20) 1 1 1 one_pos).2.1.1, ⟨by simp, fun n h => ?_⟩, by decide⟩
  by_contra l
  have := Nat.pow_le_pow_right two_pos (show n ≤ 10 by omega)
  simp at h; omega
/-- In each system a guesser that hashes once and names the answer is within each budget of one call or more. -/
theorem guesses (X : Type) (S : System X fun _ => Node) (x : X) (y : S.Entry) (f : Node → S.Out) (q r : ℕ) :
    Costs (S := S) (fun _ => .ask (.inl x) fun a => .ret [(y, f a)]) (q + 1) r :=
  fun _ => ⟨⟨Nat.le_add_left .., fun _ => trivial⟩, Nat.zero_le _, fun _ => trivial⟩
abbrev Pt := Point Node Node Unit
/-- A hash that shows the secret in an output and is 0 elsewhere. -/
def flat : Pt → Node | .output _ _ _ x _ => x | _ => 0
/-- Under this hash each chain tree meets all premises of `Unique`, at each slot. -/
theorem forked (s : ChainTree.Shape) (p) : let G := chains (.refl Pt) 1 s.h s.L
    G.Valid ∧ G.Binding ∧ (∀ v ∈ G.pub, rootView s.h 0 v ≠ none) ∧ ∃ out : _ → _ → Prog Pt (fun _ => Node) Node, ∃ π π',
      G.Forked id out flat (rootView s.h 0) p π π' := by
  obtain ⟨O, -, -, -, -, v⟩ := chainTreeIs _ _ (.refl Pt) s ()
  have run (x : Node) := (v flat 0 p (x, List.replicate s.h 0) List.length_replicate).symm.trans
    (ChainTree.sim_verify (Sim.fixed flat) (H := oracle (.refl Pt)) (H' := flat) (fun _ => rfl) ..)
  have ok (x : Node) : ChainTree.verify (M := Id) flat s 0 (pos p) () (x, List.replicate s.h 0) = some x := by
    refine (ChainTree.verify_eq ..).trans (if_pos ((ChainTree.opens_iff ..).2 ⟨List.length_replicate, ?_⟩))
    refine Eq.trans (congrArg (climbI _ 0 (pos p).1 · _) ?_) (ChainTree.Witness.climb_zero (fun _ _ _ _ => rfl) ..)
    exact (ChainTree.down_eq ..).trans (Function.iterate_succ_apply' ..)
  refine ⟨((forests _ _ 1 s.h s.L).1 _).1, (chainsBind _ _ _ 1 s.h s.L 0).1, by simp [chains, forest, rootView], O.out, _, _, 0, 1,
    ChainTree.Witness.ne01, (run 0).trans (congrArg _ (ok 0)), (run 1).trans (congrArg _ (ok 1))⟩
end Vrf.Hash.Graph.Witness
