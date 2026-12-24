import TowerProofs.PlainFirstStep
/-! The calls behind cid are set-up calls in the sense of step0P. -/
namespace TowerProofs.SliceQuantum
open FamilyFormats KeccakPrograms.ByteWires
def chainP (k : ℕ) (w : ℕ → TowerField.K) (n : ℕ) : List ℕ → List TowerField.K → OP (List TowerField.K) (List TowerField.K) (List TowerField.K)
  | [], s => .ret s
  | j :: l, s => .ask (s ++ (List.range' (16 * j) 16).map (fun i => if i < n then w i else 0) ++ [.ofNat 64 (j + k <<< 32 + 0x9f <<< 56)]) fun y => chainP k w n l (y.take 4)
/-- each of cid's chains (k = 7, 8, 10, 0) is a program whose calls all have kind k; it maps four lanes to four lanes -/
theorem chain_inert (l : Lf) {k n} (w) (a : k < 256) (b : n < 2 ^ 32) {s : List TowerField.K} (c : s.length = 4) : let p := chainP k w n (List.range ((n + 15) / 16)) s
    chain k w n s = p.run KeccakPerm.kL ∧ (chain k w n s).length = 4 ∧ ∀ x ∈ p.calls KeccakPerm.kL, kind l.κ (fun i => x.1.getD i 0) = k := by
  unfold chain
  have : ∀ j ∈ List.range ((n + 15) / 16), j < 2 ^ 32 := fun j m => by have := List.mem_range.1 m; omega
  generalize List.range _ = r at this
  induction r generalizing s with
  | nil => exact ⟨rfl, c, nofun⟩
  | cons j r ih =>
    have e : ∀ x, (KeccakPerm.kL x).length = 25 := fun x => by rw [KeccakPerm.kL_fast]; rfl
    have h := ih (s := (KeccakPerm.kL (s ++ (List.range' (16 * j) 16).map (fun i => if i < n then w i else 0) ++ [.ofNat 64 (j + k <<< 32 + 0x9f <<< 56)])).take 4) (by rw [List.length_take, e]; rfl) fun j m => this j (.tail _ m)
    exact ⟨h.1, h.2.1, List.forall_mem_cons.2 ⟨chain_kind s _ c (by simp) (this j (.head _)) a, h.2.2⟩⟩
#print axioms chain_inert
end TowerProofs.SliceQuantum
