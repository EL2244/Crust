import Vrf.Hash.Proof.Schemes
/-! # An owner tries a new key with two hashes -/
namespace Vrf.Hash.ChainTree.Witness
/-- The top sibling z may be any string. For a slot in the left half, whose top node y does not depend on z, each z gives a key
with one hash and an accepted output with one more. -/
def Tries : Prop := ∀ (Msg : Type) (g : Point Table.Key Half Msg → Node) (h : ℕ) salt (c : Fin (2 ^ (h + 1))) x (p : List Node),
  c.1 < 2 ^ h → p.length = h → let y := climb (M := Id) (Table.par g) 0 c (g (.leaf salt (ix c) x)) p
  ∀ z m, let pk : Table.Key := Fin.append salt (g (.parent y z))
    Table.verify (M := Id) g (h + 1) pk c m (x, p ++ [z]) = some (g (.output pk (ix c) (ix 1) x m))
theorem climb_last {N : Type} (f : N → N → N) (p : List N) (z : N) : ∀ l c x, c < 2 ^ p.length →
    climb (M := Id) (fun _ _ => f) l c x (p ++ [z]) = f (climb (M := Id) (fun _ _ => f) l c x p) z := by
  induction p with
  | nil => intro l c x h; obtain rfl : c = 0 := by simpa using h
           rfl
  | cons s p ih => exact fun l c x h => ih _ _ _ (by rw [List.length_cons, pow_succ] at h; omega)
theorem tries : Tries := fun _ g h salt c x p hc hp z m => by
  intro pk
  rw [Table.verify_eq]
  refine if_pos ((Table.opens_iff ..).2 ⟨by simp [hp], ?_⟩)
  rw [Table.root_append]
  show climb (M := Id) _ 0 c (g (.leaf (Table.Key.salt pk) (ix c) x)) _ = _
  rw [Table.salt_append]
  exact climb_last (fun l r => g (.parent l r)) p z 0 c _ (hp ▸ hc)
end Vrf.Hash.ChainTree.Witness
