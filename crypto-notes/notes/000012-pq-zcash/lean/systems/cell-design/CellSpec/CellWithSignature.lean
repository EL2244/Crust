import CellSpec.CellSoundness
import CellSpec.FreshWordAlgebra
import CellSpec.TransactionBalance
/-! The two checks together: the signature verifier in the cell relation is replaced by its hash calls. -/
namespace Cell
open TowerField RowChecker Leaf
variable {P : Par} {Vf Vf' : Dg → Dg → (Nat → K) → Prop}
theorem Step.mono {x a nf cm A s s'} (h : ∀ a m σ, Vf a m σ → Vf' a m σ) (q : Step P Vf x a nf cm A s s') : Step P Vf' x a nf cm A s s' :=
  ⟨q.S1, q.S2, q.O, q.A1, q.A2, ⟨h _ _ _ q.A3.1, q.A3.2⟩, q.A4, q.B⟩
theorem Accept.mono {y x u} (h : ∀ a m σ, Vf a m σ → Vf' a m σ) (q : Accept P Vf y x u) : Accept P Vf' y x u :=
  ⟨⟨q.1.shape, q.1.start, q.1.act0.mono h, q.1.act1.mono h, q.1.fin⟩, q.2⟩
/-- If both checkers accept, with the same rows Γ for the signature check, a satisfying assignment meets the cell relation, and both actions make the verifier's hash calls on their key and message. -/
theorem cell_hash_sound {o zb cap g cols find Γ ex s B cols' find' s'} (h : check P o zb cap (tableK g) cols find Γ = .ok (ex, s))
    (h' : PreimageSigRows.check P B Γ (PreimageSigRows.tab Γ) cols' find' = .ok s') (hn : Γ.nh + Γ.na < 65535) (w : Wv) (h1 : w o = 1#64)
    (hb : ∀ b, zb ≤ b → b < cap → Full (blk w b)) (hg : g.Sat w) :
    Accept P (fun ak m σ => Γ.Sat Full ak m σ ∧ PreimageSigRows.HashHalf P ak m σ B) (fun j => w (o + j)) (ex w).1 (ex w).2 :=
  (cell_sound P h w h1 hb hg).mono fun _ _ _ v => ⟨v, PreimageSigRows.ap_hash P h' hn (fun _ => And.left) v⟩
end Cell
namespace PreimageSigRows
open TowerField Leaf
/-- The state after the second step of the transcript fixes the key and the message, or its two inputs collide. -/
theorem HashHalf.binds {P ak m σ B ak' m' σ' B'} (h : HashHalf P ak m σ B) (h' : HashHalf P ak' m' σ' B') (e : out σ 25 = out σ' 25) :
    (ak = ak' ∧ m = m') ∨ Cell.Col P "ap.24.2.1" (words σ 16 76) (words σ' 16 76) := by
  have k : ∀ {ak m σ B}, HashHalf P ak m σ B → out σ 25 = Cell.H P "ap.24.2.1" (words σ 16 76) := fun h => by
    obtain ⟨⟨a, -, n⟩, -⟩ := h.chain 1 (by omega)
    rw [Cell.n64_of (nonce _ 1) 0 (by simpa using n)] at a; exact a
  refine (Cell.col_or ((k h).symm.trans (e.trans (k h')))).imp_left fun w => ?_
  have g := fun i => congrArg (·.getD i 0) w
  rw [← h.bind.1, ← h.bind.2, ← h'.bind.1, ← h'.bind.2]
  exact ⟨D.ext (g 68) (g 69) (g 70) (g 71), D.ext (g 72) (g 73) (g 74) (g 75)⟩
end PreimageSigRows
#print axioms Cell.cell_hash_sound
#print axioms PreimageSigRows.HashHalf.binds
