import RecursiveGate.FirstHiddenChildren
import UnpinnedLevels.CubeRootLevels
/-! If the mechanical check of the circuits passes, no level of any circuit uses the polynomial-multiplier test, and every level meets Cube.Cert. This folder is built at the cube-root radius, where rung(True, P) stands for P. -/
namespace RecursiveGate
open RecursiveVerifier
def CubeAll (g : Gt) : Prop := ∀ i ∈ g.R.ids, ∃ w, Sx.un (g.R.sh i) = some w ∧ w.okU ∧ ∀ n ∈ w.l0 :: w.ls, Cube.Cert (n.t * 2 ^ n.d) (n.k - 1) n.a n.B ∧ n.B + n.L * 2 ≤ 2 ^ 60
theorem Gt.cube {g : Gt} (t : g.ok = true) : rung(True, CubeAll g) := rung(trivial, fun i m => by
  obtain ⟨s, n, rfl⟩ := ids_mem.1 m; have a := (okB_id (okR_b (Gt.sp t).1) n).1; have b := a.2.2.2.2.2
  obtain ⟨w, e, -⟩ := shOf_u (Cube.unseeded b) b; have o := (shB_ok b).2.1; rw [Sx.Ok, e] at o
  have : ∀ r n, chainU r n → ∀ x ∈ n :: r, ∃ q, x.okU q := fun r => by
    induction r with
    | nil => exact fun _ c _ y => ⟨_, List.mem_singleton.1 y ▸ c⟩
    | cons _ _ h => exact fun _ c => List.forall_mem_cons.2 ⟨⟨_, c.1⟩, h _ c.2.2.2.2⟩
  exact ⟨w, (show g.R.sh s.id = _ from a.2.1) ▸ e, o.1, fun x y => have ⟨_, z⟩ := this _ _ o.1.1 x y; ⟨z.2.2.2.2.2.2, z.2.1.2⟩⟩)
open CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables LedgerRules.ChainCircuits TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes in
theorem mix_cube {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l g sh ex m cap cbLn L S z ct sv ad} (o : mixAllFirst b l g sh ex m cap cbLn L S z ct sv ad = true) : rung(True, ∀ x ∈ b :: l, isC ex x = true →
    let p := x.2.1.pin; CubeAll (gtH (S := S p) x.2.1.c (z p) (ct p) (ad p) (decW ⟨p.a, p.b, p.c, p.d⟩))) := rung(trivial, fun x y c => by
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2 x y
  simp only [c, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this; exact Gt.cube this.1.1.2)
#print axioms Gt.cube
#print axioms mix_cube
end RecursiveGate
