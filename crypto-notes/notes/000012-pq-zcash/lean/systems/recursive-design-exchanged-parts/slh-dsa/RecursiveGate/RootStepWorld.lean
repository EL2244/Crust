import RecursiveGate.Ends
import RecursiveGate.HashedFirst
/-! The root check and the step event in ONE world: the verifier on bytes runs over the cipher, the rows compute real BLAKE3, the digest is any word. One proof, no child. And what the tree gives besides: own headers. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits RecursiveGate.RootCheck
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
namespace Gt
variable (g : Gt) (D : Finset (Rows.In × ChildLayoutSteps.Cell))
/-- each proof that the verifier of a narrow id with no region accepts over a function that D shows, on calls that D holds, names ONE table; it meets the rows and shows the statement -/
def Knows : Prop := ∀ c i rank d pf, i ∈ g.R.ids → g.wd i = false ∧ ¬ g.R.rg i = true → CipherLift.Shows D c → let y := g.V i rank; let m := stm (uD g.R.key) i rank d; let r := ρ (xof c) (g.R.C i) y m pf; let n := RootCheck.nm (xof c) y r [.ofNat 64 i, .ofNat 64 rank] (cD d)
  verify (xof c) (g.R.C i) y m pf = true → (∀ a ∈ asks y r, WB c (CipherLift.Has D) (wi a, xo c (wi a))) → ∃! v, g.R.Named (· ∈ CipherLift.W D) n v ∧ g.Rows i v ∧ Rg.Shows n v
variable {g D} (t : g.ok = true)
include t
attribute [local irreducible] verify asks RootCheck.nm ρ WB Rg.rg addR rx in
theorem knows (h : g.R.Step (CipherLift.W D)) : g.Knows D := fun c i rank d pf m u s v b => by
  obtain ⟨z, k, rfl, -⟩ := row t m; have f := fine (sp t).1 k (mt (okR_rg (sp t).1 k).2 u.2)
  obtain ⟨j, w, x⟩ := verify_ok (R := g.R) (B := (· ∈ CipherLift.W D)) (t := []) f.1 (f.2 rank) v fun a q => CipherLift.holds s (b a q)
  generalize hn : RootCheck.nm _ _ _ _ _ = n at j w x; erw [hn]; rw [← j] at m u ⊢; obtain ⟨_, o, a⟩ := w.2.2.2 x
  obtain ⟨y, a, q⟩ := Lay.Ex.unbind (·.1) (show g.R.lay.Ex _ _ ((g.R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos m, Sx.VN_eq]; exact a)
  obtain ⟨tr, p, v, l⟩ := Lay.Good.acc h ⟨o, a⟩; have x : g.R.Named _ n v := ⟨tr, y, p, congrArg (·.1) q, l⟩
  have := Rg.opens (reads (fun _ _ => True) t) m x; simp only [rd, u.1, eq_false u.2, Bool.false_eq_true, if_false] at this
  exact ⟨v, ⟨x, this⟩, fun _ y => y.1.one h.1 (okR_ok (sp t).1) x⟩
/-- ONE STEP ON BYTES -/
theorem step1 (Q : ℕ) : CipherLift.bun.ideal.Rare (¬ g.Knows ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132 + 2049 / 2 ^ 256 + 1 / 2 ^ 152) + (2049 / 2 ^ 256 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) := CipherLift.Rare.imp (fun _ => mt (knows t)) (CipherLift.step_rare (okR_ok (sp t).1) Q)
/-- the header that a named table hashes is the header of its name, by a real call -/
theorem own {Ex B X n v} (l : ¬ sig.Col B) (a : g.R.Acc B n) (x : g.R.Named B n v) (y : g.R.Gd (g.rd Ex) B X n.id ((g.rd Ex).nar n.id v)) : (g.rd Ex).hd n.id ((g.rd Ex).nar n.id v) = n.m ∧ ∃ e, B e ∧ e.2 = xo realC e.1 ∧ ms e.1 = n.m ∧ dg e = n.d := by
  have o := Rg.opens (reads Ex t) a.1 x; have p := ((reads Ex t _ a.1).1 _ o.1).1; rw [o.2.d] at p; cases y with | mk y =>
  have e := (p.mono y.1).uniq l a.2.2.1 rfl; refine ⟨e, ?_⟩; rw [e] at p; generalize n.m = m, n.d = d at p; cases p with | nil p => exact ⟨_, y.1 _ p, p.1, rfl, rfl⟩
end Gt
/-- the message log has an order in which no digest comes late -/
theorem fresh_rare (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => ¬ ∃ l, (∀ e, e ∈ l ↔ e ∈ CipherLift.W D) ∧ Fresh l) ∅ Q (BlakeCipher.ρ * (Q * (2048 / 2 ^ 256 + 1 / 2 ^ 152) + (2049 / 2 ^ 256 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) :=
  CipherLift.lift (R := fun D => ¬ ∃ l, (∀ e, e ∈ l ↔ e ∈ D) ∧ Fresh l) (by positivity) (by positivity) (fun n => n ⟨[], by simp, trivial⟩) (fun D x n => by
    obtain ⟨l, e, f⟩ := not_not.1 n; have a : (#(sig.L1 D x) : ℝ) ≤ 2048 + 2049 * #D := by exact_mod_cast Sig.L1_card wt.hw wt.h0 D x
    refine le_trans (Nat.cast_le.2 (card_le_card fun c m => ?_)) ((Sig.hit_card wt.hp x _).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)).trans (le_of_eq (by ring))))
    simp only [mf, mem_univ, true_and] at m ⊢
    exact by_contra fun y => m ⟨(x, c) :: l, by simp [e], .inr fun u v w => y ((List.mem_cons.1 v).elim (fun z => mem_union_left _ (by subst z; exact w)) fun z => mem_union_right _ (mem_biUnion.2 ⟨u, (e u).1 z, mem_union_right _ w⟩)), f⟩) Q
#print axioms Gt.step1
#print axioms Gt.own
#print axioms fresh_rare
end RecursiveGate
