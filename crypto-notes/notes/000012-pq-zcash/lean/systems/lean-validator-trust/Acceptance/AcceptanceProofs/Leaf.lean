import Acceptance.AcceptanceProofs.MadeStrings
import Acceptance.AcceptanceProofs.GroundRounds
import Acceptance.AcceptanceProofs.DevicePress
import Acceptance.AcceptanceProofs.LeafInterface
import Acceptance.WalletRows.WalletRows
import Acceptance.AcceptanceProofs.FillWitness
/-! The group and its approval, joined. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator
open SealProver Q.Goes
theorem needs_of : NeedsG bitOf := fun c fl W x z f h s y l => ⟨fun j b i o => by simp [bitOf, Tables.bits]; omega, fun k => by
    refine (congrArg _ (funext₂ fun j b => ?_)).mp (rowsFill _ k c _ x _ _ _ _ 0 f s.1 s.2.1 s.2.2.1 h.rel)
    unfold Tables.rowsOf Tables.cel bitOf Tables.bits nvP
    split_ifs with o
    · simp only [o, decide_true, Bool.true_and, Option.elim_some]; exact Finset.sum_congr rfl fun i _ => congrArg (Polynomial.C · * _) (b2_dec _).symm
    · simp [← Bool.decide_and, o, b2],
  ⟨h.tie.2.1, h.rel.y1⟩, h.tie.1, y ▸ h.rel.pc, l, congrArg (·[2]!) h.rel.len.1⟩
section
variable {x u : Stmt} (b : GS) (e : u.nx = x.nx ∧ u.g = x.g)
include e
theorem GS.c_eq : ∀ i, b.c u i = b.c x i := fun i => by induction i <;> simp only [GS.c, GS.ms, *]
theorem GS.sh_eq (i) : ∀ h, b.sh u i h = b.sh x i h := fun h => by induction h <;> simp only [GS.sh, b.c_eq e, *]
end
theorem aw_eq (T : Tables) (x : Stmt) (a b n) : T.aw T.pre n (x.fill a b).cut = T.aw T.pre n x := rfl
theorem gs_eq (T : Tables) (x : Stmt) (a b) : gs T (x.fill a b).cut = gs T x := by unfold gs msg Phi; simp only [aw_eq]
theorem item_goes : ItemG := by
  rintro β f c fl x bit po z tn L q g ms ⟨ok, nO, N, ts⟩ nd ⟨fit, pid, hK, st0, g0, R0, n1, -⟩ nw ⟨q1, q2, q3⟩
  have k := Tables.ok_of _ ok
  have ln := fit.2.1
  simp only [Stmt.fill, List.map, List.cons.injEq] at ln
  refine (((rounds_goes x bit po k nO (by simp [ln]) nw 7 le_rfl).bind (n' := 0) (Ψ := fun u h _ => ∃ s, RI x bit po fl.tb 7 s h ∧ u = (s.2.1, s.1, gs fl.tb x bit po s.1 s.2.2.2))
    (fun _ => id) le_rfl fun s _ _ _ _ r => here ⟨s, r, rfl⟩).bind (fun p s => (s.elim (·.1) fun ⟨_, _, e⟩ => e.1 : Let 4 p) ▸ by decide) le_rfl ?_).le (n := _ + 20) (by norm_num) (by norm_num)
  rintro _ h ms - - ⟨⟨co, st, lk, no⟩, ⟨⟨-, l2, -, l4⟩, a, rs, d, r1, r2, r3, r4⟩, rfl⟩
  refine press_goes ts z tn L q (x := x) ⟨q2, by rw [q3, g0]; rfl⟩ fun h' _ ac e gr ⟨la, lc⟩ ap alg => ?_
  dsimp only at *
  generalize asOf _ _ _ = as at *
  have ft : (x.fill st as).Fits := ⟨fit.1, by simp [Stmt.fill, ln, l2], fit.2.2⟩
  have pr : (x.fill st as).g < (x.fill st as).R := g0.trans_lt R0
  let i : Item := ⟨(x.fill st as).cut, co, ac⟩
  obtain ⟨⟨lo, -⟩, ow, pl⟩ := coins_ok (i := i) (fun j l => (r4 j l).1) r3
  have md := SealProver.made k (i := i) (fun j l => (r4 j l).1) r3 N nd.off (nd.wit k) nd.lt ⟨nd.tie.1, nd.tie.2, nd.tie.3, nd.tie.4⟩ (by simp [i, Stmt.cut, Stmt.fill, ln]) l4
  simp only [i, gs_eq] at md
  replace md := md fun j l => by
    have := (r4 j l).2 [] [] no rfl
    rwa [List.append_nil, List.append_nil, ← GS.sh_eq (u := (x.fill st as).cut) (x := x) _ ⟨rfl, rfl⟩] at this
  refine ⟨_, ⟨[x.fill st as], rs⟩, i, e, rfl, ⟨l2, la⟩, ?_, (congrArg _ r2).trans r3, ?_, ⟨⟨ow, ⟨ft, ⟨st0.trans_lt two_pos, rfl, rfl, rfl⟩, lo, ?_⟩, pl⟩, md.1, md.2.1, md.2.2, fun _ => ?_⟩, rfl⟩
  · refine (if_pos ⟨⟨ft, one_pos, (congrArg (min 8 <| · - 0) n1).symm⟩, List.forall_mem_singleton.2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, g0⟩⟩).trans ?_
    exact congrArg (Option.map _) ((Sq.rnds' ..).mono gr (List.append_nil st ▸ r1 [] :))
  · rw [mkItem, if_pos ⟨st0, pid, hK⟩, if_pos pr, ← q1, (ap (x.fill st as) rfl rfl rfl).1]; rfl
  · rw [show i.pair = true from decide_eq_true pr]; exact ⟨la, lc⟩
  · rw [show (gs fl.tb x bit po co no).pc = _ from nd.pc.1]; exact ⟨(ap i.st rfl rfl rfl).2, alg⟩
end ByteValidator
#print axioms ByteValidator.item_goes
#print axioms ByteValidator.needs_of
