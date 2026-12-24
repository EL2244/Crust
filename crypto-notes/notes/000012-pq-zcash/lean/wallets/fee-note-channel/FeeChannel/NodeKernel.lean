import FeeChannel.KernelLemmas
import FeeChannel.KernelCalls
import FeeChannel.KernelClosing
/-! An instance checked by the kernel, on the validator that reads bytes (BLAKE3, 2-of-3 payer, true memo sizes, toy KEM and signatures): all premises of finalS, bytes_light,
    whole_owned, bytes_view hold, no event occurs, and the thin credit follows from the theorems. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem okK : okN oM FM sc (fun _ => callTab) = true := by
  unfold okN; simp only [all_cons, all_nil, Bool.and_eq_true]; exact ⟨⟨⟨⟨node_runs, calls_ok, enc_ok, trivial⟩, key_ok⟩, wit_ok⟩, press_all⟩
theorem kem_ok (s m) : ¬ (X oQ).Fails s m := fun b => b (by simp [X, ver, PS.pf, psB, kem, W4.xr, UInt64.xor_assoc])
theorem node_ex : okN oQ FF sc (fun _ => callTab) = true ∧ (∃ l ∈ sc.lg, l.1 = true) ∧ ∃ b ∈ rows sc.bl, b.1 = 4 ∧ b.2.memo.length = 2 ∧ ∃ g, g.fat = false ∧ g.v = 10 ∧
    (b, g) ∈ (X oQ).got oQ P0 H0 (aB oQ).1 (aB oQ).2.1 (rows sc.bl) ∧ Rc oQ P0 H0 (X oQ) (aB oQ).1 (aB oQ).2.1 (rows sc.bl) [] (.rcv b g) := by
  have g : ∀ H e, okN _ (FK H e) sc (fun _ => callTab) = true ∧ last _ (FK H e) = true → okN oQ FF sc (fun _ => callTab) = true ∧ last oQ FF = true := fun _ e => by subst e; exact id
  obtain ⟨h, k⟩ := g _ tb_ok ⟨okK, last_ok⟩
  obtain ⟨f, lt, _⟩ := node_gives h
  simp only [last, Bool.and_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at k
  obtain ⟨v3, ⟨n, y, ys, ss⟩, ml, rfl, r, p, b, mb, ⟨⟨e, t⟩, a⟩, x, mx, ⟨⟨v, fi⟩, nz⟩, ef⟩ := k
  obtain ⟨g, q1, _, q2, _, q4⟩ := ((f y ys ss r ml p b mb e).2.2 x mx).resolve_left (nz ·.1)
  obtain ⟨⟨l, u, q5, q6⟩, _⟩ := (q4 _ (.head _) (show 0 < 4 by decide) (show 2 ^ 127 + 77 < 2 ^ 128 by decide) ef).resolve_right fun ⟨_, _, bad⟩ => kem_ok _ _ bad
  have q8 : (b, { g with j := (aB oQ).2.2 }) ∈ (X oQ).got oQ P0 H0 (aB oQ).1 (aB oQ).2.1 (rows sc.bl) := by rw [q5, append_cons]; exact walk_mono q6
  exact ⟨h, v3, b, mb, t, a, _, (congrArg (·.first) q1).symm.trans fi, (congrArg (·.v) q2).symm.trans v, q8, (lt.rcv _ _).2 q8⟩
/-- the viewer's Sync from nothing, on the true tables of this chain, holds exactly the block reader's receipts -/
theorem view_ex (dg y) : y ∈ ((X oQ).syncV oQ P0 H0 (ikB oQ) (pkB oQ) dg ((X oQ).indexL oQ P0 1 dg sc.bl.length (rows sc.bl) []) []).flatMap (·.got) ↔
    y ∈ (X oQ).got oQ P0 H0 (aB oQ).1 (aB oQ).2.1 (rows sc.bl) := by
  rw [got, pub_pk P0_ok.on]
  exact (exactV P0_ok.on (.born [] nofun) (node_gives node_ex.1).2.2.2).resolve_right (by simp) y
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.node_ex
#print axioms LedgerRules.Safe.Node.view_ex
