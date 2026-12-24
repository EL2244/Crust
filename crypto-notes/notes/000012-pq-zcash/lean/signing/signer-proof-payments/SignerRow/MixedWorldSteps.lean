import RecursiveNode.TextSteps
import RowVerifier.OneWorldHybrid
import SignerRow.RecordRows
import SignerRow.PinnedRow
/-! With the key proofs' calls on the log D0 and all else real, each record of a checked file is an accepted line on D0. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness Leaf CompiledCircuits.FrameRows List Classical
variable (c : Par) (net : UInt64) (chw : W4) (m : ℕ) (φ : ℕ → (ℕ × List TowerField.K) × ℕ) (G : ℕ) (D0 D : Finset TowerProofs.SqueezeOracle.Ent)
/-- rr of the steps -/
noncomputable def rrU (l u : W4) : Bool := decide (∃ y, RecU c net chw m φ G D0 D l u y)
/-- THE TEST of a row file F = (records, joint key) inside the dump of x: numbers, text on the columns q, its lines are formats of φ -/
def fileOk (F : ℕ × List TowerField.K) (b : ByteArray) (cap : ℕ) (q : List ℕ) (ch : Tm → Bool) (vx : ℕ → ℕ → ℕ → ℕ) (p : CompiledCircuits.Prog) (L : Lay) : Bool :=
  (c.ok && (c.at F).lay && c.okV && (range F.1).all fun g => (range G).any (φ · == (F, g))) && BlakeRowVerifier.check (c.at F) b cap q ch vx p L
variable {c net chw m φ G D0 D}
theorem rrU_empty {l u} : rrU c net chw m φ G ∅ D l u = false := decide_eq_false fun ⟨_, _, _, _, _, h, _⟩ => Finset.notMem_empty _ h.2.1
theorem grpPairs : ∀ (r : List (W4 × W4)) (l : List TowerField.K), (CompiledCircuits.grp l).map decW = r.flatMap (fun z => [z.1, z.2]) → ∀ z ∈ r, ∃ g < r.length, let x := (l.drop (8 * g)).take 8; z.1 = decW (dg x 0) ∧ z.2 = decW (dg x 4)
  | [], _, _ => nofun
  | z :: r, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: l, h => have ⟨a, h⟩ := cons.inj h; have ⟨b, h⟩ := cons.inj h
    forall_mem_cons.2 ⟨⟨0, Nat.succ_pos _, a.symm, b.symm⟩, fun y n => have ⟨g, s, t⟩ := grpPairs r l h y n; ⟨g + 1, Nat.succ_lt_succ s, t⟩⟩
  | _ :: _, [], h | _ :: _, [_], h | _ :: _, [_, _], h | _ :: _, [_, _, _], h => nomatch h
  | _ :: _, [_, _, _, _], h | _ :: _, [_, _, _, _, _], h | _ :: _, [_, _, _, _, _, _], h | _ :: _, [_, _, _, _, _, _, _], h => nomatch (cons.inj h).2
variable {f} (gr : ∀ e ∈ D0, TowerProofs.SqueezeOracle.SQ.cell f e.1 = e.2) {x : Ob} (s : x.Sat (Hy D0)) {F q ch vx p0 L0} (k : fileOk c φ G F x.1.b x.1.cap q ch vx p0 L0 = true) {I : Inst} {p : CompiledCircuits.Prog} {L : Lay}
include gr s k
/-- the word of the file is the chain of its records, and every record, gated or not, is a line on D0 -/
theorem file_hy {n} {a : List ℕ} (l : a.length = 4) (e : (fileR n F.1).checkC I.cv x.1.b x.1.cap (a ++ q) p L = true) : let r := rdF (wit L decW x.2) (osF F.1); let y := (raL I.o r).1
    decW (dg (a.map x.2) 0) = (if n then I.o.H DomainTagNumber.it [y, zero I.o] else y) ∧ ∀ z ∈ r, rrU c net chw m φ G D0 D z.1.1 z.1.2 := by
  obtain ⟨-, -, e⟩ := relC_sound (hy_cf gr) (cf_on f I) s.1 s.2.1 s.2.2 (file_nat n F.1) e
  rw [fileR] at e; dsimp only at e; rw [chF_val] at e
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := a <;> cases l
  simp only [fileOk, Bool.and_eq_true, all_eq_true, any_eq_true, mem_range, beq_iff_eq] at k
  refine ⟨(cons.inj e).1.symm, fun z u => decide_eq_true ?_⟩
  obtain ⟨g, l, t⟩ := grpPairs ((rdF (wit L decW x.2) (osF F.1)).map (·.1)) (q.map x.2) (by rw [rdF, map_map, flatMap_map]; exact (cons.inj e).2.symm) _ (mem_map_of_mem u)
  replace l : g < F.1 := by simpa [rdF, osF] using l
  obtain ⟨j, v, w⟩ := k.1.2 g l
  obtain ⟨a, b, y, z⟩ := downL (c := c.at F) (net := net) (chw := chw) (m := m) k.1.1.1.1 k.1.1.1.2 k.1.1.2 k.2 gr x.2 s.1 s.2.1 (tableC_holds s.2.2) g l
  exact ⟨_, j, v, a, b, w ▸ y, w ▸ z ▸ t.1, w ▸ z ▸ t.2, rfl⟩
omit gr s k in
set_option maxRecDepth 100000 in
/-- at the fixed parameters only the compiled check remains -/
theorem fileOk_pin {k G b cap q ch vx p L} (g : G = 10 ∨ G = 4) (h : BlakeRowVerifier.check ((pinU k).at (fileU k G)) b cap q ch vx p L = true) : fileOk (pinU k) (phiU k) 15 (fileU k G) b cap q ch vx p L = true := by
  have y : ∀ G ∈ [10, 4], ({ pin with G } : Par).lay = true := by decide +kernel
  simp only [fileOk, Bool.and_eq_true, all_eq_true, any_eq_true, mem_range, beq_iff_eq]
  refine ⟨⟨⟨⟨pin_ok, y G (by simpa using g)⟩, pin_lay.2⟩, fun j (l : j < G) => ?_⟩, h⟩
  obtain rfl | rfl := g; exacts [⟨j, by omega, if_pos l⟩, ⟨10 + j, by omega, (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])⟩]
#print axioms rrU_empty
#print axioms fileOk_pin
end CompiledCircuits.BlakeRowVerifier
