import Planted.Facts
import Acceptance.AcceptanceProofs.EmptyBlocks
/-! A chain at the toy parameters c0 that the ledger rules accept: a block that mints a note of 10, then a block whose form names it.
The ledger rules read no proof, so the stubs are zeros. -/
namespace ByteValidator.Witness
open PlantedCases ExecLedger LedgerBytes
/-- The block at height y with the given twelve columns. -/
def blkAt (y : Nat) (l : List Str) : Str := le 4 y ++ zero 192 ++ l.flatMap fun x => lebE 5 x.length ++ x
def note : Note := nt (zero 64) al0 0 10
def mintBlk : Str := blkAt 1 (([0, 1] ++ H (note.owc c0) ++ zero 12 ++ le 7 10) :: .replicate 11 [])
/-- Outputs of 9 and 0, and a fee of 1. -/
def pay : Form := fm 1 (le 32 1) [(out (le 32 1) 0 9).cm c0, (out (le 32 1) 1 0).cm c0] [note.nf c0 0, dum 1]
def payBlk : Str := blkAt 2 [[0, 0], le 9 pay.w ++ [0, 0], pay.as.flatten, pay.cms.flatten, pay.nf.flatten, [], [], [], zero 600, [1, 0, 0, 0, 0, 1, 1], [0], []]
def net : Net := ⟨[[(1, zero 32)]]⟩
/-- A log that answers every point. -/
def fullLog : Log := fun _ => some fun _ => ⟨zero 64, rfl⟩
/-- The steps of payBlk that use no hash table. -/
def plain (s : LS) : Option Unit := do
  let cs ← cols payBlk
  let u ← rdBlk c0 s.len payBlk.length cs
  let v ← ([pay].mapM (ext c0) : Rd _) u.2
  let ys ← mines c0 net fullLog s [pay] v.1
  let an ← s.anc.head?
  let _ ← nx c0 fullLog s an [] [pay]
  let w ← (if ys.isEmpty then some ([], v.2) else rlog v.2)
  let l ← (moves c0 payBlk s.len).run' cs
  let _ ← spend c0 s l.2 [] [pay]
  test (s.names.isEmpty ∧ u.1.1.length = 0 ∧ u.1.2 = [pay] ∧ (∀ x ∈ w.2, x = []) ∧ w.1 = [([0], [])] ∧ (ys.flatMap (·.st)).length = 1 ∧
    ys.flatMap (·.ids) = l.2.flatMap (·.2.ids) ∧ signsB ys l.1)
def runs : Bool := (ledgerV c0 net fullLog [mintBlk]).any fun r => (plain r.1).isSome
def minted : Bool := (parse c0 [mintBlk]).all (·.mints.map (·.cm c0) == [note.cm c0])
def differ : Bool := note.nf c0 0 != dum 1
fast runs minted differ
theorem computed : runs = true ∧ minted = true ∧ differ = true := by fast_decide
theorem step_pay {s ch ys u} (I : Inv c0 fullLog s ch ys) (h : plain s = some u) : ∃ s' k, s.step c0 net fullLog payBlk = some (s', k) ∧ k.ys.map (·.f) = [pay] := by
  simp only [plain, bind, Option.bind_eq_some_iff, test_eq] at h
  obtain ⟨cs, h1, ⟨⟨ms, fs⟩, r0⟩, h2, ⟨xs, r1⟩, h3, zs, h6, an, h8, x, h9, w, h10, l, h13, p, h14, e, m, rfl, h11, w1, n, h7⟩ := h
  obtain rfl := List.length_eq_zero_iff.1 m
  obtain ⟨z, n⟩ := List.length_eq_one_iff.1 n
  have d : note.nf c0 0 ≠ dum 1 := by simpa [differ] using computed.2.2
  have c : ∀ a, a ∉ s.names := fun _ => Std.HashSet.not_mem_of_isEmpty e
  obtain ⟨nm, h5⟩ : ∃ S, ([pay].flatMap (·.slots c0)).foldlM (file1 c0) s.names = some S := by
    simp [Form.slots, List.range_succ, file1, Slot.filed, pay, fm, Std.HashSet.contains_insert, Cfg.ix, Cfg.era, c0, c]
    exact d
  exact ⟨_, _, step_of (ls := [([z], [])]) h1 h2 h3 (by simp) h5 h6 h8 h9 h10 h11 (by rw [n, w1]; simp [cover, once, test, Std.HashSet.size_insert]) h13 h7 h14, (mines_ok I h6).1⟩
/-- The hypotheses of run_ok hold together, at the state after the mint and a block whose form shows the minted note. -/
theorem ledger_runs : ∃ s ch ys s' ks, c0.Ok ∧ Inv c0 fullLog s ch ys ∧ ch.mints.map (·.cm c0) = [note.cm c0] ∧
    LS.run c0 net fullLog s [payBlk] = some (s', ks) ∧ (ks.flatMap (·.ys)).map (·.f) = [pay] ∧ pay.Shows c0 0 note := by
  have b := computed.2.1
  obtain ⟨⟨s, ks⟩, e, u⟩ := (Option.any_eq_true _ _).1 computed.1
  obtain ⟨ok, ch, p, -, I, -⟩ := all_ok e
  obtain ⟨s', k, v, y⟩ := step_pay I (Option.isSome_iff_exists.1 u).choose_spec
  rw [minted, p] at b
  exact ⟨s, ch, _, s', [k], ok, I, by simpa using b, by rw [LS.run, v]; rfl, by simpa using y, by decide, 0, by decide, .inl rfl⟩
end ByteValidator.Witness
#print axioms ByteValidator.Witness.ledger_runs
