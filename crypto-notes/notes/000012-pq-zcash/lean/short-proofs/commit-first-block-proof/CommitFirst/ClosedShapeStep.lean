import CommitFirst.AdmittedRowImages
import CommitFirst.OneTreeCompleteness
import CommitFirst.RandomOracleStep
/-! The error of every round, and extraction for the proof as bytes, at the shapes of the page. The extractor reads the log of oracle calls.
The hypotheses left are the layout's dimensions and one executable test on the files, and the witness is an assignment of the block circuit. -/
namespace CommitFirst.ByteVerifier
open TerminalVerifier (D4)
open LayoutChecks UniformProbability
/-- the fast, middle and short shapes, each with the number of rows of its first table -/
def pageShapes : List (List ℕ × ℕ) :=
  [([14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4,1,1,0,0,3], 103),
   ([14,11,6855,21,1490,16374,22,65,7,7,1,0,0,0,4,4,3,8,4230,19,34,34,181,16,1,4,1,1,0,0,3], 103),
   ([13,10,6566,22,1525,17548,23,65,7,7,1,0,0,0,4,4,3,8,4165,19,33,34,181,16,1,4,1,1,0,0,3], 110)]
/-- The hypothesis `Cert` of the soundness theorems, or `Cert1` for one tree, holds at all four shapes. It bounds the rounds outside `Sh.fr`: one that grinds
g bits is charged 2^g / 2^132. No round of the three-tree shapes grinds more than 23. -/
theorem shapes_certified : (fFast.Cert ∧ fMid.Cert ∧ fShort.Cert ∧ oOneTree.Cert1) ∧
    (∀ s ∈ [fFast, fMid, fShort, oOneTree], s.lam = 132) ∧ ∀ s ∈ [fFast, fMid, fShort], ∀ r ∈ s.rounds, r.g ≤ 23 :=
  ⟨⟨fFast_cert, fMid_cert, fShort_cert, oOneTree_cert⟩, by decide +kernel, by decide +kernel⟩
attribute [local irreducible] parseF chkW decW chP Pr fitF in
/-- b is the layout, c the circuit, A the prover, and Q bounds the calls of prover and verifier together. -/
theorem step_shapes {l : List ℕ} {rows : ℕ} (hl : (l, rows) ∈ pageShapes) (b c : ByteArray) (ht : Hint)
    (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = rows) (f : fitF (cnOf l) 4 b c 65 3 ht = true) (cid : D4) (Q : ℕ) (A : OP ByteArray) :
    haveI : Fact (cOk = true) := ⟨cOk_true⟩
    let m : Img := ⟨l, b⟩; let W := A.bind (chkW m.s cid b)
    W.Dep Q → Pr (fun G => W.run G = 0 ∧ ¬ ∃ R ∈ (decW m.s cid b (A.run G)).run G, ∃ a ∈ chP G 0 (msgs m.s R) 0 cid,
      let τ := trOf m.s (W.log G []) R a
      d4 τ.1.M[0]! 0 = .rd (A.run G) 0 ∧ m.Got (fun x v => Seal c 65 3 (Leaf.d4 x 0) (tabOf b (cnOf l) ht v)) τ) ≤
      Q * (1 / 2 ^ 132 + 4 * Q / 2 ^ 256) := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  intro m W d
  have k := (fitF_ok (v := 0) (x := 0) f).1.2
  have ok : m.Ok ∧ m.s.lane = 0 ∧ 132 ≤ m.s.lam := by
    simp only [pageShapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fFast_Ok b h k.2 k.1, rfl, le_of_eq rfl⟩
    · exact ⟨fMid_Ok b h k.2 k.1, rfl, le_of_eq rfl⟩
    · exact ⟨fShort_Ok b h k.2 k.1, rfl, le_of_eq rfl⟩
  have := fc_step (lane := 0) (lam := 132) (Q := Q) (Adm := (· = cid)) (img := fun _ => m)
    (Wit := fun _ x v => Seal c 65 3 (Leaf.d4 x 0) (tabOf b (cnOf l) ht v))
    (fun _ _ => ⟨ok.1, ok.2.1, ok.2.2, fun _ _ r => (fitF_ok f).2 r⟩) (A.bind fun w => .ret (cid, w))
  have e : OP.bind (fun o : D4 × ByteArray => chkW m.s o.1 m.b o.2) (A.bind fun w => .ret (cid, w)) = W := bind_assoc _ _ _
  have r : ∀ G, OP.run G (A.bind fun w => .ret (cid, w)) = (cid, A.run G) := fun G => run_bind _
  simp only [e, r, true_and] at this
  exact this d
attribute [local irreducible] parseF fitF HB in
/-- Every round of the verifier's schedule, in the front as in the opening: at most 2^g / 2^132 of the challenges of a round that grinds g bits are bad,
and if none is bad and the verifier accepts columns of the committed tables, those tables give an assignment of the circuit c. -/
theorem rounds_shapes {l : List ℕ} {rows : ℕ} (hl : (l, rows) ∈ pageShapes) (b c : ByteArray) (ht : Hint)
    (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = rows) (f : fitF (cnOf l) 4 b c 65 3 ht = true) :
    haveI : Fact (cOk = true) := ⟨cOk_true⟩
    let m : Img := ⟨l, b⟩
    (m.s.rounds.length = 70 ∧ ∀ r ∈ m.s.rounds, r.g ≤ 23) ∧
    HB (1 / 2 ^ 132) m.s.rounds 0 fun τ => ∀ col, verdict (alg m.s b τ.1 col) = 0 → range m.s τ.1 = true → Opd m.s τ col →
      m.Got (fun x v => Seal c 65 3 (Leaf.d4 x 0) (tabOf b (cnOf l) ht v)) τ := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  intro m
  have k := (fitF_ok (v := 0) (x := 0) f).1.2
  have ok : m.Ok ∧ m.s.lam = 132 ∧ m.s ∈ [fFast, fMid, fShort] := by
    simp only [pageShapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fFast_Ok b h k.2 k.1, rfl, by simp [show m.s = fFast by unfold Img.s shL; dsimp only [m]; rw [h.1, h.2]; rfl]⟩
    · exact ⟨fMid_Ok b h k.2 k.1, rfl, by simp [show m.s = fMid by unfold Img.s shL; dsimp only [m]; rw [h.1, h.2]; rfl]⟩
    · exact ⟨fShort_Ok b h k.2 k.1, rfl, by simp [show m.s = fShort by unfold Img.s shL; dsimp only [m]; rw [h.1, h.2]; rfl]⟩
  have n : ∀ s ∈ [fFast, fMid, fShort], s.rounds.length = 70 := by decide +kernel
  exact ⟨⟨n _ ok.2.2, shapes_certified.2.2 _ ok.2.2⟩, ok.2.1 ▸ Img.safe ok.1 fun _ _ r => (fitF_ok f).2 r⟩
attribute [local irreducible] parseF fitF HB in
/-- The same with one tree. Its rounds are numbered from 1, and place 0 of the transcript repeats place 1. -/
theorem rounds_oneTree (b c : ByteArray) (ht : Hint) (h : (parseF b).d.NI = 11 ∧ (parseF b).d.RD = 328) :
    haveI : Fact (cOk = true) := ⟨cOk_true⟩
    let m : Img := ⟨oneL [17,12,6533,19,364,4869,15,65,5,7,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,1,1,0,0,3], b⟩
    fitF (cnOf m.l) 4 b c 65 3 ht = true → (∀ r ∈ m.s.rounds1, r.g ≤ 15) ∧
    HB (1 / 2 ^ 132) m.s.rounds1 1 fun τ => τ.1.M[0]! = τ.1.M[1]! ∧ τ.1.C[0]! = τ.1.C[1]! → ∀ col, verdict (alg1 m.s τ.1 b col) = 0 →
      range1 m.s τ.1 = true → Opd1 m.s τ col → m.Got1 (fun x v => Seal c 65 3 (Leaf.d4 x 0) (tabOf b (cnOf m.l) ht v)) τ := by
  haveI : Fact (cOk = true) := ⟨cOk_true⟩
  intro m f
  have k := (fitF_ok (v := 0) (x := 0) f).1.2
  have e : m.s = { oOneTree with J2 := 1, mt2 := 1, pE := 364 } := by unfold Img.s shL; dsimp only [m]; rw [h.1, h.2]; rfl
  exact ⟨by rw [e]; decide +kernel, Img.safe1 (oOneTree_Ok b h k.2 k.1) fun _ _ r => (fitF_ok f).2 r⟩
/-- the bound is below 1/2 at 1.35 · 2^126 calls and above 1 at 2^127 -/
theorem step_range : let b := fun Q : ℕ => (Q : ℚ) * (1 / 2 ^ 132 + 4 * Q / 2 ^ 256)
    b (135 * 2 ^ 126 / 100) < 1 / 2 ∧ 1 < b (2 ^ 127) := by decide +kernel
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.shapes_certified
#print axioms CommitFirst.ByteVerifier.step_shapes
#print axioms CommitFirst.ByteVerifier.rounds_shapes
#print axioms CommitFirst.ByteVerifier.rounds_oneTree
#print axioms CommitFirst.ByteVerifier.step_range
