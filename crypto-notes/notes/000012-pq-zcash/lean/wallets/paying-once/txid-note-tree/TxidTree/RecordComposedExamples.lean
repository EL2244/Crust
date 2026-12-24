import TxidTree.RecordComposed
import TxidTree.TypedPathExamples
/-! claim_sound is not void; deleting the test of the record's fields, or the leftmost bit, lets a false record pass. -/
namespace LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
open Safe
def Qr : Par := { off := fun c => c == .gapLo || c == .gapHi }
def c0 : Term := linkQuad (val o) (n 0) 0 0 (topQuad o (sortW o (setOf P false vs 0)))
theorem c0_eq : chQuad o false (setOf P false vs) 1 = c0 := by rw [chQuad]; show linkQuad _ (chQuad _ _ _ 0) _ _ _ = _; rw [chQuad]; rfl
def ZT := [o.H DomainTagNumber.leaf [n 0, n 1, n 3, n 5], o.H DomainTagNumber.leaf [n 5, n 7, n 8, n 9], o.H DomainTagNumber.leaf [n 9, I, I, I], n 0]
def Z0 := [o.H DomainTagNumber.leaf [n 0, I, I, I], n 0, n 0, n 0]
def FL := (filedB 1 e1).reverse
def row (lo : U) (g : Term) := mkRowQuad o 2 0 c0 (n 0) 1 lo false none (sortW o S) ((sortW o S).idxOf g)
def rowC (r : Row Term U Bool) : List (Call Term) := (DomainTagNumber.record, r.w (val o) 0 :: (val o).pk (r.n (val o) 1) (r.n (val o) 0) (r.n (val o) 2) 0 :: r.q (val o) 3) ::
  [(DomainTagNumber.leaf, r.q (val o) 0), (DomainTagNumber.quad, r.q (val o) 1), (DomainTagNumber.quad, r.q (val o) 2)]
def DC := nodeCalls o P 2 1 e1 ++ digCalls o 1045 FL ++ [0, 1].flatMap (fun lo => S.flatMap fun g => rowC (row lo g)) ++
  [(DomainTagNumber.leaf, [n 9, I, I, I]), (DomainTagNumber.leaf, [n 0, I, I, I]), (DomainTagNumber.record, c0 :: (val o).pk 1 1 0 0 :: Z0)]
theorem wf1 : ∀ b ∈ e1, Wf o 2 b := by unfold Wf; decide +kernel
theorem nb1 : nodeCalls o P 2 1 e1 ⊆ DC := sb (by decide +kernel)
/-- the true lists, under a record whose lo field is lo -/
theorem claimAt (lo : U) (l : lo = 0 ∨ lo = 1) (off : Bool) (h : off = true ∨ lo = 1) : Claim o DC 1045 B false off Qr false 2 2 1 1 (rtB o P 2 1 e1) c0 (linkQuad (val o) c0 1 lo ZT 0) := by
  have ch : Ch o DC 1045 (zero o) FL (dig o 1045 FL) := ch_dig (sb (by decide +kernel))
  obtain ⟨k, a, e⟩ := open_live (tl := 1045) (M := B) (covB_live (P := P) (f := 1) (by decide) nb1 wf1 (by simp [e1, ds])) _ _ ch
  have rd : ∀ g ∈ FL, Qr.ok (rowQuad (val o) Qr false 2 (linkQuad (val o) c0 1 lo ZT 0) (row lo g)) = true ∧ (row lo g).b (val o) 0 = true ∧ g ∈ (row lo g).q (val o) 0 ∧ ∀ y ∈ rowC (row lo g), y ∈ DC := by
    rcases l with rfl | rfl <;> decide +kernel
  refine ⟨_, k, a, here_live ch fun g m L t => ?_, 0, _, _, _, _, n 5, n 9, I, _, _, _, _, 1, lo, 0,
    .leaf (b := n 1) (c := n 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    .leaf (b := n 7) (c := n 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    .leaf (b := I) (c := I) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), .nil,
    by rw [e]; decide +kernel, by decide +kernel, .inl rfl, by rcases l with rfl | rfl <;> decide +kernel, rfl, h.imp id fun e => ⟨rfl, e, rfl⟩⟩
  obtain ⟨r1, r2, r3, r4⟩ := rd g m
  refine .read r1 r2 r3 (r4 _ (.head _)) (fun l le => r4 _ ?_) t
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [rowC]
theorem instC : linkQuad (val o) c0 1 1 ZT 0 = chQuad o false (setOf P false vs) 2 := by
  obtain ⟨w, h⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (go vs.reverse).isSome = true)
  have r := go_run _ _ h; rw [List.reverse_reverse] at r
  exact claim_sound (D := DC) (tl := 1045) (M := B) (Q := Qr) (f := 1) (bs := ds) (dB := 2) (cv := false) (d := 2)
    ⟨fun _ => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ od (fun _ _ _ _ e => by simp only [symOps, Term.num.injEq] at e; omega) (nc _) (by decide +kernel) r
    (by simp [vs]) (by decide) (by decide +kernel) rfl rfl rfl nb1 wf1 (by rw [show chQuad o false (setOf P false vs) (1 : U).toNat = c0 from c0_eq]; exact claimAt 1 (.inr rfl) false (.inr rfl))
/-- fields untested: the true file on the true c_0 with lo = 0 passes, and is not the record -/
theorem del_fields : Claim o DC 1045 B false true Qr false 2 2 1 1 (rtB o P 2 1 e1) c0 (linkQuad (val o) c0 1 0 ZT 0) ∧ linkQuad (val o) c0 1 0 ZT 0 ≠ chQuad o false (setOf P false vs) 2 :=
  ⟨claimAt 0 (.inl rfl) true (.inl rfl), by rw [← instC]; decide +kernel⟩
/-- leftmost bit deleted: the empty file passes for a busy epoch -/
theorem del_left : Claim o DC 1045 B true false Qr false 2 2 1 1 (rtB o P 2 1 e1) c0 (linkQuad (val o) c0 1 1 Z0 0) ∧ linkQuad (val o) c0 1 1 Z0 0 ≠ chQuad o false (setOf P false vs) 2 := by
  obtain ⟨k, a, e⟩ := open_live (tl := 1045) (M := B) (skip_any_omits (P := P) (f := 1) (by decide) nb1 fun b m => (wf1 b m).1) (zero o) _ .nil
  exact ⟨⟨_, k, a, .nil, 0, _, _, _, _, I, I, I, _, _, _, _, 1, 1, 0,
    .leaf (b := I) (c := I) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), .nil, .nil, .nil,
    by rw [e]; decide +kernel, by decide +kernel, .inl rfl, by decide +kernel, rfl, .inr ⟨rfl, rfl, rfl⟩⟩, by rw [← instC]; decide +kernel⟩
-- level untested: T_f itself has a fact at level 0 that lists nothing, so the empty file of del_left would pass
example : OpenF o DC 1045 B false 1 2 (.bl 0 true) (rtB o P 2 1 e1) (zero o) (zero o) 0 := .skip rfl
/-! Kernel-checked: under such a record the base history check takes a respend by one read (note born and spent in epoch 0). -/
abbrev q := symOps le'
def ka := kaOf (val q) false (n 1)
def k0 := linkQuad (val q) (n 0) 0 0 (topQuad q (sortW q [finOf (val q) P false ka 0]))
def ps : List (Bool × Term × U) := (true, n 1, 0) :: List.replicate (P.C - 1) (false, n 1, 0)
def rows (lo : U) : List (Row Term U Bool) := [portQuad q false false 2 ps 0] ++ ps.zipIdx.map (fun y => ⟨[], [], [y.2 == 0], []⟩) ++ [mkRowQuad q 1 1 k0 ka 1 lo false (some 0) [] 0]
theorem respend : let t (lo r : U) := P.ok (chkQuad (val q) P false false 1 1 (linkQuad (val q) k0 1 lo (topQuad q [])) 2 ps (rows r)); t 0 0 = true ∧ t 1 0 = false ∧ t 1 1 = false := by decide +kernel
end LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.instC
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.del_fields
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.del_left
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.respend
