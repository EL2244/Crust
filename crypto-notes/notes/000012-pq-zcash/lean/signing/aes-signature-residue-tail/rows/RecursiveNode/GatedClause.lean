import RecursiveNode.RowFrames
/-! The gated action clause of rl: the opening of file O's word with all port bits 0, and the word that rl's glue reads. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory List
def off (A : Alg W N B) (v : Vars W N B) : Vars W N B := ⟨v.w, v.n, fun _ => A.cB false⟩
/-- ports: v ? item : child's root; child's root; file O's word -/
def clR : Rel Ck := ⟨fun _ _ => [], fun _ v => v.w 0, fun A v => [A.sel (v.b 3) (A.H DomainTagNumber.it [v.w 1, v.w 2]) (v.w 3), v.w 3, A.H 1041 (v.w 1 :: v.w 2 :: A.n (v.n 1) :: pws A (off A v))]⟩
theorem cl_nat : clR.Natural := fun {_ _ _ _ _ _ f A A'} h v => ⟨rfl, rfl, by
  have e : off A' (after f v) = after f (off A v) := by simp only [off, after, Function.comp_def, h.cB]
  simp only [clR, e, h.H, h.sel, map_cons, map_nil, h.n, pws_hom h]; rfl⟩
variable {I : Inst} {P : LedgerRules.ChainCircuits.Par} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U} {x : Ob} {p : Prog} {L : Lay}
/-- file O's step is true, uses no port, and the word a is its root if v, else the child's root k -/
theorem cl_ok (s : x.Sat RealLg) {R D e j v y a k} (nc : NC I.o.H (zero I.o) D) (vt : P.vt.Nat) (h : clR.Holds I.o v y (a :: k :: (grp ((p.port.map (·.2)).map x.2)).map decW))
    (c : (oR P e R).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true) (u : (1041, v.w 1 :: v.w 2 :: (val I.o).n (v.n 1) :: pws (val I.o) (off (val I.o) v)) ∈ D) : let i := (cutQuad P false true e 8 R).inp (wit L decW x.2); let t : StStep W4 := .baseStep (.v i.1 i.2)
    (1041, i.1.D (val I.o) :: i.1.anc :: (val I.o).n i.2.e :: (wordsQuad (val I.o) i.2.hr (i.2.hist.take 8)).tail) ∈ D →
    (∀ kn, t.ok I.o P (outQuad P true e 8) sg d alg lk rr kn) ∧ a = (if v.b 3 then t.root I.o else k) ∧ ∀ r ∈ i.2.hist.take 8, r.b (val I.o) 0 = false := fun b => by
  obtain ⟨_, _, ⟨g, rfl, rfl⟩, w, -⟩ := leaf_rows real_graph I.real s.1 s.2.1 s.2.2 (o_nat vt) c
  have q1 := cons.inj h.2.2; have q2 := cons.inj q1.2; have z := cons.inj (nc.args u b (cons.inj (q2.2.trans w)).1).2; have z' := cons.inj z.2
  refine ⟨fun _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 g⟩))⟩, q1.1.symm.trans (by rw [z.1, z'.1, q2.1]; cases v.b 3 <;> rfl), fun r m => ?_⟩
  obtain ⟨_, -, y⟩ := mem_map.1 (tie I.num (cons.inj z'.2).2 ▸ mem_map_of_mem m); exact (congrArg (·.2.2) y).symm
#print axioms cl_ok
end CompiledCircuits.FrameRows
