import CellSpec.StandardModeGadgets
import CellSpec.WideSoundness
import CircuitAlgebra.WitnessTapes
/-! Programs over the extension field with BLAKE3 calls, their meaning as a relation on registers, and a checker for them. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Recursion
open TowerField RowChecker Leaf Cell
inductive Op
  | lin (ts : List (T × Reg)) (c : T)
  /-- a free word -/
  | inp
  | dot (ps : List (Reg × Reg)) (c : Reg)
  | mulk (a b : Reg)
  | enf (ps : List (Reg × Reg)) (c : Reg)
  | eq (a b : Reg)
  /-- A compression with counter t and control word ctl. Its registers are the key, the message, the output and the second half of the output. -/
  | call (t ctl : Reg) (ins : List (Option Reg)) (cur : List Reg) (hi : Bool)
  /-- go on at another place of the circuit -/
  | jump (k : Nat)
def Op.outs : Op → Nat
  | .enf .. | .eq .. | .jump _ => 0
  | .call .. => 20
  | _ => 1
def dg (x : Nat → K) (j : Nat) : Dg := ⟨x j, x (j + 1), x (j + 2), x (j + 3)⟩
/-- The op holds, with its results in the registers from n on. In narrow shapes bit 63 of ctl asks for the second half. -/
def Op.Holds (wide : Bool) (v : Reg → T) (n : Nat) : Op → Prop
  | .lin ts c => v n = linV v ts c
  | .inp => v n = kT (v n).c0
  | .dot ps c => v n = fadd (dotV v ps) (v c)
  | .mulk a b => v n = fmul (v a) (v b)
  | .enf ps c => dotV v ps = v c
  | .eq a b => v a = v b
  | .call t ctl ins cur hi => let x := fun u => (v (n + u)).c0; let m := (dg x 4).l ++ (dg x 8).l
      (∀ u < 20, v (n + u) = kT (x u)) ∧ (∀ u < 12, ∀ r, ins.getD u none = some r → v (n + u) = v r) ∧
      (∀ len fl, okf len fl (v ctl).c0 → dg x 12 = Leaf.cmp (v t).c0 len fl (dg x 0) m ∧
        (hi → (wide = false → (v ctl).c0.getLsbD 63) → dg x 16 = cmpHi (v t).c0 len fl (dg x 0) m)) ∧
      ∀ u < 12, (v ctl).c0.getLsbD (57 + u / 2) → ∀ r, cur[u % 4]? = some r → v (n + u) = v r
  | .jump _ => True
def HoldsAll (wide : Bool) (v : Reg → T) : Nat → List Op → Prop
  | _, [] => True
  | n, o :: l => o.Holds wide v n ∧ HoldsAll wide v (n + o.outs) l
/-- the values v of the registers extend the inputs and meet every op -/
def Accepts (wide : Bool) (prog : List Op) (inputs : List K) (v : Reg → T) : Prop :=
  (∀ i < inputs.length, v i = kT (inputs.getD i 0)) ∧ HoldsAll wide v inputs.length prog
/-- the values that an assignment gives to registers, each a fixed sum of its words -/
def values (r : Array Lc) (w : Nat → K) : Reg → T := fun i => lcv w (r.getD i [])
def hiCol (wide : Bool) : Nat := if wide then 190 else 180
/-- the words of a block that hold the second half of the output -/
def HiAt (wide : Bool) (z : Nat → K) : Prop := ∀ len fl, okf len fl (z 167) → (wide = false → (z 167).getLsbD 63) →
  dg z (hiCol wide) = cmpHi (z 166) len fl (dg z 176) ((dg z 168).l ++ (dg z 172).l)
theorem HiAt.narrow' {z : Nat → K} {j len fl}
    (a : flat [z j, z (j + 1), z (j + 2), z (j + 3)] = (List.range 8).map fun i => BlakeCompression.rd (BlakeCompression.rounds 7 (flat [z 176, z 177, z 178, z 179] ++ BlakeCompression.IV.take 4 ++
      [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, (z 167).extractLsb' 0 32 &&& 0xff#32, (z 167).extractLsb' 32 32 &&& 0xff#32])
      (flat [z 168, z 169, z 170, z 171, z 172, z 173, z 174, z 175])) (i + 8) ^^^ BlakeCompression.rd (flat [z 176, z 177, z 178, z 179]) i)
    (b : (z 167).extractLsb' 0 32 &&& 0xff#32 = .ofNat 32 len) (c : (z 167).extractLsb' 32 32 &&& 0xff#32 = .ofNat 32 fl) :
    dg z j = cmpHi (z 166) len fl (dg z 176) ((dg z 168).l ++ (dg z 172).l) := by
  rw [b, c] at a; unfold cmpHi; refine Eq.trans ?_ (congrArg (fun x => ofL (unflat x)) a)
  simp [dg, flat, unflat, join, ofL, -BitVec.extractLsb'_zero]
theorem HiAt.narrow {z} (h : HiRel z) : HiAt false z := fun len fl c b => by
  simp only [okf, Bool.and_eq_true, beq_iff_eq] at c; exact HiAt.narrow' (h c.1.1 (b rfl)) c.1.2 c.2
theorem HiAt.wide {z} (h : Wide.Sat z) : HiAt true z := fun len fl c _ => by
  simp only [okf, Bool.and_eq_true, beq_iff_eq] at c; exact HiAt.narrow' (Wide.wide_high z h c.1.1) c.1.2 c.2
variable [X : Ctx]
/-- places in the circuit, as advice: fresh words so far, next hash block, next adder -/
abbrev Marks := Nat → Nat × Nat × Nat
def jump (m : Marks) (k : Nat) : M Unit := modify fun s => { s with i := (m k).1, nh := (m k).2.1, na := (m k).2.2 }
class HX (wide : Bool) : Prop where h : ∀ z, X.BS z → HiAt wide z
def need (r : RowChecker.Row) : C fun w => r.Holds w := do
  let q := normR r; let j := X.find q
  if h : X.R[j]? = some q then
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨fun w hw => (holds_norm w r).1 (hw.2.2.1 _ (Array.mem_of_getElem? h))⟩
  else throw s!"row missing at word {(← get).i} hash {(← get).nh}"
/-- equality, word by word -/
def needEq (a b : Lc) : C fun w => lcv w a = lcv w b := do
  let l := a ++ b
  let ⟨x⟩ ← need ⟨[], l.map fun e => (e.1, kT e.2.c0)⟩; let ⟨y⟩ ← need ⟨[], l.map fun e => (e.1, kT e.2.c1)⟩; let ⟨z⟩ ← need ⟨[], l.map fun e => (e.1, kT e.2.c2)⟩
  pure ⟨by
    sp; have c := comps w l; simp only [Row.Holds, dotv, c] at x y z
    rw [← fadd_eq, ← lcv_append]; exact T.ext (kT_inj (a := 0#64) x) (kT_inj (a := 0#64) y) (kT_inj (a := 0#64) z)⟩
def col : M Nat := modifyGet fun s => (X.cols.getD s.i 0, { s with i := s.i + 1 })
def callCol (wide : Bool) (b u : Nat) : Nat := 256 * b + if u < 12 then inW u else if u < 16 then 172 + u else hiCol wide + (u - 16)
def Op.reads : Op → List Reg
  | .lin ts _ => ts.map (·.2)
  | .dot ps c | .enf ps c => c :: (ps.map (·.1) ++ ps.map (·.2))
  | .mulk a b | .eq a b => [a, b]
  | .call t ctl ins cur _ => t :: ctl :: (ins.filterMap id ++ cur)
  | _ => []
omit X in theorem lin_congr {v u : Reg → T} (c) : ∀ ts : List (T × Reg), (∀ r ∈ ts.map (·.2), v r = u r) → linV v ts c = linV u ts c
  | [], _ => rfl
  | t :: ts, h => by rw [linV, linV, h t.2 (by simp), lin_congr c ts fun r m => h r (List.mem_cons_of_mem _ m)]
omit X in theorem dot_congr {v u : Reg → T} : ∀ ps : List (Reg × Reg), (∀ p ∈ ps, v p.1 = u p.1 ∧ v p.2 = u p.2) → dotV v ps = dotV u ps
  | [], _ => rfl
  | p :: ps, h => by rw [dotV, dotV, (h p (by simp)).1, (h p (by simp)).2, dot_congr ps fun r m => h r (List.mem_cons_of_mem _ m)]
def callG (wide : Bool) [Y : HX wide] (L : Reg → Lc) (t ctl : Reg) (ins : List (Option Reg)) (cur : List Reg) (hi : Bool) : G Nat fun b w =>
    ∀ n (v : Reg → T), (∀ r ∈ (Op.call t ctl ins cur hi).reads, v r = lcv w (L r)) → (∀ u < 20, v (n + u) = kT (w (callCol wide b u))) → (Op.call t ctl ins cur hi).Holds wide v n := do
  let b := (← get).nh
  let ⟨r, h⟩ ← block (vr (256 * b + 166)) (vr (256 * b + 167)) (vd (256 * b + 176)) (vd (256 * b + 168)) (vd (256 * b + 172))
  let ⟨e1⟩ ← eqd r.1 (vd (256 * b + 184)); let ⟨e2⟩ ← eqd r.2 (vd (256 * b + 180))
  modify fun s => { s with i := s.i + ins.count none }
  let ⟨ht⟩ ← needEq (var (256 * b + 166)) (L t); let ⟨hc⟩ ← needEq (var (256 * b + 167)) (L ctl)
  let ⟨hin⟩ ← allC (fun u w => ∀ r, ins.getD u none = some r → kT (w (256 * b + inW u)) = lcv w (L r)) (fun u => match ins.getD u none with
    | none => pure ⟨fun _ _ _ => nofun⟩
    | some r => do let ⟨x⟩ ← needEq (var (256 * b + inW u)) (L r); pure ⟨fun w hw _ e => by cases e; rw [← x w hw, lcv_var]⟩) 12
  let ⟨hcur⟩ ← allC (fun u w => ∀ r, cur[u]? = some r → kT (w (256 * b + 180 + u)) = lcv w (L r)) (fun u => match cur[u]? with
    | none => pure ⟨fun _ _ _ => nofun⟩
    | some r => do let ⟨x⟩ ← needEq (var (256 * b + 180 + u)) (L r); pure ⟨fun w hw _ e => by cases e; rw [← x w hw, lcv_var]⟩) 4
  if hb : X.zb ≤ b ∧ b < X.cap then pure ⟨b, by
    sp; intro n v rd out; simp only [Op.reads, List.forall_mem_cons, List.forall_mem_append] at rd
    rw [lcv_var] at ht hc; have et : (v t).c0 = w (256 * b + 166) := by rw [rd.1, ← ht]; rfl
    have ec : (v ctl).c0 = w (256 * b + 167) := by rw [rd.2.1, ← hc]; rfl
    have x : ∀ u < 20, (v (n + u)).c0 = w (callCol wide b u) := fun u hu => by rw [out u hu]; rfl
    have hh := Y.h _ (hw.2.2.2 b hb.1 hb.2)
    rw [e1, e2] at h; simp only [vd, D.e, e_vr] at h
    refine ⟨fun u hu => by dsimp only; rw [x u hu, out u hu], fun u hu r e => ?_, fun len fl c => ⟨?_, fun _ z => ?_⟩, fun u hu z r e => ?_⟩
    · rw [out u (by omega), rd.2.2.1 r (List.mem_filterMap.2 ⟨some r, by rw [List.getD_eq_getElem?_getD] at e; cases g : ins[u]? <;> simp [g] at e; exact e ▸ List.mem_of_getElem? g, rfl⟩), ← hin u hu r e, callCol, if_pos hu]
    · simp (disch := omega) only [dg, x, et]; exact h.1 len fl (ec ▸ c)
    · simp (disch := omega) only [dg, x, et]; exact hh len fl (show okf len fl (w (256 * b + 167)) = true from ec ▸ c) (fun a => show (w (256 * b + 167)).getLsbD 63 = true from ec ▸ z a)
    · rw [rd.2.2.2 r (List.mem_of_getElem? e), ← hcur _ (Nat.mod_lt _ (by omega)) r e, out u (by omega), callCol, if_pos hu]
      have := h.2 u hu (ec ▸ z); interval_cases u <;> exact congrArg kT this⟩
  else throw "block"
/-- the new registers of an op -/
def opG (wide : Bool) [HX wide] (pos : Marks) (L : Reg → Lc) (o : Op) : G (List Lc) fun r w => r.length = o.outs ∧
    ∀ n (v : Reg → T), (∀ r ∈ o.reads, v r = lcv w (L r)) → (∀ i < o.outs, v (n + i) = lcv w (r.getD i [])) → o.Holds wide v n :=
  match o with
  | .lin ts c => pure ⟨[norm (linL X.o L ts c)], fun w hw => ⟨rfl, fun n v a b => by
      have := b 0 (by simp [Op.outs]); simp only [Nat.add_zero, List.getD_cons_zero, lcv_norm, lin_ok hw.1] at this; exact this.trans (lin_congr c ts a).symm⟩⟩
  | .inp => do let c ← col; pure ⟨[var c], fun w hw => ⟨rfl, fun n v a b => by
      have := b 0 (by simp [Op.outs]); simp only [Nat.add_zero, List.getD_cons_zero, lcv_var] at this; simp only [Op.Holds, this]; rfl⟩⟩
  | .dot ps c => do
    let x ← col; let y ← col; let z ← col; let e : Lc := [(x, one), (y, yT), (z, y2T)]
    let ⟨h⟩ ← need ⟨ps.map fun p => (L p.1, L p.2), e ++ L c⟩
    pure ⟨[e], fun w hw => ⟨rfl, fun n v a b => by
      have := b 0 (by simp [Op.outs]); have h : Row.Holds w _ := h w hw; simp only [Op.reads, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map] at a
      rw [Row.Holds, dot_ok, lcv_append] at h; simp only [Nat.add_zero, List.getD_cons_zero] at this
      rw [Op.Holds, this, a.1, dot_congr (u := fun r => lcv w (L r)) ps fun p m => ⟨a.2.1 p m, a.2.2 p m⟩, fadd_mv h]⟩⟩
  | .mulk p q => do
    let x ← col; let ⟨h⟩ ← need (mulR (L p) (L q) (var x))
    pure ⟨[var x], fun w hw => ⟨rfl, fun n v a b => by
      have := b 0 (by simp [Op.outs]); simp only [Nat.add_zero, List.getD_cons_zero] at this
      rw [Op.Holds, this, a p (by simp [Op.reads]), a q (by simp [Op.reads]), (holds_mul ..).1 (h w hw)]⟩⟩
  | .enf ps c => do
    let ⟨h⟩ ← need ⟨ps.map fun p => (L p.1, L p.2), L c⟩
    pure ⟨[], fun w hw => ⟨rfl, fun n v a b => by
      have h : Row.Holds w _ := h w hw; simp only [Op.reads, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map] at a
      rw [Row.Holds, dot_ok] at h; rw [Op.Holds, a.1, dot_congr (u := fun r => lcv w (L r)) ps fun p m => ⟨a.2.1 p m, a.2.2 p m⟩, h]⟩⟩
  | .eq p q => do
    let ⟨h⟩ ← needEq (L p) (L q)
    pure ⟨[], fun w hw => ⟨rfl, fun n v a b => by rw [Op.Holds, a p (by simp [Op.reads]), a q (by simp [Op.reads]), h w hw]⟩⟩
  | .call t ctl ins cur hi => do
    let ⟨b, h⟩ ← callG wide L t ctl ins cur hi
    pure ⟨(List.range 20).map fun u => var (callCol wide b u), fun w hw => ⟨by simp [Op.outs], fun n v a c => h w hw n v a fun u hu => by
      rw [c u hu, List.getD_eq_getElem?_getD]; simp [hu, lcv_var]⟩⟩
  | .jump k => do jump pos k; pure ⟨[], fun _ _ => ⟨rfl, fun _ _ _ _ => trivial⟩⟩
def runG (wide : Bool) [HX wide] (pos : Marks) : (prog : List Op) → (a : Array Lc) → G (Array Lc) fun r w => (∀ i < a.size, r.getD i [] = a.getD i []) ∧ a.size ≤ r.size ∧
    HoldsAll wide (fun i => lcv w (r.getD i [])) a.size prog
  | [], a => pure ⟨a, fun _ _ => ⟨fun _ _ => rfl, le_rfl, trivial⟩⟩
  | o :: l, a =>
    if hr : o.reads.all (· < a.size) then do
      let ⟨x, hx⟩ ← opG wide pos (a.getD · []) o
      let ⟨r, h⟩ ← runG wide pos l (a ++ x.toArray)
      pure ⟨r, by
        sp; have sz : (a ++ x.toArray).size = a.size + o.outs := by rw [← hx.1]; simp
        have lo : ∀ i < a.size, r.getD i [] = a.getD i [] := fun i hi => (h.1 i (by omega)).trans (by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, hi])
        refine ⟨lo, by omega, hx.2 _ _ (fun q m => ?_) (fun i hi => ?_), sz ▸ h.2.2⟩
        · rw [lo q (by simpa using List.all_eq_true.1 hr q m)]
        · rw [h.1 _ (by omega)]; simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, List.getD_eq_getElem?_getD]⟩
    else throw "register"
def programG (wide : Bool) [HX wide] (pos : Marks) (prog : List Op) (inputs : List Kv) : G (Array Lc) fun r w => Accepts wide prog (Leaf.ev w inputs) (values r w) := do
  let ⟨r, h⟩ ← runG wide pos prog (inputs.map fun x => norm (toL x)).toArray
  pure ⟨r, by
    sp; simp only [List.size_toArray, List.length_map] at h
    refine ⟨fun i hi => ?_, ev_len w inputs ▸ h.2.2⟩
    rw [ev_len] at hi; rw [values, h.1 i hi]; simp [hi, lcv_norm, lcv_toL hw, Leaf.ev]⟩
end Recursion
