import LinkStatement.TablesRows
/-! The framing of calls. -/
namespace PrimeDesign.CircuitLink
variable (z : Cf)
/-- The number of a tag (0 is idle); cv gives its start word. -/
def tags : List Tag := [.kd, .hd, .pk, .cm, .pad, .fb, .mk, .nf, .sp, .ou, .rk, .fm, .fcw, .dg, .fee, .au, .af, .ak, .c, .c0, .msg, .pol, .kl,
  .kn, .sg, .wk, .ch, .nd, .list, .jn, .bn, .s0, .sq, .st, .ep, .bk, .bt, .zeta, .z2, .rl, .rn, .wd, .hv, .cg, .on,
  .ys, .yf, .yl, .em, .ez, .zb]
def lo (w : W) : K := w.setWidth 64
/-- Up to three integers below 2^64 in one word, in front of or behind words. -/
def pk4 (n : List W) (f : W → List W) : Option (List W) := if ∀ x ∈ n, x.toNat < 2 ^ 64 then some (f (w4 (lo n[0]!) (lo n[1]!) (lo (n.getD 2 0)) 0)) else none
/-- Calls on n words and nothing else. -/
def plain (t : Tag) (n : Nat) : Bool := t = .ch ∧ n = 16 ∨
  t ∈ [[], [.wd, .hv, .zb], [.pk, .fb, .sp, .rk, .fcw, .au, .af, .ak, .kn, .nd, .sq, .rn, .on, .ys, .yf], [.mk, .msg, .wk], [.dg]].getD n []
/-- The words hashed for a call; none: no row makes it. -/
def frame : Call → Option (List W)
  | (.list, [k, d, r]) => pk4 [k + 1, d] fun w => [w, swap r] | (.pol, [a, t, r, v]) => pk4 [a, t] fun w => [w, swap r, swap v]
  | (.sg, [a, m, c, p, n]) => pk4 [p, n] fun w => [swap a, swap m, swap c, w] | (.kl, [32, k, r]) => some [k, swap r]
  | (.fee, [c, f, g, v, e, t]) => if v = (lo v).signExtend 256 then some [swap c, f, swap g, (lo v).setWidth 256, e, swap t] else none
  | (.rl, [8, e, f, a, b, s]) => pk4 [8, e, f] (· :: [a, b, s, 0, 0].map swap)
  | (.hd, [15, a, Y]) => some [15, 0, swap a, swap Y, 0, 0]
  | (.yl, [a, b]) => some [a, b] | (.ez, [f, e, r, a]) => some [swap f, e, swap r, swap a]
  | (.cm, [r, p, v, s]) | (.pad, [r, p, v, s]) => some [swap r, swap p, v, swap s]
  | (.nf, [a, e]) | (.cg, [a, e]) | (.ep, [a, e]) => some [swap a, e]
  | (.st, [a, e, n]) | (.c, [a, e, n]) => some [swap a, e, swap n]
  | (.s0, [e]) => some [e] | (.c0, []) | (.em, []) => some [0] | (.ou, [t, r, p, v]) => some [swap t, swap r, swap p, v]
  | (.fm, [v, r, e, m]) => pk4 [v, m, e] fun w => [w, swap r]
  | (t, l) => if plain t l.length then some (l.map swap) else none
/-- E hashes each framed call as the digest of its framed words. -/
def Frames (E : Env) : Prop := ∀ u l, frame u = some l → E.H u = swap (md z (z.cv (tags.idxOf u.1)) l).2
abbrev cf : Cfg := .real
/-- Calls on constants: empty trees, empty lists, the start of approval lists. -/
def fixed : Pg Unit := do let _ ← void cf 12; let _ ← [Kind.tg, .act, .anc, .wd].mapM (name cf · []); let _ ← h .em []; let _ ← h .c0 []
end PrimeDesign.CircuitLink
