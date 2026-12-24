import RecursiveNode.GateRelations
/-! rl (the text that is laid out) and the glue of re and of the pay file. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B) (d g : Nat) (k : W4)
def outU (i : Nat) : W := let u := sh v (P.lgE + 43); let o := lfU d g P.C i; let y := A.H 1050 [cellU A u d P.C o, vU A u k]; let h := A.H tsn [u.w o, y]
  A.sel (u.b o) (if i = 0 then A.sel (v.b 0) y h else h) (u.w o)
def jnU (n : Nat) : List B := (range (n - 1)).map fun i => (sh v (P.lgE + 43)).b (lfU d g P.C i + 1)
/-- anchor and child; slots at s (state), s + 17 (list); the head from s + 34 on -/
def rlU (n : Nat) : Cks W N B := let s := P.lgE + 9; let u := sh v (P.lgE + 43)
  (.slot 14, .eqW A.tt (treeA A n ((range n).map fun i => u.w (lfU d g P.C i)) (jnU P v d g n)) (v.w (s + 17))) :: kidK A P v 5 ++ slotK A v s ++ slotK A v (s + 17) ++ headU A u d g k (v.w s) ++
    (range n).map fun i => (.slot 29, .isT (u.b (lfU d g P.C i)) (hdU A u))
/-- record at o: label (and the bit), u -/
def chF : W → List Nat → W
  | x, [] => x
  | x, o :: l => chF (A.sel (v.b o) (A.H tls [x, A.H 1051 [v.w o, v.w (o + 1)]]) x) l
end
/-- ports: own root, the child's, the pay file's word -/
def huR (P : Par) (d g n : Nat) (k : W4) : Rel Ck := ⟨fun A v => rlU A P v d g k n, fun _ v => v.w 0, fun A v => let u := sh v (P.lgE + 43); let t := treeA A n ((range n).map (outU A P v d g k)) (jnU P v d g n)
  [A.H DomainTagNumber.it [A.sel (u.b 1) (A.H tsn [stU A u d g k, t]) t, v.w 1], A.H DomainTagNumber.it [v.w 5, v.w 6], u.w 3]⟩
def osF (n : Nat) : List Nat := (range n).map (1 + 2 * ·)
/-- k: re (the root), else the pay file (the bare chain); then (label, u) of each row -/
def fileR (k : Bool) (n : Nat) : Rel Ck := ⟨fun _ _ => [], fun _ v => v.w 0, fun A v => let y := chF A v A.z (osF n); (if k then A.H DomainTagNumber.it [y, A.z] else y) :: (osF n).flatMap fun o => [v.w o, v.w (o + 1)]⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
