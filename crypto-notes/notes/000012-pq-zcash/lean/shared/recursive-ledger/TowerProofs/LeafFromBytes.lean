import TowerProofs.TowerAcceptance
import TowerProofs.LeafByteCheck
/-! The leaf from bytes: program file, schedule, circuit file. The check on bytes gives Lf.Row; the signature rows give the signature checker's calls. -/
namespace TowerProofs.SliceQuantum
open ReferenceVerifier Leaf KeccakPrograms.ByteWires
/-- shape and expanded circuit (bound by cid, which the program's text must hold), and advice -/
structure AdF where
  sh : List ℕ
  ex : ByteArray
  (hh nb hd : ℕ)
  kv : List KeccakPrograms.HI
  M : ℕ → ℕ → ℕ
  (pm inst : ℕ → ℕ)
  (zb cap : ℕ)
def nlOf (sh : List ℕ) (b : ByteArray) : ReferenceVerifier.NL := let x := (Array.range (b.size / 8)).map fun i => le b (8 * i) 8; let h := (sh.getD · 0)
  let ro := (List.range (min x[4]! x.size)).scanl (fun o _ => o + 1 + 4 * (x[o]! >>> 44)) 5; let DG := ((List.range 4).scanl (fun o _ => o + 1 + x[o]! + 8192) ro.getLast!).toArray; let p3 := fun o k => x[o]! >>> (21 * k) % 2097152
  let piv := (List.range 128).foldl (fun piv i => (red piv (BitVec.toNat (Q.of (1 <<< (i % 64 / 8)) * cbQ (i / 64 * 8 + i % 8)), 1 <<< i) :: piv).mergeSort (·.1 ≥ ·.1)) []
  let nds := (Array.range 4).map fun l => (Array.range (min x[DG[l]!]! x.size)).map fun i => [0, 1, 2].map (p3 (DG[l]! + 1 + i))
  ⟨h 1, h 2, h 3, h 4, h 6, h 7, h 8, x[0]!, x[1]!, x[2]!, x[3]!, cbQ, mat fun i => Q.of (red piv (1 <<< i, 0)).2,
    ro.dropLast.map fun o => let q := x[o]!; ⟨q % 256, q / 256 % 256, q / 65536 % 256 > 0, q >>> 24 % 1048576, (List.range (q >>> 44)).map fun i => let k := x[o + 1 + 4 * i]!; (k / 65536, k % 65536 / 2, k % 2, [2, 3, 4].map fun j => x[o + j + 4 * i]!)⟩,
    fun l k p => if l < 4 then p3 (DG[l]! + 1 + x[DG[l]!]! + 2 * p + k / 3) (k % 3) else 0, (nds.getD · #[]), h 0, h 12, h 13⟩
/-- R = the parsed program file, c = the circuit file; cid is computed -/
def lfOf (R : Raw) (c : ByteArray) (a : AdF) : Lf := let s := cid a.sh c a.ex
  ⟨⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩, a.hh, a.nb, a.hd, R.P, a.kv, nlOf a.sh a.ex, a.M, a.pm, a.inst, a.zb, a.cap⟩
/-- v = the cov section of the program file; for a format f take { vk0 R v f0 with f } -/
def vk0 (R : Raw) (v : ByteArray) (f : ReferenceVerifier.Fmt) : Vk := let r := fun o => le v o 4; let o := ((List.range 200).scanl (fun o _ => o + 4 + 4 * r o) 12).toArray
  let d := (Array.range (min 200 (6 + 5 * r 0))).map fun i => (Array.range (min v.size (r o[i]!))).map fun j => r (o[i]! + 4 + 4 * j)
  ⟨f, R.P, R.raw.map fun x => if x[0]! % 3 = 0 then [x[2]!, x[5]!, x[6]!, x[7]!, x[8]!] else [], R.fx.map (·.toList), r 0, r 4, r 8, d[0]!.toList, fun l i => d.getD (1 + 5 * l + i) #[]⟩
/-- the first 32 bytes of a record -/
def itemB (b : ByteArray) : Dg := ⟨pub b 0, pub b 1, pub b 2, pub b 3⟩
variable {l : Lf} {R : Raw} (e : l.KP = R.P) {b : ByteArray}
include e
theorem row_of {B} (r : (check R b).Runs (onL B) true) : ∃ ln, l.Row B (itemB b) ln := by
  obtain ⟨ln, val, s, g⟩ := check_ok r
  have : pub b = ((itemB b).l.getD · 0) := funext fun | 0 | 1 | 2 | 3 => rfl | k + 4 => if_neg (by omega)
  exact ⟨ln, ⟨val, e ▸ this ▸ s⟩, e ▸ g⟩
/-- the compiled check accepts: the rows hold on true calls of Keccak-f -/
theorem row_real (h : leafOk R b = true) : ∃ ln, l.Row Bt.RealK (itemB b) ln := row_of e (leafOk_runs h)
omit e
/-- the label names the number of queries, the kind of call and its level or step -/
def Ce.ak (c : Ce) (k n : ℕ) : Dg := Cell.kd c.C s!"ap.24.{k}.{n}"
/-- the signature rows pass the checker of the signature's 330 calls; n, cols are advice -/
def Ce.sig {τ ρ} (c : Ce) (a : AdL τ ρ) (n : ℕ) (cols : Array ℕ) : Bool := let T := SignatureCalls.tab c.Γ; let i := a.idx T
  (SignatureCalls.check c.ak c.C (Cell.kd c.C) n c.Γ T cols (a.find i)).toBool && decide (c.Γ.nh + c.Γ.na < 65535)
attribute [local irreducible] SignatureCalls.check in
theorem Ce.vf_hash {τ ρ} {c : Ce} {a : AdL τ ρ} {n cols} (h : c.sig a n cols = true) {zb cap W k m σ} (v : (envW c.C c.Γ zb cap W).Vf k m σ) : SignatureCalls.HashHalf (LgW zb cap W) c.ak k m σ n := by
  unfold Ce.sig at h; dsimp only at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h
  generalize e : SignatureCalls.check _ _ _ _ _ _ _ _ = z at h
  cases z; cases h.1; exact SignatureCalls.ap_hash _ e h.2 (real_law (fun _ _ _ _ _ _ _ x => x.1) c.C c.Γ) v
/-- the leaf side alone -/
def okL {τ ρ} (l : Lf) (c : Ce) (a : AdL τ ρ) : Bool := tasks ((fun _ => c.c1 l.norm a) :: l.norm.parts a)
theorem okL_all {τ ρ} {c : Ce} {a : AdL τ ρ} (h : okL l c a = true) : l.norm.Ok ∧ c.Ok l.norm :=
  have := List.forall_mem_cons.mp (tasks_iff.mp h); ⟨Lf.ok_of rfl this.2, Ce.ok_of this.1⟩
#print axioms row_real
#print axioms Ce.vf_hash
#print axioms okL_all
end TowerProofs.SliceQuantum
