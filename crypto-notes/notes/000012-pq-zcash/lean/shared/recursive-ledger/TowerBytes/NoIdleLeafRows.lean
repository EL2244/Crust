import TowerBytes.NoExtraSealRow
/-! No idle row in a leaf's program, with advice: the run of the op list uses every zero test and fixed row, and the reference looks up every test of the op list. No proof uses this test. -/
namespace TowerProofs.SliceQuantum.Lf
open SlotProgramsModel ReferenceVerifier KeccakPrograms
variable {τ ρ : Type} (l : Lf) (a : AdL τ ρ)
/-- rows that the run does not use -/
def idleA : Option ℕ := let P := l.KP; let t := P.tb; let y := a.AK ()
  let A : Adv (τ × Array Bool) := ⟨fun s i => let x := y.1.next s.1 i; ((x.1, s.2), x.2), y.1.find, fun s q => (y.1.note s.1 q, q.foldl (·.setIfInBounds · true) s.2)⟩
  (KeccakPrograms.sym P.ncall t A (KeccakPrograms.start false 20 (l.cid.l.map KeccakPrograms.e) l.kv) (y.2, t.R.map fun _ => false)).map fun o =>
    let u := fun r : SlotProgramsModel.Row => r = ⟨[], []⟩ || let j := y.1.find r; t.R[j]? = some r && o.2.2.getD j false
    let v := fun r => let s := KeccakPrograms.split r; u r || 1 < s.length && s.tail.all u
    P.az.countP (fun i => let r := P.row i; !(v (nrm r.ps r.c) || (P.lrow [] i).head?.any u)) + P.fx.countP fun r => !v (nrm [] ((0, r.2.2) :: (lv 0 r.1 ++ lv 1 r.2.1)))
/-- tests of the op list that the reference does not look up; an inverse that it takes, the tag of a step with a nonce and the two bytes that pad g count as looked up -/
def idleB : Option (Array (ReferenceVerifier.Fact × ℕ)) := let z := l.nl.run (0, 0); do
  let (p, n) ← strip z.2.2.1 l.kv 0; let X := (List.range n).map lane; let y := walkK l.KP.VT a.VK a.vidK p X.toArray [] {}; let k := y.2; let V := (X ++ y.1).toArray
  let s ← z.2.2.2.foldlM (fun (s : KB × Memo) i => match i with
    | .chk t => do let x ← sev a.VK a.vidK a.ptr k V t s.2; some (s.1.put (.zero (← ReferenceVerifier.split k 99 (nrm x.1.1.ps x.1.1.c))) 0, x.2)
    | .nz t => do let x ← lin (sev a.VK a.vidK a.ptr k V t s.2); some (s.1.put (.nz x.1) 0, x.2)
    | _ => none) ((l.kv.foldl (fun (s : KB × ℕ) => fun
      | .stm n => (s.1, s.2 + n) | .seed _ => (s.1, s.2 + 25) | .ar _ | .cap _ => s
      | .qry x p n .. => (if x.1 = 0 then (each (vterm a.VK a.vidK (mat fun i => if i < 48 then 0 else Q.of (2 ^ i))) (lane (p - 8))).elim s.1 fun y => s.1.put (.zero (nrm [] (nf y))) 0 else s.1, s.2 + n)
      | .step x t => ((t.bind fun t => formK l.KP.VT a.VK a.vidK t.2 [(1, t.1, lane (s.2 + (x.take 16).countP (· = none)))]).elim s.1 fun y => s.1.put (.zero (nrm [] (nf y))) 0, s.2 + x.countP (· = none) + 25)) ({}, 0)).1, {})
  let d := s.2.M.foldl (fun (d : KB) x => match x.1 with | .div .. => d.put (.spl x.2) 0 | _ => d) {}
  some (k.K.filter fun x => (s.1.find x.1).isNone && match x.1 with | .zero r => r ≠ ⟨[], []⟩ | .nz b => ((k.find (.div [(0, 1)] b)).bind fun q => d.find (.spl (pl q))).isNone | _ => false)
/-- the rows of tags fix the tag lane off its nonce, nothing else -/
def tags : Bool := let V := fun v => l.KP.VT.getD v #[]; let c := fun x : Q => BitVec.toNat x / 2 ^ 56 = 0x9f; let t := fun t : ℕ × Q => c t.2 && (V (2 * t.1) ++ V (2 * t.1 + 1)).all (hi · = 0)
  l.kv.all fun | .step _ (some x) => c x.2 ∧ BitVec.toNat x.2 % 2 ^ 32 = 0 ∧ V x.1 = (Array.range 64).map fun i => if i < 32 then 0 else Q.of (2 ^ i) | .qry _ _ _ x y .. => t x && y.all (t ·.2.2) | _ => true
end TowerProofs.SliceQuantum.Lf
