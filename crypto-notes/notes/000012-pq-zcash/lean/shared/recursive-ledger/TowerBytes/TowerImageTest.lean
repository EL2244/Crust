import TowerBytes.TowerImageOpen
import TowerProofs.RankedMergeTower
/-! The tower from bytes: one test ok on the image. Definitions only. -/
set_option maxRecDepth 20000
namespace TowerProofs.ByteImages.MergeTowerImage
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression Leaf LedgerRules.Chain
open Rows (D In Out)
/-- untrusted advice, by format -/
structure Ad (σ : Type) extends AdI σ where
  ν : ℕ → ℕ → ℕ
  AT : ℕ → Tb → Adv σ × σ
  ms : ℕ → ReferenceVerifier.Fmt → Prog → Msk × (ℕ → ℕ → ℕ)
  u : UK
  sf : ℕ → List Fm
  em : ℕ → KeccakPrograms.Emb
namespace Im
variable (I : Im) {σ τ ρ : Type} (a : Ad σ) (f : ℕ → AdF) (F : Array (Q × Q))
abbrev Inj : Prop := ∀ i j : Fin (I.n + 1), (F.getD i (0, 0)).1 = (F.getD j (0, 0)).1 → i = j
def uk : UK := { a.u with hI := I.cv 0, hS := I.cv 1, hA := I.cv 2, spd := hw I.s 4 }
def tl (h : I.Inj F) : TL := let vk := vk0 (KeccakPrograms.ByteWires.parse (sec I.m 4)) (sec I.m 5) (fmtK I.m); let U := I.T.mapIdx fun i => ren a.VT (a.ν i)
  let v := (Array.range (I.n + 1)).map fun x => (r32 (I.rc x) 0, I.fmt x); let g := fun x => v.getD x (0, vk.f); let l0 := I.lf f 0; let l1 := I.lf f 1
  ⟨⟨⟨l0, I.n, (F.getD · (0, 0)), h, fun x => (g x).1, (a.ro ·), (a.tbl ·), a.VT, (·.1 = 0), (a.body ·), fun x => { vk with f := (g x).2 }, (a.lv ·)⟩,
    a.u.bv, fun t => U.getD (t - 11) ListProofImage.e0, fun x => .ofNat _ (min (x - 1) I.r)⟩, hw I.m 15 / 2 % 2 + 1, fun j => if j = 0 then l0 else l1, fun _ r => r, fun _ => a.em⟩
/-- pads and rows of the masks: advice, computed once a format -/
def mks (t : TL) : Array (Thunk (Msk × (ℕ → ℕ → ℕ))) := (Array.finRange (t.n + 1)).map fun (x : Fin _) => .mk fun _ => a.ms x.1 (TL.nP (t.P x) (t.f x)) (t.P x)
def mg (t : TL) (M : Array (Thunk (Msk × (ℕ → ℕ → ℕ)))) (x : Fin (t.n + 1)) := match M[x.1]? with | some y => y.get | none => a.ms x (t.f x) (t.P x)
def tu (t : TL) (M : Array (Thunk (Msk × (ℕ → ℕ → ℕ)))) : TU := ⟨t, (I.r < ·.1), (·.1 - 1), I.r - 1, fun x => { (mg a t M x).1 with cs := (r32 (I.rc x) 60).testBit 17, po := r32 (I.pb x) 180 }, I.uk a, fun x => 2 ^ (I.gg 0 + 2 + x), (a.sf ·)⟩
def lastOk (t : TU) (x : Fin (t.n + 1)) : Bool := x.1 = 0 || (((t.f x).gg = I.gg x ∧ (I.r < x → t.rk (t.ch x) = r32 (I.rc I.r) 0)) &&
  I.V[x.1 - 1]?.all fun R => okN R t.VT (a.μ x) (a.inv x) (a.ix x) (a.A x) (t.ns x) (last (t.kid x) (t.fd x)))
variable (aL : ℕ → AdL τ ρ)
def parts (h : I.Inj F) : List (Unit → Bool) := let t := I.tl a f F h; let M := mks a t; let u := (I.tu a t M).norm; let b : AdB _ := ⟨a.vid, 1, a.ptr, (a.V ·)⟩
  ((fun _ => I.T.zipIdx.all fun y => renOk a.VT (a.ν y.2) y.1) :: (List.finRange _).map fun x _ => I.lastOk a u x) ++ (u.toTL.parts b aL ++ u.parts b (fun x => a.AT x (u.P x).tb) fun x => (mg a t M x).2)
/-- The test of the tower above the cells; the pin is its one parameter, all else is advice -/
def ok (pin : D) : Bool := (hash I.m = pin && I.hdOk && tasks I.rngs) && let F := I.fds; if h : I.Inj F then tasks (I.parts a f F aL h) else false
/-- The leaf check of a record (item, proof) of lane j, over the permutation -/
def leaf (j : ℕ) (b : ByteArray) : OP (List TowerField.K) (List TowerField.K) Bool := KeccakPrograms.ByteWires.check (KeccakPrograms.ByteWires.parse (sec I.m (16 - j))) b
end Im
end TowerProofs.ByteImages.MergeTowerImage
