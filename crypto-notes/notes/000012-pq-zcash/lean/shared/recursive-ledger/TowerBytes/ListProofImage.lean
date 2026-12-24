import TowerBytes.ImageLayout
import TowerBytes.DeferredClaimTable
import TowerProofs.TowerNodeRank
import TowerProofs.LeafFromBytes
/-! The image with a leaf, a batch, seals and one plain node: one test ok on its bytes, one check of (list, proof). -/
namespace TowerProofs.ByteImages.ListProofImage
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression
open Rows (D In Out)
variable (m : ByteArray)
def nf : Nat := min (hw m 2) 8
def isB (k : Nat) : Bool := r32 (vp m k) 72 = 0
def e0 : Prog := ⟨0, 0, #[], #[], #[], #[], #[], #[], #[], #[], []⟩
/-- table 15 + i = section i; gate tables are 0 to 10, and a claim names a gate table or a section -/
def tabs : Array Prog := (Array.range (min (hw m 1) 33)).map fun i => (pg (sec m i)).P
def tv (T : Array Prog) : Nat → List (List Q) → Q := tvOf fun t => T.getD (t - 15) e0
def wq (b : ByteArray) (o n : Nat) : List Q := (List.range' o n).map fun i => rq b (16 * i) 16
def dig (r : Nat) (S : List Q) : List Q := let d := (digP (ctr r 6 0) (((fl S).length + 7) / 8) (ivD S.length) (fl S)).run Rows.E; [SlotProgramsModel.q2 d.a d.b, SlotProgramsModel.q2 d.c d.d]
/-- the statement: the items, or for rank 129 the digests (real BLAKE3, rank 1) of equal runs of them -/
def stm (k : Nat) (L : ByteArray) : List Q := let n := L.size / 32; let c := hw m (115 + k) / 2 ^ 33
  if hw m (115 + k) % 2 ^ 32 = 129 ∧ n % c = 0 then (List.range (min c n)).flatMap fun i => dig 1 (wq L (2 * (n / c) * i) (2 * (n / c))) else wq L 0 (2 * n)
def run (T : Array Prog) (R : Raw) (k : Nat) (L p : ByteArray) : OP In Out Bool := let S := stm m k L
  if k < nf m ∧ hw m (16 + k) = 0 ∧ S.length = hw m (115 + k) / 2 ^ 32 then nodeCheck R (tv T) S p else .ret false
/-- The check of node k, a program over the oracle of the calls -/
def check (k : Nat) (L p : ByteArray) : OP In Out Bool := run m (tabs m) (pg (vp m k)) k L p
/-- The check of a bare leaf (item, proof), a program over the permutation -/
def leaf (b : ByteArray) : OP (List TowerField.K) (List TowerField.K) Bool := KeccakPrograms.ByteWires.check (KeccakPrograms.ByteWires.parse (aux m 3)) b
/-- more advice: records of nodes (the head of a format record; bound by FD), children, views of tables -/
structure Ad (σ : Type) extends AdI σ where
  rc : ℕ → ByteArray
  (ch bv : ℕ → ℕ)
  ν : ℕ → ℕ → ℕ
  AT : ℕ → Tb → Adv σ × σ
  AD : Tb → Adv σ × σ
  ad : ℕ → List Fm × ℕ
variable {σ τ ρ : Type} (a : Ad σ)
def rc (x : Nat) : ByteArray := if isB m x then aux m (5 + x) else a.rc x
/-- numbers of a plain node: its record r and the header, claims and factors of its program b -/
def fmtN (r b : ByteArray) : ReferenceVerifier.Fmt := let f := fmtK r; let h := fun i => r32 b (4 * i); let g := min f.gg 16; let e := (pg0 b).getD 13 0; let o := (pg0 b).getD 14 0
  { f with NE := max (max g 1) (lg (h 0 * 2 ^ g) - 4) + 4, neu := h 0, nU := 4 * h 0 + h 1, ns := h 44 + (h 13 - 1 - h 44) * 2 ^ g, tab := r32 r 36, pl := (r32 r 60).testBit 16, C := h 0, H := h 1, nu := h 3, sp := h 4, pns := h 5, voff := h 20,
           nm := h 44, np := h 13 - 1 - h 44, gb := (h <| 36 + ·), clm := (List.range (min (h 18) 64)).map fun i => (r32 b (e + 40 * i), (List.range 8).map fun j => let k := r32 b (e + 40 * i + 8 + 4 * j); if k = 2 ^ 32 - 1 then none else some k),
           fac := (List.range (min (h 19) 512)).map fun i => (r32 b (o + 12 * i), r32 b (o + 12 * i + 4), r32 b (o + 12 * i + 8)) }
def NDG : List TowerField.K := [0x4e9a99508b5ae9bc#64, 0xce99f76e99d14ec9#64, 0xd7badb76ca82da5#64, 0x17e44517881f827c#64]
/-- FD: name, net, branch, PCS header, numbers, then the digests of the leaf program and schedule, or of the node's program and the gate tables -/
def fds (nb : TowerField.K × TowerField.K) : Array (Q × Q) := let d := (hash (aux m 3)).l ++ (hash (aux m 4)).l
  (Array.range (nf m)).map fun x => let r := rc m a x; let u := [nb.1, nb.2] ++ ws r 72 40 ++ ws r 0 8
    let y := hashW (if isB m x then ws "pq/proof/node/fmt-k".toUTF8 0 4 ++ u ++ d else ws "pq/proof/node/fmt".toUTF8 0 4 ++ u ++ (hash (sec m (min (r32 r 36 - 15) 64))).l ++ List.replicate 8 0 ++ NDG); (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
abbrev Inj (F : Array (Q × Q)) : Prop := ∀ i j : Fin (nf m - 1 + 1), (F.getD i (0, 0)).1 = (F.getD j (0, 0)).1 → i = j
variable (f : AdF) (F : Array (Q × Q)) (h : Inj m F) (T : Array Prog)
def nt : Nt := let K := KeccakPrograms.ByteWires.parse (aux m 3); let vk := vk0 K (aux m 4) (fmtK m); let U := T.mapIdx fun i => ren a.VT (a.ν i)
  let v := (Array.range (nf m)).map fun x => let r := rc m a x; (isB m x, r32 r 0, if isB m x then fmtK r else fmtN r (sec m (min (r32 r 36 - 15) 64))); let g := fun x => v.getD x (true, 0, vk.f)
  ⟨⟨lfOf K (aux m 2) { f with ex := aux m (hw m 3 % 128 - nf m - T.size - 4) }, nf m - 1, (F.getD · (0, 0)), h, fun x => (g x).2.1, (a.ro ·), (a.tbl ·), a.VT, fun x => (g x).1, (a.body ·), fun x => { vk with f := (g x).2.2 }, (a.lv ·)⟩,
    a.bv, fun t => U.getD (t - 15) e0, fun x => .ofNat _ (a.ch x)⟩
def lastOk (t : Bt) (x : Fin (t.n + 1)) : Bool := let R := pg (vp m x)
  (hw m (115 + x) = t.rk x + 2 ^ 32 * t.ns x && R.P.clm.all fun c => c.1 < 11 ∨ 15 ≤ c.1 ∧ c.1 < 15 + T.size) && okN R t.VT (a.μ x) (a.inv x) (a.ix x) (a.A x) (t.ns x) (last (t.kid x) (t.fd x))
variable (c : Ce) (aL : AdL τ ρ) (n : ℕ) (cols : Array ℕ)
def parts : List (Unit → Bool) := let t := nt m a f F h T; let u := t.norm
  (fun _ => t.ok ⟨a.vid, 1, a.ptr, (a.V ·)⟩ (fun x => a.AT x (u.P x).tb) c aL) :: (fun _ => c.sig aL n cols) :: (fun _ => T.zipIdx.all fun y => renOk a.VT (a.ν y.2) y.1) :: (List.finRange _).map fun x _ => lastOk m a T u.toBt x
/-- The test. Parameters: pin, net and branch, the cell's constants c. All else is advice. -/
def ok (pin : D) (nb : TowerField.K × TowerField.K) : Bool := let F := fds m a nb; if h : Inj m F then tasks ((fun _ => hash m = pin) :: parts m a f F h (tabs m) c aL n cols) else false
variable {m a f c aL n cols}
attribute [local irreducible] okN pg Nt.ok Ce.sig renOk hash fds tabs lfOf in
theorem ok_all {pin nb} (o : ok m a f c aL n cols pin nb = true) : hash m = pin ∧ c.sig aL n cols = true ∧ ∃ h, let t := (nt m a f (fds m a nb) h (tabs m)).norm
    t.Ok ∧ c.Ok t.toLf ∧ (∀ b B, (leaf m b).Runs (KeccakPrograms.ByteWires.onL B) true → ∃ ln, t.Row B (itemB b) ln) ∧
    ∀ k L p B, (check m k L p).Runs B true → ∃ x, x.1 = k ∧ (stm m k L).length = t.ns x ∧ (t.Pass B x (stm m k L) ∨ t.PassN x B (stm m k L)) := by
  unfold ok at o; dsimp only at o; split at o; swap; cases o
  next h =>
  simp only [parts, tasks_iff, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies, lastOk, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨o1, o2, o3, o4, o5⟩ := o
  have t := Nt.ok_all o2
  refine ⟨o1, o3, h, t.1, t.2, fun b B => row_of (by unfold nt lfOf; rfl), fun k L p B r => ?_⟩
  unfold check run at r; dsimp only at r; split at r; swap; cases r
  next u =>
  have v : tv (tabs m) = (nt m a f (fds m a nb) h (tabs m)).norm.tv := by
    funext i y; rw [tv, tvOf_eq, Nt.tv, Nt.tab]; split; rfl
    show _ = tabO { ((tabs m).mapIdx fun i => ren a.VT (a.ν i)).getD (i - 15) e0 with view := a.VT } _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases e : (tabs m)[i - 15]? with
    | none => simp [tabO, tabP, e0]
    | some P => exact (tab_ren _ _ _ (Array.all_eq_true_iff_forall_mem.1 o4 (P, _) (Array.mem_zipIdx_iff_getElem?.2 e)) _).symm
  obtain ⟨x, rfl⟩ : ∃ x : Fin ((nt m a f (fds m a nb) h (tabs m)).norm.n + 1), x.1 = k := ⟨⟨k, by show k < _ - 1 + 1; omega⟩, rfl⟩
  have q : Bt.rk _ x < 65536 := (Classical.em _).elim (fun b => (t.1.1.2.2 x b).num.2.2.2.1) fun b => (t.1.2.2 x b).num.2.2.2.2.2.1
  have l : (stm m x L).length = Bt.ns _ x := by rw [u.2.2, (o5 x).1.1]; omega
  have := node_acc (x := 0) (Nt.regdBatch t.1 x) rfl (o5 x).2 l (v ▸ r)
  exact ⟨x, rfl, l, (Classical.em _).imp (⟨·, _, _, Nt.zx, this⟩) (⟨·, _, this⟩)⟩
#print axioms ok_all
end TowerProofs.ByteImages.ListProofImage
