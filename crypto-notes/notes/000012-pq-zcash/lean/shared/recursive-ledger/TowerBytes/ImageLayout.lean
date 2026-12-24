import TowerBytes.NodeByteCheck
import TowerProofs.TowerAcceptance
import TowerProofs.LeafByteCheck
/-! The image as the verifier reads it: header, sections, last verifiers of batches and seals, their format files and digests. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel SliceQuantum ReferenceVerifier
open Rows (D In Out)
variable (m : ByteArray)
def hw (i : Nat) : Nat := (w64 m m.size (8 * i)).toNat
def sec (i : Nat) : ByteArray := let o := 1024 + ((List.range i).map fun j => (hw m (24 + j) + 63) / 64 * 64).sum; m.extract o (o + hw m (24 + i))
/-- after the programs: 0 text, 1 records, 2 cell, 3 leaf program, 4 its schedule -/
def aux (i : Nat) : ByteArray := sec m (min (hw m 1) 64 + 2 + min (hw m 2) 8 + i)
def vp (k : Nat) : ByteArray := sec m (min (hw m 1) 64 + 2 + k)
/-- nodes that are checked on their own statement by a program with no claims -/
def ks : List Nat := (List.range (min (hw m 2) 8)).filter fun k => hw m (16 + k) = 0 ∧ r32 (vp m k) 72 = 0
def kf (x : Nat) : ByteArray := sec m (min (hw m 3) 88 - (ks m).length + x)
def stm (k : Nat) (b : ByteArray) : List Q := (List.range (min (hw m (115 + k) / 2 ^ 32) 65536)).map fun i => rq b (16 * i) 16
/-- the packing of a batch or seal b = statement, proof; R = the parsed program -/
def batchRun (k : Nat) (R : Raw) (b : ByteArray) : OP In Out Bool := let S := stm m k b; nodeCheck R (fun _ _ => 0) S (b.extract (16 * S.length) b.size)
def batchCheck (k : Nat) (b : ByteArray) : OP In Out Bool := if k ∈ ks m then batchRun m k (pg (vp m k)) b else .ret false
def fmtK (b : ByteArray) : ReferenceVerifier.Fmt := let u := fun i => r32 b (4 * i)
  ⟨u 1, u 2, 0, u 21, u 15, u 16, u 23, 2 ^ (min (u 1) 16 + 4), 0, false, (List.range (min (u 22) 9)).map fun l => let q := fun i => u (26 + 8 * l + i); ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, id, id, id, [], [], []⟩
/-- the verifier's reading of the leaf program K and of its schedule v -/
def vkOf (v : ByteArray) (K : KeccakPrograms.ByteWires.Raw) : Vk := let o := ((List.range 200).scanl (fun o _ => o + 4 + 4 * r32 v o) 12).toArray
  let rd := o.map fun o => (Array.range (min (r32 v o) v.size)).map fun j => r32 v (o + 4 + 4 * j)
  ⟨fmtK v, K.P, K.raw.map fun x => if x[0]! % 3 = 0 then [x[2]!, x[5]!, x[6]!, x[7]!, x[8]!] else [], K.fx.map (·.toList), min (r32 v 0) 38, r32 v 4, r32 v 8, (rd.getD 0 #[]).toList, fun l i => rd.getD (1 + 5 * l + i) #[]⟩
def ws (b : ByteArray) (o n : Nat) : List TowerField.K := (List.range n).map fun i => w64 b b.size (o + 8 * i)
/-- FD of a batch format: name, net, branch, PCS header, numbers, digests of the leaf program and of its schedule -/
def fds (nb : TowerField.K × TowerField.K) : Array (Q × Q) := let d := (hash (aux m 3)).l ++ (hash (aux m 4)).l
  (Array.range (ks m).length).map fun x => let b := kf m x; let y := hashW (ws "pq/proof/node/fmt-k".toUTF8 0 4 ++ [nb.1, nb.2] ++ ws b 72 40 ++ ws b 0 8 ++ d); (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
/-- untrusted advice, by format -/
structure AdI (σ : Type) where
  ro : ℕ → ℕ → List ℕ
  tbl : ℕ → ℕ → ℕ ⊕ ℕ
  VT : Array (Array Q)
  body : ℕ → List HI
  lv : ℕ → (LvC ⊕ UdC) × List LvC
  (μ inv ix : ℕ → ℕ → ℕ)
  A : ℕ → Tb → Adv σ × σ
  vid : Array Q → ℕ × Q
  ptr : Tm → ℕ
  V : ℕ → List ReferenceVerifier.Ins → Array Fm
variable {σ τ ρ : Type} (a : AdI σ) (l : Lf) (vk : Vk) (F : Array (Q × Q))
abbrev Inj : Prop := ∀ i j : Fin ((ks m).length - 1 + 1), (F.getD i (0, 0)).1 = (F.getD j (0, 0)).1 → i = j
def bt (h : Inj m F) : Bt := let v := (Array.range (ks m).length).map fun x => let b := kf m x; (r32 b 0, fmtK b)
  ⟨l, (ks m).length - 1, (F.getD · (0, 0)), h, fun x => (v.getD x (0, fmtK m)).1, (a.ro ·), (a.tbl ·), a.VT, fun _ => true, (a.body ·), fun x => { vk with f := (v.getD x (0, fmtK m)).2 }, (a.lv ·)⟩
def lastOk (t : Bt) (x : Fin (t.n + 1)) : Bool := let k := (ks m).getD x 0
  hw m (115 + k) = t.rk x + 2 ^ 32 * t.ns x && okN (pg (vp m k)) t.VT (a.μ x) (a.inv x) (a.ix x) (a.A x) (t.ns x) (last (t.kid x) (t.fd x))
def partsI (h : Inj m F) (c : Ce) (aL : AdL τ ρ) : List (Unit → Bool) := let t := bt m a l vk F h
  (fun _ => t.ok ⟨a.vid, 1, a.ptr, (a.V ·)⟩ c aL) :: (List.finRange _).map fun x _ => lastOk m a t.norm x
variable {m a l vk F}
attribute [local irreducible] okN pg Bt.ok in
theorem parts_ok {h c} {aL : AdL τ ρ} (o : tasks (partsI m a l vk F h c aL) = true) : let t := (bt m a l vk F h).norm
    t.Ok ∧ c.Ok t.toLf ∧ ∀ k b B, (batchCheck m k b).Runs B true → ∃ x, (ks m)[x.1]? = some k ∧ t.Pass B x (stm m k b) := by
  simp only [partsI, tasks_iff, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies, lastOk, Bool.and_eq_true, decide_eq_true_eq] at o
  have t := Bt.ok_all o.1
  refine ⟨t.1, t.2, fun k b B r => ?_⟩
  unfold batchCheck at r; split at r; swap; cases r
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem ‹_›
  have := o.2 ⟨i, by show i < _ - 1 + 1; omega⟩; have n := (t.1.2.2 ⟨i, by show i < _ - 1 + 1; omega⟩ rfl).num.2.2.2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u, Option.getD_some] at this
  exact ⟨_, List.getElem?_eq_getElem u, rfl, _, 0, fun _ _ _ _ => rfl, node_acc (Bt.regd t.1 rfl) rfl this.2 (by rw [stm, List.length_map, List.length_range, this.1]; show _ = Bt.ns _ _; omega) r⟩
#print axioms parts_ok
end TowerProofs.ByteImages
