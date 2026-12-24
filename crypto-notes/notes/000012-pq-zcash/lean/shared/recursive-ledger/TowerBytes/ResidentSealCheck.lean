import TowerBytes.NoExtraSealRow
import TowerProofs.FastListCheck
import TowerBytes.FastSealCheck
/-! The resident check of the seal images: block1, or one bare leaf, on one frame of bytes. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf
abbrev PrFormat := GD 1 × Wr × List ReferenceVerifier.Ins × ((ℕ → Q) → Bool)
variable (I : Im) (ptr : Tm → ℕ) (pa : Array Q → ℕ)
/-- every format once -/
def memoFormats : Array (Thunk PrFormat) := (Array.range I.nf).map fun i => .mk fun _ => I.preX ptr pa i
def lookMemo (q : Array (Thunk PrFormat)) (i : ℕ) := match q[i]? with | some x => x.get | none => I.preX ptr pa i
attribute [local irreducible] preX in
theorem lookMemo_eq : I.lookMemo ptr pa (I.memoFormats ptr pa) = I.preX ptr pa := funext fun i => by
  unfold lookMemo memoFormats; by_cases h : i < I.nf <;> simp only [Array.getElem?_map, Array.getElem?_range, h, if_true, if_false, Option.map_some, Option.map_none, Thunk.get]
variable (k : ℕ → KeccakPrograms.ByteWires.Raw) (q : ℕ → PrFormat)
def chkRSeal (e : Ob) : Bool := let p := q e.1; let d := p.1; let nt := e.2.1; let L := e.2.2.1; let b := e.2.2.2; let n := (L.length - nt) / d.k
  decide (e.1 < I.nf ∧ (L.length = d.k * n + nt ∧ n < 2 ^ 32 ∧ nt < 2 ^ 24) ∧ d.adm n L ∧ 32 ≤ b.size ∧ 0 < n ∧ ⟨0, 0, 0, 0⟩ ∉ L.take (d.k * n) ∧ e.1 = I.fit n ∧ b.size < 2 ^ 18 + 32) &&
    checkRefR gB (lyLanes { d with stm := fun _ _ => [] } (GSeal.ImagePinning.d32 b 0) n nt L) (d.stm n L) d.tv p.2.1 p.2.2.2 p.2.2.1 (b.extract 32 b.size)
attribute [local irreducible] checkRef checkRefR big fit in
theorem block1_run (C A b) : (I.block1 q C A b).run gB = (decide (C.length ≤ I.big) && I.chkRSeal q (I.fit (C.length / 2), A.length, C ++ A, b)) := by
  have g : ∀ (c : Prop) [Decidable c] p, (GSeal.ImagePinning.gd c p).run gB = (decide c && p.run gB) := fun c _ p => by unfold GSeal.ImagePinning.gd; split <;> simp [*, OP.run]
  have u : ∀ (p : GSeal.ImagePinning.P) (f : Bool → GSeal.ImagePinning.P), (p.bind f).run gB = (f (p.run gB)).run gB := fun p f => by induction p with | ret => rfl | ask _ _ ih => exact ih _
  rw [block1, g]; by_cases l : C.length ≤ I.big; swap; simp [l]
  have z : (C.length - 1) / I.big = 0 := (Nat.eq_zero_or_pos I.big).elim (fun e => by rw [e, Nat.div_zero]) fun e => Nat.div_eq_of_lt (by omega)
  have r : I.runs C A [b] = [(I.fit (C.length / 2), A.length, C ++ A, b)] := by simp [runs, List.take_of_length_le l, min_eq_right l]
  have c : ∀ e, (I.chkSeal q e).run gB = I.chkRSeal q e := fun e => by rw [chkSeal, g, ← checkRefR_eq]; simp only [lyLanes, toQ_fl']; rfl
  rw [blockB, z, cutB, ByteArray.extract_zero_size, blockP, g, r, chksSeal, u, g, c]; simp [l, chksSeal, OP.run]
/-- kind 1 (u32; numbered as for frames of tops and seals), bytes of the cells' words, bytes of the tail (u32 each), words, tail, seal -/
def frameBytes (b : ByteArray) : Option (List Dg × List Dg × ByteArray) := let c := 12 + r32 b 4; let a := c + r32 b 8
  if r32 b 0 = 1 ∧ a ≤ b.size ∧ r32 b 4 % 64 = 0 ∧ r32 b 8 % 32 = 0 then some (items (b.extract 12 c), items (b.extract c a), b.extract a b.size) else none
/-- kind 2 or 3 (lane 0, 1), then the record -/
def bareSeal (b : ByteArray) : Bool := r32 b 0 ∈ [2, 3] && (leafSeal k (r32 b 0 - 2, b.extract 4 b.size)).run KeccakPerm.kL
/-- The verdict on a block -/
def scoreBlock (b : ByteArray) : Bool := (frameBytes b).any fun x => x.1.length ≤ I.big && I.chkRSeal q (I.fit (x.1.length / 2), x.2.1.length, x.1 ++ x.2.1, x.2.2)
/-- it is the verdict of block1 -/
theorem scoreBlock_eq (b) : I.scoreBlock (I.lookMemo ptr pa (I.memoFormats ptr pa)) b = (frameBytes b).any fun x => (I.block1 (I.preX ptr pa) x.1 x.2.1 x.2.2).run gB := by simp only [lookMemo_eq, scoreBlock, block1_run]
/-- and a passing bareSeal passes blockX on one leaf -/
theorem bareSeal_ok {b} (h : bareSeal k b = true) : (I.blockX k q [(r32 b 0 - 2, b.extract 4 b.size)] []).run gB = true := by
  obtain ⟨a, h⟩ := Bool.and_eq_true_iff.1 h; have : r32 b 0 - 2 < 2 := by simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at a; rcases a with a | a <;> rw [a] <;> decide
  rw [blockX, GSeal.ImagePinning.gd, if_pos (by rw [List.all_cons, h, decide_eq_true this]; rfl)]; rfl
#print axioms scoreBlock_eq
#print axioms bareSeal_ok
end TowerProofs.ByteImages.FTwoLanes.Im
