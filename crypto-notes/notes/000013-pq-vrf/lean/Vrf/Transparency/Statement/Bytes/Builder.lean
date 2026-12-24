import Vrf.Transparency.Statement.Bytes.Proof
import Vrf.Transparency.Statement.AsconNets
/-! # The rotation circuit, gate by gate

The builder of circuits.py and rust/src/list/circuit.rs. A wire is the number of its node. The numbers fix the digest of the
circuit, the order of the AND gates of a depth and the order of their operands. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Vrf.Math Vrf.Vole

/-- An element of the labels' field from its 320 bits, and back. -/
def el (x : ℕ) : F320 := F320.lanes.symm fun i j => Math.bit x (64 * i + j.val)
def num320 (a : F320) : ℕ := numb (fun b : Fin 5 × ZMod 64 => 64 * b.1 + b.2.val) fun b => F320.lanes a b.1 b.2

/-- The nodes so far, and the wires of a state. -/
abbrev Built := List Node × List ℕ
def inputs (rows keys : ℕ) : List Node :=
  (List.range rows).map (⟨0, ·, 0, 0⟩) ++ (List.range (keys + 1)).map (⟨1, ·, 0, 0⟩)
/-- A gate, which is made unless it is there already. -/
def gate (kind a b : ℕ) (ns : List Node) : List Node × ℕ :=
  match ns.findIdx? fun n => n.kind = kind ∧ n.left = min a b ∧ n.right = max a b with
  | some w => (ns, w)
  | none => (ns ++ [⟨kind, min a b, max a b, max ns[a]!.depth ns[b]!.depth + (kind - 2)⟩], ns.length)
/-- Adds the wire t to place i of the state. -/
def addAt (x : Built) (i t : ℕ) : Built := let y := gate 2 x.2[i]! t x.1; (y.1, x.2.set i y.2)
def add (x : Built) (start : ℕ) (terms : List ℕ) : Built :=
  (List.range terms.length).foldl (fun x i => addAt x (start + i) terms[i]!) x
/-- Adds the wire of the constant 1 where c has a bit. -/
def addConst (one : ℕ) (x : Built) (c : ℕ) : Built := (List.range 320).foldl (fun x i => if c.testBit i then addAt x i one else x) x
def mix (x : Built) (target source : ℕ) : Built :=
  (List.range 64).foldl (fun x i => addAt x (64 * target + i) x.2[64 * source + i]!) x
def sbox (one : ℕ) (x : Built) (r : ℕ) : Built :=
  let x := addConst one (mix (mix (mix x 0 4) 4 3) 2 1) ((Ascon.rc r).toNat <<< 128)
  let s := x.2
  let y := (List.range 320).foldl (init := (x.1, [])) fun y i =>
    let u := gate 3 s[(i + 64) % 320]! s[(i + 128) % 320]! y.1
    let v := gate 2 u.2 s[(i + 128) % 320]! u.1
    let w := gate 2 v.2 s[i]! v.1
    (w.1, y.2 ++ [w.2])
  addConst one (mix (mix (mix y 1 0) 0 4) 3 2) ((2 ^ 64 - 1) <<< 128)
def linear (x : Built) : Built :=
  let s := x.2
  (List.range 320).foldl (init := (x.1, [])) fun y i =>
    let t := Ascon.turns (.ofNat 5 (i / 64))
    let u := gate 2 s[i]! s[64 * (i / 64) + (i % 64 + t.1.val) % 64]! y.1
    let v := gate 2 u.2 s[64 * (i / 64) + (i % 64 + t.2.val) % 64]! u.1
    (v.1, y.2 ++ [v.2])
/-- E under the key whose wires start at k. -/
def encrypt (long : Bool) (one : ℕ) (x : Built) (k : ℕ) : Built :=
  let x := if long then add (add (add x 0 (.range' k 64)) 256 (.range' (k + 64) 64)) 128 (.range' (k + 128) 8)
    else add (add x 64 (.range' k 64)) 128 (.range' (k + 64) 64)
  (List.range 12).foldl (init := x) fun x r =>
    let x := sbox one x r
    linear (if r = 11 then add x 192 (.range' k 128) else x)
/-- Adds a wire to a sum, which is none while it is empty. -/
def addTo (x : List Node × Option ℕ) (t : ℕ) : List Node × Option ℕ :=
  x.2.elim (x.1, some t) fun u => let y := gate 2 u t x.1; (y.1, some y.2)
/-- The product by γ. Each output is summed in groups of four inputs. -/
def scale (x : Built) (γ : F320) : Built :=
  let s := x.2
  (List.range 320).foldl (init := (x.1, [])) fun y row =>
    let total := (List.range 80).foldl (init := (y.1, none)) fun total g =>
      let part := (List.range' (4 * g) 4).foldl (init := (total.1, none)) fun part i =>
        if (num320 (γ * AdjoinRoot.root f320 ^ i)).testBit row then addTo part s[i]! else part
      part.2.elim (part.1, total.2) (addTo (part.1, total.2))
    (total.1, y.2 ++ [total.2.getD 0])
def keyBits (long : Bool) : ℕ := 128 + 8 * long.toNat
/-- E_ke(γ·E_ko(y_o) + δ) + y_e, on the row (y_o, y_e) and the key (k_o, k_e). -/
def rotation (long : Bool) (p : F320ˣ × F320) : Built :=
  let b := keyBits long
  let one := 640 + 2 * b
  let x := encrypt long one (inputs 640 (2 * b), .range 320) 640
  let x := encrypt long one (addConst one (scale x p.1) (num320 p.2)) (640 + b)
  add x 0 (.range' 320 320)

/-! ## The nodes as a circuit -/
abbrev Wire := Fin (2 ^ 18)
variable {R J : Type} (row : ℕ → Option R) (key : ℕ → Option J) (top : ℕ) (ns : List Node)
def depthOf (n : Wire) : ℕ := min ns[n.val]!.depth top
/-- What drives wire n. A node whose operands are not earlier and shallower, as they are in a built list, counts as 0. -/
def gateOf (n : Wire) : Gate R J Wire :=
  let x := ns[n.val]!
  let a : Wire := .ofNat _ x.left
  let b : Wire := .ofNat _ x.right
  if ns.length ≤ n then .xor [] else
  if x.kind = 0 then (row x.left).elim (.xor []) .row else
  if x.kind = 1 then (key x.left).elim .one .key else
  if a < n ∧ b < n ∧ depthOf top ns a + (x.kind - 2) ≤ depthOf top ns n ∧ depthOf top ns b + (x.kind - 2) ≤ depthOf top ns n then
    if x.kind = 2 then .xor [a, b] else .and a b
  else .xor []
theorem gateOf_xor {n l} (h : gateOf row key top ns n = .xor l) : ∀ a ∈ l, a < n ∧ depthOf top ns a ≤ depthOf top ns n := by
  unfold gateOf at h
  generalize ns[n.val]! = x at h
  dsimp only at h
  split_ifs at h with _ _ _ c
  · cases h; simp
  · cases e : row x.left <;> rw [e] at h <;> cases h; simp
  · cases e : key x.left <;> rw [e] at h <;> cases h
  · cases h; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl); exacts [⟨c.1, by omega⟩, ⟨c.2.1, by omega⟩]
  · cases h; simp
theorem gateOf_and {n a b} (h : gateOf row key top ns n = .and a b) :
    (a < n ∧ b < n) ∧ depthOf top ns a < depthOf top ns n ∧ depthOf top ns b < depthOf top ns n := by
  unfold gateOf at h
  generalize ns[n.val]! = x at h
  dsimp only at h
  split_ifs at h with _ _ _ c
  · cases e : row x.left <;> rw [e] at h <;> cases h
  · cases e : key x.left <;> rw [e] at h <;> cases h
  · cases h; exact ⟨⟨c.1, c.2.1⟩, by omega⟩
def circuitOf (outs : List ℕ) : Circuit R J Wire where
  gate := gateOf row key top ns
  rank := Fin.val
  rank_xor _ _ h a m := (gateOf_xor row key top ns h a m).1
  rank_and _ _ _ h := (gateOf_and row key top ns h).1
  depth := depthOf top ns
  top := top
  depth_le _ := min_le_right ..
  depth_xor _ _ h a m := (gateOf_xor row key top ns h a m).2
  depth_and _ _ _ h := (gateOf_and row key top ns h).2
  ands d := (List.finRange _).filter fun n => (∃ a b, gateOf row key top ns n = .and a b) ∧ depthOf top ns n = d
  ands_nodup _ := (List.nodup_finRange _).filter _
  mem_ands _ _ := by simp
  out := outs.map (.ofNat _)
/-- Bit i of the row, and bit i of the two keys, the odd one first. -/
def rowBit (i : ℕ) : Option (Fin 640) := if h : i < 640 then some ⟨i, h⟩ else none
def keyBit (long : Bool) (i : ℕ) : Option (Bool × Nets.KeyBit long) :=
  if h : i < keyBits long then some (false, ⟨i, h⟩) else
  if h : i - keyBits long < keyBits long then some (true, ⟨_, h⟩) else none
def circuit (long : Bool) (p : F320ˣ × F320) := circuitOf rowBit (keyBit long) 24 (rotation long p).1 (rotation long p).2
def rowBits (r : F320 × F320) : Bits (Fin 640) := bits Fin.val (num320 r.1 + 2 ^ 320 * num320 r.2)
def gates (d : ℕ) : ℕ := if 1 ≤ d ∧ d ≤ 24 then 320 else 0
/-- **The built circuit has 320 outputs and 24 depths of 320 AND gates, and it accepts exactly the rows of Lemma 1.** -/
structure Builds (long : Bool) : Prop where
  outs : ∀ p, (circuit long p).out.length = 320
  gates : ∀ p d, ((circuit long p).ands d).length = gates d
  spec : ∀ p (k : Bool → Nets.KeyBit long → F2) r, (circuit long p).Accepts (fun j => k j.1 j.2) (rowBits r) ↔
    r.2 = Nets.E (k true) (p.1 * Nets.E (k false) r.1 + p.2)
end Vrf.Transparency.Bytes
