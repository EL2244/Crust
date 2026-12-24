import SizeDepth.RAM.Textbook.Packing
import Shared.Complexity.PolyTime.Binary.Nat

/-! The RAM for a program is uniform, since its five maps are computed in polynomial time. -/

noncomputable section

namespace SizeDepth

open Complexity WordRAM

/-- Polynomial time is contained in polynomial space. -/
theorem InPolySpace.of_polyTime {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (h : PolyTime f) :
    InPolySpace f :=
  let ⟨M, c, out⟩ := h
  ⟨M, c, fun a => ⟨⟨_, out a⟩, (out a).usesSpace⟩⟩

namespace Textbook

variable {Ω : Type} {e : Ω → Tree} {w a b : Ω → ℕ} {s : Ω → State}

/-- The arithmetic on words. -/
theorem btime_op (o : WordRAM.Op) (hw : PTime e w) (ha : BTime e a) (hb : BTime e b) :
    BTime e fun ω => (o.eval (.ofNat (w ω) (a ω)) (.ofNat (w ω) (b ω))).toNat := by
  -- A shift by more than `w` places does the same as a shift by `w`.
  have left {w} (u v : BitVec w) : u <<< v.toNat = u <<< min v.toNat w := by
    rcases le_total v.toNat w with h | h <;> simp [h, BitVec.shiftLeft_eq_zero]
  have right {w} (u v : BitVec w) : u >>> v.toNat = u >>> min v.toNat w := by
    rcases le_total v.toNat w with h | h <;> simp [h, BitVec.ushiftRight_eq_zero]
  cases o <;>
    simp only [WordRAM.Op.eval, left, right, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv,
      BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor, BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight, apply_ite BitVec.toNat, BitVec.lt_def] <;>
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] <;>
    polytime

/-- A case distinction on the instruction at a computed place in the program. -/
theorem btime_instruction (p : Program) {f : Ω → Option Instr → ℕ} (ha : BTime e a) (hf : ∀ i, BTime e fun ω => f ω i) :
    BTime e fun ω => f ω p[a ω]? := by
  induction p generalizing a with
  | nil => exact hf none
  | cons i p ih =>
    refine (BTime.ite (.eqBinary ha (.const 0)) (hf (some i)) (ih (ha.subNat (.const 1)))).congr fun ω => ?_
    cases a ω <;> simp

theorem btime_exec (hs : ∀ j, BTime e fun ω => (s ω).digit j) (hw : PTime e w) (hb : BTime e b) (i : Option Instr) :
    ∀ j, BTime e fun ω => ((s ω).exec (w ω) (b ω) i).digit j := by
  have length : BTime e fun ω => (s ω).length := hs 3
  have next : BTime e fun ω => (s ω).pc + 1 := (hs 4).addNat (.const 1)
  have reg (r) : BTime e fun ω => (s ω).reg r := hs (r + 5)
  have goto {pc : Ω → ℕ} (h : BTime e pc) : ∀ j, BTime e fun ω => ((s ω).goto (pc ω)).digit j
    | 0 => hs 0 | 1 | 2 => .const 0 | 3 => length | 4 => h | r + 5 => reg r
  have assign (r) {v : Ω → ℕ} (h : BTime e v) : ∀ j, BTime e fun ω => ((s ω).assign (w ω) r (v ω)).digit j
    | 0 => hs 0 | 1 | 2 => .const 0 | 3 => length | 4 => next
    | j + 5 => .ite (.const (j = r)) (h.modNat (.powNat (.const 2) hw)) (reg j)
  obtain _ | i := i
  · exact goto (hs 4)
  cases i with
  | const r v => exact assign r (.const v)
  | op o r a b => exact assign r (btime_op o hw (reg a) (reg b))
  | load r a => exact assign r hb
  | input r a => exact assign r (.ite (.ltBinary (reg a) length) (hb.minNat (.const 1)) (.const 0))
  | length r => exact assign r length
  | draw r => exact assign r (.const 0)
  | jumpIfZero a target => exact goto (.ite (.eqBinary (reg a) (.const 0)) (.const target) next)
  | print a => exact fun | 0 => reg a | 1 | 2 => .const 0 | 3 => length | 4 => next | r + 5 => reg r
  | store a b =>
    exact fun | 0 => hs 0 | 1 => (length.addNat (.const 1)).addNat (reg a) | 2 => reg b
              | 3 => length | 4 => next | r + 5 => reg r

theorem btime_readAddress (hs : ∀ j, BTime e fun ω => (s ω).digit j) (i : Option Instr) :
    BTime e fun ω => (s ω).readAddress i := by
  obtain _ | i := i
  · exact .const 0
  cases i with
  | load _ a => exact ((hs 3).addNat (.const 1)).addNat (hs (a + 5))
  | input _ a => exact (hs (a + 5)).addNat (.const 1)
  | _ => exact .const 0

theorem ptime_toWord (m : ℕ) (hw : PTime e w) (hs : ∀ j, BTime e fun ω => (s ω).digit j) :
    PTime e fun ω => (s ω).toWord m (w ω) := by
  have packed {B : Ω → ℕ} (hB : BTime e B) (l : List ℕ) : BTime e fun ω => Nat.ofDigits (B ω) (l.map (s ω).digit) := by
    induction l with
    | nil => exact .const 0
    | cons j l ih => exact (hs j).addNat (hB.mulNat ih)
  exact ptime_wordOf hw (packed (.powNat (.const 2) (hw.divNat (.const m))) _)

theorem btime_ofWord (m : ℕ) {u : ∀ ω, Word (w ω)} (hw : PTime e w) (hu : PTime e u) (j : ℕ) :
    BTime e fun ω => (State.ofWord m (u ω)).digit j := by
  have base : BTime e fun ω => 2 ^ (w ω / m) := .powNat (.const 2) (hw.divNat (.const m))
  refine ((BTime.divNat (m := fun ω => (u ω).val.val) hu (base.powNat (.const j))).modNat base).congr fun ω => ?_
  unfold State.digit
  split <;> rfl

/-- The five maps of the RAM. -/
theorem ptime_ram (p : Program) (m : ℕ) {u d : ∀ ω, Word (w ω)} (k : Ω → ℕ) (hw : PTime e w) (hu : PTime e u)
    (hd : PTime e d) (ha : BTime e a) :
    PTime e fun ω => ((ram p m).start (w ω) (a ω) (k ω), (ram p m).readAddress (u ω), (ram p m).next (u ω) (d ω),
      (ram p m).writeAddress (u ω), (ram p m).writeData (u ω)) := by
  have hs := btime_ofWord m hw hu
  have length : BTime e fun ω => (State.ofWord m (u ω)).length := hs 3
  have pc : BTime e fun ω => (State.ofWord m (u ω)).pc := hs 4
  have exec := btime_exec (b := fun ω => (d ω).val.val) hs ((hw.divNat (.const m)).subNat (length.log2.addNat (.const m))) hd
  dsimp only [ram]
  refine .pair (ptime_toWord m hw ?_) (.pair (ptime_wordOf hw ?_) (.pair (ptime_toWord m hw fun j => ?_)
    (.pair (ptime_wordOf hw (hs 1)) (ptime_wordOf hw (hs 2)))))
  · exact fun | 3 => ha | 0 | 1 | 2 | 4 | _ + 5 => .const 0
  · exact (btime_instruction p pc (btime_readAddress hs) :)
  · exact (btime_instruction p pc (exec · j) :)

theorem isUniform_ram (p : Program) (m : ℕ) : (ram p m).IsUniform := by
  refine InPolySpace.of_polyTime (PTime.polyTime ?_)
  exact ptime_ram (Ω := Σ w : ℕ, Word w × Word w × Binary ℕ × Binary ℕ) (e := enc) (w := fun a => a.1) (u := fun a => a.2.1)
    (d := fun a => a.2.2.1) (a := fun a => a.2.2.2.1.val) p m (fun a => a.2.2.2.2.val)
    (by ptime) (by ptime) (by ptime) (by ptime)

end Textbook

end SizeDepth
