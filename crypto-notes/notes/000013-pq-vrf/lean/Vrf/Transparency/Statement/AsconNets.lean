import Vrf.Math.F320
import Vrf.Math.Ascon.Main
import Vrf.Transparency.Statement.Net
import Vrf.Transparency.Statement.Anchored
/-! # The Ascon circuits of circuits.py: rotation, anchor check and carry check

`long` selects the keys of 136 bits. AND gates have the depths that the script gives them. -/
noncomputable section
namespace Vrf.Transparency.Nets
open Vrf.Ascon (State Lane turns)
open Vrf.Math F320 Wire Function
variable {long : Bool} {A I T : Type}

/-! ## The cipher -/
/-- The places of a key's bits. -/
abbrev KeyBit (long : Bool) := Fin (128 + 8 * long.toNat)
/-- The words k1, k2 and k3 of a key, for `w` = 0, 1 and 2. -/
def word [Zero A] (k : KeyBit long → A) (w : ℕ) : Lane A :=
  fun j => if h : 64 * w + j.val < 128 + 8 * long.toNat then k ⟨_, h⟩ else 0
/-- `(0, k1, k2, 0, 0)`, or `(k1, 0, k3, 0, k2)`. -/
def keyIn [Zero A] (k : KeyBit long → A) : State A :=
  if long then ![word k 0, 0, word k 2, 0, word k 1] else ![0, word k 0, word k 1, 0, 0]
/-- `(0, 0, 0, k1, k2)`. -/
def keyOut [Zero A] (k : KeyBit long → A) : State A := ![0, 0, 0, word k 0, word k 1]
/-- The first `n` bits of a state. -/
def first (n : ℕ) (s : State A) : Fin n → A := fun i => s (Fin.ofNat 5 (i / 64)) i.val
/-- `E_k(h) = P(h + keyIn k) + Λ(keyOut k)`, on the field. -/
def E (k : KeyBit long → ZMod 2) : Equiv.Perm F320 :=
  lanes.toEquiv.symm.permCongr (((Equiv.addRight (keyIn k)).trans Ascon.P).trans (Equiv.addRight (Ascon.lin (keyOut k))))
/-- The functions of the anchored directory. -/
def cipher (long : Bool) : Anchored.Cipher (KeyBit long → ZMod 2) F320 (Fin 160 → ZMod 2) where
  E := E
  cut a := first _ (lanes a)
  P a := lanes.symm (Ascon.perm (lanes a))
  short := .mk' (fun a => first 160 (lanes a)) fun a b => by rw [map_add]; rfl

/-! ## One call -/
/-- The S-box on a column, with five AND gates. -/
def box : Net (Fin 5) (Fin 5) (Fin 5) :=
  let x : Fin 5 → Wire (Fin 5) (Fin 5) := ![input 0 + input 4, input 1, input 2 + input 1, input 3, input 4 + input 3]
  let y (g : Fin 5) := Wire.and g + x (g + 2) + x g
  ⟨fun g => (x (g + 1), x (g + 2)), ![y 0 + y 4, y 1 + y 0, y 2 + 1, y 3 + y 2, y 4]⟩
abbrev Bit := Fin 5 × ZMod 64
/-- A round, a gate of the S-box and a column. -/
abbrev Tag := Fin 12 × Bit
def lin (s : State (Wire I T)) : State (Wire I T) := fun i j => s i j + s i (j + (turns i).1) + s i (j + (turns i).2)
/-- Column `j` with the constant of round `r`. -/
def enter (r : ℕ) (s : State (Wire I T)) (j : ZMod 64) (i : Fin 5) : Wire I T := s i j + bit (Ascon.const r i j)
/-- The state after `r` rounds. -/
def state : ℕ → State (Wire Bit Tag)
  | 0 => curry input
  | r + 1 => lin fun i j => box.use (Fin.ofNat 12 r, ·, j) (enter r (state r) j) i
/-- The permutation P. -/
def perm : Net Bit Tag Bit := ⟨fun (r, g, j) => box.place (r, ·, j) (enter r (state r) j) g, uncurry (state 12)⟩
/-- A key and an input. -/
abbrev Call (long : Bool) (I T : Type) := (KeyBit long → Wire I T) × State (Wire I T)
/-- The value of a call to E, whose AND gates are named through `ι`, and the operands of these gates. -/
def value (ι : Tag → T) (c : Call long I T) : State (Wire I T) :=
  curry (perm.use ι (uncurry (c.2 + keyIn c.1))) + lin (keyOut c.1)
def gates (ι : Tag → T) (c : Call long I T) : Tag → Wire I T × Wire I T := perm.place ι (uncurry (c.2 + keyIn c.1))
/-- The AND gates of the first round that no key bit reaches. -/
def free (long : Bool) (b : Bit) : Bool := if long then b.1 < 2 ∧ 8 ≤ b.2.val else b.1 = 2 ∨ b.1 = 3
/-- The depths in a call whose key and input have the depths `d`. -/
def level (long : Bool) (d : ℕ × ℕ) (τ : Tag) : ℕ := if τ.1 = 0 ∧ free long τ.2 then d.2 + 1 else max d.1 d.2 + τ.1 + 1
/-- The product by a public element, and a public element. -/
def times (g : F320) (s : State (Wire I T)) : State (Wire I T) :=
  curry (linear (basis.equivFun.conj (LinearMap.mulLeft (ZMod 2) g)) (uncurry s))
def known (c : F320) : State (Wire I T) := fun i j => bit (lanes c i j)
/-- A row of field elements as bits. -/
def spell {n : ℕ} (z : Fin n → F320) : Fin n × Bit → ZMod 2 := fun b => lanes (z b.1) b.2.1 b.2.2

/-! ## The three circuits -/
/-- Row: odd label, even label. Keys: odd, even. The constants are γ and δ. -/
def rotation (long : Bool) (p : F320 × F320) : Net ((Fin 2 × Bit) ⊕ Bool × KeyBit long) (Fin 2 × Tag) Bit :=
  let z (a : Fin 2) : State (Wire _ (Fin 2 × Tag)) := fun i j => input (Sum.inl (a, i, j))
  let k (a : Bool) (i : KeyBit long) := input (Sum.inr (a, i))
  let c₀ := (k false, z 0)
  let c₁ := (k true, times p.1 (value (0, ·) c₀) + known p.2)
  ⟨fun τ => gates (τ.1, ·) (![c₀, c₁] τ.1) τ.2, uncurry (value (1, ·) c₁ + z 1)⟩
def rotationLevel (long : Bool) (τ : Fin 2 × Tag) : ℕ := level long (![(0, 0), (0, 12)] τ.1) τ.2
/-- Row: y, t, c, h₀, h₁, h₂. The constants are α and β. -/
def anchor (long : Bool) (p : F320 × F320) : Net ((Fin 6 × Bit) ⊕ Unit × KeyBit long) (Fin 4 × Tag) (Fin 2 × Bit) :=
  let z (a : Fin 6) : State (Wire _ (Fin 4 × Tag)) := fun i j => input (Sum.inl (a, i, j))
  let k (i : KeyBit long) := input (Sum.inr (((), i) : Unit × _))
  let c₀ := (k, z 3)
  let r := first _ (value (0, ·) c₀)
  let c₁ := (r, z 4)
  let c₂ := (r, z 5)
  let c₃ := (k, times p.1 (value (2, ·) c₂ + z 2) + known p.2)
  ⟨fun τ => gates (τ.1, ·) (![c₀, c₁, c₂, c₃] τ.1) τ.2,
    fun o => uncurry (![value (1, ·) c₁ + z 1, value (3, ·) c₃ + z 0] o.1) o.2⟩
def anchorLevel (long : Bool) (τ : Fin 4 × Tag) : ℕ := level long (![(0, 0), (12, 0), (12, 0), (0, 24)] τ.1) τ.2
/-- Nine calls, and the products with the flags `record`, `gives` and `takes`. -/
abbrev CarryTag := (Fin 9 × Tag) ⊕ Bit ⊕ Fin 160 ⊕ Fin 160
abbrev CarryIn (long : Bool) := ((Fin 12 × Bit) ⊕ Fin 160 ⊕ Fin 3) ⊕ Bool × KeyBit long
/-- Row: label, t, c, e, D, h₀, …, h₄, m₀, m₁, the share, and the flags gives, takes, record (the byte's other five bits are not
read). Keys: the entry's own, and the new one. The constants are γ₀, …, γ₃. -/
def carry (long : Bool) (γ : Fin 4 → F320) : Net (CarryIn long) CarryTag (Bit ⊕ Fin 160) :=
  let z (a : Fin 12) : State (Wire (CarryIn long) CarryTag) := fun i j => input (.inl (.inl (a, i, j)))
  let flag (a : Fin 3) : Wire (CarryIn long) CarryTag := input (.inl (.inr (.inr a)))
  let k (a : Bool) (i : KeyBit long) : Wire (CarryIn long) CarryTag := input (.inr (a, i))
  let v (a : Fin 9) (c : Call long (CarryIn long) CarryTag) := value (fun τ => .inl (a, τ)) c
  let c₀ := (k false, z 5)
  let r := first _ (v 0 c₀)
  let u := times (γ 1) (v 2 (r, z 7) + z 2) + known (γ 3)
  let d := v 3 (r, z 8) + z 3
  let G (ℓ d : State (Wire (CarryIn long) CarryTag)) : Call long _ _ := (0, times (γ 0) ℓ + u + times (γ 2) d)
  let swap : State (Wire (CarryIn long) CarryTag) := fun i j => .and (.inr (.inl (i, j)))
  let c₅ := G (v 4 (r, z 9)) (d + swap)
  let c₆ := G (z 0) d
  { ops := fun
      | .inl τ => gates (fun σ => .inl (τ.1, σ))
          (![c₀, (r, z 6), (r, z 7), (r, z 8), (r, z 9), c₅, c₆, (k true, z 10), (k true, z 11)] τ.1) τ.2
      | .inr (.inl b) => (flag 2, uncurry (d + z 4) b)
      | .inr (.inr (.inl i)) => (flag 0, first 160 (v 5 c₅) i)
      | .inr (.inr (.inr i)) => (flag 1, first 160 (v 6 c₆) i)
    out := Sum.elim (uncurry (v 1 (r, z 6) + z 1)) fun i => .and (.inr (.inr (.inl i))) + .and (.inr (.inr (.inr i))) +
      (first 160 (v 7 (k true, z 10) + v 8 (k true, z 11)) i + input (.inl (.inr (.inl i)))) }
def carryLevel (long : Bool) : CarryTag → ℕ
  | .inl τ => level long (![(0, 0), (12, 0), (12, 0), (12, 0), (12, 0), (0, 25), (0, 24), (0, 0), (0, 0)] τ.1) τ.2
  | .inr (.inl _) => 25
  | .inr (.inr (.inl _)) => 38
  | .inr (.inr (.inr _)) => 37
def carryRow (a : Anchored.CarryRow F320 (Fin 160 → ZMod 2)) : (Fin 12 × Bit) ⊕ Fin 160 ⊕ Fin 3 → ZMod 2 :=
  Sum.elim (spell ![a.label, a.t, a.c, a.e, a.D, a.h 0, a.h 1, a.h 2, a.h 3, a.h 4, a.m₀, a.m₁])
    (Sum.elim a.share fun i => cond (![a.gives, a.takes, a.record] i) 1 0)

/-! ## Claims -/
open List in
/-- The rotation circuit accepts exactly the rows of Lemma 1. It has 24 depths of 320 AND gates, 7,680 in all, and takes 1,368
messages on `2^18` rows. -/
def Rotation : Prop := ∀ long, ∃ h, let C := Net.circuit (rotation long) (rotationLevel long) h
  (∀ p (k : Bool → _) yo ye, (C p).Accepts (uncurry k) (spell ![yo, ye]) ↔ ye = E (k true) (p.1 * E (k false) yo + p.2)) ∧
  (∀ o e yo ye, (C (gamma o e, delta o e)).Accepts (uncurry (cond · e.k o.k)) (spell ![yo, ye]) ↔ Row E o e yo ye) ∧
  ∀ p, (C p).Shape (replicate 24 320) ∧ (C p).total = 7680 ∧ (C p).messages 18 = 1368
open List in
/-- The anchor check: 15,360 AND gates, depth 36, 2,076 messages. -/
def Anchor : Prop := ∀ long, ∃ h, let C := Net.circuit (anchor long) (anchorLevel long) h
  (∀ (S : Type) (p : Alternating.Pub S F320) k (a : Anchored.AnchorRow F320),
    (C (p.α, p.β)).Accepts (k ·.2) (spell ![a.y, a.t, a.c, a.h₀, a.h₁, a.h₂]) ↔ (cipher long).anchorOk p k a) ∧
  ∀ p, (C p).Shape ((if long then 544 else 576) :: replicate 11 320 ++ (if long then 416 else 384) :: replicate 11 640 ++
    replicate 12 320) ∧ (C p).total = 15360 ∧ (C p).messages 18 = 2076
open List in
/-- The carry check: 35,200 AND gates, depth 38, 2,108 messages on `2^16` rows. -/
def Carry : Prop := ∀ long, ∃ h, let C := Net.circuit (carry long) (carryLevel long) h
  (∀ γ (k : Bool → _) a, (C γ).Accepts (uncurry k) (carryRow a) ↔ (cipher long).carryOk γ (k false) (k true) a) ∧
  ∀ γ, (C γ).Shape ((if long then 1408 else 1472) :: replicate 11 960 ++ (if long then 832 else 768) :: replicate 11 1280 ++
    replicate 12 640 ++ [480, 160]) ∧ (C γ).total = 35200 ∧ (C γ).messages 16 = 2108
/-- With 128-bit keys, `E` is d-symmetric's function. -/
def Short : Prop := ∀ (k : KeyBit false → ZMod 2) h, lanes (E k h) = Ascon.F (word k 0, word k 1) (lanes h)

end Vrf.Transparency.Nets
