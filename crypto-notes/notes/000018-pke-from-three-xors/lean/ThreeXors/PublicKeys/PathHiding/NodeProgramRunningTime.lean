import ThreeXors.Background.Garbling.PolynomialTimeGarbling
import ThreeXors.PublicKeys.PathHiding.AssemblingComponents
import ThreeXors.PublicKeys.PathHiding.PolynomialTimeTreePrograms
import Foundations.PolyTime.Bits.Compare
import Foundations.PolyTime.Machine.Circuit

/-! # The node program is small

The node program runs in time polynomial in the length `w` of an address (`Kit.Computed.program`), although it hands out
a garbling of 2^w gates. This is what lets the obfuscator be applied to it. The reason is that each long pseudorandom
string is needed at a few addresses only, and each of them takes one path in a tree of keys. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 16384

namespace Pke.Path.Pass

open Unif Garble

universe v

variable {α : Type v} {e : α → Unif.Tree} {n u w σ o : α → ℕ} {Γ : α → Type} [∀ a, Coded (Γ a)]

section Parts
variable {St Out KX Om Pc Pd Ω R : α → Type} [∀ a, Bits (Om a)] [∀ a, Bits (Pc a)] [∀ a, Coded (St a)]
  [∀ a, Coded (Out a)] [∀ a, Coded (KX a)] [∀ a, Coded (Idx (Om a))] [∀ a, Coded (Pc a)] [∀ a, Coded (Idx (Pc a))]
  [∀ a, Coded (Pd a)] [∀ a, Coded (Ω a)] [∀ a, Coded (R a)] [∀ a, Zero (St a)] [∀ a, Zero (Out a)] [∀ a, Zero (KX a)]
  [∀ a, Zero (Pc a)] [∀ a, Zero (R a)]

/-- The components that the node program calls run in polynomial time, and the cells can be listed. -/
structure Parts.Computed (e : α → Unif.Tree)
    (S : ∀ a, Parts (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (Pd a) (Ω a) (R a)) : Prop where
  hn : PTime e n
  cells : Listed e fun a => Cell (Om a) (Pc a)
  zeroFlag : PTime e fun a => (0 : F2 × Pc a)
  zeroSeed : PTime e fun a => (0 : Seed (n a) (u a) (St a) (KX a) × V (w a))
  zeroGarbling : PTime e fun a => (0 : R a)
  zeroOut : PTime e fun a => (0 : Out a)
  value : PTime (ext e fun a => KX a × Group (u a) (w a)) fun p => (S p.1).value p.2.1 p.2.2
  lab : PTime (ext e fun a => V (n a)) fun p => (S p.1).lab p.2
  pad : PTime (ext e fun a => V (n a)) fun p => (S p.1).pad p.2
  coin : PTime (ext e fun a => V (n a)) fun p => (S p.1).coin p.2
  mask : PTime (ext e fun a => V (n a) × V (w a)) fun p => (S p.1).mask p.2.1 p.2.2
  garble : PTime (ext e fun a => Ω a × Hidden (n a) (u a) (w a) (St a) (KX a) (Pc a) ×
    (Cell (Om a) (Pc a) → F2 → Pd a)) fun p => (S p.1).garble p.2.1 p.2.2.1 p.2.2.2

namespace Parts.Computed
variable {S : ∀ a, Parts (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (Pd a) (Ω a) (R a)}
  (h : Parts.Computed e S)
include h

theorem hidden : PTime (ext e fun a => Record (n a) (u a) (w a) (St a) (KX a) × V (w a)) fun p =>
    (S p.1).hidden p.2.1 p.2.2 := by
  cases h
  unfold Parts.hidden
  ptime [PDec.num_lt_num]

theorem entry : PTime (ext e fun a => V (u a) × Record (n a) (u a) (w a) (St a) (KX a) × Group (u a) (w a) ×
    (Cell (Om a) (Pc a) → F2 → V (n a) × Pd a)) fun p => (S p.1).entry p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have := h.hidden
  cases h
  unfold Parts.entry
  ptime

/-- The node program runs in polynomial time if its components do. -/
theorem program : PTime (ext e fun a => Datum (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (R a) × F2 ×
    Group (u a) (w a)) fun p => (S p.1).program p.2.1 p.2.2 := by
  have := h.entry
  cases h
  unfold Parts.program
  ptime

end Parts.Computed
end Parts

/-- The tree program, the generators, the lengths and the addresses of the data are computed in polynomial time, and
there are polynomially many levels. -/
structure Base.Computed (e : α → Unif.Tree) (B : ∀ a, Base (n a) (u a) (w a) (σ a) (o a)) : Prop where
  hn : PTime e n
  hu : PTime e u
  hw : PTime e w
  hσ : PTime e σ
  ho : PTime e o
  levels : PBound e fun a => 2 ^ u a
  tree : Program.Computed e fun a => (B a).toProgram
  depth : PTime e fun a => (B a).depth
  place : PTime e fun a => (B a).place
  double : PTime (ext e fun a => V (n a)) fun p => (B p.1).double p.2
  label : PTime (ext e fun a => V (n a)) fun p => (B p.1).label p.2
  gate : PTime (ext e fun a => V (n a)) fun p => (B p.1).gate p.2
  coin : PTime (ext e fun a => V (n a)) fun p => (B p.1).coin p.2
  block : PTime (ext e fun a => V (n a)) fun p => (B p.1).block p.2
  seed : PTime (ext e fun a => V (n a)) fun p => (B p.1).seed p.2

namespace Base.Computed
variable {B : ∀ a, Base (n a) (u a) (w a) (σ a) (o a)} (h : Base.Computed e B)
include h

/-- This persists under a polynomial-time change of the index. -/
theorem pull {α' : Type v} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Base.Computed e' fun a => B (φ a) :=
  ⟨h.hn.pull φ hφ, h.hu.pull φ hφ, h.hw.pull φ hφ, h.hσ.pull φ hφ, h.ho.pull φ hφ, h.levels.pull φ hφ,
    ⟨h.tree.next.pull _ (hφ.ext_map _), h.tree.out.pull _ (hφ.ext_map _)⟩, h.depth.pull φ hφ, h.place.pull φ hφ,
    h.double.pull _ (hφ.ext_map _), h.label.pull _ (hφ.ext_map _), h.gate.pull _ (hφ.ext_map _),
    h.coin.pull _ (hφ.ext_map _), h.block.pull _ (hφ.ext_map _), h.seed.pull _ (hφ.ext_map _)⟩

/-! ## The spaces -/

theorem pSpace_key : PSpace e fun a => Key (n a) (u a) (w a) := by
  cases h
  ptime

theorem pSpace_short : PSpace e fun a => Short (n a) (u a) (w a) (V (σ a)) (V (o a)) (Key (n a) (u a) (w a)) := by
  cases h
  ptime

theorem pSpace_hid : PSpace e fun a => Hid (n a) (u a) (w a) (σ a) := by
  cases h
  ptime

theorem pSpace_wiring : PSpace e fun a => Wiring (w a) := by
  cases h
  ptime

theorem pSpace_piece : PSpace e fun a => Piece (n a) := by
  cases h
  ptime

/-! ## Key trees -/

/-- A tree of keys with a polynomial-time map `f` at its leaves is a polynomial-time tree program. -/
private theorem doubling {Y : α → Type} [∀ a, Coded (Y a)] (f : ∀ a, V (n a) → Y a)
    (hf : PTime (ext e fun a => V (n a)) fun p => f p.1 p.2) :
    Program.Computed e fun a => Program.mk (B a).double (f a) := by
  have := h.double
  exact ⟨by ptime, hf⟩

private theorem bounded : Bounded e fun a => V (n a) := (PSpace.cube h.hn).bounded

/-- The puncturable function is evaluated in polynomial time from an ordinary key. -/
theorem leaf : PTime (ext e fun a => V (n a) × Group (u a) (w a)) fun p => (B p.1).frame.leaf p.2.1 p.2.2 := by
  have := (h.doubling (fun _ k => k) .var).value h.bounded (h.hu.addNat h.hw)
  change PTime _ fun p : Σ a, V (n a) × Group (u a) (w a) =>
    (Program.mk (B p.1).double fun k => k).value p.2.1 (Fin.append p.2.2.1 p.2.2.2)
  ptime

/-- The same holds for a key that may be punctured. -/
theorem value : PTime (ext e fun a => Key (n a) (u a) (w a) × Group (u a) (w a)) fun p =>
    (B p.1).frame.value p.2.1 p.2.2 := by
  have zero := (PSpace.cube h.hn).pAdd.zero
  have len := h.hu.addNat h.hw
  have := ((h.doubling (fun _ k => k) .var).punctured zero zero len).value h.pSpace_key.bounded len
  change PTime _ fun p : Σ a, Key (n a) (u a) (w a) × Group (u a) (w a) =>
    ((Program.mk (B p.1).double fun k => k).punctured (u p.1 + w p.1)).value p.2.1 (Fin.append p.2.2.1 p.2.2.2)
  ptime

theorem whole : PTime (ext e fun a => V (n a)) fun p => (B p.1).frame.whole p.2 :=
  have zero := (PSpace.cube h.hn).pAdd.zero
  ptime_whole zero.weaken zero.weaken (h.hu.addNat h.hw).weaken .var

/-- The data of a node are computed in polynomial time from its depth, its state and its keys. -/
theorem normal : PTime (ext e fun a => V (u a) × V (σ a) × Key (n a) (u a) (w a) × Kids (n a)) fun p =>
    (B p.1).frame.normal p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have := h.whole
  have next : PTime (ext e fun a => V (σ a) × F2) fun p => (B p.1).frame.next p.2.1 p.2.2 := h.tree.next
  have out : PTime (ext e fun a => V (σ a)) fun p => (B p.1).frame.out p.2 := h.tree.out
  have depth : PTime e fun a => (B a).frame.depth := h.depth
  cases h
  unfold Frame.normal Frame.record Frame.succ
  ptime

/-! ## Long generators at a single address -/

/-- One label of a long pad is computed in polynomial time. -/
theorem pads : PTime (ext e fun a => V (n a) × Row (V (w a)) × F2) fun p => (B p.1).pads p.2.1 p.2.2 := by
  have := (h.doubling (fun a => (B a).label) h.label).value h.bounded (h.hw.addNat (.const 3))
  unfold Generators.pads
  ptime

theorem gates : PTime (ext e fun a => V (n a) × V (w a)) fun p => (B p.1).gates p.2.1 p.2.2 :=
  (h.doubling (fun a => (B a).gate) h.gate).value h.bounded h.hw

theorem coins : PTime (ext e fun a => V (n a) × V (w a)) fun p => (B p.1).coins p.2.1 p.2.2 :=
  (h.doubling (fun a => (B a).coin) h.coin).value h.bounded h.hw

theorem mask : PTime (ext e fun a => V (n a) × V (w a)) fun p => (B p.1).mask p.2.1 p.2.2 :=
  (h.doubling (fun a => (B a).block) h.block).value h.bounded h.hw

/-! ## The pieces -/

/-- One hidden input of the obfuscator's circuit is computed in polynomial time. -/
private theorem source :
    PTime (ext e fun a => Short (n a) (u a) (w a) (V (σ a)) (V (o a)) (Key (n a) (u a) (w a)) × V (n a) × F2 × V (w a))
      fun p => source (B p.1).place p.2.1 ((B p.1).coins p.2.2.1) p.2.2.2 := by
  have := h.coins
  have := h.place
  obtain ⟨idx, read, -⟩ := h.pSpace_short
  unfold Pass.source
  ptime

/-- One gate of the obfuscator is garbled in polynomial time. -/
theorem piece : PTime (ext e fun a => Seed (n a) (u a) (V (σ a)) (Key (n a) (u a) (w a)) × V (w a) × Wiring (w a))
    fun p => (B p.1).piece p.2.1 p.2.2.1 p.2.2.2 := by
  have := h.pads
  have := h.gates
  have := h.source
  have := h.normal
  have := h.seed
  have := h.hn
  unfold Base.piece Generators.piece Name.node Name.entry
  refine .pair ?_ (.lam (.const _) (.lam (.const _) (ptime_row ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))) <;> ptime

/-- The function of the inner circuit runs in polynomial time. -/
theorem choose : PTime (ext e fun a => Hid (n a) (u a) (w a) (σ a) × Wiring (w a) × Piece (n a)) fun p =>
    choose (B p.1).piece p.2.1 p.2.2 := by
  have := h.piece
  have := h.pSpace_piece.pAdd
  unfold Pass.choose
  ptime

end Base.Computed

variable [∀ a, Fintype (Γ a)]

/-- Besides the base, the inner circuit is written in polynomial time, and the remaining generators run in polynomial
time. -/
structure Kit.Computed (e : α → Unif.Tree) (K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)) : Prop
    extends Base.Computed e fun a => (K a).toBase where
  gates : Listed e Γ
  lab : PTime (ext e fun a => V (n a)) fun p => (K p.1).lab p.2
  pad : PTime (ext e fun a => V (n a)) fun p => (K p.1).pad p.2
  innerCoins : PTime (ext e fun a => V (n a)) fun p => (K p.1).innerCoins p.2
  innerPads : PTime (ext e fun a => V (n a)) fun p => (K p.1).innerPads p.2
  net : UNet e fun a => (K a).net

namespace Kit.Computed
variable {K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)} (h : Kit.Computed e K)
include h

/-- This persists under a polynomial-time change of the index. -/
theorem pull {α' : Type v} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Kit.Computed e' fun a => K (φ a) :=
  ⟨h.toComputed.pull φ hφ, h.gates.pull φ hφ, h.lab.pull _ (hφ.ext_map _), h.pad.pull _ (hφ.ext_map _),
    h.innerCoins.pull _ (hφ.ext_map _), h.innerPads.pull _ (hφ.ext_map _), h.net.pull φ hφ⟩

theorem cells : Listed e fun a => Cell (Wiring (w a)) (Piece (n a)) :=
  (h.pSpace_wiring.prod h.pSpace_piece).idx

theorem pSpace_inner : PSpace e fun a => Inner (n a) (Γ a) := by
  have := h.hn
  have := h.gates
  have := h.pSpace_piece.idx
  ptime

theorem pSpace_value : PSpace e fun a => Value (n a) (w a) (o a) (Γ a) := by
  have := h.hn
  have := h.ho
  have := h.cells
  have := h.pSpace_inner
  ptime

theorem pSpace_data : PSpace e fun a => Data (n a) (u a) (w a) (σ a) (o a) (Γ a) := by
  have := h.hu
  have := h.hw
  have := h.pSpace_short
  have := h.pSpace_value
  ptime

/-- The inner garbling is computed from the coins, the hidden input and the pads. -/
theorem garble : PTime (ext e fun a => Coins (n a) (Γ a) × Hid (n a) (u a) (w a) (σ a) ×
    (Cell (Wiring (w a)) (Piece (n a)) → F2 → Pads (n a) (Γ a))) fun p =>
      (K p.1).parts.garble p.2.1 p.2.2.1 p.2.2.2 := by
  have := h.innerPads
  have := ptime_garble (pad := fun a => (K a).innerPads) h.net h.hn h.gates h.pSpace_piece.idx (by ptime)
  obtain ⟨idx, read, -⟩ := h.pSpace_hid
  dsimp only [parts]
  ptime

/-- The components of the node program run in polynomial time. -/
private theorem toParts : Parts.Computed e fun a => (K a).parts :=
  have zero := h.pSpace_hid.pAdd.zero
  ⟨h.hn, h.cells, zero.fst, zero.snd, h.pSpace_inner.pAdd.zero, (PSpace.cube h.ho).pAdd.zero, h.value, h.lab, h.pad,
    h.innerCoins, h.mask, h.garble⟩

/-- **The node program runs in polynomial time.** Nothing is assumed about the number 2^w of addresses. -/
theorem program : PTime (ext e fun a => Data (n a) (u a) (w a) (σ a) (o a) (Γ a) × F2 × Group (u a) (w a)) fun p =>
    (K p.1).parts.program p.2.1 p.2.2 := h.toParts.program

/-- The generators of the trees and the data of a node have circuits of polynomial size. -/
theorem exists_small : ∃ c, PBound e c ∧ ∀ a, (K a).Small (c a) := by
  have keys := PSpace.cube h.hn
  have hn := h.hn
  have hu := h.hu
  have hw := h.hw
  have hσ := h.hσ
  obtain ⟨s₁, h₁, double⟩ := PTime.hasCirc (f := fun a => (K a).double) h.double keys (by ptime)
  obtain ⟨s₂, h₂, label⟩ := PTime.hasCirc (f := fun a => (K a).label) h.label keys (by ptime)
  obtain ⟨s₃, h₃, gate⟩ := PTime.hasCirc (f := fun a => (K a).gate) h.gate keys (by ptime)
  obtain ⟨s₄, h₄, coin⟩ := PTime.hasCirc (f := fun a => (K a).coin) h.coin keys (by ptime)
  obtain ⟨s₅, h₅, block⟩ := PTime.hasCirc (f := fun a => (K a).block) h.block keys (by ptime)
  obtain ⟨s₆, h₆, normal⟩ := PTime.hasCirc
    (f := fun a (p : V (u a) × V (σ a) × Key (n a) (u a) (w a) × Kids (n a)) =>
      (K a).frame.normal p.1 p.2.1 p.2.2.1 p.2.2.2) h.normal (by ptime) h.pSpace_short
  have short := (((PTime.len h.pSpace_short.idx).addNat (.fintypeCard h.gates)).addNat hu).addNat hw
  refine ⟨_, ((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add hn.succ.pbound).add short.pbound, fun a =>
    ⟨⟨(double a).mono ?_, (label a).mono ?_, (gate a).mono ?_, (coin a).mono ?_, (block a).mono ?_, ?_⟩,
      fun i s k => ((normal a).comp_proj (f := fun τ => (i, s, k, τ)) (by fun_prop)).mono ?_, ?_⟩⟩ <;> omega

end Kit.Computed

end Pke.Path.Pass
