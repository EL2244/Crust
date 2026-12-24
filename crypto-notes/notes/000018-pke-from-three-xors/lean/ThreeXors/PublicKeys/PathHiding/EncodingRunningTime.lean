import ThreeXors.PublicKeys.PathHiding.NodeProgramRunningTime

/-! # Running time of the encoding

Encoding a state and reading a leaf take time polynomial in the number 2^w of addresses, if the components run in
polynomial time (`Kit.Computed.encoding`). This corresponds to Theorem 14.10(c). The components that the reductions run
then have circuits of polynomial size (`exists_system_small`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 16384

namespace Pke.Path.Pass

open Unif Garble

universe v

variable {α : Type v} {e : α → Unif.Tree} {n u w σ o b : α → ℕ}

section System
variable {St Out KX Om Pc Pd Ω R Text Rho Ξ : α → Type} [∀ a, Bits (Om a)] [∀ a, Bits (Pc a)] [∀ a, Coded (St a)]
  [∀ a, Coded (Out a)] [∀ a, Coded (Om a)] [∀ a, Coded (Idx (Om a))] [∀ a, Coded (Pc a)] [∀ a, Coded (Idx (Pc a))]
  [∀ a, Coded (Pd a)] [∀ a, Coded (R a)] [∀ a, Coded (Text a)] [∀ a, Coded (Rho a)] [∀ a, Zero (Out a)]
  [∀ a, Zero (R a)]

/-- The groups and cells can be listed, and the components that the encoder and the reader call run in polynomial
time. -/
structure System.Computed (e : α → Unif.Tree)
    (S : ∀ a, System (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (Pd a) (Ω a) (R a) (Text a) (Rho a) (Ξ a)) :
    Prop where
  hn : PTime e n
  hu : PTime e u
  hw : PTime e w
  levels : Listed e fun a => V (u a)
  gates : Listed e fun a => V (w a)
  idx : Listed e fun a => Cell (Om a) (Pc a)
  read : PBits e fun a => Om a × Pc a
  text : Bounded e Text
  depth : PTime e fun a => (S a).depth
  leaf : PTime (ext e fun a => V (n a) × Group (u a) (w a)) fun p => (S p.1).leaf p.2.1 p.2.2
  lab : PTime (ext e fun a => V (n a)) fun p => (S p.1).lab p.2
  pad : PTime (ext e fun a => V (n a)) fun p => (S p.1).pad p.2
  evaluate : PTime (ext e fun a => (Cell (Om a) (Pc a) → F2) × (Cell (Om a) (Pc a) → Pd a) × R a) fun p =>
    (S p.1).evaluate p.2.1 p.2.2.1 p.2.2.2
  root : PTime (ext e fun a => St a × V (n a) × Kids (n a) × Rho a) fun p =>
    (S p.1).obf ((S p.1).normal 0 p.2.1 ((S p.1).whole p.2.2.1) p.2.2.2.1, 0) p.2.2.2.2
  eval : PTime (ext e fun a => Text a × F2 × Group (u a) (w a)) fun p => (S p.1).eval p.2.1 p.2.2
  wiring : PTime (ext e fun a => V (w a)) fun p => (S p.1).wiring p.2
  unpack : PTime (ext e fun a => V (w a) → Pc a) fun p => (S p.1).unpack p.2

namespace System.Computed
variable {S : ∀ a, System (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (Pd a) (Ω a) (R a) (Text a) (Rho a)
  (Ξ a)} (h : System.Computed e S)
include h

theorem cells : PTime (ext e fun a => (Group (u a) (w a) → Pc a) × Group (u a) (w a)) fun p =>
    (S p.1).cells p.2.1 p.2.2 := by
  cases h
  unfold System.cells
  ptime

theorem top : PTime (ext e fun a => V (n a) × Text a × (Group (u a) (w a) → Pc a)) fun p =>
    (S p.1).top p.2.1 p.2.2 := by
  have := h.cells
  cases h
  unfold System.top System.labels
  ptime

/-- One step of the reader takes polynomial time. -/
theorem descend : PTime (ext e fun a => (Group (u a) (w a) → Pc a) × V (u a) × F2 ×
    (Group (u a) (w a) → Cell (Om a) (Pc a) → V (n a)) × Text a) fun p =>
      (S p.1).descend p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have := h.cells
  cases h
  unfold System.descend
  ptime

/-- The encoder and the reader run in polynomial time. -/
theorem encoding : Encoding.Computed e fun a => (S a).encoding := by
  have := h.top
  have := h.descend
  cases h
  unfold System.encoding
  constructor <;> ptime

end System.Computed
end System

variable {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)]

/-- The obfuscator for node programs and its evaluator run in polynomial time, its circuit is written in polynomial
time, and there are polynomially many addresses. -/
structure Maker.Computed (e : α → Unif.Tree) (M : ∀ a, Maker (n a) (u a) (w a) (σ a) (o a) (b a) (Γ a)) : Prop where
  hb : PTime e b
  addresses : PBound e fun a => 2 ^ w a
  obf : PTime (ext e fun a => Data (n a) (u a) (w a) (σ a) (o a) (Γ a) × (V (w a) → F2)) fun p =>
    (M p.1).obf p.2.1 p.2.2
  eval : PTime (ext e fun a => V (b a) × F2 × Group (u a) (w a)) fun p => (M p.1).eval p.2.1 p.2.2
  net : UNet e fun a => (M a).net

/-- The wiring of a gate is computed in polynomial time. -/
theorem ptime_wiring {O : α → Type} [∀ a, Coded (O a)] [∀ a, Finite (O a)]
    {N : ∀ a, Net (F2 × V (w a)) F2 (V (w a)) (O a)} (h : UNet e N) (hw : PTime e w) (hO : Listed e O) :
    PTime (ext e fun a => V (w a)) fun p => wiring (N p.1) p.2 := by
  cases h
  unfold wiring
  ptime

namespace Kit.Computed
variable {K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)} (h : Kit.Computed e K)
include h

/-- An inner garbling is evaluated in polynomial time. -/
theorem evaluate : PTime (ext e fun a => (Cell (Wiring (w a)) (Piece (n a)) → F2) ×
    (Cell (Wiring (w a)) (Piece (n a)) → Pads (n a) (Γ a)) × Inner (n a) (Γ a)) fun p =>
      (K p.1).parts.evaluate p.2.1 p.2.2.1 p.2.2.2 := by
  have := h.hn
  have := h.innerPads
  have := ptime_evaluate (pad := fun a => (K a).innerPads) h.net h.hn h.gates (by ptime) (by ptime)
  dsimp only [parts]
  ptime

variable {M : ∀ a, Maker (n a) (u a) (w a) (σ a) (o a) (b a) (Γ a)} (hM : Maker.Computed e M)
include hM

/-- The outer garbling is evaluated in polynomial time. -/
theorem unpack : PTime (ext e fun a => V (w a) → Piece (n a)) fun p => (K p.1).unpack (M p.1).net p.2 := by
  have := h.hn
  have := hM.hb
  have gates := Listed.cube h.hw hM.addresses
  have := hM.net.out
  have := ptime_evaluate (pad := fun a => (K a).pads) hM.net h.hn gates (by ptime) h.pads
  unfold Generators.unpack
  ptime

/-- The program of the root is obfuscated in polynomial time. -/
theorem root : PTime (ext e fun a => V (σ a) × V (n a) × Kids (n a) × (V (w a) → F2)) fun p =>
    let S := (K p.1).system (M p.1)
    S.obf (S.normal 0 p.2.1 (S.whole p.2.2.1) p.2.2.2.1, 0) p.2.2.2.2 := by
  have := h.hn
  have := h.hu
  have := h.hw
  have := h.ho
  have := h.gates
  have := h.normal
  have := hM.obf
  dsimp only [system, parts, Base.frame, keys] at *
  ptime

/-- All components that the encoder and the reader call run in polynomial time. -/
theorem system : System.Computed e fun a => (K a).system (M a) :=
  have := h.hn
  have := h.hw
  have := hM.hb
  { hn := h.hn
    hu := h.hu
    hw := h.hw
    levels := .cube h.hu h.levels
    gates := .cube h.hw hM.addresses
    idx := by ptime
    read := by ptime
    text := by ptime
    depth := h.depth
    leaf := h.leaf
    lab := h.lab
    pad := h.pad
    evaluate := h.evaluate
    root := h.root hM
    eval := hM.eval
    wiring := ptime_wiring hM.net h.hw (.fin hM.hb)
    unpack := h.unpack hM }

/-- **The encoding runs in polynomial time.** -/
theorem encoding : Encoding.Computed e fun a => ((K a).system (M a)).encoding := (h.system hM).encoding

/-- The components that the reductions run have circuits of polynomial size. -/
theorem exists_system_small : ∃ T, PBound e T ∧ ∀ a, (K a).Serves (M a) → ((K a).system (M a)).Small (T a) := by
  have := h.hn
  have := h.hu
  have := h.hw
  have := h.hσ
  have := hM.hb
  have := h.gates
  have := Listed.cube h.hw hM.addresses
  -- Each polynomial-time component has circuits of polynomial size.
  obtain ⟨c₁, h₁, obf⟩ := hM.obf.hasCirc (f := fun a p => (M a).obf p.1 p.2) (h.pSpace_data.prod (by ptime)) (by ptime)
  obtain ⟨c₂, h₂, value⟩ := h.value.hasCirc (f := fun a (p : _ × _) => (K a).frame.value p.1 p.2) (by ptime) (by ptime)
  obtain ⟨c₃, h₃, lab⟩ := h.lab.hasCirc (f := fun a => (K a).lab) (by ptime) (by ptime)
  obtain ⟨c₄, h₄, pad⟩ := h.pad.hasCirc (f := fun a => (K a).pad) (by ptime) (by ptime)
  obtain ⟨c₅, h₅, coin⟩ := h.innerCoins.hasCirc (f := fun a => (K a).innerCoins) (by ptime) (by ptime)
  obtain ⟨c₆, h₆, garble⟩ := h.garble.hasCirc (f := fun a (p : _ × _ × _) => (K a).parts.garble p.1 p.2.1 p.2.2)
    (by ptime) (by ptime)
  -- Take the sum of these sizes, the 2^w gates of the simulator, and the lengths.
  have addresses := hM.addresses
  refine ⟨fun a => c₁ a + c₂ a + c₃ a + c₄ a + c₅ a + c₆ a + 2 ^ w a +
    (n a + len (Piece (n a)) + len (Wiring (w a) × Piece (n a)) + 1), by ptime, fun a serves => ?_⟩
  obtain ⟨f, net, -⟩ := serves.net
  have := Nat.two_pow_pos (w a)
  beta_reduce
  exact {
    obf ρ := ((obf a).comp_proj (f := (·, ρ)) (by fun_prop)).mono (by omega)
    value g := ((value a).comp_proj (f := (·, g)) (by fun_prop)).mono (by omega)
    lab := (lab a).mono (by omega)
    pad := (pad a).mono (by omega)
    coin := (coin a).mono (by omega)
    garble x := ((garble a).comp_proj (f := fun p : _ × _ => (p.1, x, p.2)) (by fun_prop)).mono (by omega)
    sim ξ := (Generators.hasCirc_sim net ξ).mono (by omega)
    lens := by omega }

end Kit.Computed

end Pke.Path.Pass
