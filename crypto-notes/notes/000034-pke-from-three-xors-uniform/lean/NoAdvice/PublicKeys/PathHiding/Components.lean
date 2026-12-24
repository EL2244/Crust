import NoAdvice.Method.FastTime
import NoAdvice.PublicKeys.PathHiding.Games
import ThreeXors.Background.Library
import ThreeXors.PublicKeys.PathHiding.EncodingWithPolynomialLoss

/-! # Path hiding: the components

The encoding is that of Three XORs. Every node of the tree has an obfuscated program, which garbles the obfuscator for
its children, one gate at a time. A *group* is a pair of a level and a gate. `Components` lists what the reduction has
to compute, and what it assumes to be secure. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- Programs with the same table look alike. -/
def obfuscatorGame : Datum n u w St Out KX Om Pc R × Datum n u w St Out KX Om Pc R → Game Text
  | (Δ, Δ') => { legal := S.program Δ = S.program Δ', left := law (S.obf Δ), right := law (S.obf Δ') }

/-- Given the key punctured at g, the leaf at g looks uniform. -/
def leafKeyGame (g : Pass.Group u w) : Game (KX × V n) where
  left := law fun k => (S.punc g k, S.leaf k g)
  right := law fun k : V n × V n => (S.punc g k.1, k.2)

/-- The inner garbling hides which of two inputs with the same value was garbled. -/
def innerGame : Pass.Hidden n u w St KX Pc × Pass.Hidden n u w St KX Pc × (Om × Pc) × (Cell Om Pc → Pd) → Game R
  | (x, x', p, act) =>
    { legal := Pass.choose S.piece x p = Pass.choose S.piece x' p
      left := law fun q : Ω × _ => S.garble q.1 x (plant₂ act (bits p) q.2)
      right := law fun q : Ω × _ => S.garble q.1 x' (plant₂ act (bits p) q.2) }

/-- The garbled obfuscator can be simulated from the program that it outputs. -/
def outerGame : V u × St × KX → Game (V w → Pc)
  | (l, s, k) =>
    { left := law fun σ => S.pieces (l, s, k, σ)
      right := law fun q : (Kids n × Rho) × Ξ => S.sim q.2 (S.obf (S.normal l s k q.1.1, 0) q.1.2) }

end Games

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n u w : α → ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : α → Type}
  [∀ a, Bits (Om a)] [∀ a, Bits (Pc a)] [∀ a, Coded (St a)] [∀ a, Coded (Out a)] [∀ a, Coded (KX a)]
  [∀ a, Coded (Om a)] [∀ a, Coded (Idx (Om a))] [∀ a, Coded (Pc a)] [∀ a, Coded (Idx (Pc a))] [∀ a, Coded (Pd a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (R a)] [∀ a, Coded (Text a)] [∀ a, Coded (Rho a)] [∀ a, Coded (Ξ a)]
  [∀ a, Zero (St a)] [∀ a, Zero (Out a)] [∀ a, Zero (KX a)] [∀ a, Zero (R a)] [∀ a, AddCommGroup (Pc a)]
  [∀ a, Finite (Pc a)] [∀ a, Finite (Pd a)] [∀ a, Nonempty (Pd a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  [∀ a, Finite (Rho a)] [∀ a, Nonempty (Rho a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
  {S : ∀ a, System (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (Pd a) (Ω a) (R a) (Text a) (Rho a) (Ξ a)}

variable (e S) in
/-- The components of the encoding are computed, their coins can be drawn, and they are secure against algorithms. -/
structure Components : Prop where
  parts : Parts.Computed e fun a => (S a).toParts
  system : System.Computed e S
  tree : Program.Computed e fun a => (S a).toProgram
  states : Bounded e St
  keys : Bounded e KX
  add : PAdd e Pc
  zero : PTime e fun a => (0 : Override (u a) (w a) (Entry (n a) (Cell (Om a) (Pc a)) (R a) (Out a)))
  coins : Coins e Pc ∧ Coins e Pd ∧ Coins e Ω ∧ Coins e Rho ∧ Coins e Ξ
  whole : PTime (ext e fun a => V (n a)) fun p => (S p.1).whole p.2
  punc : PTime (ext e fun a => Pass.Group (u a) (w a) × V (n a)) fun p => (S p.1).punc p.2.1 p.2.2
  obf : PTime (ext e fun a => Datum (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (R a) × Rho a)
    fun p => (S p.1).obf p.2.1 p.2.2
  pieces : PTime (ext e fun a => Seed (n a) (u a) (St a) (KX a)) fun p => (S p.1).pieces p.2
  sim : PTime (ext e fun a => Ξ a × Text a) fun p => (S p.1).sim p.2.1 p.2.2
  obfuscator : SecureGame e fun a => obfuscatorGame (S a)
  leafKey : SecureGame e fun a => leafKeyGame (S a)
  inner : SecureGame e fun a => innerGame (S a)
  outer : SecureGame e fun a => outerGame (S a)
  lab : LooksUniform e fun a => (S a).lab
  pad : LooksUniform e fun a => (S a).pad
  coin : LooksUniform e fun a => (S a).coin
  mask : LooksUniform e fun a => (S a).mask

/-- Brings the running times of the components into view of `ptime`. -/
scoped macro "components " h:term : tactic => `(tactic| (
  have := ($h).system.hn; have := ($h).system.hu; have := ($h).system.hw; have := ($h).system.depth
  have := ($h).system.levels; have := ($h).system.gates; have := ($h).system.idx; have := ($h).system.read
  have := ($h).coins.1; have := ($h).coins.2.1; have := ($h).coins.2.2.1; have := ($h).coins.2.2.2.1
  have := ($h).coins.2.2.2.2; have := ($h).add; have := ($h).zero; have := ($h).whole; have := ($h).punc
  have := ($h).system.leaf; have := ($h).parts.lab; have := ($h).parts.pad))

namespace Components
variable (h : Components e S)
include h

theorem few_gates : PBound e fun a => 2 ^ w a := h.system.gates.pbound_card.of_le fun _ => by simp

theorem few_levels : PBound e fun a => 2 ^ u a := h.system.levels.pbound_card.of_le fun _ => by simp

theorem ptime_zeroState : PTime e fun a => (0 : St a) := h.parts.zeroSeed.fst.snd.fst

theorem ptime_body : PTime (ext e fun a => KX a × V (u a) × (F2 → Record (n a) (u a) (w a) (St a) (KX a)))
    fun p => body (Out := Out p.1) p.2.1 p.2.2.1 p.2.2.2 :=
  ((PTime.const (0 : F2)).pair h.parts.zeroOut).weaken.pair .var

theorem ptime_put : PTime (ext e fun a => (Pass.Group (u a) (w a) → Pc a) × V (u a) × (V (w a) → Pc a))
    fun p => put p.2.1 p.2.2.1 p.2.2.2 := by
  components h
  unfold System.put
  ptime

theorem ptime_succ : PTime (ext e fun a => V (u a)) fun p => Frame.succ p.2 := by
  unfold Frame.succ
  ptime [h.system.hu, h.few_levels]

theorem ptime_record : PTime (ext e fun a => V (u a) × St a × V (n a) × V (n a) × V (n a))
    fun p => (S p.1).record p.2.1 p.2.2.1 p.2.2.2 := by
  components h
  unfold Frame.record
  ptime

theorem ptime_normal : PTime (ext e fun a => V (u a) × St a × KX a × Kids (n a))
    fun p => (S p.1).normal p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  components h
  unfold Frame.normal
  ptime [h.ptime_record, h.ptime_succ, h.tree.next, h.tree.out, h.few_levels]

theorem ptime_spent : PTime (ext e fun a => KX a × KX a × V (n a))
    fun p => (spent p.2.1 p.2.2.1 p.2.2.2 : Record _ (u p.1) (w p.1) (St p.1) _) := by
  components h
  have := h.few_gates
  have := h.ptime_zeroState
  unfold spent
  ptime

end Components
end NoAdvice.PathHiding
