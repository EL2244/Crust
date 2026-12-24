import WeightedVote.Circuits.Simulations
import WeightedVote.Definitions.ExplicitCircuits
import Shared.Complexity.PolyTime.Bits.Positions

/-!
# From networks to explicit circuits

A network is unrolled into a circuit that has one copy of every gate for every tick.
-/

noncomputable section
namespace WeightedVote
open Complexity

variable {B : Basis}

/-- The gates of a basis, in the library's terms. -/
def Basis.gates (fanIn : ℕ) : Basis → GateSet
  | .nc => .binary
  | .ac => .andOr
  | .tc => .majority fanIn

section OneCircuit
variable {W ι : Type} {D n : ℕ}

theorem fires_and (y : Fin n → Bool) : Basis.nc.fires (List.ofFn y) = (Gate.and n).fn y :=
  Bool.eq_iff_iff.2 (by simp [Basis.fires, Gate.and])

theorem fires_majority (y : Fin n → Bool) : Basis.tc.fires (List.ofFn y) = (Gate.majority n).fn y :=
  congrArg (fun k => decide (k < 2 * countOnes y)) List.length_ofFn

/-- A gate of a network as a gate of a circuit. -/
def Basis.toGate (B : Basis) (l : Args W) : Gate := ⟨l.length, fun y => B.fires (List.ofFn fun a => (l.get a).2 ^^ y a)⟩

theorem Basis.toGate_eq (l : Args W) : B.toGate l = GateName.gate (decide (B = .tc), l.map Prod.snd, false) := by
  have named (s : List Bool) (k : ℕ) (neg : Fin k → Bool) (arity : s.length = k) (same : ∀ a, s.get a = neg (a.cast arity)) :
      ⟨k, fun y => B.fires (List.ofFn fun a => neg a ^^ y a)⟩ = GateName.gate (decide (B = .tc), s, false) := by
    subst arity
    obtain rfl : s.get = neg := funext same
    cases B <;> refine congrArg (Gate.mk s.length) (funext fun y => ?_)
    case tc => exact (fires_majority _).trans (Bool.false_xor _).symm
    all_goals exact (fires_and _).trans (Bool.false_xor _).symm
  exact named _ _ _ (List.length_map _) (by simp)

theorem Basis.toGate_mem {l : Args W} {fanIn : ℕ} (narrow : B = .nc → l.length ≤ 2) (short : l.length ≤ fanIn) :
    B.gates fanIn (B.toGate l) := by
  cases B with
  | nc => exact narrow rfl
  | ac => exact ⟨_, ⟨_, rfl⟩, _, _, toGate_eq l⟩
  | tc => exact ⟨_, ⟨_, (List.length_map Prod.snd).trans_le short, rfl⟩, _, _, toGate_eq l⟩

variable (args : W → Args W) (input : W → Option ι) (out : W) (number : Fin (D + 1) × W ≃ Fin n)
  (ordered : ∀ p q, p.1.val < q.1.val → number p < number q)

/-- Where the circuit has the value that the wire `u` carries after `t` ticks. -/
def wireAt (t : Fin (D + 1)) (u : W) : Source ι n :=
  if t.val = 0 then (input u).elim (.const false) .input else .gate (number (⟨t.val - 1, by omega⟩, u))

/-- The circuit that runs a network for `D + 1` ticks. -/
def unroll (B : Basis) : Circuit ι Unit where
  size := n
  gate j := B.toGate (args (number.symm j).2)
  arg j a := wireAt input number (number.symm j).1 ((args (number.symm j).2).get a).1
  out _ := .gate (number (Fin.last D, out))
  acyclic j a i reads := by
    unfold wireAt at reads
    split_ifs at reads with first
    · generalize input _ = o at reads
      cases o <;> cases reads
    · cases reads
      exact (ordered _ (number.symm j) (Nat.sub_one_lt first)).trans_eq (number.apply_symm_apply j)

theorem unroll_depth : (unroll args input out number ordered B).DepthAtMost (D + 1) := by
  refine ⟨fun j => (number.symm j).1, fun j a i reads => ?_⟩
  simp only [unroll, wireAt] at reads
  split_ifs at reads with first
  · generalize input _ = o at reads
    cases o <;> cases reads
  · cases reads
    simpa only [Equiv.symm_apply_apply, Fin.lt_def] using Nat.sub_one_lt first

theorem unroll_eval (x : ι → Bool) :
    (unroll args input out number ordered B).eval x () = (tick B args)^[D + 1] (fun u => (input u).elim false x) out := by
  let state (t : ℕ) := (tick B args)^[t] fun u => (input u).elim false x
  let values (j : Fin n) := state ((number.symm j).1 + 1) (number.symm j).2
  have read (t u) : (wireAt input number t u).value x values = state t u := by
    unfold wireAt
    split_ifs with first
    · cases is : input u <;> simp [state, first, is]
    · simp only [Source.value, values, Equiv.symm_apply_apply, Nat.sub_one_add_one first]
  have all : (unroll args input out number ordered B).value x = values := Circuit.value_unique _ _ fun j => by
    refine (congrFun (Function.iterate_succ_apply' ..) _).trans (congrArg B.fires ?_)
    exact List.ext_getElem (by simp) fun a _ _ => by simp [unroll, -Source.value, read, state]
  exact (congrFun all _).trans (by simp only [values, Equiv.symm_apply_apply]; rfl)

end OneCircuit

variable {X : ℕ → Type} [∀ N, Bits (X N)] [∀ N, Coded (Idx (X N))] {f : ∀ N, X N → F2} {d : ℕ → ℕ}

/-- `Shallow`, for a bit that is computed from the bits of the argument. -/
abbrev ShallowOnBits {α : Type} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] (e : α → Tree) (B : Basis)
    (f : ∀ a, X a → F2) (d : α → ℕ) : Prop :=
  Shallow e B (fun a (i : Idx (X a)) x => bit i x = 1) (fun a x => f a x = 1) d

theorem Shallow.hasExplicitCircuits (h : ShallowOnBits enc B f d) (hX : Listed enc fun N => Idx (X N)) (hd : PTime enc d) :
    ∃ c, HasExplicitCircuits f (fun N => B.gates ((N + 2) ^ c)) (fun N => (N + 2) ^ c) fun N => c * (d N + 1) := by
  obtain ⟨W, _, _, args, input, out, c, hW, hargs, hinput, hout, narrow, computes⟩ := h.exists_ticks hX
  have copies : Listed enc fun N => Fin (c * (d N + 1) + 1) × W N := by ptime
  obtain ⟨number, hnumber, hsymm, ordered⟩ := copies.exists_equivFin_rank (rk := fun _ p => p.1.val) (by ptime)
  obtain ⟨b, hb, fanIn⟩ := hargs.length.pbound.exists_forall_le hW.bounded
  obtain ⟨k, small⟩ := exists_le_add_two_pow (hb.add (PTime.fintypeCard copies).pbound)
  replace small (N) := (small N).trans (Nat.pow_le_pow_right (N + 1).succ_pos (Nat.le_add_right k (c + 1)))
  refine ⟨k + (c + 1), fun N => unroll (args N) (input N) (out N) (number N) (ordered N) B,
    ⟨fun N j => (decide (B = .tc), (args N ((number N).symm j).2).map Prod.snd, false), fun _ _ => B.toGate_eq _, ?_⟩,
    fun N => ⟨fun j => ?_, Nat.le_of_add_left_le (small N), (unroll_depth ..).mono (by nlinarith), fun x => ?_⟩⟩
  · have named (N t u) : wireName (wireAt (input N) (number N) t u) = if t.val = 0
        then (input N u).elim (.inr (.inl false)) fun i => .inl i
        else .inr (.inr (number N (⟨t.val - 1, by omega⟩, u))) := by
      unfold wireAt
      split_ifs <;> cases input N u <;> rfl
    have := hnumber.unlam
    have := hsymm.unlam
    refine PTime.polyTime (.pair (.lam hsymm.listed ?_) (by simp only [unroll, wireName]; ptime))
    dsimp only [unroll, Basis.toGate]
    simp only [named]
    ptime
  · exact B.toGate_mem (fun nc => narrow nc N _) ((fanIn ⟨N, _⟩).trans (Nat.le_of_add_right_le (small N)))
  · rw [unroll_eval, Bool.eq_iff_iff, decide_eq_true_iff, computes N x _ (Nat.le_succ _)]
    congr!

variable (hX : Listed enc fun N => Idx (X N))
include hX

theorem Shallow.explicitNC1 (h : ShallowOnBits enc .nc f Nat.log2) : ExplicitNC1 f := h.hasExplicitCircuits hX (by ptime)

theorem Shallow.explicitTC0 (h : ShallowOnBits enc .tc f fun _ => 0) : ExplicitTC0 f := by
  simpa [ExplicitTC0, Basis.gates] using h.hasExplicitCircuits hX (.const 0)

theorem Shallow.explicitAC0 (h : ShallowOnBits enc .ac f fun _ => 0) : ExplicitAC0 f := by
  simpa [ExplicitAC0, Basis.gates] using h.hasExplicitCircuits hX (.const 0)

end WeightedVote
