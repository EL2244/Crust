import LpnObfuscation.General.Construction
import LpnObfuscation.Lpn.LooksUniform
import LpnObfuscation.Parameters.Settings
import Shared.Complexity.Machines.Time
import Shared.LinearAlgebra.GrowthTactic

/-! # The parameters of the construction, as the input of its algorithms -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Filter
open Generic (Large Setting U E)

variable {G : GateSet} {κ c₀ L L' : ℕ}

/-- The three demands become weaker as the level falls. -/
theorem Quoted.Hypothesis.mono {W j z : ℕ} (h : Quoted.Hypothesis G κ W j z L) (le : L' ≤ L) :
    Quoted.Hypothesis G κ W j z L' := by
  have inv : Generic.inv L ≤ Generic.inv L' :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.two_pow_pos L')) (Nat.cast_le.2 (two_pow_le le))
  have size {ι : Type} {A : ThreeXors.Bits ι → ThreeXors.Bits Unit} :
      ExtraGates.HasCircuit G A (2 ^ L') → ExtraGates.HasCircuit G A (2 ^ L) :=
    fun ⟨s, c, cost, circuit⟩ => ⟨s, c, cost.trans (two_pow_le le), circuit⟩
  obtain ⟨pads, ⟨_, _, f, key, point, layers, program, r, H, shift, hidden⟩, hint⟩ := h
  refine ⟨fun col fits e depth D S => ?_,
    ⟨_, _, f, key, point, layers, program, r, H, shift, fun A hA => (hidden A (size hA)).imp inv.trans' inv.trans'⟩,
    fun ⟨r, S, small, solves⟩ => hint ⟨r, S, fun ω => size (small ω), fun c x => (add_le_add le_rfl inv).trans (solves c x)⟩⟩
  obtain ⟨r, P, Q, blind, hidden⟩ := pads col fits e depth D S
  exact ⟨r, P, Q, blind, fun A hA => (hidden A (size hA)).imp inv.trans' inv.trans'⟩

namespace Parameters
variable {P : Parameters}

def triple (P : Parameters) : ℕ × ℕ × ℕ := (P.W, P.j, P.m)

theorem Meets.both (h : P.Meets G κ L) (le : L' ≤ L) :
    ∀ z ∈ [P.m, U κ P.j * P.m], Quoted.Hypothesis G κ P.W P.j z L' :=
  List.forall_mem_cons.2 ⟨h.small.mono le, List.forall_mem_singleton.2 (h.large.mono le)⟩

theorem exists_valid (c₀ : ℕ) : ∃ P : Parameters, P.Valid c₀ :=
  let ⟨j, setting⟩ :=
    (show ∀ᶠ j : ℕ in atTop, 0 < j ∧ c₀ ^ 2 * (j + 2) ≤ 2 ^ j ∧ 4 * c₀ ^ 2 * (1 + 12) ^ 2 ≤ 2 ^ j by growth).exists
  ⟨⟨1, j, c₀⟩, ⟨one_pos, setting⟩, le_rfl⟩

/-- The number of coordinates bounds the other parameters. -/
theorem Valid.le_coordinates (h : P.Valid c₀) (large : Large κ c₀) :
    0 < P.m ∧ P.W ≤ P.coordinates κ ∧ P.j ≤ P.coordinates κ ∧ P.m ≤ P.coordinates κ := by
  have pos : 0 < P.m := lt_of_lt_of_le (by decide) (large.2.1.trans h.2)
  have := scale_le large h.1 1
  have := P.j.lt_two_pow_self
  have : U κ P.j ≤ U κ P.j ^ 2 := Nat.le_self_pow two_ne_zero _
  have : U κ P.j ^ 2 ≤ P.coordinates κ := Nat.le_mul_of_pos_right _ pos
  exact ⟨pos, by omega, by omega, Nat.le_mul_of_pos_left _ (by omega)⟩

/-- What the algorithms are given: the parameters, padded to the length of a table. -/
def code (κ : ℕ) (P : Parameters) : Tree := enc (P.triple, 2 ^ P.coordinates κ)

end Parameters

section
variable {α : Type} {e : α → Tree}

theorem pdec_le_two_pow {x k : α → ℕ} (hx : PTime e x) (hk : PTime e k) : PDec e fun a => x a ≤ 2 ^ k a := by
  have : PDec e fun a => x a - 1 < 2 ^ k a := by ptime [PDec.lt_pow]
  exact this.congr fun a => by have := Nat.two_pow_pos (k a); omega

theorem pdec_valid {P : α → Parameters} (h : PTime e fun a => (P a).triple) : PDec e fun a => (P a).Valid c₀ :=
  have test {W j m : α → ℕ} (hW : PTime e W) (hj : PTime e j) (hm : PTime e m) :
      PDec e fun a => Setting c₀ (W a) (j a) ∧ c₀ ≤ m a :=
    .and (.and (by ptime) (.and (by ptime) (.and (pdec_le_two_pow (by ptime) hj) (pdec_le_two_pow (by ptime) hj)))) (by ptime)
  test h.fst h.snd.fst h.snd.snd

end

theorem Affordable.code {α : Type} [Coded α] {T : α → ℕ} {P : α → Parameters} (h : Affordable κ T P) :
    PTime (paddedBy T) fun a => ((P a).triple, 2 ^ (P a).coordinates κ) := by
  have triple : PTime (paddedBy T) fun a => (P a).triple := h.computable.ptime.pull id PTime.paddedBy_self
  have j : PTime (paddedBy T) fun a => (P a).j := triple.snd.fst
  have m : PTime (paddedBy T) fun a => (P a).m := triple.snd.snd
  have tables := pbound_paddedBy_iff.2 h.tables
  -- If `m = 0`, then `U` may be too large to write down, but it is not needed.
  have eq (P : Parameters) : P.coordinates κ = 2 ^ (if P.m = 0 then 0 else P.j * (E κ * 2)) * P.m := by
    by_cases zero : P.m = 0 <;> simp [Parameters.coordinates, U, zero, pow_mul]
  have square := (PTime.const 2).powNat (.ite (.eq m (.const 0)) (.const 0) (j.mulNat (.const (E κ * 2)))) <|
    tables.of_le fun a => by
      by_cases zero : (P a).m = 0
      · rw [ite_eq_left zero]; exact Nat.two_pow_pos _
      · exact ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)).trans (eq _).ge).trans Nat.lt_two_pow_self.le
  exact triple.pair ((PTime.const 2).powNat ((square.mulNat m).congr fun a => eq _) tables)

end LpnObfuscation
