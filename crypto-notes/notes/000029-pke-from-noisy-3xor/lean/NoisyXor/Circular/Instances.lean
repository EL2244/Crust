import LpnObfuscation.General.Demands
import Shared.Complexity.Circuit.OnBits
import Shared.Cryptography.ExtraGates.Indist

/-! # Random instances of a generalized hint problem

A solver has to work for every parameter and all hidden bits. So it is ruled out by two laws of instances that look alike,
one in which the wanted bit is always 0 and one in which it is always 1. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography
open LpnObfuscation (planted HintSolved HasCircularSecurity)

variable {G : GateSet} {R V P : Type}

theorem ex_unif_option [Finite V] [Finite P] [Nonempty P] (F : (Option V → P) → ℝ) :
    (unif (Option V → P)).ex F = (unif P).ex fun a => (unif (V → P)).ex fun g => F fun o => o.elim a g := by
  rw [← ex_unif_equiv (Equiv.piOptionEquivProd (β := fun _ : Option V => P)).symm, ex_unif_pair]
  exact Law.ex_congr _ fun a => Law.ex_congr _ fun g => congrArg F (funext fun o => by cases o <;> rfl)

section
variable [Finite V] [Finite P] [Nonempty P]

/-- The parameter and the hidden bits are drawn together. An instance shows the parameter and both strings of every bit. -/
def instances (φ : R × (V → F2) → V → P) (draw : Law (R × (V → F2))) : Law (R × (V → F2 → P)) :=
  draw.bind fun p => (planted p.2 (φ p)).map fun Y => (p.1, Y)

variable [Bits R] [Bits P]

/-- Some instances whose bit `v₀` is 0 look like instances in which it is 1, at the level `L`. -/
def HidesBit (G : GateSet) (φ : R × (V → F2) → V → P) (v₀ : V) (L : ℕ) : Prop :=
  ∃ draw : F2 → Law (R × (V → F2)), (∀ b, ∀ p ∈ (draw b).support, p.2 v₀ = b) ∧
    instances φ (draw 0) ≈[G; 2 ^ L, 1 / 2 ^ L] instances φ (draw 1)

theorem HidesBit.not_solved {φ : R × (V → F2) → V → P} {v₀ : V} {L : ℕ} (h : HidesBit G φ v₀ L) :
    ¬HintSolved G φ v₀ L := by
  obtain ⟨draw, bit, alike⟩ := h
  rintro ⟨solver, small, solves⟩
  have finds (b : F2) : 1 / 2 + 1 / 2 ^ L ≤ solver.ex fun A => (instances φ (draw b)).pr (A · = b) := by
    simp only [instances, Law.pr_bind, Law.pr_map]
    rw [Law.ex_comm]
    exact Law.const_le_ex_support _ fun p hp => bit b p hp ▸ solves p.1 p.2
  have fooled : (solver.ex fun A => (instances φ (draw 0)).pr (A · = 0) + (instances φ (draw 1)).pr (A · = 1))
      ≤ 1 + 1 / 2 ^ L := Law.ex_le_const_support _ fun A hA => by
    have flip := (instances φ (draw 0)).pr_not (A · = 1)
    rw [Law.pr_congr _ fun a => F2.ne_one_iff (c := A a)] at flip
    linarith [(abs_le.1 (alike A (small A hA))).1]
  rw [Law.ex_add] at fooled
  have : (0 : ℝ) < 1 / 2 ^ L := by positivity
  linarith [finds 0, finds 1]

end

/-- Some map with labels in `S → F2` hides a bit. Its circuit, its parameter and its hidden bits have size at most `T`. -/
def HasHiddenBit (G : GateSet) (S : Type) [Fintype S] (T L : ℕ) : Prop :=
  ∃ (R V : Type) (_ : Bits R) (_ : Fintype V) (φ : R × (V → F2) → V → S → F2) (v₀ : V),
    Fintype.card V ≤ T ∧ len R ≤ T ∧ HasCirc φ T ∧ HidesBit G φ v₀ L

/-- A circuit can be run on any string in place of its parameter. -/
theorem exists_on_strings {C S : Type} [Bits R] [Bits C] [Finite V] [Finite S] {φ : R × C → V → S → F2} {T : ℕ}
    (h : HasCirc φ T) : ∃ ψ : (Idx R → F2) × C → V → S → F2, HasCirc ψ T ∧ ∀ ρ c, ψ (bits ρ, c) = φ (ρ, c) := by
  obtain ⟨F, circuit, agrees⟩ := h.exists_on_bits
  have input : IsProj fun q : (Idx R → F2) × C => Sum.elim q.1 (bits q.2) := .sumElim IsProj.id.fst IsProj.id.snd.bits
  have output : IsProj fun (y : Idx (V → S → F2) → F2) (v : V) (j : S) => y ⟨v, j, ()⟩ :=
    .pi fun v => .pi fun j => IsProj.apply (δ := fun _ => F2) _
  refine ⟨_, output.comp_circ (circuit.comp_proj input), fun ρ c => funext₂ fun v j => ?_⟩
  have joined : Sum.elim (bits ρ) (bits c) = bits (ρ, c) := funext fun i => by cases i <;> rfl
  exact congrFun ((congrArg F joined).trans (agrees (ρ, c))) ⟨v, j, ()⟩

/-- It remains to write the parameter as a string, and to number the hidden bits so that `v₀` comes first. -/
theorem HidesBit.circularSecurity [Bits R] [Fintype V] {M T s L : ℕ} {φ : R × (V → F2) → V → Str M} {v₀ : V}
    (h : HidesBit G φ v₀ L) (few : Fintype.card V ≤ M) (circuit : HasCirc φ T) (size : T + len R ≤ s) :
    HasCircularSecurity G M s L := by
  obtain ⟨draw, bit, alike⟩ := h
  obtain ⟨ψ, circuit, agrees⟩ := exists_on_strings circuit
  obtain ⟨n, count⟩ : ∃ n, Fintype.card V = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨v₀⟩).ne'
  obtain ⟨e, first⟩ : ∃ e : Fin (n + 1) ≃ V, e 0 = v₀ :=
    let e := Fintype.equivFinOfCardEq count
    ⟨(Equiv.swap 0 (e v₀)).trans e.symm, by simp⟩
  let φ' (q : (Idx R → F2) × Str (n + 1)) (a : Fin (n + 1)) : Str M := ψ (q.1, fun v => q.2 (e.symm v)) (e a)
  let write (p : R × (V → F2)) : (Idx R → F2) × Str (n + 1) := (bits p.1, fun a => p.2 (e a))
  have renamed (ν : Law (R × (V → F2))) :
      instances φ' (ν.map write) = (instances φ ν).map fun w => (bits w.1, fun a => w.2 (e a)) := by
    simp only [instances, Law.map_bind, Law.bind_map, Law.map_map]
    refine ν.bind_congr fun p => ?_
    rw [planted, ← law_equiv (e.symm.arrowCongr (.refl (Str M)))]
    simp only [φ', write, Equiv.apply_symm_apply, agrees]
    rfl
  have small : HasCirc φ' T :=
    IsProj.comp_circ (g := fun (y : V → Str M) a => y (e a)) (by fun_prop) (circuit.comp_proj (by fun_prop))
  refine ⟨Idx R → F2, inferInstance, inferInstance, inferInstance, n, T, φ', count ▸ few, small, ?_,
    HidesBit.not_solved ⟨fun b => (draw b).map write, fun b q hq => ?_, ?_⟩⟩
  · have := Fintype.ofFinite (Idx R)
    rwa [len_fun, len_F2, mul_one, ← Nat.card_eq_fintype_card]
  · obtain ⟨p, hp, rfl⟩ := Law.mem_support_map.1 hq
    exact (congrArg p.2 first).trans (bit b p hp)
  · rw [renamed, renamed]
    exact alike.map_proj (IsProj.id.fst.bits.prodMk (by fun_prop))

end NoisyXor.Circular
