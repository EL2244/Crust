import QuantumSponge.Circuit.Fast

/-! # Operators on a small register, controlled by everything else -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Complexity
open scoped Kronecker
variable {P : Type} [Scale P] {X X' α α' L R : P → Type} [∀ p, Bits (α p)] [∀ p, Bits (α' p)] [∀ p, Bits (L p)] [∀ p, Bits (R p)]
  {e : ∀ p, X p → α p}

/-- The code `e`, and a register beside it. -/
abbrev withRegister (e : ∀ p, X p → α p) (L : P → Type) (p : P) (x : X p × L p) : α p × L p := (e p x.1, x.2)

theorem cheap_context : Cheap (withRegister e L) fun p x => e p x.1 := (Cheap.refl (e := withRegister e L)).fst

theorem cheap_register : Cheap (withRegister e L) fun _ x => x.2 := (Cheap.refl (e := withRegister e L)).snd

theorem Cheap.beside {f : ∀ p, X p → α' p} (h : Cheap e f) : Cheap (withRegister e L) fun p x => f p x.1 :=
  cheap_context.trans (h.comap fun p (x : X p × L p) => x.1)

variable [Family] [Lengths P] [∀ p, Fintype (L p)] [∀ p, Fintype (R p)]

/-- With `q` hash queries, `U H x` can be applied to a register while other qubits hold the code of `x`. -/
structure Local (q : ℕ) (e : ∀ p, X p → α p) (U : ∀ p, Hash Message → X p → Op (L p)) : Prop where
  fast : Fast q (withRegister e L) (withRegister e L) fun p H T x => ((fun l => T (x.1, l)) ᵥ* U p H x.1) x.2

variable {q q' : ℕ} {U V : ∀ p, Hash Message → X p → Op (L p)}

namespace Local

theorem congr (h : Local q e U) (eq : ∀ p H x, U p H x = V p H x) : Local q e V := (by funext p H x; exact eq p H x : U = V) ▸ h

theorem mul (hU : Local q e U) (hV : Local q' e V) : Local (q' + q) e fun p H x => U p H x * V p H x :=
  have both := hV.fast.andThen hU.fast
  ⟨both.congr fun p H T x => congrFun (vecMul_vecMul (fun l => T (x.1, l)) (U p H x.1) (V p H x.1)) x.2⟩

variable [Short α] [Short L]

/-- A cheap classical map that is its own inverse. -/
theorem involution [∀ p, DecidableEq (L p)] {f : ∀ p, X p → L p → L p} (hf : Cheap (withRegister e L) fun p x => f p x.1 x.2)
    (twice : ∀ p x, (f p x).Involutive) : Local 0 e fun p _ x => basisMap (f p x) :=
  ⟨(Fast.classical (b := withRegister e L) (fun p (x : X p × L p) => (x.1, f p x.1 x.2)) (cheap_context.pair hf)
    (((cheap_context.pair hf).comap fun p (x : X p × L p) => (x.1, f p x.1 x.2)).congr
      fun p x => congrArg (Prod.mk _) (twice p x.1 x.2))).congr
    fun p _ T x => (vecMul_basisMap (fun l => T (x.1, l)) (f p x.1) x.2).symm⟩

/-- The control may be computed from other data. -/
theorem comap [Short α'] (h : Local q e U) {e' : ∀ p, X' p → α' p} (u : ∀ p, X' p → X p) (hu : Cheap e' fun p x => e p (u p x)) :
    Local q e' fun p H x => U p H (u p x) :=
  have split := (cheap_context (e := e') (L := L)).pair (hu.beside.pair cheap_register)
  have all := Cheap.refl (e := fun p (x : X' p × L p) => (e' p x.1, e p (u p x.1), x.2))
  have join := all.fst.pair all.snd.snd
  ⟨h.fast.within (fun p x => e' p x.1) (fun p x => (u p x.1, x.2)) (fun p x => e' p x.1) (fun p x => (u p x.1, x.2))
    split join split join fun _ _ _ _ => rfl⟩

variable [Short R] [∀ p, DecidableEq (R p)]

/-- One half of the register may be part of the control. -/
theorem controlled {U : ∀ p, Hash Message → X p → R p → Op (L p)} (h : Local q (withRegister e R) fun p H x => U p H x.1 x.2) :
    Local q e fun p H x => controlled (U p H x) :=
  have both := cheap_register (e := e) (L := fun p => R p × L p)
  have split := (Cheap.const fun _ => false).pair ((cheap_context.pair both.fst).pair both.snd)
  have all := (Cheap.refl (e := fun p (x : X p × R p × L p) => (false, (e p x.1, x.2.1), x.2.2))).snd
  have join := all.fst.fst.pair (all.fst.snd.pair all.snd)
  ⟨h.fast.within (fun _ _ => false) (fun _ x => ((x.1, x.2.1), x.2.2)) (fun _ _ => false) (fun _ x => ((x.1, x.2.1), x.2.2))
    split join split join fun p H T x => (vecMul_controlled (fun l : R p × L p => T false ((x.1, l.1), l.2)) (U p H x.1) x.2).symm⟩

theorem onRight (h : Local q e U) : Local q e fun p H x => (1 : Op (R p)) ⊗ₖ U p H x :=
  (controlled (U := fun p H x (_ : R p) => U p H x) (h.comap (fun p (x : X p × R p) => x.1) cheap_context)).congr
    fun _ _ _ => controlled_const _

theorem onLeft (h : Local q e U) : Local q e fun p H x => U p H x ⊗ₖ (1 : Op (R p)) :=
  have both := cheap_register (e := e) (L := fun p => L p × R p)
  have split := both.snd.pair (cheap_context.pair both.fst)
  have all := Cheap.refl (e := fun p (x : X p × L p × R p) => (x.2.2, e p x.1, x.2.1))
  have join := all.snd.fst.pair (all.snd.snd.pair all.fst)
  ⟨h.fast.within (fun _ x => x.2.2) (fun _ x => (x.1, x.2.1)) (fun _ x => x.2.2) (fun _ x => (x.1, x.2.1))
    split join split join fun p H T x => by simp [vecMul, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]⟩

/-- Ancillas that start and end in the state `zero` can be left out. -/
theorem hide {W : ∀ p, Hash Message → X p → Op (R p)} (h : Local q e fun p H x => U p H x ⊗ₖ W p H x) (zero : ∀ p, R p)
    (clean : ∀ p H x, W p H x *ᵥ ket (zero p) = ket (zero p)) : Local q e U := by
  have add : Fast 0 (withRegister e L) (withRegister e fun p => L p × R p) fun p _ T x => T (x.1, x.2, zero p) :=
    have all := Cheap.refl (e := fun p (x : X p × L p) => (e p x.1, x.2, zero p))
    .classical (a := withRegister e L) (b := withRegister e fun p => L p × R p) (fun p (x : X p × L p) => (x.1, x.2, zero p))
      (cheap_context.pair (cheap_register.pair (.const zero))) (all.fst.pair all.snd.fst)
  have drop : Fast 0 (fun p (x : X p × L p) => (e p x.1, x.2, zero p)) (withRegister e L) fun _ _ T => T :=
    have all := Cheap.refl (e := fun p (x : X p × L p) => (e p x.1, x.2, zero p))
    .classical (fun _ x => x) (all.fst.pair all.snd.fst) (cheap_context.pair (cheap_register.pair (.const zero)))
  have act : Fast q (withRegister e L) (fun p (x : X p × L p) => (e p x.1, x.2, zero p))
      fun p H T x => ((fun l => T (x.1, l)) ᵥ* U p H x.1) x.2 := by
    obtain ⟨s, hs, runs⟩ := add.andThen h.fast
    rw [Nat.zero_add] at runs
    refine ⟨s, hs, fun p => (runs p).along id (fun _ => rfl) fun H T x => ?_⟩
    have column (r) : W p H x.1 r (zero p) = ket (zero p) r := congrFun ((mulVec_ket _ _).symm.trans (clean p H x.1)) r
    simp [vecMul, dotProduct, Fintype.sum_prod_type, column, ket_apply, withRegister]
  have whole := act.andThen drop
  exact ⟨whole⟩

end Local

end QuantumSponge.Circuit
