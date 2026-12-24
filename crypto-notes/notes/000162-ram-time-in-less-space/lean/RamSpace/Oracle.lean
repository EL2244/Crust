import RamSpace.Background.Strings

/-! # Machines whose maps are computed in small space

The simulation needs to know nothing about the maps of a machine except their values. -/

namespace RamSpace.Context

variable {α : Type} {γ : α → Type} [∀ a, Numbered (γ a)] {Γ : Context α} {w : α → ℕ} {M : ∀ a, Machine (w a)}
  {k : α → Fin 6} {u v : ∀ a, Word (w a)}

/-- The queries about the machine `M` are answered in space `O(Γ.space)`. -/
def Oracle (Γ : Context α) {w : α → ℕ} (M : ∀ a, Machine (w a)) : Prop :=
  (Γ.ext fun a => Fin 6 × Word (w a) × Word (w a)).Computes fun p => (M p.1).answer p.2.1 p.2.2.1 p.2.2.2

theorem Oracle.weaken (h : Γ.Oracle M) : (Γ.ext γ).Oracle fun p => M p.1 :=
  Computes.pull h (Extends.refl.weaken.weaken.ext .var)

@[space_rule] theorem Oracle.answer (h : Γ.Oracle M) (hk : Γ.Computes k) (hu : Γ.Computes u) (hv : Γ.Computes v) :
    Γ.Computes fun a => (M a).answer (k a) (u a) (v a) := Computes.pull h (Extends.refl.ext (hk.pair (hu.pair hv)))

@[space_rule] theorem Oracle.start (h : Γ.Oracle M) : Γ.Computes fun a => (M a).start :=
  have zero : Γ.Computes fun a => BitVec.zero (w a) := Computes.const 0
  (h.answer (.const 0) zero zero).congr fun _ => rfl

@[space_rule] theorem Oracle.init (h : Γ.Oracle M) (hu : Γ.Computes u) : Γ.Computes fun a => (M a).init (u a) :=
  (h.answer (.const 1) hu hu).congr fun _ => rfl

@[space_rule] theorem Oracle.raddr (h : Γ.Oracle M) (hu : Γ.Computes u) : Γ.Computes fun a => (M a).raddr (u a) :=
  (h.answer (.const 2) hu hu).congr fun _ => rfl

@[space_rule] theorem Oracle.next (h : Γ.Oracle M) (hu : Γ.Computes u) (hv : Γ.Computes v) :
    Γ.Computes fun a => (M a).next (u a) (v a) := (h.answer (.const 3) hu hv).congr fun _ => rfl

@[space_rule] theorem Oracle.waddr (h : Γ.Oracle M) (hu : Γ.Computes u) : Γ.Computes fun a => (M a).waddr (u a) :=
  (h.answer (.const 4) hu hu).congr fun _ => rfl

@[space_rule] theorem Oracle.wdata (h : Γ.Oracle M) (hu : Γ.Computes u) : Γ.Computes fun a => (M a).wdata (u a) :=
  (h.answer (.const 5) hu hu).congr fun _ => rfl

end RamSpace.Context
