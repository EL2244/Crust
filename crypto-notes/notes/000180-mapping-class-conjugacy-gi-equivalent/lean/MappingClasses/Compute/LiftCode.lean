import MappingClasses.Compute.Tables
import MappingClasses.Compute.Searching
import MappingClasses.Cover.CommonCover

/-!
# The code of a lift

A lift is written down by its smallest table and that of its inverse. So lifts can be applied, multiplied, inverted and
compared in polynomial time, with no need to say between which surfaces they run.

The paper stores a class by its coordinates, which determine a lift only up to the deck group. Storing the lift itself
lets the algorithms use the same formulas as the proofs. `Tracing.Classes` converts between the two.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Compressed

/-- A lift keeps the deck group, so the edges of the surface can serve as colours. -/
theorem IsLift.colors {T T' : Triangulation} {φ : Perm Cusp} (h : IsLift T T' φ) :
    Colors (keeps φ) T.size fun E => (T.under E.1 E.2).val :=
  T.colors.mono fun γ hγ => ⟨T.deck_le_modular hγ, _, T'.deck_le_modular (h.conj_mem hγ), by simp⟩

theorem Compressed.describes_lift (f : Lift) : ∃ state, (table f.1).Describes f.1 state ∧
    (table f.1).image (table f.1).start = shape f.1 1 ∧ ∀ i, ∃ γ ∈ modular, state γ = i :=
  let ⟨_, _, h⟩ := mem_lifts_iff.1 f.2
  h.colors.describes f.1.injective

theorem Compressed.eval_table (f : Lift) : (table f.1).eval = f.1 :=
  let ⟨_, h, base, _⟩ := describes_lift f
  h.eval_eq base

/-- An algorithm stores a lift as two tables. Equal lifts have equal codes. -/
instance : Coded Lift where
  enc f := enc (table f.1, table f⁻¹.1)
  enc_injective f g eq := Subtype.ext <| DFunLike.coe_injective <|
    (eval_table f).symm.trans ((congrArg (·.1.eval) (enc_injective eq)).trans (eval_table g))

variable {A : Type} {e : A → Tree} {T T' : A → Triangulation} {x y z : A → Cusp} {φ ψ : A → Perm Cusp} {f g : A → Lift}

theorem Compressed.presented_lift (hf : PTime e f) : Presented e fun a => (f a).1 :=
  Table.presented (M := fun a => table (f a).1) (PTree.fst hf) fun a =>
    let ⟨state, h, base, _⟩ := describes_lift (f a)
    ⟨state, h, base⟩

theorem Compressed.Presented.ptime_lift (h : Presented e fun a => (f a).1) (h' : Presented e fun a => (f a)⁻¹.1) :
    PTime e f := h.ptime_table.pair h'.ptime_table

/-- Lifts can be inverted. -/
@[ptime] theorem ptime_lift_inv (hf : PTime e f) : PTime e fun a => (f a)⁻¹ := PTree.node (.snd hf) (.fst hf)

/-- Lifts can be multiplied. -/
@[ptime] theorem ptime_lift_mul (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a * g a :=
  Presented.ptime_lift ((presented_lift hf).comp (presented_lift hg))
    ((presented_lift (ptime_lift_inv hg)).comp (presented_lift (ptime_lift_inv hf)))

/-- The permutation `φ a` is a lift, and is computed in polynomial time. This lets the tactic `polytime` read formulas
that are written in `Perm Cusp`. -/
structure LiftTime (e : A → Tree) (φ : A → Perm Cusp) : Prop where
  mem : ∀ a, φ a ∈ lifts
  ptime : PTime e fun a => (⟨φ a, mem a⟩ : Lift)

open Classical in
/-- A permutation as a member of the group of lifts, if it is one. -/
@[irreducible] def toLift (φ : Perm Cusp) : Lift := if h : φ ∈ lifts then ⟨φ, h⟩ else 1

theorem coe_toLift {φ : Perm Cusp} (h : φ ∈ lifts) : (toLift φ).1 = φ := by simp [toLift, h]

@[simp] theorem toLift_coe (f : Lift) : toLift f.1 = f := Subtype.ext (coe_toLift f.2)

theorem LiftTime.pull {B : Type} {e' : B → Tree} (h : LiftTime e φ) (b : B → A) (hb : PTree e' fun a => e (b a)) :
    LiftTime e' fun a => φ (b a) := ⟨fun _ => h.mem _, h.ptime.pull b hb⟩

theorem LiftTime.weaken {ι : A → Type} [∀ a, Coded (ι a)] (h : LiftTime e φ) : LiftTime (ext e ι) fun p => φ p.1 :=
  h.pull _ ptree_ext

theorem LiftTime.congr (h : LiftTime e φ) (eq : ∀ a, ψ a = φ a) : LiftTime e ψ := (funext eq : ψ = φ) ▸ h

@[ptime] theorem LiftTime.val (hf : PTime e f) : LiftTime e fun a => (f a).1 := ⟨fun a => (f a).2, hf⟩

@[ptime] theorem ptime_toLift (hφ : LiftTime e φ) : PTime e fun a => toLift (φ a) :=
  hφ.ptime.congr fun a => Subtype.ext (coe_toLift (hφ.mem a))

@[polytime] theorem LiftTime.ptime_mk {h : ∀ a, φ a ∈ lifts} (hφ : LiftTime e φ) :
    PTime e fun a => (⟨φ a, h a⟩ : Lift) :=
  hφ.ptime

@[ptime] theorem LiftTime.one : LiftTime e fun _ => 1 := .val (.const 1)

@[ptime] theorem LiftTime.mul (hφ : LiftTime e φ) (hψ : LiftTime e ψ) : LiftTime e fun a => φ a * ψ a :=
  .val (ptime_lift_mul hφ.ptime hψ.ptime)

@[ptime] theorem LiftTime.inv (hφ : LiftTime e φ) : LiftTime e fun a => (φ a)⁻¹ := .val (ptime_lift_inv hφ.ptime)

@[ptime] theorem LiftTime.ite {c : A → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hφ : LiftTime e φ)
    (hψ : LiftTime e ψ) : LiftTime e fun a => if c a then φ a else ψ a :=
  (LiftTime.val (PTime.ite hc hφ.ptime hψ.ptime)).congr fun a => by split <;> rfl

/-- Lifts can be applied to cusps. -/
@[ptime] theorem LiftTime.apply (hφ : LiftTime e φ) (hx : PTime e x) : PTime e fun a => φ a (x a) :=
  (presented_lift hφ.ptime).apply hx

/-- Lifts can be compared. -/
@[ptime] theorem LiftTime.pdec_eq (hφ : LiftTime e φ) (hψ : LiftTime e ψ) : PDec e fun a => φ a = ψ a :=
  (PDec.eq hφ.ptime hψ.ptime).congr fun a => by simp

/-! ## Members of the modular group -/

theorem Compressed.Spelled.liftTime (h : Spelled e φ) : LiftTime e φ :=
  ⟨fun a => modular_le_lifts (h.mem a), h.presented.ptime_lift h.inv.presented⟩

@[ptime] protected theorem LiftTime.ofEdge (hx : PTime e x) (hy : PTime e y) : LiftTime e fun a => ofEdge (x a) (y a) :=
  (Spelled.ofEdge hx hy).liftTime

theorem LiftTime.spelled (hφ : LiftTime e φ) (mem : ∀ a, φ a ∈ modular) : Spelled e φ :=
  (Spelled.ofEdge (hφ.apply (.const ⊤)) (hφ.apply (.const 0))).congr fun a => (modular.ofEdge_eq (mem a)).symm

@[ptime] theorem pdec_mem_modular (hφ : LiftTime e φ) : PDec e fun a => φ a ∈ modular :=
  .congr (p := fun a => ofEdge (φ a ⊤) (φ a 0) = φ a) (by polytime) fun _ => ⟨modular.ofEdge_eq, (· ▸ ofEdge_mem _ _)⟩

/-- One can decide whether a lift is a deck transformation, and hence whether two lifts give the same class. -/
@[ptime] theorem pdec_mem_deck (hT : PTime e T) (hφ : LiftTime e φ) : PDec e fun a => φ a ∈ (T a).deck :=
  .congr (by polytime) fun a => (T a).mem_deck_iff farey_base

@[ptime] protected theorem LiftTime.carry {c d : A → Chord} (hc : PTime e c) (hd : PTime e d) :
    LiftTime e fun a => carry (c a) (d a) := (Spelled.carry hc hd).liftTime

@[ptime] theorem LiftTime.loop (hT : PTime e T) (hx : PTime e x) : LiftTime e fun a => (T a).loop (x a) :=
  (Spelled.loop hT hx).liftTime

@[ptime] theorem LiftTime.loop_zpow {k : A → ℤ} (hT : PTime e T) (hx : PTime e x) (hk : BTime e k) :
    LiftTime e fun a => (T a).loop (x a) ^ k a := ((Spelled.loop hT hx).zpow hk).liftTime

end MappingClasses
