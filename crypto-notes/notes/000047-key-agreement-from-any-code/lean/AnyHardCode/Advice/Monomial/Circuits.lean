import AnyHardCode.Advice.Algorithms.Generators
import AnyHardCode.Advice.Monomial.Induced
import AnyHardCode.Advice.Monomial.Permutations
import AnyHardCode.Advice.QuasiPolynomial
import Shared.Complexity.Circuit.OnBits

/-! # An efficient action of the masks is an action on strings

We keep only the circuits of the action and of its transporter, and let them read permutations in place of masks. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv PermGroups Shared
open scoped RightActions

variable {F X : Type} [Field F] [Bits F] [Bits X] {b n : ℕ} [MulAction (Mon F n)ᵐᵒᵖ X]

variable (F b n) in
/-- Circuits for an action and a transporter. They can be run on any strings, whether or not these stand for objects. -/
structure Circuits where
  w : ℕ
  act : Str w × Mon F n → Str w
  transport : (Fin (Nat.log 2 (Nat.card (Mon F n))) → Mon F n) × Str w × Str w → Idx (Mon F n) → F2
  short : w ≤ n ^ b
  size_act : HasCirc act (quasiPoly b n)
  size_transport : HasCirc transport (quasiPoly b n)

/-- They are correct when each object `x` is written as the string `name x`. -/
structure Circuits.Correct (c : Circuits F b n) (name : X → Str c.w) : Prop where
  wires : IsProj name
  injective : name.Injective
  act : ∀ x g, c.act (name x, g) = name (x <• g)
  transport : ∀ γ, Group.IsSolvable (generated γ) → ∀ x y, (∃ g ∈ generated γ, x <• g = y) →
    ∃ g ∈ generated γ, x <• g = y ∧ c.transport (γ, name x, name y) = bits g

theorem exists_circuits [Faithful X] (hX : EfficientAction (Mon F n) X (n ^ b) (quasiPoly b n)) :
    ∃ (c : Circuits F b n) (name : X → Str c.w), c.Correct name := by
  obtain ⟨short, size_act, f, size_transport, answers⟩ := hX
  obtain ⟨act, size_act, acts⟩ := size_act.exists_on_bits
  obtain ⟨transport, size_transport, transports⟩ := size_transport.exists_on_bits
  obtain ⟨place⟩ : Nonempty (Idx X ≃ Fin (len X)) := ⟨Finite.equivFin _⟩
  have unnamed (x : X) : (bits x ∘ place.symm) ∘ place = bits x := by ext; simp
  refine ⟨⟨len X, fun p i => act (Sum.elim (p.1 ∘ place) (bits p.2)) (place.symm i),
    fun p j => transport (Sum.elim (bits p.1) (Sum.elim (p.2.1 ∘ place) (p.2.2 ∘ place))) (.inr j), short, ?_, ?_⟩,
    fun x => bits x ∘ place.symm, .pi fun _ => IsProj.id.bit _, place.symm.surjective.injective_comp_right.comp Faithful.inj,
    fun x g => ?_, fun γ solvable x y ⟨g, mem, maps⟩ => ?_⟩
  · exact (IsProj.pi fun _ => .apply _).comp_circ <| size_act.comp_proj <| .pi fun
      | .inl i => (IsProj.apply (place i)).comp IsProj.id.fst
      | .inr j => IsProj.id.snd.bit j
  · exact (IsProj.pi fun _ => .apply _).comp_circ <| size_transport.comp_proj <| .pi fun
      | .inl j => IsProj.id.fst.bit j
      | .inr (.inl i) => (IsProj.apply (place i)).comp IsProj.id.snd.fst
      | .inr (.inr i) => (IsProj.apply (place i)).comp IsProj.id.snd.snd
  · simp only [unnamed]
    exact congrArg (· ∘ place.symm) ((congrArg act (by ext (_ | _) <;> rfl)).trans (acts (x, g)))
  · have answer := answers γ x y solvable
    have output := transports (γ, x, y)
    generalize f (γ, x, y) = found at answer output
    rcases found with _ | h
    · exact (answer g mem maps).elim
    refine ⟨h, answer.1, answer.2, funext fun j => ?_⟩
    simp only [unnamed]
    exact congrFun ((congrArg transport (by ext (_ | _ | _) <;> rfl)).trans output) (.inr j)

/-! ## Permutations in place of masks -/

/-- A scale for `ν` points. -/
def Scale.ofPoints (ν : ℕ) : Scale (Fin ν) where
  ω := Nat.clog 2 (ν ^ 2) + 64
  large := Nat.le_add_left ..
  points := by grw [Fintype.card_fin, ← Nat.le_add_right, ← Nat.le_pow_clog one_lt_two]

variable [Fintype F] [DecidableEq F] [Coded F]

omit [Bits F] in
theorem generated_ofPerm {R : Subgroup (Perm (Fin (Mon.degree F n)))} (le : R ≤ Mon.toPerm.range) :
    (generated fun j : Fin (Nat.log 2 (Nat.card (Mon F n))) => Mon.ofPerm (nthGenerator R j)) = R.comap Mon.toPerm := by
  have injective : Function.Injective (Mon.toPerm (F := F) (n := n)) := Function.LeftInverse.injective Mon.ofPerm_toPerm
  have generates := generated_nthGenerator R (k := Nat.log 2 (Nat.card (Mon F n))) <| Nat.log_mono_right <|
    (Subgroup.card_le_of_le le).trans (Nat.le_of_dvd Nat.card_pos (Subgroup.card_range_dvd _))
  apply Subgroup.map_injective injective
  rw [Subgroup.map_comap_eq_self le, MonoidHom.map_closure, ← Set.range_comp]
  refine Eq.trans (congrArg generated (funext fun j => ?_)) generates
  obtain ⟨g, same⟩ := le (generates.le (Subgroup.subset_closure (Set.mem_range_self j)))
  simp [← same]

namespace Circuits
variable (c : Circuits F b n)

/-- The action of permutations, which is on the left. -/
def permute (p : Perm (Fin (Mon.degree F n)) × Str c.w) : Str c.w := c.act (p.2, Mon.ofPerm p.1⁻¹)

/-- The transporter for groups of permutations. -/
def search (p : Subgroup (Perm (Fin (Mon.degree F n))) × Str c.w × Str c.w) : Perm (Fin (Mon.degree F n)) :=
  Mon.toPerm (Mon.ofBits (c.transport (fun j => Mon.ofPerm (nthGenerator p.1 j), p.2.2, p.2.1)))

/-- Programs for these two functions. -/
abbrev Programs : Type := {p : Program _ _ // p.run = c.permute} × {p : Program _ _ // p.run = c.search}

/-- The action on strings that they describe. -/
abbrev action (programs : c.Programs) : StringAction :=
  ⟨Mon.degree F n, c.w, .ofPoints _, Mon.toPerm.range, programs.1.1, programs.2.1⟩

variable {c} {name : X → Str c.w} (correct : c.Correct name) (programs : c.Programs)
include correct

theorem Correct.run_act (x : X) (g : Mon F n) : programs.1.1.run (Mon.toPerm g, name x) = name (x <• g⁻¹) := by
  rw [programs.1.2, permute, ← map_inv, Mon.ofPerm_toPerm, correct.act]

theorem Correct.isObject [Faithful F] (x : X) : (c.action programs).IsObject (name x) where
  one := by simpa using correct.run_act programs x 1
  mul := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    simp only [← map_mul, correct.run_act, op_smul_op_smul, mul_inv_rev]
  transports := by
    rintro R le solvable _ ⟨g, rfl⟩ r mem
    obtain ⟨r, rfl⟩ := le mem
    have injective : Function.Injective (Mon.toPerm (F := F) (n := n)) := Function.LeftInverse.injective Mon.ofPerm_toPerm
    -- The masks that the transporter is given generate the preimage of `R`.
    let γ (j : Fin (Nat.log 2 (Nat.card (Mon F n)))) : Mon F n := Mon.ofPerm (nthGenerator R j)
    have generates : generated γ = R.comap Mon.toPerm := generated_ofPerm le
    have : Group.IsSolvable (R.comap Mon.toPerm) := Group.isSolvable_of_isSolvable_injective
      (f := Mon.toPerm.subgroupComap R) fun _ _ same => Subtype.ext (injective (congrArg Subtype.val same))
    obtain ⟨t, found, maps, output⟩ := correct.transport γ (generates ▸ this) (x <• (r * g)⁻¹) (x <• g⁻¹)
      ⟨r, generates ▸ mem, by rw [op_smul_op_smul, mul_inv_rev, inv_mul_cancel_right]⟩
    simp only [← map_mul, correct.run_act, programs.2.2, search]
    rw [output, Mon.ofBits_bits]
    exact ⟨generates.le found, by rw [mul_inv_rev, ← op_smul_op_smul, ← maps, MulOpposite.op_inv, inv_smul_smul]⟩

end Circuits

/-! ## The advice is short -/

variable (F b) [Faithful F]

/-- The numbers that the machines are told, with the group of the masks and its scale. -/
def parameters (n : ℕ) : ℕ × ℕ × ℕ × ℕ × Scale (Fin (Mon.degree F n)) × Subgroup (Perm (Fin (Mon.degree F n))) :=
  (n, n ^ b, quasiPoly b n, Nat.log 2 (Nat.card (Mon F n)), .ofPoints _, Mon.toPerm.range)

theorem quasiPolyBounded_parameters : QuasiPolyBounded fun n => (enc (parameters F b n)).size := by
  have number {f : ℕ → ℕ} (h : QuasiPolyBounded f) : QuasiPolyBounded fun n => (enc (f n)).size := by
    simpa only [size_enc_nat] using ((QuasiPolyBounded.const 2).mul h).add (.const 1)
  have pair {f g : ℕ → Tree} (hf : QuasiPolyBounded fun n => (f n).size) (hg : QuasiPolyBounded fun n => (g n).size) :
      QuasiPolyBounded fun n => ((f n).node (g n)).size := (hf.add hg).add (.const 1)
  have scale : QuasiPolyBounded fun ν => (enc (Scale.ofPoints ν)).size :=
    have ω : PolylogBounded fun ν => Nat.clog 2 (ν ^ 2) + 64 := by fun_prop
    pair (number ω.polyBounded.quasiPolyBounded) (number (.pow (.const 2) (ω.pow 40)))
  have degree : PTime enc fun n => Mon.degree F n := Mon.ptime_degree .self
  have group := (Bounded.subgroups (.fin degree)).psize fun n => (Mon.toPerm (F := F) (n := n)).range
  exact pair (number .id) <| pair (number (.pow .id (.const b))) <| pair (number (quasiPolyBounded_quasiPoly b .id)) <|
    pair (number (polyBounded_log_card_mon F).quasiPolyBounded) <|
    pair (scale.comp (polyBounded_of_pbound degree.pbound).quasiPolyBounded) (polyBounded_of_pbound group).quasiPolyBounded

/-- From advice `e` of quasi-polynomial length, which contains the circuits, the action is written down in polynomial time. -/
theorem exists_programs [Coded (Idx F)] :
    ∃ (e : (Σ n, Circuits F b n) → Tree) (q : ℕ → ℕ) (programs : ∀ a : Σ n, Circuits F b n, a.2.Programs),
      QuasiPolyBounded q ∧ (∀ a, (e a).size ≤ q a.1) ∧ (PTime e fun a => a.1) ∧ PTime e fun a => a.2.action (programs a) := by
  -- To the parameters we append the width, and then the two circuits.
  let e₀ (a : Σ n, Circuits F b n) := (enc (parameters F b a.1)).node (enc a.2.w)
  have short₀ : PBound (fun a : Σ n, Circuits F b n => enc (parameters F b a.1)) fun a => (e₀ a).size :=
    have known : PTime (fun a : Σ n, Circuits F b n => enc (parameters F b a.1)) fun a => parameters F b a.1 := PTree.self
    (PBound.size.add (known.snd.fst.pbound.of_le fun a => a.2.short).size_enc_nat).add (.const 1)
  have told {e} (h : PTree e e₀) : PTime e fun a => (parameters F b a.1, a.2.w) := h
  have numbers {e} (h : PTree e e₀) : (PTime e fun a => a.1) ∧ (PTime e fun a => a.2.w) ∧ (PTime e fun a => quasiPoly b a.1) ∧
      PTime e fun a => Nat.log 2 (Nat.card (Mon F a.1)) :=
    ⟨(told h).fst.fst, (told h).snd, (told h).fst.snd.snd.fst, (told h).fst.snd.snd.snd.fst⟩
  obtain ⟨e₁, first, short₁, act⟩ := have ⟨_, _, size, _⟩ := numbers .self
    exists_advice (e := e₀) (fun a => a.2.size_act) size.pbound (by ptime) (by ptime)
  obtain ⟨e, second, short₂, transport⟩ := have ⟨length, _, size, _⟩ := numbers first
    exists_advice (e := e₁) (fun a => a.2.size_transport) size.pbound (by ptime) (.arrow (Mon.pspace length).idx (.const F2))
  replace act := act.pull (e' := ext e _) (fun p => p) (second.ext_map _)
  have known : PTree e e₀ := first.pull (fun a => a) second
  have group := (told known).fst.snd.snd.snd.snd
  obtain ⟨length, width, -, generators⟩ := numbers known
  obtain ⟨p, hp, permutes⟩ := exists_program (e := e) (fun a => a.2.permute) (by polytime) (by ptime) (by ptime)
  obtain ⟨s, hs, searches⟩ := exists_program (e := e) (fun a => a.2.search) (by polytime) (by ptime) (by ptime)
  obtain ⟨k, short⟩ := short₂.pull_of_size (fun a => a) (short₁.pull_of_size (fun a => a) short₀)
  exact ⟨e, _, fun a => (⟨p a, permutes a⟩, ⟨s a, searches a⟩),
    ((quasiPolyBounded_parameters F b).add (.const 1)).pow (.const k), short, length,
    StringAction.ptime_mk (Mon.ptime_degree length) width group.fst group.snd hp hs⟩

end AnyHardCode.Advice
