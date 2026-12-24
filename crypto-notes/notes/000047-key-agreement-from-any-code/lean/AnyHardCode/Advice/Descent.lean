import AnyHardCode.Advice.Descent.Solver

/-! # A secure protocol or a solver, for any group of permutations

The solver keeps a group `H` that contains a solution, and shrinks it until it is solvable. The *claim* of a coset is the line
that says that this coset contains a symmetry of the object.

1. `exists_plan`: if `H` is not solvable, it has a solvable normal subgroup `R` and some elements `t`, the *labels*, for which
   the transporter can test the claim of `t R`. If these claims are true at all copies, then a smaller group has the same orbit.
2. `deriveLabel`: the claim of a label follows from claims about cosets of small index. So if it is false, these are refuted.
3. `exists_protocol`: the parties run this refutation. Whoever breaks it tells two copies of the object apart.
4. `finds_separation` and `finds_alignment`: this colors the cosets, and only a smaller group preserves the colors.

The first step is in `Plan.lean`, the second in `Derivation/`, and the others in `Descent/`, where `Solver.lean` repeats them.
They rest on the group theory in `Groups/` and on the subroutines in `Algorithms/`. Here it remains to see that the strings are
long enough. Then `ProtocolOrSolver.lean` passes from permutations to masks, and `Corollaries.lean` to codes. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography Equiv Filter PermGroups Shared

variable {I : Type} [Coded I] {S : I → Setting}

/-- For settings of length `w`, the number `N w` bounds the numbers of cosets and the lengths of the false labels. -/
def HasRoom (S : I → Setting) (N : ℕ → ℕ) : Prop :=
  ∀ w i, Short S i w → (S i).scale.bound 13 ≤ N w ∧ ∀ σ ≥ 2, ∀ ℓ ≥ N w * Nat.log 2 σ, Long S i σ ℓ

theorem exists_room (hS : Setting.Efficient enc S) : ∃ N, PolyBounded N ∧ HasRoom S N := by
  have := (SmallIf.finset_card_le (Scale.pbound hS.scale 12 fun _ => le_rfl) (.permutations hS.points)).bounded_subtype
  have group := Bounded.subgroups hS.points
  have element := Bounded.permutations hS.points
  obtain ⟨b, hb, labels⟩ := group.prod (group.prod (group.prod (this.prod (element.prod element))))
  obtain ⟨N, hN, large⟩ :=
    ((Scale.pbound hS.scale 13 fun _ => le_rfl).add ((PBound.size.add hb).add (.const 9))).exists_le_of_codeLength
  refine ⟨N, polyBounded_of_pbound hN.pbound, fun w i short => ?_⟩
  replace large := large i w ((codeLength_eq _).trans_le short.size_le)
  refine ⟨by omega, fun σ two ℓ long => ⟨by omega, fun l => (codeLength_eq _).trans_le ?_⟩⟩
  have : (enc l).size ≤ b i := labels i (l.H, l.R, l.M, ⟨l.Λ, l.labels.few⟩, l.t, l.g)
  show (enc i).size + ((enc l).size + (enc (Nat.log 2 σ + 2)).size + 1) + 1 ≤ ℓ
  nlinarith [size_enc_nat (Nat.log 2 σ + 2), Nat.log_pos one_lt_two two]

/-- The length `w` of a setting, the level `σ` of security, and a length `ℓ` that exceeds everything else. -/
structure Sizes (N : ℕ → ℕ) (advice : ℕ → Tree) where
  (w σ ℓ : ℕ)
  two : 2 ≤ σ
  long : N w * Nat.log 2 σ ≤ ℓ
  longer : w + (advice (N w)).size < ℓ

namespace Sizes
variable {N : ℕ → ℕ} {advice : ℕ → Tree}

/-- What is wired into the solver: two numbers, and the circuits for string isomorphism. -/
def code (p : Sizes N advice) : Tree := .node (enc (p.σ, p.ℓ)) (advice (N p.w))

theorem pbound_w : PBound (code (N := N) (advice := advice)) w :=
  (PTime.pbound (n := ℓ) (PTree.self (e := code)).fst.snd).of_le fun p => by
    linarith [p.longer, Nat.zero_le (advice (N p.w)).size]

/-- A size that is polynomial in all this is polynomial in `σ ℓ`. -/
theorem eventually_le {α : Type} {e : α → Tree} {s : α → ℕ} (p : α → Sizes N advice) (polynomial : PBound e s)
    (short : ∀ a, (e a).size ≤ (p a).code.size + (p a).w + 1) : ∀ᶠ C in atTop, ∀ a, s a ≤ ((p a).σ * (p a).ℓ) ^ C := by
  have pos (a) : 0 < (p a).ℓ := (p a).longer.pos
  have linear (a) : (e a).size ≤ 8 * ((p a).σ * (p a).ℓ) := by
    have : (p a).code.size = (enc (p a).σ).size + (enc (p a).ℓ).size + 1 + (advice (N (p a).w)).size + 1 := rfl
    nlinarith [short a, size_enc_nat (p a).σ, size_enc_nat (p a).ℓ, (p a).two, (p a).longer, pos a]
  have two (a) : 2 ≤ (p a).σ * (p a).ℓ := (p a).two.trans (Nat.le_mul_of_pos_right _ (pos a))
  have product : PTime (fun a => enc ((p a).σ * (p a).ℓ)) fun a => (p a).σ * (p a).ℓ := PTree.self
  obtain ⟨c, le⟩ := (polynomial.pull_of_size id (((PBound.const 8).mul product.pbound).of_le linear)).exists_le_pow two
  filter_upwards [eventually_ge_atTop c] with C larger a
  exact (le a).trans (Nat.pow_le_pow_right (one_le_two.trans (two a)) larger)

end Sizes

variable (A : Parties S) {N : ℕ → ℕ} {advice : ℕ → Tree}

variable (N advice) in
/-- The situation of part (a): one eavesdropper breaks all strings. -/
structure OneAttack extends Sizes N advice where
  oracle : Oracle
  breaks : ∀ z, z.length = ℓ → ¬SecureAgainst A.protocol σ z oracle.eve

variable (N advice) in
/-- The situation of part (b): a setting is given, and each string has a small eavesdropper. -/
structure ManyAttacks extends Sizes N advice where
  i : I
  short : Short S i w
  oracle : Word → Oracle
  size : ∀ z, HasCirc (oracle z).guess σ
  breaks : ∀ z, z.length = ℓ → ¬SecureAgainst A.protocol σ z (oracle z).eve

theorem exists_oracles {P : Word → BitAgreement} {σ ℓ : ℕ}
    (insecure : ¬∃ z : Word, z.length = ℓ ∧ ∀ E : Eve, E.HasSize σ → SecureAgainst P σ z E) (z : Word) :
    ∃ E : Oracle, HasCirc E.guess σ ∧ (z.length = ℓ → ¬SecureAgainst P σ z E.eve) := by
  by_cases length : z.length = ℓ
  · push Not at insecure
    obtain ⟨E, ⟨m, _, ⟨r, -, D, size, coins⟩, reads⟩, breaks⟩ := insecure z length
    obtain rfl := funext fun t => (reads t).trans (coins _)
    exact ⟨⟨m, r, D⟩, size, fun _ => breaks⟩
  · exact ⟨⟨0, 0, 0⟩, (IsProj.const 0).hasCirc, fun same => (length same).elim⟩

section
variable (maroti : Maroti) (babai : HasStringIso advice fun n => n) (hS : Setting.Efficient enc S) (room : HasRoom S N)
include maroti babai hS room

theorem OneAttack.solves : ∀ᶠ C in atTop, ∀ a : OneAttack A N advice, ∃ B : _ → Str a.w → Str a.w,
    HasOracleCirc B ((a.σ * a.ℓ) ^ C) ∧ ∀ i, Short S i a.w → SolvedBy S i (B a.oracle.guess) := by
  have code := PTree.self (e := fun a : OneAttack A N advice => a.code)
  obtain ⟨s, polynomial, solves⟩ := A.every_pair (α := OneAttack A N advice) (σ := (·.σ)) (ℓ := (·.ℓ)) maroti hS
    (babai.pull _ code.snd) code.fst.fst code.fst.snd (Sizes.pbound_w.pull _ code)
    (fun a i short => (room _ i short).imp_right (· _ a.two _ a.long)) breaks
  filter_upwards [Sizes.eventually_le toSizes polynomial fun _ => by omega] with C small a
  exact (solves a).imp fun _ => .imp_left (·.mono (small a))

theorem ManyAttacks.solves : ∀ᶠ C in atTop, ∀ a : ManyAttacks A N advice, ∃ f : Str a.w → Str a.w,
    HasCirc f ((a.σ * a.ℓ) ^ C) ∧ SolvedBy S a.i f := by
  have code := PTree.self (e := fun a : ManyAttacks A N advice => .node a.code (enc a.i))
  obtain ⟨s, polynomial, solves⟩ := A.one_point (α := ManyAttacks A N advice) (i := i) (σ := (·.σ)) (ℓ := (·.ℓ)) maroti hS
    ((babai.pull _ code.fst.snd).mono fun a => (room _ _ a.short).1) code.snd code.fst.fst.fst code.fst.fst.snd
    (fun a => (room _ _ a.short).2 _ a.two _ a.long) oracle size breaks (Sizes.pbound_w.pull toSizes code.fst) short
  filter_upwards [Sizes.eventually_le toSizes polynomial fun a => Nat.succ_le_succ (Nat.add_le_add_left a.short.size_le _)]
    with C small a
  exact (solves a).imp fun _ => .imp_left (·.mono (small a))

end

/-- **Theorem 11.2 for groups of permutations.** -/
theorem exists_descent (maroti : Maroti) (babai : BabaiForStrings) (hS : Setting.Efficient enc S) :
    ∃ (P : Word → BitAgreement) (C : ℕ), IsUniform P ∧ ∀ w ≥ 4, ∀ σ ≥ 2, ∀ ℓ ≥ quasiPoly C w * Nat.log 2 σ ^ C,
      (∀ m r, ∀ D : Str m × Str r → F2, (∀ z : Word, z.length = ℓ → ¬SecureAgainst P σ z (.ofFun D)) →
        ∃ A : _ → Str w → Str w, HasOracleCirc A ((σ * ℓ) ^ C) ∧ ∀ i, Short S i w → SolvedBy S i (A D)) ∧
      ∀ i, Short S i w → (∃ z : Word, z.length = ℓ ∧ ∀ E : Eve, E.HasSize σ → SecureAgainst P σ z E) ∨
        ∃ f : Str w → Str w, HasCirc f ((σ * ℓ) ^ C) ∧ SolvedBy S i f := by
  obtain ⟨A⟩ := nonempty_parties maroti hS
  obtain ⟨advice, quasi, babai⟩ := exists_stringIso babai
  obtain ⟨N, polynomial, room⟩ := exists_room hS
  have needed : QuasiPolyBounded fun w => N w + w + 1 + (advice (N w)).size :=
    .add (by fun_prop) (quasi.comp polynomial.quasiPolyBounded)
  obtain ⟨C, pos, absorbs, everyPair, onePoint⟩ := ((eventually_gt_atTop 0).and <| (eventually_le_quasiPoly _ needed).and <|
    (OneAttack.solves A maroti babai hS room).and (ManyAttacks.solves A maroti babai hS room)).exists
  refine ⟨A.protocol, C, A.uniform, fun w four σ two ℓ large => ?_⟩
  replace large := (Nat.mul_le_mul (absorbs w four) (Nat.le_self_pow pos.ne' _)).trans large
  let p : Sizes N advice := ⟨w, σ, ℓ, two, le_trans (by gcongr; omega) large,
    lt_of_lt_of_le (by omega) ((Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two two)).trans large)⟩
  refine ⟨fun m r D breaks => everyPair ⟨p, ⟨m, r, D⟩, breaks⟩, fun i short => or_iff_not_imp_left.2 fun insecure => ?_⟩
  choose oracle size breaks using exists_oracles insecure
  exact onePoint ⟨p, i, short, oracle, size, breaks⟩

end AnyHardCode.Advice
