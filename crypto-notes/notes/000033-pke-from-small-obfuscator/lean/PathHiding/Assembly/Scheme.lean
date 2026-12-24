import PathHiding.Assembly.AnyProgram
import PathHiding.Assembly.Programs
import Shared.Cryptography.Efficient

/-!
# The scheme from a generator and an obfuscator (Section 12.1)

The generators come from stretching, and the encodings of the `3 N + 1` programs from Theorem 11.1.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

section RunningTime
variable {α : Type} {e : α → Tree} {N : α → ℕ} {G : ∀ a, Generator (N a)}
  {start : ∀ a, Encoding (Punctured (StartState (N a)) (Tag (N a)) (3 * N a)) (Tag (N a)) (3 * N a)}
  {step : ∀ p : Σ a, Fin (3 * N a), Encoding (Punctured (StepState (N p.1)) (F2 → Tag (N p.1)) (stepDepth (N p.1) p.2))
    (F2 → Tag (N p.1)) (stepDepth (N p.1) p.2)}
  (hN : PTime e N) (hG : PTime e G) (hstart : Encoding.Computed e start)
  (hstep : Encoding.Computed (ext e fun a => Fin (3 * N a)) step)

include hN hG hstart hstep in
theorem psample_keyGen : PSample e fun a => (Scheme.mk (.of (G a)) (start a) fun i => step ⟨a, i⟩).keyGen := by
  obtain ⟨coins, length, encode, -⟩ := hstart
  obtain ⟨coins', length', encode', -⟩ := hstep
  unfold Scheme.keyGen Scheme.publishStart Scheme.publishSteps whole
  ptime

include hN hstart hstep in
theorem psample_enc : PSample (ext e fun a => (Str (start a).length × ∀ i, Str (step ⟨a, i⟩).length) × F2) fun p =>
    Function.uncurry (Scheme.mk (.of (G p.1)) (start p.1) fun i => step ⟨p.1, i⟩).encryption.enc p.2 := by
  obtain ⟨-, length, -, read⟩ := hstart
  obtain ⟨-, length', -, read'⟩ := hstep
  have : PTime (ext e fun a => (Str (start a).length × ∀ i, Str (step ⟨a, i⟩).length) × Secret (N a)) fun p =>
      (Scheme.mk (.of (G p.1)) (start p.1) fun i => step ⟨p.1, i⟩).encapsulate p.2.1 p.2.2 := by
    simp only [Scheme.encapsulate, Fin.foldl_eq_finRange_foldl]
    ptime
  unfold Scheme.encryption Function.uncurry
  ptime

include hN hG in
theorem ptime_dec : PTime (ext e fun a => Str (N a) × Blocks (N a) × F2 × Str (N a)) fun p =>
    (Scheme.mk (.of (G p.1)) (start p.1) fun i => step ⟨p.1, i⟩).encryption.dec p.2.1 p.2.2 := by
  have : PTime (ext e fun a => Str (N a) × Blocks (N a)) fun p =>
      (Generators.of (G p.1)).tree.value p.2.1 (Scheme.lastWord p.2.2) := by
    refine Generators.ptime_leaf hN.weaken hG.weaken ?_
    unfold Scheme.lastWord toLeaf
    ptime
  unfold Scheme.encryption Scheme.decapsulate
  ptime

end RunningTime

/-- The part of the primitives on which the programs depend. -/
abbrev Primitives.generatorCode (I : Primitives) : Tree := enc (I.N, I.G)

theorem Primitives.generatorCode_short :
    PBound (fun I : Primitives => enc (I.l + I.N + I.G.1)) fun I => I.generatorCode.size :=
  PSize.pair (pbound_of_le fun _ => by omega).size_enc_nat
    (psize_generator (pbound_of_le fun _ => by omega) (pbound_of_le fun _ => by omega))

variable (pathHiding : PathHidingFromObfuscator)
include pathHiding

theorem exists_startEncoding : ∃ E : ∀ I : Primitives, Encoding _ _ (3 * I.N), Encoding.Computed enc E ∧
    ∃ k, ∀ I : Primitives, I.Suffice k → I.Encode (I.bound k) (E I) ((Generators.of I.G).start.punctured (3 * I.N)) :=
  have hN : PTime Primitives.generatorCode fun I => I.N := PTree.self.fst
  have hG : PTime Primitives.generatorCode fun I => I.G := PTree.self.snd
  pathHiding.exists_encodings (I := fun I => I) (small := Primitives.generatorCode)
    ((Generators.start_computed hN hG).punctured (d := fun I => 3 * I.N) (by ptime) (by ptime) (by ptime))
    (by ptime) (by ptime) (by ptime) Primitives.generatorCode_short
    ((Primitives.ptime_N .self).pair (Primitives.ptime_G .self)) .self

theorem exists_stepEncoding : ∃ E : ∀ p : Σ I : Primitives, Fin (3 * I.N), Encoding _ _ (stepDepth p.1.N p.2),
    Encoding.Computed (ext enc fun I : Primitives => Fin (3 * I.N)) E ∧ ∃ k, ∀ p : Σ I : Primitives, Fin (3 * I.N),
      p.1.Suffice k → p.1.Encode (p.1.bound k) (E p) (((Generators.of p.1.G).step p.2).punctured (stepDepth p.1.N p.2)) := by
  have hN : PTime Primitives.generatorCode fun I => I.N := PTree.self.fst
  have hG : PTime Primitives.generatorCode fun I => I.G := PTree.self.snd
  have known : PTree enc Primitives.generatorCode := (Primitives.ptime_N .self).pair (Primitives.ptime_G .self)
  have index : PSize (fun p : Σ I : Primitives, Fin (3 * I.N) => enc (p.1.l + p.1.N + p.1.G.1)) fun p => p.2.val :=
    (((PBound.const 3).mul (pbound_of_le fun _ => le_rfl)).of_le fun p => by omega).size_enc_nat
  have depth : PTime (ext Primitives.generatorCode fun I => Fin (3 * I.N)) fun p => stepDepth p.1.N p.2.val := by ptime
  have step : TreeProgram.Computed (ext Primitives.generatorCode fun I => Fin (3 * I.N)) fun p =>
      (Generators.of p.1.G).step p.2 := Generators.step_computed hN.weaken hG.weaken .var
  exact pathHiding.exists_encodings (I := Sigma.fst) (step.punctured depth (by ptime) (by ptime)) depth (by ptime) (by ptime)
    (PSize.pair (f := fun p : Σ I : Primitives, Fin (3 * I.N) => (p.1.N, p.1.G))
      (Primitives.generatorCode_short.pull Sigma.fst PTree.self) index)
    ((known.pull Sigma.fst ptree_ext).node PTime.var) ptree_ext

theorem scheme_from_path_hiding : SchemeFromObfuscator := by
  obtain ⟨start, hstart, k₁, start_good⟩ := exists_startEncoding pathHiding
  obtain ⟨step, hstep, k₂, step_good⟩ := exists_stepEncoding pathHiding
  obtain ⟨k₃, stretch⟩ : ∃ k, ∀ I : Primitives, AtMost (I.l + I.N + I.G.1) k
      ((len (F2 → Str I.N) + len (Tag I.N × Str I.N) + len (Trigger I.N)) * (I.G.1 + 1)) := by small
  have hN := Primitives.ptime_N .self
  have hG := Primitives.ptime_G .self
  refine ⟨k₁ + k₂ + 2 * k₃ + 1, fun I => ⟨.of I.G, start I, fun i => step ⟨I, i⟩⟩,
    samplable_iff.2 (psample_keyGen hN hG hstart hstep :),
    ppt_iff.2 (psample_enc (G := fun I : Primitives => I.G) hN hstart hstep :),
    efficient_iff.2 (ptime_dec (start := start) (step := step) hN hG :), fun I large compressing => ?_⟩
  have suffice : I.Suffice _ := ⟨large, compressing⟩
  replace start_good := (start_good I (suffice.mono (by omega))).mono (I.bound_mono (k := k₁ + k₂ + 2 * k₃ + 1) (by omega))
  replace step_good (i) :=
    (step_good ⟨I, i⟩ (suffice.mono (by omega))).mono (I.bound_mono (k := k₁ + k₂ + 2 * k₃ + 1) (by omega))
  have base := (pow_one _).ge.trans (suffice.mono (j := 1) (by omega)).large
  have table : 2 * I.O.work ≤ 2 ^ I.l := (Nat.mul_le_mul_right _ (by omega)).trans compressing
  have := I.O.le_work
  replace stretch := I.le_bound (e := k₁ + k₂ + 2 * k₃ + 1) (stretch I) (by omega) (by omega) (by omega)
  have gates {n} (le : n ≤ len (F2 → Str I.N) + len (Tag I.N × Str I.N) + len (Trigger I.N)) :=
    (Nat.mul_le_mul le I.G.1.le_succ).trans stretch
  refine ⟨⟨(hasCirc_expand ..).mono (gates (by omega)), (hasCirc_expand ..).mono (gates (by omega)),
    (hasCirc_expand ..).mono (gates (by omega)), start_good.size, fun i => (step_good i).size⟩,
    fun correct => ⟨start_good.correct correct, fun i => (step_good i).correct correct⟩, fun S ε generator obfuscator =>
    ⟨?_, ?_, ?_, start_good.hides S ε generator obfuscator, fun i => (step_good i).hides S ε generator obfuscator⟩⟩ <;>
  exact Indist.mono (pseudorandom_expand _ S ε (Indist.mono generator (Nat.add_le_add_left (gates (by omega)) S) le_rfl)) le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (by omega) ((Nat.le_mul_of_pos_right _ I.G.1.succ_pos).trans stretch)))
      (Indist.nonneg generator))

end PathHiding
