import LpnObfuscation.General.CommonString
import LpnObfuscation.General.Numbers
import LpnObfuscation.General.Translate
import LpnObfuscation.ThreeXors.QuotedConstruction
import Bridges.ThreeXors.Conclusions

/-! # The obfuscators of the general construction (Theorem 8.6 (b))

This file only translates. Circuits become lists of gates, stack machines become Turing machines, and lists of outcomes become
laws. The attackers are still circuits with extra gates. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Bridges
open Generic (Large Setting U Setup)
open ThreeXors (append)

variable {G : GateSet} {κ c₀ : ℕ}

/-! ## One obfuscator -/

def ofSetup {B l t : ℕ} (O : Setup B l t) : SetupObfuscator l t := ⟨B, B, fun w => toObfuscator (O.fix w)⟩

section
variable {l t S : ℕ} {ε : ℚ} {O : CircuitObfuscation.Obfuscator l t}

theorem correct_of_keeps (h : O.Keeps) (pos : 0 < l) : (toObfuscator O).Correct 0 := fun C =>
  (Law.pr_eq_zero (unif (Str O.coins)) fun ρ wrong =>
    wrong (funext fun x => (h (describe C) ρ x).trans (run_describe C x pos))).le

theorem Quoted.Hides.hidesWith (h : Quoted.Hides G O S ε) (pos : 0 < l) : HidesWith G (toObfuscator O) S ε :=
  fun C C' same => (Quoted.ind_iff (describes_bits O.coins) (describes_bits O.coins) _ _ _).1 <|
    h (describe C) (describe C') <| funext fun x =>
      (run_describe C x pos).trans ((congrFun same x).trans (run_describe C' x pos).symm)

end

theorem computed_ofSetup {α : Type} {e : α → Tree} {B l t : α → ℕ} {O : ∀ a, Setup (B a) (l a) (t a)} (hB : PTime e B)
    (hl : PTime e l) (ht : PTime e t)
    (obf : PTime (ext e fun a => Str (B a + (4 * (l a + t a + t a) ^ 2 + B a))) (β := fun p => Str (B p.1))
      fun p => (O p.1).obf p.2)
    (eval : PTime (ext e fun a => Str (B a + (B a + l a))) (β := fun p => Str (t p.1)) fun p => (O p.1).eval p.2) :
    SetupObfuscator.Computed e fun a => ofSetup (O a) := by
  refine ⟨hl, ht, hB, hB, ?_, ?_⟩
  · let e' := ext (ext e fun a => Str (B a) × Gates (Fin (l a)) (Fin (t a)) (t a)) fun p => Str (B p.1)
    have input : PTime e' fun p => p.1.2 := PTime.var.weaken
    have coins : PTime e' fun p => p.2 := .var
    exact ⟨fun p => B p.1, fun p ρ => (O p.1).obf (append p.2.1 (append (describe p.2.2) ρ)), hB.weaken,
      obf.pull (e' := e') (fun p => ⟨p.1.1, append p.1.2.1 (append (describe p.1.2.2) p.2)⟩) (PTree.self.fst.fst.node
        (ptime_append input.fst (ptime_append (ptime_describe hl.weaken.weaken ht.weaken.weaken input.snd) coins))),
      fun _ => rfl⟩
  · let e' := ext e fun a => Str (B a) × Str (B a) × Str (l a)
    have input : PTime e' fun p => p.2 := .var
    exact eval.pull (e' := e') (fun p => ⟨p.1, append p.2.1 (append p.2.2.1 p.2.2.2)⟩)
      (ptree_ext.node (ptime_append input.fst (ptime_append input.snd.fst input.snd.snd)))

/-! ## The whole family -/

/-- Parameters, and the numbers `l` of inputs and `t` of gates of the circuits to be obfuscated. -/
structure Task where
  P : Parameters
  (l t : ℕ)

namespace Task

def Fits (c₀ : ℕ) (q : Task) : Prop := q.P.Valid c₀ ∧ q.l ≤ 2 ^ q.P.m ∧ q.t ≤ 2 ^ q.P.m

def code (κ : ℕ) (q : Task) : Tree := .node (q.P.code κ) (enc (q.l, q.t))

/-- Polynomial in the length of a task means polynomial in the length of a table. -/
theorem exists_exponent {s : Task → ℕ} (h : PBound (code κ) s) (large : Large κ c₀) :
    ∃ c, ∀ q : Task, q.Fits c₀ → s q ≤ 2 ^ (c * q.P.coordinates κ) := by
  let table (q : {q : Task // q.Fits c₀}) := 2 ^ q.1.P.coordinates κ
  have base : PBound (fun q => enc (table q)) table := PTime.pbound PTree.self
  obtain ⟨c, le⟩ := (h.pull_of_size Subtype.val (((PBound.const 30).mul base).of_le fun ⟨q, valid, hl, ht⟩ => by
    have := valid.le_coordinates large
    have := two_pow_le this.2.2.2
    have := (q.P.coordinates κ).lt_two_pow_self
    change (enc q.P.W).size + ((enc q.P.j).size + (enc q.P.m).size + 1) + 1 + (enc (2 ^ q.P.coordinates κ)).size + 1 +
      ((enc q.l).size + (enc q.t).size + 1) + 1 ≤ 30 * 2 ^ q.P.coordinates κ
    simp only [size_enc_nat]
    omega)).exists_le_pow fun q => two_pow_le (a := 1) (by have := q.2.1.le_coordinates large; omega)
  exact ⟨c, fun q fits => (le ⟨q, fits⟩).trans_eq (pow_mul' ..).symm⟩

end Task

/-- **Theorem 8.6 (b), against extra gates.** On a task that does not fit, the obfuscator outputs zeros. -/
theorem exists_obfuscators {a₀ : ℕ} {H : ℕ × ℕ × ℕ → ℕ → Prop}
    (h : Quoted.Obfuscates G (fun i : ℕ × ℕ × ℕ => Setting c₀ i.1 i.2.1 ∧ c₀ ≤ i.2.2) (fun i => [i.1, i.2.1, i.2.2]) a₀
      (fun i => U κ i.2.1 ^ 2 * i.2.2) (fun i => i.2.2) H) :
    ∃ O : ∀ q : Task, SetupObfuscator q.l q.t, SetupObfuscator.Computed (Task.code κ) O ∧ ∀ q, q.Fits c₀ → 0 < q.l →
      ((unif _).pr fun w => ¬(((O q).given w).Correct 0 ∧
        ∀ β, H q.P.triple (β + q.l) → HidesWith G ((O q).given w) (2 ^ β) (1 / 2 ^ β))) ≤ 1 / 2 ^ 2 ^ q.P.m := by
  classical
  obtain ⟨O, obf, eval, good⟩ := h
  let index (q : Task) := (q.P.triple, q.l, q.t)
  obtain ⟨total, inside, outside⟩ : ∃ total : ∀ q : Task, Setup (2 ^ (a₀ * q.P.coordinates κ)) q.l q.t,
      (∀ q, q.Fits c₀ → total q = O (index q)) ∧ ∀ q, ¬q.Fits c₀ → total q = ⟨fun _ _ => 0, fun _ _ => 0⟩ :=
    ⟨fun q => if q.Fits c₀ then O (index q) else ⟨fun _ _ => 0, fun _ _ => 0⟩, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  refine ⟨fun q => ofSetup (total q), ?_, fun q fits pos => ?_⟩
  · have triple : PTime (Task.code κ) fun q => q.P.triple := PTree.self.fst.fst
    have table : PTime (Task.code κ) fun q => 2 ^ q.P.coordinates κ := PTree.self.fst.snd
    have hl : PTime (Task.code κ) Task.l := PTree.self.snd.fst
    have ht : PTime (Task.code κ) Task.t := PTree.self.snd.snd
    have fits : PDec (Task.code κ) (Task.Fits c₀) :=
      (pdec_valid triple).and ((pdec_le_two_pow hl triple.snd.snd).and (pdec_le_two_pow ht triple.snd.snd))
    have args := triple.fst.cons (triple.snd.fst.cons (triple.snd.snd.cons (hl.cons (ht.cons .nil))))
    have obf := ptime_runs_if obf index fits args table.pbound (table.two_pow_mul a₀) (fun q => (total q).obf)
      (fun q h => congrArg Setup.obf (inside q h)) fun q h => congrArg Setup.obf (outside q h)
    have eval := ptime_runs_if eval index fits args table.pbound ht (fun q => (total q).eval)
      (fun q h => congrArg Setup.eval (inside q h)) fun q h => congrArg Setup.eval (outside q h)
    exact computed_ofSetup (O := total) (table.two_pow_mul a₀) hl ht obf eval
  · have rare := ((describes_bits _).prob_le_iff _ _).1 (good (index q) fits)
    beta_reduce
    rw [inside q fits]
    refine le_trans (Law.pr_mono _ fun w => mt fun ⟨keeps, hides⟩ => ?_) (rare.trans_eq (Quoted.inv_eq _))
    refine ⟨correct_of_keeps keeps pos, fun β met C C' same =>
      ((hides _ met).hidesWith pos C C' same).mono (two_pow_le (β.le_add_right _)) ?_⟩
    rw [Rat.cast_mul, Rat.cast_natCast, Quoted.inv_eq]
    exact mul_inv_two_pow_le le_rfl le_rfl

end LpnObfuscation
