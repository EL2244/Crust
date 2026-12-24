import NoAdvice.General.Family
import ThreeXors.GeneralTheorem.Parameters.PairingTwoScales

/-! # The compressing obfuscator of a pair of parameters

The obfuscator takes its noisy tables from one parameter and its generator from another. What it loses is polynomial in
the size of the generator and in the inverse bias of the tables, but not in the size of the tables. So it compresses as
soon as the tables save more than that. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Schemes Pke.Keys Pke.IndependentFactors Unif

/-- The two halves of a string, as lists. -/
def twoLists {B : ℕ} (y : V (B + B)) : List F2 × List F2 := (List.ofFn (Pke.left y), List.ofFn (Pke.right y))

theorem pr_halves {m n : ℕ} (P : V m × V n → Prop) :
    ((unif (V (m + n))).pr fun y => P (Pke.left y, Pke.right y)) = (unif _).pr P :=
  pr_of_unif (law_bijective (Fin.appendEquiv m n).symm.bijective) P

namespace ScaleFamily
variable (F : ScaleFamily)

/-- A parameter for the tables and one for the generator, each with a string that has passed its test. -/
abbrev Pair : Type := F.tables.Passed × F.generator.Passed

def code (a : F.Pair) : Unif.Tree := .node (F.tables.code a.1) (F.generator.code a.2)

/-- The small code of a pair keeps only four numbers of the tables. -/
def small (a : F.Pair) : Unif.Tree :=
  .node (enc (F.n a.1.1.1, 2 ^ F.p a.1.1.1, F.tables.n₁ a.1, F.tables.n₂ a.1)) (F.generator.code a.2)

theorem uTables : UTables F.code (fun a => F.tables.X a.1) fun a => F.tables.σ a.1 :=
  F.tables.time.pull (e' := F.code) (·.1) PTree.self.fst

theorem uStep : UStep F.small (fun a => F.generator.G a.2) fun a => F.generator.c a.2 :=
  F.generator.time.pull (e' := F.small) (·.2) PTree.self.snd

theorem ptime_n : PTime F.e F.n := F.points.log2.congr fun _ => Nat.log2_two_pow.symm

theorem ptree_small : PTree F.code F.small :=
  have first : PTree F.code fun a => F.e a.1.1.1 := PTree.self.fst.fst
  PTree.node ((F.ptime_n.pull _ first).pair ((F.bias.pull _ first).pair (F.uTables.rows.pair F.uTables.cols)))
    PTree.self.snd

theorem expSize_code : ExpSize F.code fun a => F.n a.1.1.1 + F.n a.2.1.1 :=
  ((F.tables.expSize F.size).comp Prod.fst).node ((F.generator.expSize F.size).comp Prod.snd)

theorem expSize_small : ExpSize F.small fun a => F.p a.1.1.1 + F.n a.2.1.1 := by
  have four {n p n₁ n₂ : ℕ} (pos : 0 < p) (le : n ≤ 2 ^ p) (entries : n₁ + n₂ ≤ n) :
      (enc (n, 2 ^ p, n₁, n₂)).size + 1 ≤ 2 ^ (5 * p) := by
    have : 2 ^ p * 16 ≤ 2 ^ (5 * p) := (pow_add 2 p 4).ge.trans (Nat.pow_le_pow_right two_pos (by omega))
    have := Nat.two_pow_pos p
    show (enc n).size + ((enc (2 ^ p)).size + ((enc n₁).size + (enc n₂).size + 1) + 1) + 1 + 1 ≤ _
    simp only [size_enc_nat]
    omega
  exact ExpSize.node ⟨5, fun a : F.Pair => four (F.p_pos _) (F.n_le _) (F.tables.entries a.1)⟩
    ((F.generator.expSize F.size).comp Prod.snd)

variable {γ : Type} [HasInput γ] {e' : γ → Tree} in
theorem generator_secure (ψ : γ → F.generator.Passed) (hψ : PTree e' fun x => F.generator.code (ψ x))
    (ok : UpToCode F.e F.generatorOk e' fun x => (ψ x).1.1) : LooksUniform e' fun x => F.generator.G (ψ x) := by
  obtain ⟨ψ', same, ok⟩ := F.generator.exists_same ψ ok
  exact same_generator same F.generator.time.seed F.generator.time.ptime (F.generator.secure ψ' (hψ.congr same) ok)

/-- Obfuscators for circuits with l inputs that are meant to save the factor C. Besides a pair they read two public
lists: one for the points at which the tables are shown, and one for the shift that removes the error. -/
structure Obfuscators (l C : F.Pair → ℕ) : Type where
  (s r b M : (Σ _ : F.Pair, List F2 × List F2) → ℕ)
  O : ∀ q : Σ _ : F.Pair, List F2 × List F2, Obf (l q.1) (s q) (r q) (b q)
  time : UObf (ext F.code fun _ => List F2 × List F2) O M
  (κ k : ℕ)
  /-- If the tables save enough, then nearly all long lists make the obfuscator save the factor C. -/
  saves : ∀ a : F.Pair, κ * (F.p a.1.1.1 + F.n a.2.1.1) ≤ F.ℓ a.1.1.1 → ∀ B ≥ 2 ^ (k * (F.n a.1.1.1 + F.n a.2.1.1)),
    ((unif (V (B + B))).pr fun y => ¬Saves (O ⟨a, twoLists y⟩) (M ⟨a, twoLists y⟩) (C a)) ≤
      1 / 2 ^ 2 ^ F.z a.2.1.1 + 1 / 2 ^ 2 ^ F.z a.2.1.1
  hides : ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → Σ _ : F.Pair, List F2 × List F2),
    (PTree e' fun x => ext F.code _ (ψ x)) → (UpToCode F.e F.tablesOk e' fun x => (ψ x).1.1.1.1) →
    (UpToCode F.e F.generatorOk e' fun x => (ψ x).1.2.1.1) → HidesCircuits e' fun x => O (ψ x)

/-- There are such obfuscators for every factor C that is polynomial in the small code. The number l of inputs does not
depend on C. -/
theorem exists_obfuscators : ∃ l, PTime F.small l ∧ (PBound F.code fun a => 2 ^ l a) ∧
    ∀ C, PBound F.small C → Nonempty (F.Obfuscators l C) := by
  have numbers : PTime F.small fun a => (F.n a.1.1.1, 2 ^ F.p a.1.1.1, F.tables.n₁ a.1, F.tables.n₂ a.1) :=
    PTree.self.fst
  have first : PTree F.code fun a => F.e a.1.1.1 := PTree.self.fst.fst
  have second : PTree F.small fun a => F.e a.2.1.1 := PTree.self.snd.fst
  obtain ⟨Z, hZ, compress⟩ := exists_compressing F.ptree_small F.uTables numbers.snd.snd.fst numbers.snd.snd.snd F.uStep
    numbers.snd.fst (F.scale.pull _ second)
  -- Beyond the coordinates of a table, the circuits need more than log Z further inputs.
  obtain ⟨i, longer⟩ := F.expSize_code.bound hZ
  have further : PTime F.small fun a => i * (F.n a.1.1.1 + F.n a.2.1.1) :=
    (PTime.const i).mulNat (numbers.fst.addNat (F.ptime_n.pull _ second))
  have few : PBound F.code fun a => 2 ^ (i * (F.n a.1.1.1 + F.n a.2.1.1)) :=
    ((((F.points.pull _ first).mulNat (F.points.pull _ (second.pull (fun a => a) F.ptree_small))).congr
      fun _ => pow_add ..).two_pow_mul i).pbound
  refine ⟨_, further.addNat (numbers.snd.snd.fst.addNat numbers.snd.snd.snd),
    (few.mul F.uTables.points).of_le fun _ => (pow_add ..).le, fun C hC => ?_⟩
  obtain ⟨Y, L, s, r, b, M, O, hY, hL, time, saves, hides⟩ := compress further few hC
  obtain ⟨κ, loss⟩ := F.expSize_small.bound hY
  obtain ⟨k, length⟩ := F.expSize_code.bound hL
  refine ⟨s, r, b, M, O, time, κ, k, fun a ratio B long => ?_, fun ψ hψ ok₁ ok₂ => ?_⟩
  · have enough : Y a ≤ 2 ^ F.ℓ a.1.1.1 := (loss a).le.trans (Nat.pow_le_pow_right two_pos ratio)
    have rare := saves a (Nat.two_pow_pos _) (by simpa using F.tables.correct a.1) (F.tables.cost_pos _) (longer a)
      (((mul_comm ..).trans_le (Nat.mul_le_mul_left _ enough)).trans (F.tables.saves a.1)) B ((length a).le.trans long)
    rwa [← pr_halves] at rare
  · -- The reduction fills in the omitted data. This changes neither the code nor the obfuscator.
    obtain ⟨ψ₁, same₁, ok₁⟩ := F.tables.exists_same (fun x => (ψ x).1.1) ok₁
    let ψ' (x) : Σ _ : F.Pair, List F2 × List F2 := ⟨(ψ₁ x, (ψ x).1.2), (ψ x).2⟩
    have same (x) : ext F.code _ (ψ' x) = ext F.code _ (ψ x) :=
      congrArg (fun t => Unif.Tree.node (.node t (F.generator.code (ψ x).1.2)) (enc (ψ x).2)) (same₁ x)
    have hψ' := hψ.congr same
    exact same_obfuscator same time (hides ψ' hψ' (fun _ => (F.tables.correct _).zero)
      (F.generator_secure (fun x => (ψ x).1.2) hψ.fst.snd ok₂) (F.tables.secure ψ₁ hψ'.fst.fst ok₁))

/-! ## Reading a pair from two lists -/

/-- The two lists pass the tests of the tables at a₁ and of the generator at a₂. -/
def Passes (a₁ a₂ : F.Param) (u : List F2 × List F2) : Prop :=
  F.tables.passes (F.tables.read a₁ u.1) ∧ F.generator.passes (F.generator.read a₂ u.2)

variable {F} {a₁ a₂ : F.Param} {l C : F.Pair → ℕ}

def Passes.pair {u : List F2 × List F2} (h : F.Passes a₁ a₂ u) : F.Pair := (⟨_, h.1⟩, ⟨_, h.2⟩)

/-- The lists u select a pair, whose obfuscator with the lists v saves the factor C. -/
def Obfuscators.Good (X : F.Obfuscators l C) (a₁ a₂ : F.Param) (u v : List F2 × List F2) : Prop :=
  ∃ h : F.Passes a₁ a₂ u, Saves (X.O ⟨h.pair, v⟩) (X.M ⟨h.pair, v⟩) (C h.pair)

/-- Nearly every long string is good. Each of its four parts fails with probability at most 2^-(T + 2). -/
theorem Obfuscators.rarely_bad (X : F.Obfuscators l C) {T B : ℕ} (ratio : X.κ * (F.p a₁ + F.n a₂) ≤ F.ℓ a₁)
    (sure₁ : T + 2 ≤ 2 ^ F.z a₁) (sure₂ : T + 2 ≤ 2 ^ F.z a₂)
    (long : F.tables.w a₁ + F.generator.w a₂ + 2 ^ (X.k * (F.n a₁ + F.n a₂)) ≤ B) :
    Rare T fun y : V (B + B + (B + B)) => ¬X.Good a₁ a₂ (twoLists (Pke.left y)) (twoLists (Pke.right y)) := by
  have strings := Nat.le_of_add_right_le long
  have tests : Rare (T + 1) fun y : V (B + B) => ¬F.Passes a₁ a₂ (twoLists y) :=
    rare_halves ((F.tables.rare_read (Nat.le_of_add_right_le strings)).of_le sure₁)
      ((F.generator.rare_read (Nat.le_of_add_left_le strings)).of_le sure₂)
  have tiny : (1 : ℝ) / 2 ^ 2 ^ F.z a₂ ≤ 1 / 2 ^ (T + 2) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two sure₂)
  refine (pr_halves fun y : V (B + B) × V (B + B) => ¬X.Good a₁ a₂ (twoLists y.1) (twoLists y.2)).trans_le ?_
  refine (pr_pair_le_add (q := 1 / 2 ^ (T + 2) + 1 / 2 ^ (T + 2)) _ (by positivity) tests fun y pass => ?_).trans_eq
    (by ring)
  exact (Law.pr_mono _ fun _ => mt fun saves => ⟨pass, saves⟩).trans
    ((X.saves pass.pair ratio B (Nat.le_of_add_left_le long)).trans (add_le_add tiny tiny))

end ScaleFamily
end NoAdvice
