import NoAdvice.PublicKeys.PathHiding
import NoAdvice.PublicKeys.Obfuscation.PublicString
import ThreeXors.PublicKeys.Obfuscation.FromCompressingObfuscator

/-! # Obfuscation for any number of inputs

The obfuscation of a circuit is the path-hiding encoding of a program that runs it. To pass from one circuit to an
equivalent one, a threshold moves past the 2^l inputs one at a time. So the reduction needs time polynomial in 2^l: it
has that if l is logarithmic, or if the assumption is subexponential. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice
open Pke Pke.Keys Pke.Path Pke.IndependentFactors Unif
open scoped ContextFirst Fast

namespace Obfuscation
open Pke.Obf
reuse Pke.Obf.Threshold in ThreeXors.PublicKeys.Obfuscation.ThresholdProgram : hybrid extend hybrid_zero next_extend

/-- The number j as a word of d bits, with the leading bit first. -/
def word (d j : ℕ) : V d := fun i => ((j / 2 ^ (d - (i.val + 1)) : ℕ) : F2)

/-- The threshold j, for j ≤ 2^d. -/
def threshold (d j : ℕ) : Option (V d) := if j < 2 ^ d then some (word d j) else none

theorem word_zero (d : ℕ) : word d 0 = 0 := funext fun _ => by simp [word]

theorem word_succ {d k : ℕ} (b : ℕ) (lt : k < 2 ^ d) :
    word (d + 1) (k + b * 2 ^ d) = Fin.cons (b : F2) (word d k) := by
  refine funext (Fin.cases ?_ fun i => ?_)
  · simp [word, Nat.add_mul_div_right, Nat.div_eq_of_lt lt]
  · have split : b * 2 ^ d = b * 2 ^ i.val * 2 * 2 ^ (d - (i.val + 1)) := by
      rw [mul_assoc b, ← pow_succ, mul_assoc, ← pow_add, Nat.add_sub_cancel' i.2]
    simp only [word, Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right]
    rw [split, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      add_zero]

theorem threshold_succ {d k : ℕ} (b : Fin 2) (le : k ≤ 2 ^ d) :
    threshold (d + 1) (k + b * 2 ^ d) = extend (b.val : F2) (threshold d k) := by
  have pos := Nat.two_pow_pos d
  unfold threshold
  rcases le.lt_or_eq with lt | rfl
  · rw [ite_eq_left lt, ite_eq_left (by rw [pow_succ]; nlinarith [b.2]), word_succ _ lt]
    rfl
  rw [ite_eq_right (lt_irrefl (2 ^ d))]
  match b with
  | 0 =>
    have half := word_succ 1 pos
    rw [Nat.zero_add, one_mul, word_zero] at half
    simp [extend, half, pow_succ]
  | 1 => simp [extend, pow_succ, mul_two]

/-- Neighbouring thresholds give programs that differ only along one path. -/
theorem agreeOff_threshold {C Out : Type} [Zero C] {t d : ℕ} {run : C → V t → Out} {c c' : C} (same : run c = run c')
    (le : d ≤ t) {j : ℕ} (lt : j < 2 ^ d) (p : V t) :
    (Threshold.program run).AgreeOff (hybrid c c' (threshold d j) p) (hybrid c c' (threshold d (j + 1)) p)
      (word d j) := by
  induction d generalizing j p with
  | zero =>
    obtain rfl : j = 0 := by omega
    refine ⟨?_, Subsingleton.elim _ _⟩
    rw [show threshold 0 0 = some 0 from congrArg some (Subsingleton.elim _ _), hybrid_zero]
    exact congrFun same p
  | succ d ih =>
    obtain ⟨b, k, small, rfl⟩ : ∃ (b : Fin 2) (k : ℕ), k < 2 ^ d ∧ k + b * 2 ^ d = j :=
      ⟨⟨j / 2 ^ d, Nat.div_lt_of_lt_mul lt⟩, _, Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_add_div' ..⟩
    rw [Nat.add_right_comm, threshold_succ b small.le, threshold_succ b small, word_succ _ small]
    simp only [Program.AgreeOff, Program.value_cons, Program.leaving_cons, next_extend le]
    exact ⟨(ih (by omega) small _).1, by rw [(ih (by omega) small _).2]⟩

variable {α : Type} {e small : α → Unif.Tree} {l s r b n : α → ℕ}

/-- **A path-hiding encoding of the threshold program is an obfuscation** (Proposition 20.6(a)). -/
theorem hidesCircuits [HasInput α]
    {B : ∀ a, Encoding (Threshold (Desc (l a) (s a)) (l a)) (V (s a)) (V (r a)) (V (b a)) (l a)}
    (h : HidesPaths e B fun a => Schemes.thr (l a) (s a)) (hl : PTime e l) (hs : PTime e s)
    (few : PBound e fun a => 2 ^ l a) : HidesCircuits e fun a => Schemes.ofEnc (B a) := by
  have steps : PTime e fun a => 2 ^ l a := .powNat (.const 2) hl few
  have : PTime (ext e fun _ => ℕ) fun p => word (l p.1) p.2 := by
    unfold word
    ptime
    exact ((few.pull _ ptree_ext).pull _ ptree_ext).two_pow_of_le fun _ => Nat.sub_le ..
  have : PTime (ext e fun a => Desc (l a) (s a) × Desc (l a) (s a) × ℕ) fun p =>
      hybrid p.2.1 p.2.2.1 (threshold (l p.1) p.2.2.2) (0 : V (l p.1)) := by
    unfold hybrid threshold Threshold.normal Threshold.plain
    ptime
  refine Secure.congr (Secure.chain
    (fun p j => law ((B p.1.1).enc (hybrid p.1.2.1 p.1.2.2 (threshold (l p.1.1) j) 0))) (n := fun p => 2 ^ l p.1.1)
    steps.weaken.restrict ?_) (fun p => ?_) fun p => ?_
  · exact Secure.pull h fun q => ⟨⟨q.1.1.1, hybrid q.1.1.2.1 q.1.1.2.2 (threshold (l q.1.1.1) q.2) 0,
      hybrid q.1.1.2.1 q.1.1.2.2 (threshold (l q.1.1.1) (q.2 + 1)) 0, word (l q.1.1.1) q.2⟩,
      agreeOff_threshold q.1.2 le_rfl q.2.2 0⟩
  · rw [threshold, ite_eq_left (Nat.two_pow_pos _), word_zero, hybrid_zero]
    rfl
  · rw [threshold, ite_eq_right (lt_irrefl _)]
    rfl

/-- **From a compressing obfuscator to one for all sizes** (Proposition 20.6(b)). There is a polynomial c such that an
obfuscator O that saves the factor c gives an obfuscator O' for any numbers of inputs and gates. O' never errs, and it
is secure wherever O and the generator are, and the reduction has time for all the inputs. -/
theorem exists_of_compressing {G : ∀ a, V (n a) → V (n a) × F2} (le : PTree e small) (hl : PTime small l)
    (hn : PTime small n) (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2)
    (few : PBound e fun a => 2 ^ l a) :
    ∃ c, PBound (ext small fun _ => ℕ × ℕ) c ∧ ∀ {s r b M : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)}, UObf e O M →
      ∃ (r' b' : (Σ _ : α, ℕ × ℕ) → ℕ) (O' : ∀ p : Σ _ : α, ℕ × ℕ, Obf p.2.1 p.2.2 (r' p) (b' p)),
        RunsObf (ext e fun _ => ℕ × ℕ) O' ∧ (∀ p : Σ _ : α, ℕ × ℕ, Saves (O p.1) (M p.1) (c p) → (O' p).Errs 0) ∧
        ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → Σ _ : α, ℕ × ℕ), (PTree e' fun x => ext e _ (ψ x)) →
          (∀ x, Saves (O (ψ x).1) (M (ψ x).1) (c (ψ x))) → (PBound e' fun x => 2 ^ (ψ x).2.1) →
          (LooksUniform e' fun x => G (ψ x).1) → (HidesCircuits e' fun x => O (ψ x).1) →
          HidesCircuits e' fun x => O' (ψ x) := by
  have program := Schemes.thr_computed (e := ext small fun _ => ℕ × ℕ) (l := fun p => p.2.1) (s := fun p => p.2.2)
    PTime.var.fst PTime.var.snd
  obtain ⟨c, hc, encode⟩ := PathHiding.exists_encoding (small := ext small fun _ => ℕ × ℕ) (G := fun p => G p.1)
    (d := fun p => p.2.1) hl.weaken hn.weaken (by ptime) (by ptime) (by ptime) (by ptime) program
  refine ⟨c, hc, fun {s r b M O} hO => ?_⟩
  obtain ⟨r', b', B, hr', hb', ⟨_, _⟩, correct, hides⟩ := encode (e := ext e fun _ => ℕ × ℕ)
    (le.ext_map (φ := fun a => a) _) (few.pull _ ptree_ext) (uObf_pull hO _ ptree_ext)
  exact ⟨r', b', fun p => Schemes.ofEnc (B p),
    ⟨hr', hb', by unfold Schemes.ofEnc Threshold.plain; ptime, by unfold Schemes.ofEnc; ptime⟩,
    fun p saves => Schemes.ofEnc_errs (correct p saves), fun ψ hψ saves steps generator obfuscator =>
      hidesCircuits (B := fun x => B (ψ x)) (hides ψ hψ saves generator obfuscator) hψ.snd.fst hψ.snd.snd steps⟩

end Obfuscation

variable {α : Type} {e small : α → Unif.Tree} {l n : α → ℕ}

/-- There is one obfuscator for every scale m and all numbers l of inputs and t of gates, which runs in time polynomial
in 2^m, l and t. If l + t ≤ 2^m, it almost never errs, and it is secure in every context that satisfies the assumption
and has time for 2^l steps. -/
def GivesObfuscator (Hyp : Assumption) : Prop :=
  ∃ (r b : (Σ _ : ℕ, ℕ × ℕ) → ℕ) (O : ∀ p : Σ _ : ℕ, ℕ × ℕ, Obf p.2.1 p.2.2 (r p) (b p)),
    RunsObf (ext (budget id) fun _ => ℕ × ℕ) O ∧
    (∃ m₀, ∀ p : Σ _ : ℕ, ℕ × ℕ, m₀ ≤ p.1 → p.2.1 + p.2.2 ≤ 2 ^ p.1 →
      (unif (V (r p))).pr (ErrsWith (O p)) ≤ 1 / 2 ^ 2 ^ p.1) ∧
    ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → Σ _ : ℕ, ℕ × ℕ),
      (PTree e' fun x => ext (budget id) _ (ψ x)) →
      (∀ x, (ψ x).2.1 + (ψ x).2.2 ≤ 2 ^ (ψ x).1) → (PBound e' fun x => 2 ^ (ψ x).2.1) → (Hyp e' fun x => (ψ x).1) →
      HidesCircuits e' fun x => O (ψ x)

/-- **Obfuscation from a compressing obfuscator** that a public random string selects. -/
theorem givesObfuscator {G : ∀ a, V (n a) → V (n a) × F2} (le : PTree e small) (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) (few : PBound e fun a => 2 ^ l a) :
    ∃ c, PBound (ext small fun _ => ℕ × ℕ) c ∧ ∀ {s r b M : α → ℕ} {O : ∀ a, Obf (l a) (s a) (r a) (b a)} {X : Setup e}
      {Hyp : Assumption}, UObf e O M → X.Supplies Hyp G O M c → GivesObfuscator Hyp := by
  obtain ⟨c, hc, build⟩ := Obfuscation.exists_of_compressing le hl hn time few
  refine ⟨c, hc, fun {s r b M O X Hyp} hO supplies => ?_⟩
  obtain ⟨r₁, b₁, O₁, runs, correct, hides⟩ := build hO
  -- The parameters are now a scale, the numbers l and t, and a public string that passes the test.
  have forget : PTree (ext (ext (budget id) fun _ => ℕ × ℕ) fun p => V (X.w p.1))
    fun q => ext (budget id) (fun m => V (X.w m)) ⟨q.1.1, q.2⟩ := ptree_ext.ext_map fun m => V (X.w m)
  let φ (q : {q : Σ p : Σ _ : ℕ, ℕ × ℕ, V (X.w p.1) // X.passes ⟨q.1.1, q.2⟩}) : Σ _ : α, ℕ × ℕ :=
    ⟨X.select ⟨_, q.2⟩, q.1.1.2⟩
  have hφ : PTree (sub (ext (ext (budget id) fun _ => ℕ × ℕ) fun p => V (X.w p.1)) fun q => X.passes ⟨q.1.1, q.2⟩)
      fun q => ext e _ (φ q) :=
    (X.time.pull (fun q => ⟨_, q.2⟩) (forget.pull _ ptree_sub)).node PTree.self.fst.snd
  obtain ⟨r₂, b₂, O₂, runs₂, errs, hides₂⟩ := Obfuscation.exists_without_setup (l := fun p => p.2.1)
    (s := fun p => p.2.2) (e := ext (budget id) fun _ => ℕ × ℕ) (w := fun p => X.w p.1)
    (good := fun q => X.good ⟨q.1.1, q.2⟩) (runs.pull φ hφ) X.length.weaken PTime.var.snd (X.test.pull _ forget)
    X.good_passes
  refine ⟨r₂, b₂, O₂, runs₂, X.rare.imp fun m₀ rare p large fits => ?_, fun {γ _ e'} ψ hψ fits steps hyp => ?_⟩
  · exact (errs p fun y good => correct _ (supplies.saves _ good p.2 fits)).trans (rare _ large)
  obtain ⟨rare, generator, obfuscator⟩ := supplies.secure (fun x => (ψ x).1) hψ.fst hyp
  have selected : PTree (sub (ext e' fun x => V (X.w (ψ x).1)) fun p => X.good ⟨(ψ p.1).1, p.2⟩)
      fun p => ext e _ (φ ⟨⟨ψ p.1.1, p.1.2⟩, X.good_passes p.2⟩) :=
    hφ.pull _ ((hψ.ext_map fun p => V (X.w p.1)).pull _ ptree_sub)
  have hidden := hides _ selected (fun p => supplies.saves _ p.2 _ (fits _)) (steps.pull _ (ptree_ext.pull _ ptree_sub))
    generator obfuscator
  exact hides₂ ψ hψ rare hidden

end NoAdvice
