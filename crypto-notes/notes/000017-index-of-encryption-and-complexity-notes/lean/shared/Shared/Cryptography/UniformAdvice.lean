import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Efficient

/-! # Advice of logarithmic length does not help a distinguisher

A hybrid argument yields a distinguisher that has to be told which hybrid to attack. If both laws can be sampled, it can
do without: it guesses the advice, and tries the resulting test on one sample of each law to see which way the test leans.
Its advantage is then the mean of the *squares* of the advantages, so that good and bad advice do not cancel. -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

/-! ## Tests -/
section
variable {X : Type} {A A' : X → Law F2} {μ ν : Law X}

/-- How much more often the test accepts `μ` than `ν`. -/
def signedAdvantage (A : X → Law F2) (μ ν : Law X) : ℝ := (μ.bind A).pr (· = 1) - (ν.bind A).pr (· = 1)

theorem advantage_le_of_close_tests {η : ℝ} (h : ∀ x, Close η (A' x) (A x)) (μ ν : Law X) :
    advantage A μ ν ≤ advantage A' μ ν + 2 * η := by
  have first := abs_le.1 (Close.bind μ h (· = 1))
  have second := abs_le.1 (Close.bind ν h (· = 1))
  have third := abs_le.1 (le_refl (advantage A' μ ν))
  exact abs_le.2 ⟨by linarith [first.2, second.1, third.1], by linarith [first.1, second.2, third.2]⟩

/-- Run `A` on one sample of each law. If the two answers differ, say which of them the answer on `x` agrees with. -/
def signCorrected (A : X → Law F2) (μ ν : Law X) (x : X) : Law F2 :=
  (μ.bind A).bind fun y => (ν.bind A).bind fun y' => (A x).map fun z => (y + y') * (z + y')

theorem pr_compare_bits (ρ σ τ : Law F2) :
    (ρ.bind fun y => σ.bind fun y' => τ.map fun z => (y + y') * (z + y')).pr (· = 1) =
      (1 - ρ.pr (· = 1)) * σ.pr (· = 1) + (ρ.pr (· = 1) - σ.pr (· = 1)) * τ.pr (· = 1) := by
  obtain ⟨one, eq⟩ : ∃ one : F2 → ℝ, one = fun c => if c = 1 then 1 else 0 := ⟨_, rfl⟩
  have pr (π : Law F2) : π.pr (· = 1) = π.ex one := eq ▸ π.pr_eq _
  have table (y y' z : F2) : one ((y + y') * (z + y')) = (1 - one y) * one y' + (one y - one y') * one z := by
    have bit : ∀ c : F2, c = 0 ∨ c = 1 := by decide
    have two : (1 + 1 : F2) = 0 := by decide
    obtain rfl | rfl := bit y <;> obtain rfl | rfl := bit y' <;> obtain rfl | rfl := bit z <;> simp [eq, two]
  simp only [pr, Law.ex_bind, Law.ex_map, table, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]

theorem signedAdvantage_signCorrected (A : X → Law F2) (μ ν : Law X) :
    signedAdvantage (signCorrected A μ ν) μ ν = advantage A μ ν ^ 2 := by
  have accept (π : Law X) : (π.bind (signCorrected A μ ν)).pr (· = 1) =
      (1 - (μ.bind A).pr (· = 1)) * (ν.bind A).pr (· = 1) + signedAdvantage A μ ν * (π.bind A).pr (· = 1) := by
    rw [Law.pr_bind]
    simp only [signCorrected, pr_compare_bits, Law.ex_add, Law.ex_const, Law.ex_const_mul]
    rfl
  rw [signedAdvantage, accept, accept, advantage, sq_abs, signedAdvantage]
  ring

theorem signedAdvantage_bind {I : Type} (ρ : Law I) (A : I → X → Law F2) (μ ν : Law X) :
    signedAdvantage (fun x => ρ.bind fun i => A i x) μ ν = ρ.ex fun i => signedAdvantage (A i) μ ν := by
  rw [signedAdvantage, Law.bind_comm μ, Law.bind_comm ν]
  exact (ρ.ex_sub _ _).symm

end

/-! ## A program does something on every input -/
section
universe u
variable {α : Type u} {e g : α → Tree}

theorem exists_total_of_ptree (h : PTree e g) : ∃ G : Tree → Tree, PTree (fun x => x) G ∧ ∀ a, G (e a) = g a := by
  obtain ⟨t, s, ⟨c, steps⟩, eval⟩ := h
  obtain ⟨M, outputs⟩ := t.exists_machine_word
  have size : PTime (fun x : Tree => x) fun x => x.size := ptime_size
  have result := M.ptime_result (e := fun x : Tree => x) (x := fun x => x.word)
    (t := fun x => 200 * (x.size + (x.size + 1) ^ c) ^ 2) PTree.self.word (by ptime)
  refine ⟨_, (PTree.parse (result.optionGetD .nil)).fst, fun a => ?_⟩
  rw [TuringMachine.result_eq_some.2 ((outputs _ _ _ (eval a)).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (steps a) _) 2))),
    Option.getD_some, ← List.append_nil (g a).word, Tree.parse_word_append]
  rfl

theorem PSample.exists_total_test {B : α → Law F2} (h : PSample e B) :
    ∃ T : Tree → Law F2, PSample (fun x => x) T ∧ ∀ a, T (e a) = B a := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨R, hR, coins⟩ := exists_total_of_ptree hr
  obtain ⟨G, hG, output⟩ := exists_total_of_ptree hg
  let run (x : Tree) (k : ℕ) : Law F2 := law fun ρ : Str k => if G (.node x (enc ρ)) = enc (1 : F2) then 1 else 0
  have size : PTime (fun x => x) fun x => (R x).size := (ptime_size (e := fun x : Tree => x)).pull R hR
  refine ⟨fun x => run x ((R x).size / 2), PSample.law (by ptime) (PTime.ite (PDec.eq (β := fun _ => Tree)
    (hG.pull (ext (fun x => x) fun x => Str ((R x).size / 2)) .self) (.const _)) (.const 1) (.const 0)), fun a => ?_⟩
  have count : (R (e a)).size / 2 = r a := by rw [coins, size_enc_nat]; omega
  refine ((congrArg (run (e a)) count).trans (law_congr fun ρ => ?_)).trans (eq a).symm
  have same : G (.node (e a) (enc ρ)) = enc (g a ρ) := output ⟨a, ρ⟩
  simp only [same, enc_injective.eq_iff]
  exact (by decide : ∀ c : F2, (if c = 1 then 1 else 0) = c) _

end

/-! ## Logarithmic advice -/

/-- The code `e n` can be computed from one number that is polynomially bounded in `n`. -/
def LogAdvice (e : ℕ → Tree) : Prop := ∃ m : ℕ → ℕ, PolyBounded m ∧ PTree (fun n => enc (m n)) e

namespace LogAdvice
variable {e e' : ℕ → Tree}

theorem nat {m : ℕ → ℕ} (h : PolyBounded m) : LogAdvice fun n => enc (m n) := ⟨m, h, .self⟩

theorem self : LogAdvice fun n => enc n := nat .id

theorem of_ptree (h : LogAdvice e) (h' : PTree e e') : LogAdvice e' :=
  let ⟨m, small, he⟩ := h
  ⟨m, small, h'.pull (fun n => n) he⟩

theorem node (h : LogAdvice e) (h' : LogAdvice e') : LogAdvice fun n => .node (e n) (e' n) := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨y, hy, he'⟩ := h'
  obtain ⟨m, small, eq⟩ : ∃ m, PolyBounded m ∧ ∀ n, m n = (x n + y n) * (x n + y n) + x n :=
    ⟨_, ((hx.add hy).mul (hx.add hy)).add hx, fun _ => rfl⟩
  have hm : PTime (fun n => enc (m n)) m := PTree.self
  have root (n) : (m n).sqrt = x n + y n := by rw [eq]; exact Nat.sqrt_add_eq _ (by omega)
  have first : PTime (fun n => enc (m n)) x :=
    PTime.congr (f := fun n => m n - (m n).sqrt * (m n).sqrt) (by ptime) fun n => by rw [root, eq]; omega
  have second : PTime (fun n => enc (m n)) y :=
    PTime.congr (f := fun n => (m n).sqrt - x n) (by ptime) fun n => by rw [root]; omega
  exact ⟨m, small, (he.pull (fun n => n) first).node (he'.pull (fun n => n) second)⟩

theorem polyBounded (h : LogAdvice e) {N : ℕ → ℕ} (hN : PBound e N) : PolyBounded N :=
  let ⟨_, small, he⟩ := h
  polyBounded_of_pbound ((hN.pull (fun n => n) he).pull_of_size (fun n => n) (pbound_of_polyBounded small).size_enc_nat)

/-- A fixed number of polynomially bounded numbers. -/
theorem list {I : Type} (f : ℕ → I → ℕ) : ∀ l : List I, (∀ i ∈ l, PolyBounded (f · i)) → LogAdvice fun n => enc (l.map (f n))
  | [], _ => self.of_ptree (.const _)
  | i :: l, h => (nat (h i (by simp))).node (list f l fun j mem => h j (by simp [mem]))

end LogAdvice

variable {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] {μ ν : ∀ n, Law (X n)}

/-- Every polynomial-time test with advice of logarithmic length has negligible advantage. -/
def LogIndistinguishable (μ ν : ∀ n, Law (X n)) : Prop :=
  ∀ e, LogAdvice e → ∀ B : ∀ n, X n → Law F2, (PApprox (ext e X) fun p => B p.1 p.2) →
    Negligible fun n => advantage (B n) (μ n) (ν n)

theorem LogIndistinguishable.uniformly (h : LogIndistinguishable μ ν) : UniformlyIndistinguishable μ ν :=
  fun B hB => h _ .self B (ppt_iff.1 hB).approx

/-- Two ensembles on inputs of length at least `2 ^ w` that can be sampled, and that no polynomial-time test distinguishes
with an advantage of `1 / poly (2 ^ w)`. -/
structure SampledAndHard (μ ν : ∀ w, Law (X w)) : Prop where
  long : PTime (ext enc X) fun p => 2 ^ p.1
  left : PApprox (ext enc X) fun p => μ p.1
  right : PApprox (ext enc X) fun p => ν p.1
  hard : ∀ A : ∀ w, X w → Law F2, PPT A → ∀ j : ℕ, ∀ᶠ w in atTop, advantage (A w) (μ w) (ν w) ≤ 1 / (2 ^ w) ^ j

namespace SampledAndHard

theorem approximate (h : SampledAndHard μ ν) {A : ∀ w, X w → Law F2} (hA : PApprox (ext enc X) fun p => A p.1 p.2)
    (j : ℕ) : ∀ᶠ w in atTop, advantage (A w) (μ w) (ν w) ≤ 1 / (2 ^ w) ^ j := by
  obtain ⟨A', hA', close⟩ := hA.exists_sample (k := fun p => p.1 * (j + 1)) (by ptime)
  filter_upwards [h.hard (fun w x => A' ⟨w, x⟩) (ppt_iff.2 hA') (j + 1), eventually_ge_atTop 2] with w small large
  have le := advantage_le_of_close_tests (η := 1 / (2 ^ w) ^ (j + 1)) (A := A w) (A' := fun x => A' ⟨w, x⟩)
    (fun x => by simpa only [pow_mul] using close ⟨w, x⟩) (μ w) (ν w)
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) large
  have pos : (0 : ℝ) < 1 / (2 ^ w) ^ (j + 1) := by positivity
  have eq : (1 : ℝ) / (2 ^ w) ^ j = 2 ^ w * (1 / (2 ^ w) ^ (j + 1)) := by rw [pow_succ]; field_simp
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_right four pos.le]

/-- A test that is told a number below `2 ^ (c * w)` has negligible advantage, whatever the number. -/
theorem every_advice (h : SampledAndHard μ ν) {T : ℕ → ∀ w, X w → Law F2}
    (hT : PApprox (ext (ext enc X) fun _ => ℕ) fun p => T p.2 p.1.1 p.1.2) (c j : ℕ) :
    ∀ᶠ w in atTop, ∀ m ≤ (2 ^ w) ^ c, advantage (T m w) (μ w) (ν w) ≤ 1 / (2 ^ w) ^ j := by
  have guesses : PApprox (ext enc X) fun p => unif (Fin ((2 ^ p.1) ^ c + 1)) := .unif (.fin (h.long.powConst c))
  have left := h.left
  have right := h.right
  have guess := h.approximate (A := fun w x =>
    (unif (Fin ((2 ^ w) ^ c + 1))).bind fun m => signCorrected (fun y => T m.val w y) (μ w) (ν w) x)
    (by unfold signCorrected; ptime) (j * 2 + (c + 1))
  filter_upwards [guess, eventually_ge_atTop 1] with w small large m le
  have mean := ((le_abs_self _).trans small).trans' (signedAdvantage_bind (unif (Fin ((2 ^ w) ^ c + 1)))
    (fun m => signCorrected (T m.val w) (μ w) (ν w)) (μ w) (ν w)).ge
  simp only [signedAdvantage_signCorrected] at mean
  have one := (Law.mass_mul_le_ex _ (fun _ => sq_nonneg _) ⟨m, Nat.lt_succ_of_le le⟩).trans mean
  have count : (((2 ^ w) ^ c + 1 : ℕ) : ℝ) ≤ (2 ^ w) ^ (c + 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (Nat.one_lt_two_pow (by omega : w ≠ 0)) c.lt_succ_self
  rw [mass_unif, Fintype.card_fin, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at one
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (one.trans ((mul_le_mul_of_nonneg_left count (by positivity)).trans_eq ?_))
  rw [pow_add _ (j * 2), pow_mul _ j 2]
  field_simp

/-- **Logarithmic advice does not help.** The ensembles `μ'` and `ν'` are `μ` and `ν` at any lengths `w n = Ω(log n)`. -/
theorem logIndistinguishable (h : SampledAndHard μ ν) {μ' ν' : ∀ n, Law (Y n)} (w : ℕ → ℕ) (c : ℕ)
    (long : ∀ᶠ n in atTop, n ≤ (2 ^ w n) ^ c)
    (same : ∀ᶠ n in atTop, (μ' n).map enc = (μ (w n)).map enc ∧ (ν' n).map enc = (ν (w n)).map enc) :
    LogIndistinguishable μ' ν' := by
  intro e short B hB
  obtain ⟨m, small, he⟩ := LogAdvice.self.node short
  have hn : PTime (fun n => enc (m n)) fun n => n := he.fst
  obtain ⟨B', hB', close⟩ := (hB.pull _ (PTree.ext_map (e := e) (φ := fun n => n) he.snd Y)).exists_sample hn.weaken
  obtain ⟨T, hT, eq⟩ := hB'.exists_total_test
  have every := h.every_advice (T := fun m _ x => T (.node (enc m) (enc x)))
    (hT.pull (fun p : Σ _ : Σ w, X w, ℕ => .node (enc p.2) (enc p.1.2)) (PTree.self.snd.node PTree.self.fst.snd)).approx
  obtain ⟨d, below⟩ := polyBounded_iff_eventually.1 small
  have grows : Tendsto w atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [long, eventually_gt_atTop ((2 ^ b) ^ c)] with n le lt
    exact not_lt.1 fun h => lt.not_ge (le.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos h.le) c))
  have exact : Negligible fun n => advantage (fun x => B' ⟨n, x⟩) (μ' n) (ν' n) := negligible_def.2 fun j => by
    filter_upwards [grows.eventually (every (c * d) (c * j)), long, same, below, eventually_gt_atTop 0]
      with n every long same below pos
    have test : (fun x => B' ⟨n, x⟩) = fun x => T (.node (enc (m n)) (enc x)) := funext fun x => (eq ⟨n, x⟩).symm
    have moved := congrArg₂ (advantage fun y => T (.node (enc (m n)) y)) same.1 same.2
    rw [test, advantage, abs_abs]
    refine (moved.le.trans (every (m n) (below.trans (pow_mul (2 ^ w n) c d ▸ Nat.pow_le_pow_left long d)))).trans
      (one_div_le_one_div_of_le (by positivity) ?_)
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left long j
  refine (exact.add (Negligible.inv_two_pow.add .inv_two_pow)).of_le (.of_forall fun n => ?_)
  rw [← two_mul]
  exact (abs_abs _).trans_le (advantage_le_of_close_tests (fun x => close ⟨n, x⟩) _ _)

end SampledAndHard
end Cryptography
