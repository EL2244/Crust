import RigidMatrices.Checking.NormalForm
import RigidMatrices.Universal.Margin
import RigidMatrices.Universal.Simulation
import RigidMatrices.Universal.Size

/-!
# The description of a verifier

A verifier is a finite list of constraints, so for large `N` it is described by a few entries of one matrix. This is
what lets it read its own description. (The paper describes a circuit by its wiring, and has to compress that.)
-/

noncomputable section

namespace RigidMatrices

open Filter Pairing

variable {q ν m : ℕ}

/-- Every list of constraints is described by a matrix, once the order is large. -/
theorem exists_matrix (code : List (Constraint ℕ)) : ∃ M : ∀ ν, BitMatrix ν, Accessible M ∧
    ∀ᶠ ν in atTop, described (M ν) = fun op i j k => ⟨op, i, j, k⟩ ∈ code := by
  induction code with
  | nil => exact ⟨fun _ => .of fun _ _ => false, by checkable, .of_forall fun _ => by ext; simp [described]⟩
  | cons c code ih =>
    obtain ⟨M, hM, describes⟩ := ih
    obtain ⟨op, i, j, k⟩ := c
    refine ⟨fun ν => .of fun u v => u.val = pair (Data.key op) i ∧ v.val = pair j k ∨ M ν u v = true, by checkable, ?_⟩
    filter_upwards [describes, eventually_ge_atTop (pair (Data.key op) i + pair j k)] with ν describes large
    have := @Nat.lt_two_pow_self ν
    ext op' i' j' k'
    rw [List.mem_cons, ← show described (M ν) op' i' j' k' = (⟨op', i', j', k'⟩ ∈ code) by rw [describes]]
    simp only [described, Matrix.of_apply, decide_eq_true_eq, and_or_left, exists_or]
    refine or_congr_left ⟨fun ⟨u, v, hu, hv, e⟩ => ?_, fun e => ?_⟩
    · simpa [hu, hv, Word.key_injective.eq_iff, and_assoc] using e
    · cases e
      exact ⟨⟨pair (Data.key op) i, by omega⟩, ⟨pair j k, by omega⟩, rfl, rfl, rfl, rfl⟩

/-- The gates, as they are read from the input. -/
def gatesIn (ν m : ℕ) (input : ℕ → ℕ) (l : ℕ) : Gate ν where
  left := .of fun u v => cell m input 0 l u v % 2 = 1
  right := .of fun u v => cell m input 1 l u v % 2 = 1
  result := .of fun u v => ⟨cell m input 2 l u v % 2 ^ (ν + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The given matrices, as they are read from the input. -/
def givenIn (ν m a : ℕ) (input : ℕ → ℕ) (j : Fin a) : BitMatrix ν := .of fun u v => cell m input (j + 3) 0 u v % 2 = 1

theorem loaded_iff {a : ℕ} {given : Fin a → BitMatrix ν} {input : ℕ → ℕ} :
    Loaded q m given input ↔ (∀ l < 2 ^ m, (gatesIn ν m input l).Correct q) ∧ givenIn ν m a input = given := by
  simp only [Gate.Correct, gatesIn, givenIn, bitProduct, Matrix.of_apply, ← Nat.testBit_zero,
    funext_iff (f := givenIn ν m a input), ← Matrix.ext_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Any gates and matrices can be laid out as an input. -/
theorem exists_input {a : ℕ} (m : ℕ) (gates : ℕ → Gate ν) (given : Fin a → BitMatrix ν) : ∃ input : ℕ → ℕ,
    (∀ k, input k < 2 ^ (ν + 1)) ∧ (∀ l < 2 ^ m, gatesIn ν m input l = gates l) ∧ givenIn ν m a input = given := by
  let entry (x : Position m ν) : ℕ → ℕ
    | 0 => ((gates x.1.toNat).left x.2.1 x.2.2).toNat
    | 1 => ((gates x.1.toNat).right x.2.1 x.2.2).toNat
    | 2 => (gates x.1.toNat).result x.2.1 x.2.2
    | j + 3 => (if h : j < a then given ⟨j, h⟩ x.2.1 x.2.2 else false).toNat
  let input (k : ℕ) := entry (.ofNat (k % 2 ^ (m + 2 * ν))) (k / 2 ^ (m + 2 * ν))
  have cells {l} (lt : l < 2 ^ m) (j u v) : cell m input j l u v = entry (.ofNatLT l lt, u, v) j := by
    let x : Position m ν := (.ofNatLT l lt, u, v)
    show entry (.ofNat ((j * _ + Position.number x) % _)) ((j * _ + Position.number x) / _) = entry x j
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mod_eq_of_lt (Position.number_lt x),
      Nat.div_eq_of_lt (Position.number_lt x), Position.ofNat_number, Nat.add_zero]
  have small (b : Bool) : b.toNat < 2 ^ (ν + 1) := b.toNat_le.trans_lt (Nat.one_lt_two_pow ν.succ_ne_zero)
  have bit (b : Bool) : decide (b.toNat % 2 = 1) = b := by cases b <;> rfl
  refine ⟨input, fun k => ?_, fun l lt => ?_, ?_⟩
  · simp only [input, entry]
    split
    exacts [small _, small _, Fin.is_lt _, small _]
  · ext u v <;> simp only [gatesIn, Matrix.of_apply, cells lt, entry, bit, BitVec.toNat_ofNatLT]
    exact Nat.mod_eq_of_lt (Fin.is_lt _)
  · ext j u v
    simp only [givenIn, Matrix.of_apply, cells (Nat.two_pow_pos m), entry, bit, dite_eq_left j.2]

/-- A list of constraints has only finitely many variables. -/
theorem eventually_variables_lt (code : List (Constraint ℕ)) :
    ∀ᶠ b in atTop, ∀ k ∈ code, k.result < b ∧ k.first < b ∧ k.second < b :=
  code.finite_toSet.eventually_all.2 fun k _ => (eventually_gt_atTop (k.result + k.first + k.second)).mono (by omega)

variable (d : Dimensions) {a : ℕ → ℕ} (ha : Accessible a) {P : (Σ ν, Fin (a ν) → BitMatrix ν) → Prop}
  (h : HasSize q (fun x => d.m x.1) P)
include ha h

/-- A small verifier is a list of constraints on words of length `b₀ = polylog(N)`. One margin absorbs the logarithmic
factors in the number of its gates and of its indices. -/
theorem HasSize.exists_code : ∃ (code : List (Constraint ℕ)) (b₀ : ℕ → ℕ), Polylog b₀ ∧ ∀ᶠ ν in atTop, ∀ given,
    (HasRun q (d.m ν + margin ν) code given (fun _ => True) → P ⟨ν, given⟩) ∧
      ∀ b, b₀ ν < b → P ⟨ν, given⟩ → HasRun q (d.m ν + margin ν) code given (· < 2 ^ b) := by
  obtain ⟨m, μ, hm, hμ, μ_small, room⟩ := d
  have m_small : Logarithmic fun ν => m ν + margin ν := μ_small.of_le _ fun ν => by have := room ν; omega
  obtain ⟨R, c, checks, sound, complete⟩ := h.exists_gates
  obtain ⟨code, c', verifies⟩ := (checks.comp (fun x : Σ _ : ℕ, Table =>
    ⟨⟨x.1, givenIn x.1 (m x.1 + margin x.1) (a x.1) x.2.get⟩,
      2 ^ (m x.1 + margin x.1), gatesIn x.1 (m x.1 + margin x.1) x.2.get⟩) (by checkable)).normal_form
  refine ⟨code, fun ν => (μ ν + 2 * ν + 2) * (ν + 2) ^ c', by checkable, ?_⟩
  filter_upwards [eventually_le_margin (n := fun ν => 2 * (ν + 2) ^ c) (by checkable),
    eventually_le_margin (n := fun ν => 2 * (ν + 2) ^ c') (by checkable)] with ν large large' given
  have room := room ν
  refine ⟨fun ⟨input, guess, loaded, _, _, run⟩ => ?_, fun b long holds => ?_⟩
  · obtain ⟨correct, rfl⟩ := loaded_iff.1 loaded
    refine sound ((verifies ν input).sound guess fun x lt => (run x (lt.trans_le ?_)).imp fun _ h => h.2) correct
    exact (absorb_margin (m ν + 2 * ν) large').trans_eq (by rw [Nat.add_right_comm])
  · obtain ⟨gates, correct, accepts⟩ :=
      complete (γ := ⟨ν, given⟩) ((Nat.mul_comm ..).trans_le (absorb_margin (m ν) large)) holds
    obtain ⟨input, small, same, rfl⟩ := exists_input (ν := ν) (m ν + margin ν) gates given
    have le {e} (h : e ≤ μ ν + 2 * ν + 1) := Nat.pow_le_pow_right Nat.two_pos h
    obtain ⟨guess, guessFits, run⟩ := (verifies ν input).complete (2 ^ (μ ν + 2 * ν + 1))
      (fun k => (small k).le.trans (le (by omega))) (accepts _ same)
    have fits : (2 ^ (μ ν + 2 * ν + 1) + 2) ^ (ν + 2) ^ c' < 2 ^ b := by
      refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by omega) long)
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by have := Nat.two_pow_pos (μ ν + 2 * ν); simp only [Nat.pow_succ]; omega) _
    have wide : μ ν + 2 * ν + 2 < b := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans_lt long
    exact ⟨input, guess, loaded_iff.2 ⟨fun l lt => same l lt ▸ correct l, rfl⟩,
      fun k => (small k).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)), fun k => (guessFits k).trans_lt fits,
      fun x lt => (run x (lt.le.trans (le (by omega)))).imp fun y h => ⟨fun i => (h.1 i).trans_lt fits, h.2⟩⟩

/-- **A small verifier accepts exactly if its description has a transcript.** Any word length `b` is sound, and all
those in a range that starts at `b₀ = polylog(N)` are complete. -/
theorem HasSize.exists_description : ∃ (M : ∀ ν, BitMatrix ν) (b₀ : ℕ → ℕ), Accessible M ∧ Polylog b₀ ∧
    ∀ᶠ ν in atTop, ∀ given b, d.μ ν + 2 * ν < b →
      (HasTranscript q (d.μ ν) (d.m ν + margin ν) b (described (M ν)) given → P ⟨ν, given⟩) ∧
      (b₀ ν < b → a ν + 3 + b ≤ 2 ^ margin ν → P ⟨ν, given⟩ →
        HasTranscript q (d.μ ν) (d.m ν + margin ν) b (described (M ν)) given) := by
  obtain ⟨code, b₀, b₀_small, runs⟩ := h.exists_code d ha
  obtain ⟨M, hM, describes⟩ := exists_matrix code
  obtain ⟨ν₀, few⟩ := eventually_atTop.1 (eventually_variables_lt code)
  refine ⟨M, b₀, hM, b₀_small, ?_⟩
  filter_upwards [describes, runs, eventually_ge_atTop ν₀] with ν describes runs large given b wide
  have := d.room ν
  rw [describes]
  exact ⟨fun transcript => (runs given).1 (transcript.hasRun (by omega) (few b (by omega))),
    fun long short holds => ((runs given).2 b long holds).hasTranscript wide.le (d.segments_fit short)⟩

end RigidMatrices
