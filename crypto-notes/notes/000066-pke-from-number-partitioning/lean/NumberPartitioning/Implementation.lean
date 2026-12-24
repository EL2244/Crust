import NumberPartitioning.Statements
import NumberPartitioning.Implementation.Prime
import NumberPartitioning.Implementation.Cost

/-!
# The scheme runs in classical polynomial time (Sections 4 and 5.5)

The exact scheme uses real probabilities and a uniform prime, which fair coins cannot give. We carry out each of its four
steps to within `2 ^ (-5m)` in time `poly(m)`, and repeat the last three `R` times.

In the library's calculus of polynomial time, `PTime` says that a value is computed, `PSample` that a law is drawn exactly
from fair coins, and `ext` adds an argument to the machine's input.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Parameters

theorem stepInput_precision : PTime stepInput fun P => 5 * P.m := (PTime.const 5).mulNat stepInput_m

/-- **The prime** is found by testing random numbers. -/
theorem drawing_the_prime : ∃ prime : ∀ P : Parameters, Law (Str P.m), PSample stepInput prime ∧
    ∀ P, Close (1 / 2 ^ (5 * P.m)) (prime P) (law fun q : Modulus P.m => bin P.m q) :=
  (papprox_modulus stepInput_m fun P => le_trans (by decide) P.m_large).exists_sample stepInput_precision

/-- **A key** needs uniform residues and the noise, whose probabilities can be computed. -/
theorem drawing_a_key : ∃ key : ∀ P : Parameters, Str P.m → Law ((P.Index → P.WrittenPair) × Str P.m),
    (PSample (ext stepInput fun P => Str P.m) fun p => key p.1 p.2) ∧
    ∀ P (q : Modulus P.m), Close (1 / 2 ^ (5 * P.m)) (key P (bin P.m q)) (P.writtenKeyGen q) := by
  -- The machine reads the modulus 0, which it is never given, as 1.
  have modulus : BTime (ext stepInput fun P => Str P.m) fun p => num p.2 - 1 + 1 :=
    ((Noise.btime_num stepInput_m.weaken .var).subNat (.const 1)).addNat (.const 1)
  obtain ⟨key, fast, close⟩ :=
    (papprox_writtenKeyGen stepInput_m.weaken stepInput_k.weaken modulus).exists_sample stepInput_precision.weaken
  refine ⟨fun P q => key ⟨P, q⟩, fast, fun P q => ?_⟩
  simpa only [num_bin q.lt, Nat.sub_add_cancel q.2.1.pos] using close ⟨P, bin P.m q⟩

/-- **Encryption** needs uniform indices and sums. -/
theorem encrypting : ∃ encrypt : ∀ P : Parameters, Str P.m × (P.Index → P.WrittenPair) × F2 → Law P.WrittenPair,
    (PSample (ext stepInput fun P => Str P.m × (P.Index → P.WrittenPair) × F2) fun p => encrypt p.1 p.2) ∧
    ∀ P q key β, Close (1 / 2 ^ (5 * P.m)) (encrypt P (q, key, β)) (P.writtenEncrypt (num q) key β) := by
  have input : PTime (ext stepInput fun P => Str P.m × (P.Index → P.WrittenPair) × F2) fun p => p.2 := .var
  obtain ⟨encrypt, fast, close⟩ := (papprox_writtenEncrypt stepInput_m.weaken stepInput_k.weaken
    (Noise.btime_num stepInput_m.weaken input.fst) input.snd.fst input.snd.snd).exists_sample stepInput_precision.weaken
  exact ⟨fun P v => encrypt ⟨P, v⟩, fast, fun P q key β => close ⟨P, q, key, β⟩⟩

/-- **The score** is a cosine. -/
theorem computing_the_score : ∃ score : ∀ P : Parameters, Str P.m × Str P.m × P.WrittenPair → Str (5 * P.m + 2),
    (PTime (ext stepInput fun P => Str P.m × Str P.m × P.WrittenPair) fun p => score p.1 p.2) ∧
    ∀ P q s c, |num (score P (q, s, c)) / 2 ^ (5 * P.m) - (1 + P.score (num s) (P.read (num q) c))| ≤ 1 / 2 ^ (5 * P.m) := by
  have input : PTime (ext stepInput fun P => Str P.m × Str P.m × P.WrittenPair) fun p => p.2 := .var
  have exact := preal_score stepInput_m.weaken stepInput_k.weaken (Noise.btime_num stepInput_m.weaken input.fst)
    (Noise.btime_num stepInput_m.weaken input.snd.fst) input.snd.snd
  obtain ⟨n, fast, close⟩ := ((PReal.ratCast (.const 1)).add exact).exists_nat stepInput_precision.weaken
  refine ⟨fun P v => bin _ (n ⟨P, v⟩), ptime_binaryDigits (stepInput_precision.weaken.addNat (.const 2)) fast,
    fun P q s c => ?_⟩
  obtain ⟨above, below⟩ : -1 ≤ P.score (num s) (P.read (num q) c) ∧ P.score (num s) (P.read (num q) c) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have near := close ⟨P, q, s, c⟩
  simp only [Rat.cast_one] at near
  replace near := near (by linarith)
  have small : (n ⟨P, q, s, c⟩ : ℝ) / 2 ^ (5 * P.m) < 4 := by linarith [(abs_le.1 near).2, one_div_two_pow_le_one (5 * P.m)]
  have fits : n ⟨P, q, s, c⟩ < 4 * 2 ^ (5 * P.m) := by exact_mod_cast (div_lt_iff₀ (by positivity)).1 small
  rwa [num_bin (fits.trans_eq (by ring))]

/-- The four steps can be carried out to within `2 ^ (-5m)` in time `poly(m)`. -/
theorem exists_steps : ∃ T : ∀ P, Steps P, Steps.AreFast T ∧ ∀ P, (T P).AreAccurate := by
  obtain ⟨prime, fast₁, close₁⟩ := drawing_the_prime
  obtain ⟨key, fast₂, close₂⟩ := drawing_a_key
  obtain ⟨encrypt, fast₃, close₃⟩ := encrypting
  obtain ⟨score, fast₄, close₄⟩ := computing_the_score
  exact ⟨fun P => ⟨prime P, key P, encrypt P, score P⟩, ⟨fast₁, fast₂, fast₃, fast₄⟩,
    fun P => ⟨close₁ P, close₂ P, close₃ P, close₄ P⟩⟩

/-- **The running time in Theorem 4.2.** -/
theorem scheme_is_efficient : SchemeIsEfficient := by
  obtain ⟨T, fast, accurate⟩ := exists_steps
  obtain ⟨c, size⟩ := fast.hasSize
  exact ⟨fun P => (T P).scheme, c, fast.samplable_gen, fast.ppt_enc, fast.efficient_dec,
    fun P few => ⟨(accurate P).isRounding few, size P few⟩⟩

end NumberPartitioning
