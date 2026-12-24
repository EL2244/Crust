import PlantedClique.Key.Xor
import PlantedClique.Machines
import PlantedClique.Tradeoff.Roots
import Shared.Complexity.Math.Log2
import Shared.Cryptography.Monotonic
import Shared.Cryptography.PublicKey.Guessing
import Shared.LinearAlgebra.GrowthTactic

/-!
# From weak key bits to a key (Section 12.2)

The parties have many ways to agree on a bit, and do not know which of them is secure. So they use all of them, many
times each, and multiply the bits. The errors add up, and by the XOR lemma the product is hidden as soon as one of the
ways hides its bit a little. Parts II and III both end like this, with `tradeoff_of_key_bits`.

A way to agree on a bit is given by the joint law of Eve's view, Alice's bit and Bob's bit. The security parameter λ is
called `n`. We use each way λ times, where the paper needs only lg λ. In return, Eve's correlation with a single bit may
be as large as 1/4.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cryptography Filter

/-! ## Multiplying keys -/

section

variable {ι W : Type} [Fintype ι] {V : ι → Type} {ε : ℝ}

/-- The probability that Alice's bit differs from Bob's. -/
def disagreement (bit : Law (W × Bool × Bool)) : ℝ := bit.pr fun (_, a, b) => a ≠ b

/-- The parties agree on many bits in parallel, and each outputs the product of its own. -/
def multiplyKeys (bit : ∀ i, Law (V i × Bool × Bool)) : Law ((∀ i, V i) × Bool × Bool) :=
  ((Law.pi bit).map Machines.unzip).map fun (views, a, b) => (views, signProduct a, signProduct b)

/-- For Eve, guessing Bob's product is the problem of the XOR lemma. -/
theorem withBobsSign_multiplyKeys (bit : ∀ i, Law (V i × Bool × Bool)) :
    withBobsSign (multiplyKeys bit) = multiplySigns fun i => withBobsSign (bit i) := by
  simp only [withBobsSign, multiplySigns, Law.pi_map]
  rfl

/-- The products differ only if one pair of factors does. -/
theorem disagreement_multiplyKeys {bit : ∀ i, Law (V i × Bool × Bool)} (correct : ∀ i, disagreement (bit i) ≤ ε) :
    disagreement (multiplyKeys bit) ≤ Fintype.card ι * ε :=
  let fails (i : ι) : V i × Bool × Bool → Prop := fun (_, a, b) => a ≠ b
  calc disagreement (multiplyKeys bit) ≤ (Law.pi bit).pr fun bits => ∃ i, fails i (bits i) :=
        (Law.pi bit).pr_mono fun _ differ => not_forall.1 fun same => differ (congrArg signProduct (funext same))
    _ ≤ Fintype.card ι * ε :=
        Law.pr_exists_le_card_mul_const _ fun i => (Law.pr_pi_apply bit i (fails i)).trans_le (correct i)

end

section

variable {α : Type} {e : α → Tree} {r : α → ℕ} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]

@[ptime] theorem ptime_signProduct {b : ∀ a, ι a → Bool} (hb : PTime e b) : PTime e fun a => signProduct (b a) := by
  have := hb.listed
  unfold signProduct
  ptime

/-- If each of polynomially many bits is feasible, then so is their product. -/
theorem Feasible.multiplyKeys {V : ∀ a, ι a → Type} [∀ a i, Bits (V a i)] (bit : ∀ a i, Law (V a i × Bool × Bool))
    (few : Listed e ι) (h : Feasible (ext e ι) (r ·.1) fun p (_ _ : Unit) => bit p.1 p.2) :
    Feasible e r fun a (_ _ : Unit) => multiplyKeys (bit a) :=
  (start e r (fun _ => Unit) fun _ => Unit)
    |>.call (pi (fun a i (_ _ : Unit) => bit a i) h) (fun _ _ _ => ()) (fun _ _ _ => ())
    |>.finish (fun _ views => ((), views)) (fun _ (_, a) => signProduct a) (fun _ (_, b) => signProduct b)
      fun _ _ _ => rfl

end

/-! ## It is enough to analyze an experiment -/

/-- A protocol inherits correctness and security from an experiment that it implements. -/
theorem Implements.secure {A B M V : Type} [Bits M] [Bits V] {P : Protocol A B M F2} {key : Law (V × Bool × Bool)}
    {S : ℕ} {ε : ℝ} (h : Implements ε P key) (correct : disagreement key ≤ ε)
    (hidden : SignIsHidden S ε (withBobsSign key)) : P.error ≤ 2 * ε ∧ P.Secure S (4 * ε) := by
  obtain ⟨messages, free, close⟩ := h
  have agree : P.error ≤ 2 * ε :=
    calc P.error ≤ (key.pr fun (_, a, b) => F2.ofBool a ≠ F2.ofBool b) + ε := close.pr_le fun (_, a, b) => a ≠ b
      _ ≤ disagreement key + ε := by gcongr; exact key.pr_mono fun _ => mt (congrArg F2.ofBool)
      _ ≤ 2 * ε := by linarith
  -- A guess at Bob's key has a correlation of at most ε in the experiment, and of at most 2 ε more in the protocol.
  have bob : BitUncorrelated (P.outcome.map fun (sent, _, b) => (sent, b)) S (3 * ε) := fun guess small => by
    have ideal := signIsHidden_iff.1 hidden _ (small.comp_proj free).toBool
    have near := close.abs_ex_sub_le_mul (φ := fun (sent, _, b) => bitSign (guess sent + b))
      (fun _ => (abs_le.1 (abs_bitSign _).le).1) fun _ => (abs_le.1 (abs_bitSign _).le).2
    have signs (g : F2) (b : Bool) : bitSign (g + F2.ofBool b) = sgn b * sgn (F2.toBool g) := by
      obtain rfl | rfl := F2.eq_zero_or_one g <;> cases b <;> simp [bitSign_add, F2.ofBool, F2.toBool]
    simp only [Law.ex_map, signs, withBobsSign] at near ideal ⊢
    linarith [(abs_sub_abs_le_abs_sub _ _).trans near]
  -- Security is defined for Alice's key, but that is nearly always the same as Bob's.
  have alice := bob.pseudorandomGiven.of_agree (ρ := P.outcome) (k' := fun (_, a, _) => a) IsProj.id agree
  exact ⟨agree, alice.mono le_rfl (by linarith [(key.pr_nonneg _).trans correct])⟩

/-- If a feasible experiment defeats larger circuits when it is given more rounds, then so do the machines that
implement it. -/
theorem tradeoff_of_key {V : ℕ → ℕ → Type} [∀ r n, Bits (V r n)] (key : ∀ r n, Law (V r n × Bool × Bool))
    (feasible : Feasible enc Prod.fst fun (p : ℕ × ℕ) (_ _ : Unit) => key p.1 p.2)
    (correct : ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r ≤ n, disagreement (key r n) ≤ 1 / (n : ℝ) ^ C)
    (hidden : ∀ C : ℕ, ∃ r₀, ∀ᶠ n : ℕ in atTop, ∀ r ≥ r₀,
      SignIsHidden (n ^ C) (1 / (n : ℝ) ^ C) (withBobsSign (key r n))) : Tradeoff := by
  obtain ⟨F, c, pos, implements⟩ := feasible.exists_family
  refine ⟨F, fun C => ?_⟩
  -- The exponent C + 1 leaves room for the constant factors that the implementation loses.
  obtain ⟨r₀, hidden⟩ := hidden (C + 1)
  have room : ∀ᶠ n : ℕ in atTop, n ^ C ≤ n ^ (C + 1) ∧ 1 / 2 ^ n ≤ 1 / (n : ℝ) ^ (C + 1) ∧
      2 * (1 / (n : ℝ) ^ (C + 1)) ≤ 1 / n ^ C ∧ 4 * (1 / (n : ℝ) ^ (C + 1)) ≤ 1 / n ^ C := by growth
  refine ⟨(r₀ + 1) * c, ?_⟩
  filter_upwards [correct (C + 1), hidden, room] with n correct hidden ⟨size, rounding, error, advantage⟩ r low high
  -- With `r` messages, the machines implement the experiment for `r / c - 1` rounds.
  have enough : r₀ ≤ r / c - 1 := Nat.le_sub_one_of_lt ((Nat.le_div_iff_mul_le pos).2 low)
  have few : r / c - 1 ≤ n := by have := r.div_le_self c; omega
  obtain ⟨agree, secure⟩ := ((implements r ((Nat.le_mul_of_pos_left c r₀.succ_pos).trans low) n).mono rounding).secure
    (correct _ few) (hidden _ enough)
  exact ⟨agree.trans error, secure.mono size advantage⟩

/-! ## The final key -/

/-- By the XOR lemma, `n` repetitions turn a constant correlation into one of at most `1 / n ^ C`. -/
theorem eventually_hidden_repeated (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Bits V] {μ : Law (V × Bool)},
    SignIsHidden (n ^ (3 * C + 1)) (1 / 4) μ →
      SignIsHidden (n ^ C) (1 / (n : ℝ) ^ C) (multiplySigns fun _ : Fin n => μ) := by
  have room : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (2 * (4 * n ^ C)) ^ 2 * (n ^ C + 11) ≤ n ^ (3 * C + 1) ∧
      1 / 4 ^ n + 2 / (4 * (n : ℝ) ^ C) ≤ 1 / n ^ C := by growth
  filter_upwards [room] with n ⟨pos, affordable, accurate⟩ V _ μ hidden
  -- The lemma is applied with `4 ^ k` samples, where `2 ^ k` is just above `4 n ^ C`.
  obtain ⟨k, low, high⟩ := exists_lt_two_pow_le (x := 4 * n ^ C) (by positivity)
  have size : 4 ^ k * (n ^ C + 11) ≤ n ^ (3 * C + 1) :=
    calc 4 ^ k * (n ^ C + 11) = (2 ^ k) ^ 2 * (n ^ C + 11) := congrArg (· * _) (pow_right_comm 2 2 k)
      _ ≤ (2 * (4 * n ^ C)) ^ 2 * (n ^ C + 11) := by gcongr
      _ ≤ n ^ (3 * C + 1) := affordable
  refine (xor_lemma (hidden.mono size le_rfl) (by norm_num) n).mono le_rfl ?_
  calc ((1 / 4) ^ n + 2 / 2 ^ k : ℝ) = 1 / 4 ^ n + 2 / 2 ^ k := by rw [one_div_pow]
    _ ≤ 1 / 4 ^ n + 2 / (4 * (n : ℝ) ^ C) := by gcongr; exact_mod_cast low.le
    _ ≤ 1 / n ^ C := accurate

/-! For each number `r` of rounds and each security parameter `n`, the parties have finitely many ways `bit r n i` to
agree on a bit. -/

variable {ι : ℕ → ℕ → Type} [∀ r n, Fintype (ι r n)] {V : ∀ r n, ι r n → Type}
  (bit : ∀ r n i, Law (V r n i × Bool × Bool))

/-- **Steps 3 and 4 of Construction 12.3,** with more repetitions than in the paper. The parties use every way `n`
times, and multiply all the bits. -/
def finalKey (r n : ℕ) : Law ((∀ i, Fin n → V r n i) × Bool × Bool) :=
  multiplyKeys fun i => multiplyKeys fun _ : Fin n => bit r n i

/-- Polynomially many negligible errors add up to a negligible one. -/
theorem finalKey_correct [∀ r n, Coded (ι r n)] (listed : Listed enc fun p : ℕ × ℕ => ι p.1 p.2)
    (correct : ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r i, disagreement (bit r n i) ≤ 1 / (n : ℝ) ^ C) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ n, disagreement (finalKey bit r n) ≤ 1 / (n : ℝ) ^ C := by
  obtain ⟨c, degree⟩ := listed.pbound_card
  have room : ∀ᶠ n : ℕ in atTop, ((4 * n + 4) ^ c : ℕ) * (n * (1 / (n : ℝ) ^ (C + c + 2))) ≤ 1 / n ^ C := by growth
  filter_upwards [correct (C + c + 2), room] with n correct room r le
  have few : Fintype.card (ι r n) ≤ (4 * n + 4) ^ c :=
    calc Fintype.card (ι r n) ≤ (2 * r + 2 * n + 4) ^ c := by
          simpa only [Nat.card_eq_fintype_card, size_enc_pair] using degree (r, n)
      _ ≤ (4 * n + 4) ^ c := Nat.pow_le_pow_left (by omega) c
  calc _ ≤ Fintype.card (ι r n) * (Fintype.card (Fin n) * (1 / (n : ℝ) ^ (C + c + 2))) :=
        disagreement_multiplyKeys fun i => disagreement_multiplyKeys fun _ => correct r i
    _ ≤ ((4 * n + 4) ^ c : ℕ) * (n * (1 / (n : ℝ) ^ (C + c + 2))) := by rw [Fintype.card_fin]; gcongr
    _ ≤ 1 / n ^ C := room

variable [∀ r n i, Bits (V r n i)]

/-- If one way hides its bit a little, then its repetitions hide their product well, and the other ways do no harm. -/
theorem finalKey_hidden (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r,
    (∃ i, SignIsHidden (n ^ (3 * C + 1)) (1 / 4) (withBobsSign (bit r n i))) →
      SignIsHidden (n ^ C) (1 / (n : ℝ) ^ C) (withBobsSign (finalKey bit r n)) := by
  filter_upwards [eventually_hidden_repeated C] with n repeated r ⟨i, hidden⟩
  simp only [finalKey, withBobsSign_multiplyKeys]
  exact .multiplySigns (i := i) (repeated hidden)

/-- **Weak key bits are enough.** Suppose that

* the parties can list the ways to agree on a bit,
* given `n` and any one of the ways, they can carry it out in polynomial time and `O(r)` rounds,
* all the ways have negligible error, and
* for every polynomial bound on Eve, once `r` is large, one of the ways hides Bob's bit a little.

Then more messages defeat larger circuits. -/
theorem tradeoff_of_key_bits [∀ r n, Coded (ι r n)] (listed : Listed enc fun p : ℕ × ℕ => ι p.1 p.2)
    (feasible : ∀ {α : Type} {e : α → Tree} {r n : α → ℕ} {i : ∀ a, ι (r a) (n a)}, PTime e n → PTime e i →
      Feasible e r fun a (_ _ : Unit) => bit (r a) (n a) (i a))
    (correct : ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r i, disagreement (bit r n i) ≤ 1 / (n : ℝ) ^ C)
    (hidden : ∀ C : ℕ, ∃ r₀, ∀ᶠ n : ℕ in atTop, ∀ r ≥ r₀, ∃ i,
      SignIsHidden (n ^ C) (1 / 4) (withBobsSign (bit r n i))) : Tradeoff := by
  refine tradeoff_of_key (finalKey bit) ?_ (finalKey_correct bit listed correct) fun C => ?_
  · refine .multiplyKeys _ listed (.multiplyKeys _ (by ptime) ?_)
    exact feasible (by ptime) (by ptime)
  · obtain ⟨r₀, hidden⟩ := hidden (3 * C + 1)
    refine ⟨r₀, ?_⟩
    filter_upwards [hidden, finalKey_hidden bit C] with n hidden amplify r enough
    exact amplify r (hidden r enough)

end PlantedClique
