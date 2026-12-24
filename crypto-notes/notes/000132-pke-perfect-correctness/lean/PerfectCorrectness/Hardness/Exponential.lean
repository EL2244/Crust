import PerfectCorrectness.Background.Strings
import PerfectCorrectness.Hardness.LowerBound
import Shared.Probability.Extractors.Time

/-!
# An exponentially secure one-way function gives a hard language in E (Section 9.3)

The hard language inverts the function by brute force. Its inputs must have only `O(n)` bits, so it is told a short hash
of the value to be inverted. It is also told a string `w`, and it answers with the inner product of `w` and the preimage
that it finds.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared PolynomialHash

namespace Inversion

section OneLength
variable {n m : ℕ} (f : Str n → Str m)

/-- The first string whose image under `f` has the hash `v`. -/
def firstPreimage (key v : Word n) : Str n := ((allOf (Str n)).find? fun z => polynomialHash key (f z) = v).getD 0

/-- For most keys no other value of `f` has the hash of `f x`, and then the search inverts `f`. -/
theorem firstPreimage_inverts (x : Str n) :
    1 - m / 2 ^ n ≤ (unif (Word n)).pr fun key => f (firstPreimage f key (polynomialHash key (f x))) = f x := by
  have found (key : Word n) :
      polynomialHash key (f (firstPreimage f key (polynomialHash key (f x)))) = polynomialHash key (f x) := by
    unfold firstPreimage
    cases h : (allOf (Str n)).find? fun z => polynomialHash key (f z) = polynomialHash key (f x)
    · simpa using List.find?_eq_none.1 h x (mem_allOf x)
    · simpa using List.find?_some h
  have collision := (unif (Word n)).pr_exists_le_card_mul_const (p := m * 2⁻¹ ^ (2 * n))
    (E := fun z key => f z ≠ f x ∧ polynomialHash key (f z) = polynomialHash key (f x)) fun z => by
      by_cases same : f z = f x
      · simp only [same, ne_eq, not_true, false_and, Law.pr_false]; positivity
      · exact (pr_polynomialHash_eq_le same).trans' (Law.pr_mono _ fun _ => And.right)
  have total : (Fintype.card (Str n) : ℝ) * (m * 2⁻¹ ^ (2 * n)) = m / 2 ^ n := by simp [two_mul, pow_add, field]
  have wrong := (Law.pr_mono (E := fun key => ¬f (firstPreimage f key (polynomialHash key (f x))) = f x) _
    fun key ne => ⟨_, ne, found key⟩).trans collision
  rw [Law.pr_not, total] at wrong
  linarith

/-- So for some key, the search has no small circuit. -/
theorem firstPreimage_hard {S : ℕ} {ε : ℝ} (secure : OneWay f S ε) (small : ε + m / 2 ^ n < 1) :
    ¬∀ key : Word n, HasCirc (fun y : Str m => firstPreimage f key (polynomialHash key y)) S := fun circuit => by
  have fails := (unif (Word n)).ex_le_const fun key => secure _ (circuit key)
  have succeeds := (unif (Str n)).ex_mono (firstPreimage_inverts f)
  simp only [Law.pr_eq, Law.ex_const] at fails succeeds
  rw [Law.ex_comm] at fails
  linarith

end OneLength

variable {m : ℕ → ℕ} (f : ∀ n, Str n → Str (m n))

/-- The `k` bits of `x` from the position `start` on. -/
def field (x : List Bool) (start k : ℕ) : Str k := fun j => F2.ofBool (x.getD (start + j) false)

/-- The answer to a question `x` that consists of a key, a hash and a string `w`. -/
def answer (n : ℕ) (x : List Bool) : F2 :=
  field x (width n + width n) n ⬝ᵥ firstPreimage (f n) (field x 0 _) (field x (width n) _)

/-- The hard language. A question about preimages of `n` bits has at most `13 n` bits, and any further bits are ignored. -/
def inversion : Lang := {x | answer f (x.length / 13) x = 1}

variable {f}

theorem inversion_mem_E (hf : Efficient f) : inversion f ∈ Complexity.E := by
  have inputs : Listed (paddedBy fun x : List Bool => 2 ^ x.length) fun x => Str (x.length / 13) :=
    .cube (by ptime) ((PTime.paddedBy_bound _).pbound.two_pow_of_le fun _ => Nat.div_le_self ..)
  refine mem_E_iff.2 (show PDec _ fun x : List Bool => answer f (x.length / 13) x = 1 from ?_)
  unfold answer firstPreimage field
  ptime [hf.call]

/-- A circuit for the language, asked once for each bit, carries out the search. -/
theorem hasCirc_firstPreimage {ℓ S : ℕ} (long : 13 ≤ ℓ) (circuit : InSize .binary (atLength (inversion f) ℓ) S)
    (key : Word (ℓ / 13)) : HasCirc (firstPreimage (f (ℓ / 13)) key) (ℓ / 13 * S) := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ / 13 = n := ⟨_, rfl⟩
  have fits : width n + width n + n ≤ ℓ := by have := width_le (t := n) (by omega); omega
  revert key
  rw [hn]
  intro key
  have asked (v : Word n) (j : Fin n) :
      firstPreimage (f n) key v j = slice (inversion f) ℓ (resize _ ℓ (Fin.append (Fin.append key v) (Pi.single j 1))) := by
    generalize hq : Fin.append (Fin.append key v) (Pi.single j 1) = q
    have read {start k : ℕ} (le : start + k ≤ width n + width n + n) :
        field (List.ofFn fun i => F2.toBool (resize _ ℓ q i)) start k = fun i : Fin k => q ⟨start + i, by omega⟩ := by
      funext i
      simp [field, resize_apply, show start + i < ℓ by omega, show start + i < width n + width n + n by omega]
    have first (i : Fin (width n)) : q ⟨0 + i, by omega⟩ = key i := by
      rw [← hq, ← Fin.append_left key v, ← Fin.append_left (Fin.append key v) (Pi.single j 1)]
      exact congrArg _ (Fin.ext (zero_add _))
    have second (i : Fin (width n)) : q ⟨width n + i, by omega⟩ = v i :=
      hq ▸ (Fin.append_left _ _ _).trans (Fin.append_right key v i)
    have third (i : Fin n) : q ⟨width n + width n + i, by omega⟩ = (Pi.single j 1 : Str n) i := hq ▸ Fin.append_right ..
    have value : answer f n (List.ofFn fun i => F2.toBool (resize _ ℓ q i)) = firstPreimage (f n) key v j := by
      rw [answer, read le_rfl, read (by omega), read (by omega)]
      simp only [first, second, third]
      exact single_one_dotProduct ..
    simp only [slice, atLength, inversion, Set.mem_ofPred_eq, List.length_ofFn, hn, value]
    rcases F2.eq_zero_or_one (firstPreimage (f n) key v j) with h | h <;> simp [h, F2.ofBool]
  refine (HasCirc.pi_const fun j => ((hasCirc_slice.2 circuit).comp_proj ?_).congr (asked · j)).mono (by simp)
  fun_prop

end Inversion

theorem Exponentially.exists_div {P : ℕ → ℕ → ℝ → Prop} (h : Exponentially P) (hP : Monotonic P) :
    ∃ q > 0, AtSize (fun n => 2 ^ (n / q)) P :=
  let ⟨_, pos, secure⟩ := h
  let ⟨q, hq, le⟩ := exists_div_le_floor pos
  ⟨q, hq, secure.of_le hP (.of_forall fun n => ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right two_pos (le n)⟩)⟩

theorem Exponentially.polynomially ⦃P : ℕ → ℕ → ℝ → Prop⦄ (h : Exponentially P) (hP : Monotonic P) : Polynomially P :=
  let ⟨_, hq, secure⟩ := h.exists_div hP
  fun c => secure.of_le hP
    (((eventually_gt_atTop 0).mono fun _ => Nat.pow_pos).and (eventually_le_two_pow_div (.pow .id c) hq))

open Inversion in
/-- **An exponentially secure one-way function shows that E requires exponential-size circuits.** -/
theorem eRequiresExponentialCircuits_of_oneWay (owf : OneWayFunctionExists Exponentially) :
    ERequiresExponentialCircuits := by
  obtain ⟨m, f, hf, secure⟩ := owf
  obtain ⟨q, hq, secure⟩ := secure.exists_div (by monotonic)
  have hm : PTime enc m := hf.length (x := fun _ _ => 0) (by ptime)
  obtain ⟨t, ht, hash⟩ := exists_size_hardwired (fun n (key : Word n) (y : Str (m n)) => polynomialHash key y) (by efficient)
  -- Hashing and `n` circuits of size `2 ^ (n / 2q)` would together be an inverter of size `2 ^ (n / q)`.
  have hard : ∀ᶠ n in atTop, ¬∀ key, HasCirc (firstPreimage (f n) key) (n * 2 ^ (n / (q * 2))) := by
    filter_upwards [secure, eventually_le_two_pow_div (.add .id (polyBounded_of_pbound ht.pbound)) (Nat.mul_pos hq two_pos),
      eventually_le_two_pow_div (.mul (.const 3) (polyBounded_of_pbound hm.pbound)) one_pos,
      eventually_le_two_pow_div (.const 3) hq] with n secure overhead short three search
    refine firstPreimage_hard (f n) secure ?_ fun key => ((search key).comp (hash n key)).mono ?_
    · have rare := one_div_natCast_le three_pos three
      have : (m n : ℝ) / 2 ^ n ≤ 1 / 3 := by
        rw [Nat.div_one] at short
        rw [div_le_div_iff₀ (by positivity) three_pos, one_mul, mul_comm]
        exact_mod_cast short
      rw [Nat.cast_ofNat] at rare
      linarith
    · have half : 2 ^ (n / (q * 2)) * 2 ^ (n / (q * 2)) ≤ 2 ^ (n / q) := by
        rw [← pow_add, ← Nat.div_div_eq_div_mul]
        exact Nat.pow_le_pow_right two_pos (by omega)
      linarith [Nat.mul_le_mul_right (2 ^ (n / (q * 2))) overhead,
        Nat.le_mul_of_pos_right (t n) (Nat.two_pow_pos (n / (q * 2)))]
  refine ⟨inversion f, inversion_mem_E hf, ((13 * (q * 2) : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  obtain ⟨n₀, hard⟩ := eventually_atTop.1 hard
  filter_upwards [eventually_ge_atTop (13 * (n₀ + 1))] with ℓ long circuit
  rw [← div_eq_inv_mul, Nat.floor_div_eq_div, ← Nat.div_div_eq_div_mul] at circuit
  exact hard (ℓ / 13) (by omega) (hasCirc_firstPreimage (by omega) circuit)

end PerfectCorrectness
