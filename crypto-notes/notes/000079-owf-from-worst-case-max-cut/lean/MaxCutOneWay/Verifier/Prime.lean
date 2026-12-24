import MaxCutOneWay.Verifier.Lists
import MaxCutOneWay.Verifier.LongNumbers
import MaxCutOneWay.Verifier.Williams
import MerklePuzzles.Cost.Noticeable

/-!
# Proving that no cut has the target weight

The prover names a prime of about `σ N` bits. The candidates are the cuts that hit the target modulo this prime, and
Williams's algorithm counts them in time `2 ^ (σ N) · 2 ^ (ω N / 3)`. If there is no solution, then some prime has only
about `2 ^ ((1 - σ) N)` candidates, and the prover lists them. The two costs meet at `σ = (3 - ω) / 6`.

The verifier need not check that the modulus is prime.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles MerklePuzzles.Cuts Finset Exponential

/-! ## The candidates modulo a prime -/

section
variable {N p : ℕ}

/-- The cut hits the target modulo `p`. -/
abbrev Candidate (p : ℕ) (f : Terms N ℕ) (t : ℕ) (v : Triangle N) : Prop := total f (cutOf v) ≡ t [MOD p]

/-- A number up to `k p` is congruent to `t` exactly if it is one of `k + 1` different targets. -/
theorem sum_targets (pos : 0 < p) {s k : ℕ} (le : s ≤ k * p) (t : ℕ) :
    (∑ i : Fin (k + 1), if s = t % p + p * i then 1 else 0) = if s % p = t % p then 1 else 0 := by
  split_ifs with hit
  · have parts := Nat.mod_add_div s p
    have quotient : s / p < k + 1 := Nat.lt_succ_of_le (Nat.div_le_of_le_mul (le.trans_eq (mul_comm ..)))
    rw [Fintype.sum_eq_single (⟨_, quotient⟩ : Fin _), ite_eq_left (show s = t % p + p * (s / p) by omega)]
    refine fun i ne => ite_eq_right fun eq => ne (Fin.ext ?_)
    exact Nat.eq_of_mul_eq_mul_left pos (show p * i.val = p * (s / p) by omega)
  · exact sum_eq_zero fun i _ => ite_eq_right fun eq => hit (by simp [eq])

/-- For a candidate, the reduced weights add up to exactly one of a few short targets. -/
theorem card_candidates (pos : 0 < p) (f : Terms N ℕ) (t : ℕ) : #{v | Candidate p f t v} =
    ∑ i : Fin (N * N + 1), #{v : Triangle N | total (fun u v a b => f u v a b % p) (cutOf v) = t % p + p * i} := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have same : total (fun u v a b => f u v a b % p) (cutOf v) % p = total f (cutOf v) % p :=
    (ZMod.natCast_eq_natCast_iff' ..).1 (by simp [total])
  have short : total (fun u v a b => f u v a b % p) (cutOf v) ≤ N * N * p :=
    sum_pairs_le fun _ _ => (Nat.mod_lt _ pos).le
  rw [sum_targets pos short, same]
  rfl

/-- Chebyshev's estimate: up to a number `M` of `H` bits, there are at least `M / (2 H)` primes. -/
theorem many_primes {H M : ℕ} (two : 2 ≤ M) (short : M < 2 ^ H) : M ≤ 2 * (H * #M.primesLE) := by
  have chebyshev : M ≤ H + H * #M.primesLE := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.two_pow_le_mul_pow_card_primes (by omega)).trans ?_)
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul short (Nat.pow_le_pow_left short.le _)
  have := Nat.le_mul_of_pos_right H (card_pos.2 ⟨2, Nat.mem_primesLE.2 ⟨two, Nat.prime_two⟩⟩)
  omega

/-- **Some prime has few candidates,** since a cut that misses the target is a candidate for at most `H` primes. -/
theorem exists_good_prime {f : Terms N ℕ} {t H M : ℕ} (none : ∀ v : Triangle N, total f (cutOf v) ≠ t)
    (weights : ∀ x, total f x ≤ 2 ^ H) (target : t ≤ 2 ^ H) (two : 2 ≤ M) (short : M < 2 ^ H) :
    ∃ r : Fin M, #{v | Candidate (r.val + 1) f t v} ≤ 2 * H * H * cutVertices 3 N ^ 3 / M := by
  obtain ⟨p, mem, least⟩ := M.primesLE.exists_min_image (fun p => #{v | Candidate p f t v})
    ⟨2, Nat.mem_primesLE.2 ⟨two, Nat.prime_two⟩⟩
  have average : #M.primesLE * #{v | Candidate p f t v} ≤ cutVertices 3 N ^ 3 * H :=
    calc _ ≤ #(univ : Finset (Triangle N)) * H :=
          card_mul_le_card_mul (Candidate · f t) least fun v _ => card_congruent_le (none v) (weights _) target
            fun p mem => (mem_filter.1 mem).imp_left Nat.prime_of_mem_primesLE
      _ = _ := by simp
  obtain ⟨small, prime⟩ := Nat.mem_primesLE.1 mem
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 prime.pos
  refine ⟨⟨r, small⟩, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
  linear_combination #{v | Candidate (r + 1) f t v} * many_primes two short + 2 * H * average

end

/-! ## The proof and its cost -/

/-- A graph with long weights, and a long target. -/
abbrev Question (N h K h' K' : ℕ) : Type := Terms N (Numeral h K) × Numeral h' K'

variable [Model] (h K h' K' : ℕ → ℕ) [Param h] [Small h] [Param h'] [Small h'] {σ a : ℝ}

/-- Williams's algorithm counts the candidates, one short target at a time. The input is a question and a number `r`,
and the modulus is `r + 1`. -/
theorem count_modulo {M : ℕ → ℕ} [Param M] (modulus : Grows M σ) (lt : σ + ω / 3 < a) :
    Fast a fun N (p : Question N (h N) (K N) (h' N) (K' N) × Fin (M N)) =>
      #{v | Candidate (p.2.val + 1) (values p.1.1) (value p.1.2) v} := by
  have := modulus.nonneg
  have short {M : ℕ} (r : Fin M) (v : ℕ) : v % (r.val + 1) ≤ M := (Nat.mod_lt _ r.val.succ_pos).le.trans r.2
  have counting := count_solutions (X := fun N => (Question N (h N) (K N) (h' N) (K' N) × Fin (M N)) × Fin (N * N + 1))
    .infer (fun N => M N + M N * (N * N)) (ξ := σ) .infer lt
    (f := fun _ (((f, _), r), _) u v a b => value (f u v a b) % (r.val + 1))
    (t := fun _ (((_, t), r), i) => value t % (r.val + 1) + (r.val + 1) * i.val)
    (.table (.table (.table (.table local_value_mod)))) (.add local_value_mod (by locality))
    (fun _ _ _ _ _ _ => (short ..).trans (Nat.le_add_right ..))
    fun _ ((_, r), i) => Nat.add_le_add (short ..) (Nat.mul_le_mul r.2 i.is_le)
  have := counting.nonneg
  have targets : Fast a fun N (p : Question N (h N) (K N) (h' N) (K' N) × Fin (M N)) (i : Fin (N * N + 1)) => (p, i) :=
    Fast.of_local (.table .id)
  exact (fast_sum targets counting).of_eq fun N p => (card_candidates p.2.val.succ_pos (values p.1.1) _).symm

variable [Param K] [Small K] [Param K'] [Small K']

/-- **The verifier's time (2.2),** for primes up to a bound `M` of between `σ' N` and `σ N` bits. -/
theorem provable_modulo_prime {M : ℕ → ℕ} [Param M] {σ' : ℝ} (two : ∀ N, 2 ≤ M N)
    (large : ∀ N, (scale N : ℝ) ^ σ' ≤ M N) (modulus : Grows M σ) (le_one : σ' ≤ 1)
    (counting : σ + ω / 3 < a) (listing : 1 - σ' ≤ a) :
    Provable a fun N (p : Question N (h N) (K N) (h' N) (K' N)) =>
      ∀ v : Triangle N, ¬ total (values p.1) (cutOf v) = value p.2 := by
  -- The weights of the cuts, the target and the modulus have at most `H` bits.
  obtain ⟨H, _, _, short⟩ : ∃ H, Param H ∧ Small H ∧
      ∀ N, h N * (N * N * K N) + h N ≤ H N ∧ h' N * K' N + h' N ≤ H N ∧ M N < 2 ^ H N := by
    obtain ⟨c, fits⟩ := modulus.poly.exists_lt_two_pow
    refine ⟨fun N => h N * (N * N * K N) + h N + (h' N * K' N + h' N) + c * logScale N, inferInstance, inferInstance,
      fun N => ?_⟩
    dsimp only
    exact ⟨by omega, by omega, (fits N).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))⟩
  -- So the list has about `2 ^ N / M` entries.
  have cuts : Grows (fun N => 2 * H N * H N * cutVertices 3 N ^ 3) 1 := .infer
  have length := (cuts.div_of_rpow_le le_one (.of_forall large)).mono listing
  refine provable_by_counting (X := fun N => Question N (h N) (K N) (h' N) (K' N)) (Test := fun N => Fin (M N))
    (J := fun N => Triangle N) (candidate := fun N p v => Candidate (p.2.val + 1) (values p.1.1) (value p.1.2) v)
    .infer ?tests .infer (.table ?isSolution) (.table ?isCandidate) (count_modulo h K h' K' modulus counting) length
    ?coarse ?few
  case tests =>
    have (N : ℕ) : Nonempty (Fin (M N)) := ⟨⟨1, two N⟩⟩
    exact .infer
  case isSolution => simp only [total_values]; exact local_value_eq
  case isCandidate => simp only [Candidate, Nat.ModEq, total_values]; exact .eq local_value_mod local_value_mod
  case coarse => exact fun N p r v solves => congrArg (· % (r.val + 1)) solves
  case few =>
    intro N (f, t) none
    obtain ⟨weights, target, fits⟩ := short N
    exact exists_good_prime (f := values f) none
      (fun x => (total_values f x).trans_le (value_lt_two_pow (sumDigits f x) weights).le)
      (value_lt_two_pow t target).le (two N) fits

/-- **That no cut has the target weight can be proved in time about `2 ^ ((3 + ω) N / 6)`.** -/
theorem provable_no_solution (lt : (3 + ω) / 6 < a) :
    Provable a fun N (p : Question N (h N) (K N) (h' N) (K' N)) =>
      ∀ v : Triangle N, ¬ total (values p.1) (cutOf v) = value p.2 := by
  have two : 2 ≤ ω := Shared.two_le_matMulExponent ..
  have three : ω ≤ 3 := Shared.matMulExponent_le_three ..
  obtain ⟨σ, more, less⟩ := _root_.exists_between (show (3 - ω) / 6 < a - ω / 3 by linarith)
  obtain ⟨M, _, grows, large⟩ := exists_param_between (by linarith) more
  have := grows.nonneg
  exact provable_modulo_prime h K h' K' (M := fun N => M N + 1) (σ := σ) (fun N => Nat.succ_le_succ (large N).1)
    (fun N => (large N).2.trans (Nat.cast_le.2 (Nat.le_succ _))) .infer (by linarith) (by linarith) (by linarith)

end MaxCutOneWay.Verifier
