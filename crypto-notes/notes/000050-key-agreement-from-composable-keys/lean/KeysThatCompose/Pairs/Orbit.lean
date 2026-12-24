import KeysThatCompose.Pairs.Samples

/-!
# Plaintexts from one orbit (Sections 2 and 6.2)

If the plaintexts are the random encryptions of a public block, then the challenge that the walk on pairs sets to Eve is
just the problem of comparing keys. It can also be made from a Diffie–Hellman triple. When the challenge is hard and the
orbit has more than one block, the orbit must be huge, so Bob almost never misreads Alice's bit.
-/

noncomputable section
namespace KeysThatCompose.Pairs
open Complexity Cryptography Filter

section
variable {G X : Type} [Group G] [Finite G] [MulAction G X] {x : X} {S : ℕ} {ε : ℝ}

/-! ## Three ways to pose one problem -/

/-- On one orbit a ciphertext under an independent key is a fresh plaintext, so comparing keys is the same as telling
two ciphertexts from fresh plaintexts. -/
theorem resistsComparison_iff [Bits X] :
    ResistsComparison G (randomEncryption G x) S ε ↔ PseudorandomOn G (randomEncryption G x) 2 S ε := by
  have fresh : ((randomEncryption G x).bind fun y => law fun g : G => (y, g • y)) =
      (randomEncryption G x).prod (randomEncryption G x) :=
    (unif G).bind_congr fun g => congrArg (Law.map · (g • x, ·)) (randomEncryption_smul g x)
  rw [ResistsComparison, PseudorandomOn, fresh]

/-- A challenge consists of two known pairs, under equal or independent keys. -/
theorem challenge_is_hard [Bits X] (h : ResistsComparison G (randomEncryption G x) S ε) :
    challenge G x 1 ≈[S, ε] challenge G x 0 := by
  rw [challenge_zero, challenge, randomPair, encryptPair_zero]
  exact pair_is_pseudorandom (resistsComparison_iff.1 h)

variable (G) in
/-- The block `x` under a key `g`, under a key `h`, and then under both if `a = 1` but under a third key if `a = 0`. -/
def diffieHellman (x : X) (a : F2) : Law (X × X × X) :=
  (unif G).bind fun g => (unif G).bind fun h => law fun r : G => (g • x, h • x, if a = 1 then h • g • x else r • x)

/-- Put `x` in front of such a triple, and encrypt the first two blocks under one more key. This makes a challenge. -/
theorem challenge_eq_diffieHellman (x : X) (a : F2) :
    challenge G x a = (diffieHellman G x a).bind fun t => law fun s : G => ((s • x, s • t.1), t.2) := by
  refine Law.ext' fun φ => Eq.trans ?_ ((unif G).ex_comm (diffieHellman G x a) fun s t => φ ((s • x, s • t.1), t.2))
  rw [challenge, randomPair, encryptPair_zero]
  refine (unif G).ex_congr fun s => (ex_unif_comp (law_mul_left s) _).symm.trans ((unif G).ex_congr fun g => ?_)
  show ((encryptPair G a (s • x, (s * g) • x)).ex fun p => φ ((s • x, (s * g) • x), p)) = (unif G).ex fun h =>
    (unif G).ex fun r => φ ((s • x, s • g • x), h • x, if a = 1 then h • g • x else r • x)
  rcases F2.eq_zero_or_one a with rfl | rfl
  · rw [encryptPair_zero_smul, randomPair, encryptPair_zero, mul_smul]
    rfl
  · conv_rhs => rw [← ex_unif_comp (law_mul_right s)]
    simp [encryptPair_one, mul_smul]

/-! ## Equal pairs -/

/-- All the blocks of an orbit are equally likely, so if there are two then none has probability above one half. -/
theorem collision_le_half {g : G} (moved : g • x ≠ x) : (randomEncryption G x).collision ≤ 1 / 2 := by
  have equal (h : G) : (randomEncryption G x).mass (h • x) = (randomEncryption G x).mass x := by
    simpa [Law.mass_def, randomEncryption, mul_smul] using
      (pr_unif_comp (law_mul_left h) fun k : G => k • x = h • x).symm
  have both := (randomEncryption G x).pr_le_one fun y => y = g • x ∨ y = x
  rw [Law.pr_or_of_disjoint _ fun y first second => moved (first.symm.trans second), ← Law.mass_def, ← Law.mass_def,
    equal] at both
  exact (unif G).ex_le_const fun h => (equal h).trans_le (by linarith)

/-- Anyone can see that an equal pair has come back unequal. This never happens under one key. Under two keys it happens
to at least half of the equal pairs, unless no key moves the public block. -/
theorem equal_pairs_le (ν : Law X) : (ν.ex fun x => (randomPair G x).pr fun p => p.1 = p.2) ≤
    2 * ((withInput ν (challenge G · 0)).pr (Parted ·.2) - (withInput ν (challenge G · 1)).pr (Parted ·.2)) +
      ν.pr fun x => ¬∃ g : G, g • x ≠ x := by
  classical
  rw [Law.pr_bind, Law.pr_bind, ν.pr_eq, ← Law.ex_sub, ← Law.ex_const_mul, ← Law.ex_add]
  refine ν.ex_mono fun x => ?_
  have parted : (challenge G x 0).pr Parted - (challenge G x 1).pr Parted =
      (randomEncryption G x).collision * (1 - (randomEncryption G x).collision) := by
    rw [challenge_zero, challenge, randomPair, encryptPair_zero]
    exact pr_parted
  have equal : ((randomPair G x).pr fun p => p.1 = p.2) = (randomEncryption G x).collision := by
    rw [randomPair, encryptPair_zero, Law.collision_eq_pr]
  have nonneg := (randomEncryption G x).collision_nonneg
  have le_one := equal.ge.trans (Law.pr_le_one _ _)
  simp only [Law.pr_map]
  rw [parted, equal]
  by_cases moved : ∃ g : G, g • x ≠ x
  · rw [ite_eq_right (not_not.2 moved)]
    linarith [mul_le_mul_of_nonneg_left (collision_le_half moved.choose_spec) nonneg]
  · rw [ite_eq_left moved]
    linarith [mul_le_mul_of_nonneg_left le_one nonneg]

end

variable {L : Level} [Robust L] {G X : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Bits (X n)]
  [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, MulAction (G n) (X n)] {ν : ∀ n, Law (X n)}

/-- **A random pair is almost never equal,** if keys cannot be compared and some key moves the public block. -/
theorem equal_pairs_are_rare_of_moved (hidden : L fun n => Hides (ν n) (challenge (G n)))
    (moved : L fun n _ ε => NearlyAll (ν n) ε fun x => ∃ g : G n, g • x ≠ x) (hX : PSpace enc X) :
    L fun n _ ε => ((ν n).ex fun x => (randomPair (G n) x).pr fun p => p.1 = p.2) ≤ ε :=
  have parted := pr_sub_negligible (indistinguishable_symm (L := L) hidden) (fun _ c => Parted c.2)
    (by unfold Parted; ptime)
  Robust.error_le (Robust.error_add (Robust.error_add parted parted) moved)
    (.of_forall fun n => (equal_pairs_le (ν n)).trans_eq (by rw [two_mul]))

end KeysThatCompose.Pairs
