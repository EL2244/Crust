import FeistelBeyondBirthday.Networks
import FeistelBeyondBirthday.Degree.Independence
import Shared.Probability.Independence
import Shared.Quantum.Algorithms.Classical

/-! # The definitions say what the paper says

The networks compute the paper's recurrences, and uniform tables meet the hypothesis of Theorem 7.2, while fixed ones do not.
Security against quantum attackers covers classical ones, near independence implies security, and a single round has neither.
Four more checks are elsewhere:

* on two words, the contracting network is the balanced one (`contracting_two_words`, in TwoWords);
* a random permutation is independent (`wiseIndependent_unif`, in Degree/Independence);
* a classical search for the key breaks both kinds of network (`exists_key_search`, in KeySearch);
* not every key is good (`VanishesOn.not_isGoodKey`, in Grid). -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv

variable {G : Type} [AddCommGroup G] {n r : ℕ}

theorem network_apply {Table V : Type} {round : Table → Perm V} {key : Fin r → Table} (state : ℕ → V)
    (step : ∀ h : Fin r, round (key h) (state h) = state (h + 1)) : network round key (state 0) = state r := by
  suffices ∀ h ≤ r, firstRounds round key h (state 0) = state h from this r le_rfl
  intro h hr
  induction h with
  | zero => rfl
  | succ h ih => rw [firstRounds_succ _ _ hr, Perm.mul_apply, ih (by omega), step ⟨h, hr⟩]

/-- The balanced network computes the recurrence of Section 1, and the last two words are the ciphertext. -/
theorem balanced_recurrence (key : Fin r → G → G) (z : ℕ → G) (step : ∀ h : Fin r, z (h + 2) = z h + key h (z (h + 1))) :
    network feistelRound key (z 0, z 1) = (z r, z (r + 1)) :=
  network_apply (fun h => (z h, z (h + 1))) fun h => Prod.ext rfl (step h).symm

/-- `entry` is the word at which the table of round `h` is read. -/
theorem entry_reads (key : Fin r → G → G) (h : Fin r) (x : G × G) :
    firstRounds feistelRound key (h + 1) x = (entry key h x, (firstRounds feistelRound key h x).1 + key h (entry key h x)) := by
  rw [firstRounds_succ _ _ h.2]; rfl

/-- The balanced network is `feistel` of the shared library, where the theorems of Luby and Rackoff are proved for it. -/
theorem network_eq_feistel (key : Fin r → G → G) : network feistelRound key = Cryptography.feistel key := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Cryptography.feistel, ← ih]; exact firstRounds_tail ..

/-- The contracting network computes the recurrence (7.1), and the last `n + 1` words are the ciphertext. -/
theorem contracting_recurrence (key : Fin r → (Fin n → G) → G) (z : ℕ → G)
    (step : ∀ h : Fin r, z (n + (h + 1)) = z h + key h fun i => z (i + 1 + h)) :
    network contractingRound key (fun i => z i) = fun i : Fin (n + 1) => z (i + r) :=
  network_apply (fun h (i : Fin (n + 1)) => z (i + h)) fun h => funext fun i => by
    induction i using Fin.lastCases with
    | last => simp [contractingRound, step, Fin.tail_def]
    | cast i => simp [contractingRound, Fin.tail, add_assoc, add_comm 1]

/-- Uniformly random tables are a case of Theorem 7.2. -/
theorem uniform_tables (b n r D : ℕ) : ∃ tables : Fin r → Law ((Fin n → Word b) → Word b),
    (∀ h, (tables h).KWiseUniform D) ∧ (Law.pi tables).map (network contractingRound) = contracting b n r :=
  ⟨fun _ => unif _, fun _ => Law.kWiseUniform_unif D, congrArg (Law.map · _) (unif_pi _).symm⟩

/-! ## Security and independence -/

section
open Shared.Quantum
variable {Key V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- An attacker can run any classical algorithm with adaptive queries in both directions. -/
theorem exists_attacker_of_classical {T : Cryptography.QueryAlg (Bool × V) V Bool} {q : ℕ} (hT : T.AtMost q) :
    ∃ A : Attacker V, A.queries ≤ q ∧ ∀ μ, accepts A μ = μ.pr fun π => T.run (bothWays π) = true := by
  obtain ⟨A, queries, prob⟩ := HasQueryAlgorithm.of_queryAlg (fun π : Perm V => bothWays π) hT
  exact ⟨A, queries, fun μ => μ.ex_congr fun π => prob π _⟩

/-- So a cipher that resists quantum queries resists as many classical ones. -/
theorem Resists.queryIndist {μ : Law (Perm V)} {q : ℕ} {δ : ℝ} (h : Resists μ q δ) :
    Cryptography.QueryIndist q δ (μ.map bothWays) ((unif (Perm V)).map bothWays) := fun T hT => by
  obtain ⟨A, queries, prob⟩ := exists_attacker_of_classical hT
  have := h A (Nat.cast_le.2 queries)
  rwa [advantage, prob, prob] at this

omit [AddCommGroup V] in
/-- Independence on all points leaves only the uniform distribution. -/
theorem WiseIndependent.eq_unif {ν : Law (Perm V)} (h : WiseIndependent (Fintype.card V) ν) : ν = unif (Perm V) := by
  have e := (Fintype.equivFin V).symm
  have same (π : Perm V) : (· = π) = fun σ : Perm V => ∀ i, σ (e i) = π (e i) :=
    funext fun σ => propext ⟨fun h _ => h ▸ rfl, fun h => Equiv.ext fun x => by simpa using h (e.symm x)⟩
  refine Law.ext_mass fun π => ?_
  rw [Law.mass, Law.mass, same]
  exact (h _ le_rfl e _ e.injective (π.injective.comp e.injective)).trans
    (wiseIndependent_unif _ _ le_rfl e _ e.injective (π.injective.comp e.injective)).symm

omit [AddCommGroup V] in
/-- A nearly independent cipher is statistically close to an exactly independent one (Remark 8.4). -/
theorem NearlyIndependent.exists_close {keys : Law Key} {cipher : Key → Perm V} {D : ℕ} {δ a : ℝ}
    (h : NearlyIndependent keys cipher D δ a) : ∃ ν, WiseIndependent D ν ∧ Close (δ + a) (keys.map cipher) ν := by
  obtain ⟨good, ν, likely, independent, dominated⟩ := h
  exact ⟨ν, independent,
    (((close_cond keys good).mono (by rw [Law.pr_not]; linarith)).map cipher).trans (close_of_mass_le dominated)⟩

/-- Therefore it resists `D / 2` quantum queries. -/
theorem NearlyIndependent.resists {keys : Law Key} {cipher : Key → Perm V} {D : ℕ} {δ a : ℝ}
    (h : NearlyIndependent keys cipher D δ a) : Resists (keys.map cipher) (D / 2) (δ + a) := by
  obtain ⟨ν, independent, close⟩ := h.exists_close
  exact (independent.resists.of_close close).mono le_rfl (add_zero _).le

/-- One decryption query breaks a single round, because half of the block passes through unchanged. -/
theorem one_round_broken (b : ℕ) {δ : ℝ} (h : Resists (balanced b 1) 1 δ) : 1 - 1 / 2 ^ b ≤ δ := by
  obtain ⟨A, queries, prob⟩ := exists_attacker_of_classical (V := Word b × Word b) (q := 1)
    (T := .ask (true, 0) fun x => .ret (decide (x.2 = 0))) fun _ => trivial
  simp only [Cryptography.QueryAlg.run, bothWays, ite_true, decide_eq_true_eq] at prob
  have real : accepts A (balanced b 1) = 1 := (prob _).trans ((unif _).pr_eq_one fun key => rfl)
  have ideal : accepts A (unif _) = 1 / 2 ^ b := by
    have uniform := congrArg (Law.pr · fun x => x.2 = 0) (law_perm_apply (0 : Word b × Word b))
    refine (prob _).trans ((pr_unif_equiv (Equiv.inv _) fun π : Perm (Word b × Word b) => (π 0).2 = 0).trans (uniform.trans ?_))
    simpa using (pr_unif_snd (Ξ := Word b) fun w : Word b => w = 0).trans (pr_unif_eq 0)
  exact le_trans (by rw [advantage, real, ideal]; exact le_abs_self _) (h A (by exact_mod_cast queries))

/-- So a single round is not nearly independent, not even on two plaintexts. -/
theorem one_round_not_nearlyIndependent (b : ℕ) {δ a : ℝ}
    (h : NearlyIndependent (unif (Fin 1 → Word b → Word b)) (network feistelRound) 2 δ a) : 1 - 1 / 2 ^ b ≤ δ + a :=
  one_round_broken b (h.resists.mono (by norm_num) le_rfl)

/-- A fixed table does not meet the hypothesis of Theorem 7.2. -/
theorem fixed_table_not_independent {b n : ℕ} (hb : 0 < b) (f : (Fin n → Word b) → Word b) : ¬(Law.pure f).KWiseUniform 1 := fun h => by
  have certain := (congrArg (Law.pr · (· = fun i : ({0} : Finset (Fin n → Word b)) => f i)) (h {0} (by simp))).trans (pr_unif_eq _)
  rw [Law.map_pure, Law.pr_eq_one_iff.2 (by simp), eq_comm, div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at certain
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_unique, pow_one] at certain
  exact (Nat.one_lt_two_pow hb.ne').ne (mod_cast certain)

end

end FeistelBeyondBirthday
