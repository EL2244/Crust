import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Ideal.Transcripts

/-!
# Ideal permutations and ciphers

A query in either direction reveals one pair `(x, π x)`. When `i` pairs are known, a query reveals any given new pair with
probability at most `1 / (N - i)`.
-/

noncomputable section
namespace Cryptography
open Finset

variable {Q R K X α : Type} {n : ℕ}

/-- The law of the next answer is a ratio of probabilities of traces. -/
theorem Possible.pr_given_eq {μ : Law (Q → R)} {τ : List (Q × R)} (h : Possible μ τ) (q : Q) (r : R) :
    (given μ τ).pr (· q = r) = μ.pr (Agrees · (τ ++ [(q, r)])) / μ.pr (Agrees · τ) := by
  simp [given, Law.pr_cond h.pos]

/-- The adaptive union bound for an oracle whose answers reveal entries of a table. Every new entry has probability at most `δ`,
and at most `b` of the answers to a query make a good table bad. -/
theorem QueryAlg.AtMost.pr_bad_le_of_entries {E : Type} [DecidableEq E] [Finite R] {A : QueryAlg Q R α} (hA : A.AtMost n)
    {μ : Law (Q → R)} (entry : Q × R → E) {δ : ℝ} (nonneg : 0 ≤ δ)
    (rare : ∀ τ q r, Possible μ τ → τ.length < n → entry (q, r) ∉ τ.map entry → (given μ τ).pr (· q = r) ≤ δ)
    {bad : Finset E → Prop} (start : ¬bad ∅) {b : ℕ}
    (step : ∀ (T : Finset E) q, T.card < n → ¬bad T → Nat.card {r // bad (insert (entry (q, r)) T)} ≤ b) :
    (μ.pr fun O => bad ((A.trace O).map entry).toFinset) ≤ n * (b * δ) := by
  classical
  have := Fintype.ofFinite R
  refine hA.pr_bad_le (bad := fun τ => bad (τ.map entry).toFinset) start (by positivity) fun τ q hτ short good => ?_
  have table e : ((τ ++ [e]).map entry).toFinset = insert (entry e) (τ.map entry).toFinset := by
    ext; simp only [List.map_append, List.mem_toFinset, List.mem_append, mem_insert, List.map_cons, List.map_nil,
      List.mem_singleton, or_comm]
  have few := step (τ.map entry).toFinset q ((List.toFinset_card_le _).trans_lt (by simpa using short)) good
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at few
  refine (Law.pr_mono _ fun O h => ⟨O q, mem_filter.2 ⟨mem_univ _, table _ ▸ h⟩, rfl⟩).trans
    ((Law.pr_exists_mem_le_card_mul _ {r | bad (insert (entry (q, r)) (τ.map entry).toFinset)}
      fun r hr => rare τ q r hτ short fun old => good ?_).trans (by gcongr))
  simpa only [insert_eq_of_mem (List.mem_toFinset.2 old)] using (mem_filter.1 hr).2

/-! ## One permutation -/

/-- The pair `(x, π x)` that a query and its answer reveal. -/
def pairOf (e : (Bool × X) × X) : X × X := if e.1.1 then (e.1.2, e.2) else (e.2, e.1.2)

@[simp] theorem bothWays_true (π : Equiv.Perm X) (x : X) : bothWays π (true, x) = π x := rfl
@[simp] theorem bothWays_false (π : Equiv.Perm X) (y : X) : bothWays π (false, y) = π.symm y := rfl
@[simp] theorem pairOf_true (x y : X) : pairOf ((true, x), y) = (x, y) := rfl
@[simp] theorem pairOf_false (x y : X) : pairOf ((false, y), x) = (x, y) := rfl

theorem bothWays_eq_iff {π : Equiv.Perm X} {e : (Bool × X) × X} : bothWays π e.1 = e.2 ↔ π (pairOf e).1 = (pairOf e).2 := by
  obtain ⟨⟨_ | _, x⟩, y⟩ := e
  exacts [π.symm_apply_eq.trans eq_comm, Iff.rfl]

variable [DecidableEq X] {τ : List ((Bool × X) × X)}

/-- The pairs that a trace reveals. -/
def knownPairs (τ : List ((Bool × X) × X)) : Finset (X × X) := (τ.map pairOf).toFinset

theorem card_knownPairs_le (τ : List ((Bool × X) × X)) : (knownPairs τ).card ≤ τ.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem knownPairs_snoc (e : (Bool × X) × X) : knownPairs (τ ++ [e]) = insert (pairOf e) (knownPairs τ) := by
  ext; simp only [knownPairs, List.map_append, List.mem_toFinset, List.mem_append, mem_insert, List.map_cons, List.map_nil,
    List.mem_singleton, or_comm]

theorem agrees_bothWays {π : Equiv.Perm X} : Agrees (bothWays π) τ ↔ ∀ p ∈ knownPairs τ, π p.1 = p.2 := by
  simp only [knownPairs, List.mem_toFinset, List.forall_mem_map, Agrees, bothWays_eq_iff]

variable [Fintype X]

omit [DecidableEq X] in
/-- The probability that a uniform permutation contains a given part of the graph of another. -/
theorem pr_perm_extends {T : Finset (X × X)} {σ : Equiv.Perm X} (h : ∀ p ∈ T, σ p.1 = p.2) :
    ((unif (Equiv.Perm X)).pr fun π => ∀ p ∈ T, π p.1 = p.2) = 1 / (Fintype.card X).descFactorial T.card :=
  pr_perm_forall_mem_eq T (fun p hp p' hp' e => Prod.ext e (by rw [← h p hp, ← h p' hp', e]))
    fun p hp p' hp' e => Prod.ext (σ.injective (by rw [h p hp, h p' hp', e])) e

/-- The probability of a consistent trace. -/
theorem pr_agrees_idealPermutation (h : Possible (idealPermutation X) τ) :
    (idealPermutation X).pr (Agrees · τ) = 1 / (Fintype.card X).descFactorial (knownPairs τ).card := by
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨σ, rfl⟩ := mem_support_law.1 hO
  simp only [idealPermutation, pr_law, agrees_bothWays]
  exact pr_perm_extends (agrees_bothWays.1 h)

/-- **Lazy sampling:** all the answers that can occur and reveal a new pair are equally likely. -/
theorem pr_given_idealPermutation {q : Bool × X} {r : X} (h : Possible (idealPermutation X) (τ ++ [(q, r)]))
    (new : pairOf (q, r) ∉ knownPairs τ) :
    (given (idealPermutation X) τ).pr (· q = r) = 1 / (Fintype.card X - (knownPairs τ).card : ℕ) := by
  have hτ : Possible (idealPermutation X) τ := h.imp fun _ h => ⟨h.1, (agrees_append.1 h.2).1⟩
  rw [hτ.pr_given_eq, div_eq_iff hτ.pos.ne', pr_agrees_idealPermutation h, pr_agrees_idealPermutation hτ, knownPairs_snoc,
    card_insert_of_notMem new, Nat.descFactorial_succ, Nat.cast_mul, one_div_mul_one_div]

theorem pr_given_idealPermutation_le (h : Possible (idealPermutation X) τ) (short : τ.length ≤ n)
    (room : n < Fintype.card X) {q : Bool × X} {r : X} (new : pairOf (q, r) ∉ knownPairs τ) :
    (given (idealPermutation X) τ).pr (· q = r) ≤ 1 / (Fintype.card X - n : ℕ) := by
  by_cases possible : Possible (idealPermutation X) (τ ++ [(q, r)])
  · have := card_knownPairs_le τ
    rw [pr_given_idealPermutation possible new]
    exact one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (by omega))
  · exact (Law.pr_eq_zero_iff.2 fun O hO (e : O q = r) => possible (e ▸ h.snoc hO q)).trans_le (by positivity)

/-- The adaptive union bound for an ideal permutation. In each direction at most `b` answers make a good table bad. -/
theorem QueryAlg.AtMost.pr_bad_le_idealPermutation {A : QueryAlg (Bool × X) X α} (hA : A.AtMost n)
    (room : n < Fintype.card X) {bad : Finset (X × X) → Prop} (start : ¬bad ∅) {b : ℕ}
    (forward : ∀ (T : Finset (X × X)) x, T.card < n → ¬bad T → Nat.card {y // bad (insert (x, y) T)} ≤ b)
    (backward : ∀ (T : Finset (X × X)) y, T.card < n → ¬bad T → Nat.card {x // bad (insert (x, y) T)} ≤ b) :
    ((idealPermutation X).pr fun O => bad (knownPairs (A.trace O))) ≤ n * b / (Fintype.card X - n : ℕ) := by
  refine (hA.pr_bad_le_of_entries pairOf (by positivity)
    (fun τ q r h short new => pr_given_idealPermutation_le h short.le room (mt List.mem_toFinset.1 new)) start (b := b)
    ?_).trans_eq (by ring)
  rintro T ⟨_ | _, x⟩
  exacts [backward T x, forward T x]

/-! ## Ciphers -/

section Cipher
variable [DecidableEq K] {τ : List ((K × Bool × X) × X)}

/-- The part of a trace that concerns the key `k`. -/
def atKey (k : K) (τ : List ((K × Bool × X) × X)) : List ((Bool × X) × X) :=
  (τ.filter (·.1.1 = k)).map fun e => (e.1.2, e.2)

/-- The triple `(k, x, E k x)` that a query and its answer reveal. -/
def tripleOf (e : (K × Bool × X) × X) : K × X × X := (e.1.1, pairOf (e.1.2, e.2))

omit [DecidableEq X] [Fintype X] in
theorem agrees_cipher {E : K → Equiv.Perm X} :
    Agrees (fun q : K × Bool × X => bothWays (E q.1) q.2) τ ↔ ∀ k, Agrees (bothWays (E k)) (atKey k τ) := by
  simp only [Agrees, atKey, List.forall_mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h k e ⟨he, hk⟩ => hk ▸ h e he, fun h e he => h _ e ⟨he, rfl⟩⟩

omit [DecidableEq X] in
theorem pr_agrees_idealCipher [Fintype K] :
    (idealCipher K X).pr (Agrees · τ) = ∏ k, (idealPermutation X).pr (Agrees · (atKey k τ)) := by
  simp only [idealCipher, idealPermutation, pr_law, agrees_cipher]
  rw [unif_fun, Law.pr_pi_forall _ fun k π => Agrees (bothWays π) (atKey k τ)]

variable [Finite K]

omit [DecidableEq X] in
/-- Queries under other keys say nothing about the permutation under `k`. -/
theorem given_idealCipher (h : Possible (idealCipher K X) τ) (k : K) : Possible (idealPermutation X) (atKey k τ) ∧
    ((given (idealCipher K X) τ).map fun O q => O (k, q)) = given (idealPermutation X) (atKey k τ) := by
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨E, rfl⟩ := mem_support_law.1 hO
  refine ⟨⟨_, mem_support_law.2 ⟨E k, rfl⟩, agrees_cipher.1 h k⟩, ?_⟩
  simp only [given, idealCipher, idealPermutation, law, Law.cond_map, agrees_cipher]
  rw [unif_fun, Law.pi_cond (E := fun k π => Agrees (bothWays π) (atKey k τ))
    fun k => pr_unif_pos ⟨E k, agrees_cipher.1 h k⟩]
  rw [← Law.pi_map_apply (fun k => (unif (Equiv.Perm X)).cond fun π => Agrees (bothWays π) (atKey k τ)) k]
  rfl

theorem pr_given_idealCipher_le (h : Possible (idealCipher K X) τ) {q : K × Bool × X} {r : X}
    (short : (atKey q.1 τ).length ≤ n) (room : n < Fintype.card X) (new : tripleOf (q, r) ∉ τ.map tripleOf) :
    (given (idealCipher K X) τ).pr (· q = r) ≤ 1 / (Fintype.card X - n : ℕ) := by
  obtain ⟨possible, e⟩ := given_idealCipher h q.1
  refine (congrArg (Law.pr · (· q.2 = r)) e).trans_le (pr_given_idealPermutation_le possible short room fun old => new ?_)
  rw [knownPairs, atKey, List.mem_toFinset, List.map_map, List.mem_map] at old
  obtain ⟨e, he, same⟩ := old
  exact List.mem_map.2 ⟨e, (List.mem_filter.1 he).1, Prod.ext (of_decide_eq_true (List.mem_filter.1 he).2) same⟩

/-- The adaptive union bound for an ideal cipher. -/
theorem QueryAlg.AtMost.pr_bad_le_idealCipher {A : QueryAlg (K × Bool × X) X α} (hA : A.AtMost n)
    (room : n < Fintype.card X) {bad : Finset (K × X × X) → Prop} (start : ¬bad ∅) {b : ℕ}
    (forward : ∀ (T : Finset _) k x, T.card < n → ¬bad T → Nat.card {y // bad (insert (k, x, y) T)} ≤ b)
    (backward : ∀ (T : Finset _) k y, T.card < n → ¬bad T → Nat.card {x // bad (insert (k, x, y) T)} ≤ b) :
    ((idealCipher K X).pr fun O => bad ((A.trace O).map tripleOf).toFinset) ≤ n * b / (Fintype.card X - n : ℕ) := by
  refine (hA.pr_bad_le_of_entries tripleOf (by positivity) (fun τ q r h short => pr_given_idealCipher_le h
    (((List.length_map _).trans_le (List.length_filter_le _ _)).trans short.le) room) start (b := b) ?_).trans_eq (by ring)
  rintro T ⟨k, _ | _, x⟩
  exacts [backward T k x, forward T k x]

end Cipher

/-! ## The switching lemma -/

omit [DecidableEq X] in
/-- A trace of `m ≤ q` pairs is almost as likely for a function as for a permutation. -/
theorem switching_ratio [Nonempty X] {m q : ℕ} (h : m ≤ q) :
    (1 - q.choose 2 / Fintype.card X) * (1 / (Fintype.card X).descFactorial m) ≤ (1 / Fintype.card X ^ m : ℝ) := by
  have birthday := pr_not_injective_le_choose (ι := Fin m) (α := X)
  rw [Law.pr_not, pr_unif_injective, Fintype.card_fin] at birthday
  have fewer : (m.choose 2 / Fintype.card X : ℝ) ≤ q.choose 2 / Fintype.card X :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose 2 h)) (by positivity)
  rw [mul_one_div]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by rw [one_div, inv_mul_eq_div]; linarith)

omit [DecidableEq X] in
/-- **The switching lemma:** a random function and a random permutation look alike up to the birthday bound. -/
theorem queryIndist_switching [Nonempty X] (q : ℕ) :
    QueryIndist q (q.choose 2 / Fintype.card X) (randomOracle X X) (law fun π : Equiv.Perm X => ⇑π) := by
  classical
  refine .of_agrees (by positivity) fun τ short O hO h => ?_
  obtain ⟨σ, rfl⟩ := mem_support_law.1 hO
  have ideal := pr_perm_extends (T := τ.toFinset) fun p hp => h p (List.mem_toFinset.1 hp)
  simp only [List.mem_toFinset] at ideal
  rw [pr_agrees_randomOracle h, pr_law]
  exact (congrArg _ ideal).trans_le (switching_ratio (τ.toFinset_card_le.trans short))

end Cryptography
