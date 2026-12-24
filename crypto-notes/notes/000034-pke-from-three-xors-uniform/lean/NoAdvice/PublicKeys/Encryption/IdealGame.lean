import NoAdvice.PublicKeys.Games

/-! # Chosen ciphertexts under a uniform session key

A ciphertext consists of a capsule, the masked message, and its tag under an affine hash function. Suppose that the
session key of the challenge is uniform. Then the mask hides the message, and a query with the challenge's capsule is
rejected unless it guesses a tag. This holds for any attacker that makes few queries. -/

noncomputable section
namespace NoAdvice.Encryption
open Pke Unif
open Complexity (OracleAlgorithm)

variable {B t J : ℕ}

/-- A session key: a mask for t bits, and a hash function with tags of J bits. -/
abbrev _root_.NoAdvice.SessionKey (t J : ℕ) : Type := V t × HashKey (V t) (Fin J)

/-- The masked message and the tag of a ciphertext. -/
def contents (q : V (B + (t + J))) : V t × V J := (Pke.left (Pke.right q), Pke.right (Pke.right q))
def ciphertext (c : V B) (u : V t × V J) : V (B + (t + J)) := Fin.append c (Fin.append u.1 u.2)

/-- The encryption of m with the capsule c and its session key K. -/
def wrap (c : V B) (K : SessionKey t J) (m : V t) : V (B + (t + J)) := ciphertext c (m + K.1, affineHash K.2 (m + K.1))

/-- Decryption, given the session key K of the capsule. It rejects if the tag is wrong. -/
def unwrap (K : SessionKey t J) (q : V (B + (t + J))) : Option (V t) :=
  if affineHash K.2 (contents q).1 = (contents q).2 then some ((contents q).1 + K.1) else none

section Questions
variable {X Q R Y : Type} (M : OracleAlgorithm X Q R Y) {O O' : Q → R} {x : X} {T : ℕ}

/-- Question number i. -/
def asked (O : Q → R) (x : X) (i : ℕ) : Q := M.query x (M.answers O x i)

/-- An algorithm does not notice a change of the oracle at questions that it does not ask. -/
theorem run_congr (few : M.rounds x ≤ T) (same : ∀ i : Fin T, O' (asked M O x i) = O (asked M O x i)) :
    M.run O' x = M.run O x := by
  have answers (k : ℕ) (le : k ≤ T) : M.answers O' x k = M.answers O x k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [OracleAlgorithm.answers, ih (by omega)]
      exact congrArg (fun y => _ ++ [y]) (same ⟨k, le⟩)
  exact congrArg _ (answers _ few)

end Questions

/-- **With a uniform session key for the capsule c, the challenge bit hardly matters** (Proposition 20.5(b)). -/
theorem ideal_game {X S : Type} (A : Attacker X (V (B + (t + J))) (V t) S) {T : ℕ} {seen : X}
    (early : A.choose.rounds seen ≤ T) (late : ∀ y, A.guess.rounds y ≤ T) (κ : V B → SessionKey t J) (c : V B) :
    Close (4 * T * (1 / 2 ^ J))
      (law fun K => A.Accepts seen (fun q => unwrap (if Pke.left q = c then K else κ (Pke.left q)) q) (wrap c K) 0)
      (law fun K =>
        A.Accepts seen (fun q => unwrap (if Pke.left q = c then K else κ (Pke.left q)) q) (wrap c K) 1) := by
  -- The blind game rejects every query with the capsule c, and its masked message is uniform.
  obtain ⟨O, hO⟩ : ∃ O : V (B + (t + J)) → Option (V t),
    ∀ q, O q = if Pke.left q = c then none else unwrap (κ (Pke.left q)) q := ⟨_, fun _ => rfl⟩
  let after (u : V t × V J) := ((A.choose.run O seen).2, ciphertext c u)
  suffices near : ∀ b, Close (T * (1 / 2 ^ J) + T * (1 / 2 ^ J))
      (law fun K => A.Accepts seen (fun q => unwrap (if Pke.left q = c then K else κ (Pke.left q)) q) (wrap c K) b)
      (law fun K : SessionKey t J => A.guess.run O (after (K.1, affineHash K.2 K.1)) = 1) from
    ((near 0).trans (near 1).symm).mono (le_of_eq (by ring))
  intro b
  obtain ⟨m, hm⟩ : ∃ m, (A.choose.run O seen).1 b = m := ⟨_, rfl⟩
  rw [← law_comp_fst fun _ => law_add_left m, law_prod, law_prod]
  refine Close.bind _ fun x => ?_
  -- The games differ only if an early query guesses a tag, or a late one forges a tag.
  have guess := (unif (HashKey (V t) (Fin J))).pr_exists_le_card_mul_const fun i : Fin T =>
    pr_affineHash_eq (contents (asked A.choose O seen i)).1 (contents (asked A.choose O seen i)).2
  have forge := (unif (HashKey (V t) (Fin J))).pr_exists_le_card_mul_const fun i : Fin T =>
    pr_affineHash_forged x fun τ => contents (asked A.guess O (after (x, τ)) i)
  simp only [Fintype.card_fin] at guess forge
  refine (Close.of_bad (unif _) fun h good => congrArg Law.pure ?_).mono
    ((Law.pr_or_le ..).trans (add_le_add guess forge))
  simp only [not_or, not_exists] at good
  have rejects (q) (wrong : Pke.left q = c → affineHash h (contents q).1 ≠ (contents q).2) :
      unwrap (if Pke.left q = c then (m + x, h) else κ (Pke.left q)) q = O q := by
    rw [hO]
    split_ifs with eq
    exacts [ite_eq_right (wrong eq), rfl]
  have challenge : wrap c (m + x, h) m = ciphertext c (x, affineHash h x) := by
    simp only [wrap, LinearBits.add_add_cancel_left]
  dsimp only [Attacker.Accepts]
  rw [run_congr A.choose (O := O) (O' := fun q => unwrap (if Pke.left q = c then (m + x, h) else κ (Pke.left q)) q)
    early fun i => rejects _ fun _ => good.1 i, hm, challenge]
  refine congrArg (· = (1 : F2)) (run_congr A.guess (O := O) (x := after _) (late _) fun i => ?_)
  have honest := good.2 i
  generalize asked A.guess O (after _) i = q at honest
  by_cases same : q = ciphertext c (x, affineHash h x)
  · rw [ite_eq_left same, hO, ite_eq_left (by rw [same, ciphertext, left_append])]
  refine (ite_eq_right same).trans (rejects q fun capsule tag => honest ⟨fun body => same ?_, tag⟩)
  rw [← capsule, ← body, tag]
  exact Fin.append_castAdd_natAdd.symm.trans (congrArg _ Fin.append_castAdd_natAdd.symm)

/-- A reduction that can encrypt and decrypt can play the game with the attacker. -/
theorem pdec_accepts {α : Type} {e : α → Unif.Tree} {X C M S : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (C a)]
    [∀ a, DecidableEq (C a)] [∀ a, Coded (M a)] [∀ a, Coded (S a)] {A : ∀ a, Attacker (X a) (C a) (M a) (S a)}
    (first : RunsWithOracle e fun a => (A a).choose) (second : RunsWithOracle e fun a => (A a).guess)
    (short : Bounded e M) (x : ∀ a, X a) (O : ∀ a, C a → Option (M a)) (ct : ∀ a, M a → C a) (b : F2)
    (hx : PTime e x) (hO : PTime (ext e C) fun p => O p.1 p.2) (hct : PTime (ext e M) fun p => ct p.1 p.2) :
    PDec e fun a => (A a).Accepts (x a) (O a) (ct a) b := by
  obtain ⟨chosen, time, eq⟩ : ∃ chosen : ∀ a, (F2 → M a) × S a, PTime e chosen ∧
    ∀ a, (A a).choose.run (O a) (x a) = chosen a := ⟨_, first.run short.option hO hx, fun _ => rfl⟩
  simp only [Attacker.Accepts, eq]
  exact .eq (second.run (O := fun a q => if q = ct a ((chosen a).1 b) then none else O a q) short.option (by ptime)
    (by ptime)) (.const _)

end NoAdvice.Encryption
