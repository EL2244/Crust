import NoAdvice.PublicKeys.Obfuscation.PublicString
import Shared.Complexity.Definitions.Netlist
import Shared.Complexity.Definitions.Oracle

/-! # The two games, with their coins written out

These are the conclusions of `Definitions` in the language of the proofs: every experiment is a function of uniform
coins, and polynomial time is `PTime`. The folder `Translation` leads back to the statements. -/

noncomputable section
namespace NoAdvice
open Pke Pke.Keys Unif Filter
open Complexity (OracleAlgorithm)

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

/-! ## Algorithms with an oracle -/
section Oracle
variable {X Q R Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)] [∀ a, Coded (Y a)]
  {M : ∀ a, OracleAlgorithm (X a) (Q a) (R a) (Y a)} {O : ∀ a, Q a → R a} {x : ∀ a, X a}

variable (e M) in
/-- The number of questions, the next question and the output are computed in polynomial time. -/
structure RunsWithOracle : Prop where
  rounds : PTime (ext e X) fun p => (M p.1).rounds p.2
  query : PTime (ext e fun a => X a × List (R a)) fun p => (M p.1).query p.2.1 p.2.2
  output : PTime (ext e fun a => X a × List (R a)) fun p => (M p.1).output p.2.1 p.2.2

theorem RunsWithOracle.pull (h : RunsWithOracle e M) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    RunsWithOracle e' fun a => M (φ a) :=
  ⟨ptime_along h.rounds φ hφ, ptime_along h.query φ hφ, ptime_along h.output φ hφ⟩

/-- A reduction can run the algorithm, if it can compute the oracle and the answers are short. -/
theorem RunsWithOracle.run (h : RunsWithOracle e M) (short : Bounded e R) (hO : PTime (ext e Q) fun p => O p.1 p.2)
    (hx : PTime e x) : PTime e fun a => (M a).run (O a) (x a) := by
  obtain ⟨c, hc, each⟩ := (show PTime (ext e R) fun p => [p.2] by ptime).size.exists_forall_le short
  have rounds : PTime e fun a => (M a).rounds (x a) := h.rounds.subst (f := fun a => (M a).rounds) hx
  have query := h.query
  have size (a) (i : ℕ) : (enc ((M a).answers (O a) (x a) i)).size ≤ 1 + i * c a := by
    induction i with
    | zero => exact Nat.le_add_right ..
    | succ i ih =>
      have : (enc [O a ((M a).query (x a) ((M a).answers (O a) (x a) i))]).size ≤ c a := each ⟨a, _⟩
      have := size_enc_append ((M a).answers (O a) (x a) i) [O a ((M a).query (x a) ((M a).answers (O a) (x a) i))]
      rw [OracleAlgorithm.answers, Nat.succ_mul]
      omega
  have answers := PTime.recurrence_of_small (σ := fun a => (M a).answers (O a) (x a))
    (f := fun a _ l => l ++ [O a ((M a).query (x a) l)]) (fun _ _ _ => rfl) rounds .nil (by ptime)
    ((PBound.const 1).add (rounds.pbound.mul hc)) fun a i le => (size a i).trans (by gcongr)
  exact h.output.subst (f := fun a p => (M a).output p.1 p.2) (hx.pair answers)

end Oracle

/-! ## Encryption -/
namespace Encryption

/-- The two stages of an attacker that starts from an input in X and keeps a state in S. -/
structure Attacker (X C M S : Type) : Type where
  choose : OracleAlgorithm X C (Option M) ((F2 → M) × S)
  guess : OracleAlgorithm (S × C) C (Option M) F2

/-- The attacker accepts in the chosen-ciphertext game, if decryption is O and the encryption of m is `ct m`. -/
def Attacker.Accepts {X C M S : Type} [DecidableEq C] (A : Attacker X C M S) (x : X) (O : C → Option M) (ct : M → C)
    (b : F2) : Prop :=
  let chosen := A.choose.run O x
  A.guess.run (fun q => if q = ct (chosen.1 b) then none else O q) (chosen.2, ct (chosen.1 b)) = 1

/-- Encryption of t bits, with r coins, into c bits. The secret key is the s coins that give the public key. -/
structure Scheme (t s p r c : ℕ) : Type where
  key : V s → V p
  encrypt : (V p × V t) × V r → V c
  decrypt : V s × V c → Option (V t)

section
variable {t s p r c T : ℕ} (F : Scheme t s p r c)

/-- The secret key ρ decrypts some honest ciphertext wrongly. -/
def Scheme.Errs (ρ : V s) : Prop := ∃ m r, F.decrypt (ρ, F.encrypt ((F.key ρ, m), r)) ≠ some m

/-- The probability that an attacker with T coins accepts, if the challenge bit is b. -/
def Scheme.game (A : Attacker (V T × V p) (V c) (V t) (V T)) (b : F2) : ℝ :=
  (unif (V T × V s × V r)).pr fun ω =>
    A.Accepts (ω.1, F.key ω.2.1) (fun q => F.decrypt (ω.2.1, q)) (fun m => F.encrypt ((F.key ω.2.1, m), ω.2.2)) b
end

/-- The scheme runs in polynomial time. -/
structure Scheme.Runs {t s p r c : α → ℕ} (e : α → Unif.Tree) (F : ∀ a, Scheme (t a) (s a) (p a) (r a) (c a)) :
    Prop where
  secret : PTime e s
  coins : PTime e r
  key : PTime (ext e fun a => V (s a)) fun x => (F x.1).key x.2
  encrypt : PTime (ext e fun a => (V (p a) × V (t a)) × V (r a)) fun x => (F x.1).encrypt x.2
  decrypt : PTime (ext e fun a => V (s a) × V (c a)) fun x => (F x.1).decrypt x.2

end Encryption

/-- The working form of `SecureEncryptionExists`. -/
def EncryptionExists (T : ℕ → ℕ → ℕ) : Prop :=
  ∃ (s p r c : ℕ → ℕ) (F : ∀ t, Encryption.Scheme t (s t) (p t) (r t) (c t)), Encryption.Scheme.Runs enc F ∧
    ∀ j, (∀ᶠ t in atTop, (unif _).pr (F t).Errs ≤ 1 / T j t) ∧
      ∀ A : ∀ t, Encryption.Attacker (V (T j t) × V (p t)) (V (c t)) (V t) (V (T j t)),
        (RunsWithOracle enc fun t => (A t).choose) → (RunsWithOracle enc fun t => (A t).guess) →
        ∀ᶠ t in atTop, |(F t).game (A t) 0 - (F t).game (A t) 1| ≤ 1 / T j t

/-! ## Obfuscation -/

/-- The probability that an attacker with T coins chooses two descriptions of one function, and accepts the obfuscation
of number i. -/
def obfuscationGame {l s r b T : ℕ} (O : Obf l s r b) (choose : V T → F2 → Desc l s) (guess : V T × V b → F2) (i : F2) :
    ℝ :=
  (unif (V T × V r)).pr fun ω =>
    SameFunction l s (choose ω.1 0) (choose ω.1 1) ∧ guess (ω.1, O.obf (choose ω.1 i, ω.2)) = 1

/-- The working form of `SecureObfuscatorExists`, for the descriptions of circuits that Three XORs uses. -/
def ObfuscatorExists (Given : ℕ × ℕ → Type) [∀ a, Coded (Given a)] (inputs T : ℕ → ℕ → ℕ) : Prop :=
  ∃ (r b : ℕ × ℕ → ℕ) (O : ∀ a : ℕ × ℕ, Obf a.1 a.2 (r a) (b a)), RunsObf enc O ∧
    (∀ᶠ t in atTop, ∀ l, (unif _).pr (ErrsWith (O (l, t))) ≤ 1 / 2 ^ t) ∧
    ∀ i j (choose : ∀ a : ℕ × ℕ, Given a × V (T j a.2) → F2 → Desc a.1 a.2)
      (guess : ∀ a : ℕ × ℕ, (Given a × V (T j a.2)) × V (b a) → F2),
      (PTime (ext enc fun a : ℕ × ℕ => Given a × V (T j a.2)) fun x => choose x.1 x.2) →
      (PTime (ext enc fun a : ℕ × ℕ => (Given a × V (T j a.2)) × V (b a)) fun x => guess x.1 x.2) →
      ∀ᶠ t in atTop, ∀ l ≤ inputs i t, ∀ given,
        let game := obfuscationGame (O (l, t)) (fun coins => choose (l, t) (given, coins))
          fun x => guess (l, t) ((given, x.1), x.2)
        |game 0 - game 1| ≤ 1 / T j t

/-! ## Listing all circuits -/

/-- The circuits of the statements, with l inputs, t gates and t outputs. -/
abbrev Wiring (a : ℕ × ℕ) : Type := Complexity.Gates (Fin a.1) (Fin a.2) a.2

theorem wiring_injective {l t : ℕ} :
    Function.Injective fun C : Complexity.Gates (Fin l) (Fin t) t => (C.op, C.left, C.right, C.out) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

instance {l t : ℕ} : Coded (Complexity.Gates (Fin l) (Fin t) t) := .comap _ wiring_injective
instance {l t : ℕ} : Finite (Complexity.Gates (Fin l) (Fin t) t) := .of_injective _ wiring_injective

/-- In time 2^O(t²), all circuits with t gates and at most t inputs can be listed. -/
theorem listed_wiring {a : α → ℕ × ℕ} (ha : PTime e a) (few : ∀ x, (a x).1 ≤ (a x).2)
    (time : PBound e fun x => 2 ^ (a x).2 ^ 2) : Listed e fun x => Wiring (a x) := by
  have gates : Listed e fun x => Fin (a x).2 := .fin ha.snd
  have wires : Listed e fun x => Fin (a x).2 → Fin (a x).1 ⊕ F2 ⊕ Fin (a x).2 := by
    refine .pi gates (((Listed.fin ha.fst).sum ((Listed.const F2).sum gates)).pull _ ptree_ext)
      ((time.two_pow_of_le_mul 4 (m := fun x => ((a x).1 + (2 + (a x).2)) * (a x).2) fun x => ?_).of_le fun x => ?_)
    · have := few x
      rcases (a x).2.eq_zero_or_pos with zero | pos
      · simp [zero]
      · nlinarith
    · rw [pow_mul]
      simpa [Nat.card_eq_fintype_card] using Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have ops : Listed e fun x => Fin (a x).2 → F2 → F2 → F2 :=
    .words ha.snd (time.two_pow_of_le fun x => Nat.le_self_pow two_ne_zero _)
  exact .of_range (φ := fun _ C => (C.op, C.left, C.right, C.out)) (fun _ _ => rfl)
    (ops.prod (wires.prod (wires.prod wires))) fun _ p =>
      iff_of_true (mem_allOf p) ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, rfl⟩

end NoAdvice
