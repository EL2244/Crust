import AnyHardCode.Basic.Circuits
import AnyHardCode.Definitions.Advice
import AnyHardCode.Protocol.Lengths
import Shared.Cryptography.Ideal.Protocols

/-! # Without a bound on size, every code is solved and every protocol is broken -/

noncomputable section
namespace AnyHardCode.Examples
open Complexity Cryptography

/-- A table of masks solves any code. -/
theorem not_hard_of_table {F : Type} [Field F] {n : ℕ} [Fintype F] [Bits F] [Faithful F] (x : Mat F n) :
    ¬Hard x (Fintype.card (Mat F n) * (3 * len (Mat F n)) : ℕ) := fun hard => by
  classical
  have solves : Solves x fun x' => .pure (Classical.epsilon (Unmasks x x')) := fun x' copy =>
    le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1) (ite_eq_left (Classical.epsilon_spec copy)).ge
  refine (hard _ _ ⟨0, Nat.zero_le _, _, (HasCirc.table _).comp_proj IsProj.id.fst, fun _ => (law_const _).symm⟩ solves).ne ?_
  congr 2
  omega

/-- Some function of the messages guesses Bob's bit. -/
theorem exists_guess (P : BitAgreement) :
    ∃ g : List Word → F2, 1 / 2 - 2 * P.error ≤ Eve.advantage (fun t => .pure (g t)) P := by
  obtain ⟨g, wins⟩ := P.exists_eavesdropper
  refine ⟨g, le_sub_iff_add_le.2 ?_⟩
  have either : (P.secretA.ex fun a => P.secretB.pr fun b => g (P.transcript a b) = P.keyA a (P.transcript a b)) ≤
      (P.secretA.ex fun a => P.secretB.pr fun b => g (P.transcript a b) = P.keyB b (P.transcript a b)) + P.error := by
    rw [Protocol.error, ← Law.ex_add]
    exact Law.ex_mono _ fun a => Law.pr_le_add _ fun b right => (em _).imp_left right.trans
  exact le_trans (by linarith) (le_of_eq (rfl : (P.secretA.ex fun a => P.secretB.pr fun b =>
    g (P.transcript a b) = P.keyB b (P.transcript a b)) = _))

/-- A function of `m` bits computes any function of the transcripts that fit in `m` bits. -/
theorem exists_ofFun (g : List Word → F2) (m : ℕ) :
    ∃ D : Str m × Str 0 → F2, ∀ t, codeLength t ≤ m → Eve.ofFun D t = .pure (g t) := by
  have injective : Function.Injective fun t : {t : List Word // codeLength t ≤ m} => firstBits m (encode t.1) := by
    intro t u same
    have := (ofFn_firstBits _ m t.2).symm.trans ((congrArg (fun v : Str m => List.ofFn fun i => decide (v i = 1)) same).trans
      (ofFn_firstBits _ m u.2))
    exact Subtype.ext (enc_injective (Tree.word_append_inj this).1)
  refine ⟨fun p => Function.extend (fun t : {t : List Word // codeLength t ≤ m} => firstBits m (encode t.1)) (fun t => g t.1)
    (fun _ => 0) p.1, fun t short => ?_⟩
  exact (law_const _).trans (congrArg Law.pure (injective.extend_apply _ _ ⟨t, short⟩))

/-- So every protocol with a small error is broken by a circuit that holds a table of the transcripts. -/
theorem broken_by_table {P : BitAgreement} {L : ℕ} (short : SendsAtMost P L) (error : P.error < 1 / 4) :
    Broken P (2 ^ L * (L + 2)) (1 / 2 - 2 * P.error) := by
  obtain ⟨g, wins⟩ := exists_guess P
  obtain ⟨D, reads⟩ := exists_ofFun g L
  refine ⟨Nat.mul_pos (by positivity) (by omega), by linarith, .ofFun D,
    ⟨L, _, ⟨0, Nat.zero_le _, D, ?_, fun _ => rfl⟩, fun _ => rfl⟩,
    wins.trans_eq (congrArg (· - _) (Law.ex_congr_support _ fun a ha => Law.ex_congr_support _ fun b hb => ?_))⟩
  · simpa using HasCirc.table D
  · rw [reads _ (mod_cast short a ha b hb)]

/-- And one function breaks all the strings of a given length, so the premise of Theorem 11.2(a) can hold. -/
theorem all_strings_broken {P : Word → BitAgreement} (uniform : IsUniform P) (ℓ : ℕ) {S : ℕ} (large : 7 ≤ S) :
    ∃ (m : ℕ) (D : Str m × Str 0 → F2), ∀ z : Word, z.length = ℓ → ¬SecureAgainst P S z (.ofFun D) := by
  obtain ⟨c, short⟩ := uniform.short
  choose g wins using fun z => exists_guess (P z)
  obtain ⟨D, reads⟩ := exists_ofFun (fun t => g (t.headD []) t.tail) (4 * ℓ + 2 + (4 * ℓ + 2) ^ c)
  refine ⟨_, D, fun z length ⟨error, secure⟩ => ?_⟩
  have string : codeLength z ≤ 4 * ℓ + 1 := by
    grw [codeLength_eq, size_enc_list_le (l := z) (k := 3) fun b _ => by cases b <;> decide]
    omega
  have same : Eve.advantage (fun t => Eve.ofFun D (z :: t)) (P z) = Eve.advantage (fun t => .pure (g z t)) (P z) := by
    refine congrArg (· - _) (Law.ex_congr_support _ fun a ha => Law.ex_congr_support _ fun b hb => ?_)
    have : codeLength ((P z).transcript a b) ≤ (codeLength z + 1) ^ c := mod_cast short z a ha b hb
    have : (codeLength z + 1) ^ c ≤ (4 * ℓ + 2) ^ c := Nat.pow_le_pow_left (by omega) c
    exact congrArg (Law.pr · _) (reads _ (by rw [Length.cons]; omega))
  have : (1 : ℝ) / S ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (mod_cast large)
  linarith [wins z]

end AnyHardCode.Examples
