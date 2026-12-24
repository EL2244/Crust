import PermutablePRP.Trapdoor.Strings
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.OneWay.Existence
import Shared.Cryptography.Pseudorandom.OracleCircuits
import Shared.Cryptography.Pseudorandom.Permutations

/-!
# Checks on the definitions

A cipher on two points hides everything, and a cipher whose permutation ignores the key hides nothing. The conclusions of the
two main theorems are not to be had for free: neither a permutable PRP nor a trapdoor permutation in our sense can exist without
one-way functions.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

variable {lam n N S : ℕ} {ε : ℝ}

/-- If every key gives the same permutation, then anyone who can run a permuted key sees whether `Γ` was applied. -/
theorem Cipher.Hides.one_le {P : Cipher lam N} {side : Side} {Γ π : Perm (Fin N)} (h : P.Hides side Γ S ε) (correct : P.Correct)
    (same : ∀ k, P.perm k = π) (moves : Γ ≠ 1)
    (run : ∀ x, HasCirc (fun key : Str (P.keyLength #Γ.support) => P.eval (List.ofFn key) x) S) : 1 ≤ ε := by
  obtain ⟨x, j, differ⟩ : ∃ x j, bit j (permuted side Γ false π x) ≠ bit j (permuted side Γ true π x) := by
    by_contra! alike
    have : permuted side Γ true π = π := Equiv.ext fun x => (Faithful.inj (funext (alike x))).symm
    cases side <;> simp [permuted, moves] at this
  have bound := h _ ((IsProj.id.bit j).comp_circ (run x))
  simp only [permutedKey, Law.pr_eq, ex_law, (correct side _ Γ _).1, same, Law.ex_const] at bound
  generalize bit j (permuted side Γ false π x) = a, bit j (permuted side Γ true π x) = b at differ bound
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> simp_all

/-- A cipher on two points. The one bit of the key says whether they are exchanged, and `Γ` is applied by flipping it. -/
def twoPoints : Cipher 1 2 where
  perm k := if k 0 = 1 then swap 0 1 else 1
  keyLength _ := 1
  permute _ k Γ c := if c = true ∧ Γ ≠ 1 then k + 1 else k
  eval key := if key = [1] then swap 0 1 else id
  evalInv key := if key = [1] then swap 0 1 else id

/-- It is correct, and it hides every `Γ` perfectly. -/
theorem twoPoints_hides : twoPoints.Correct ∧ ∀ side Γ, twoPoints.Hides side Γ S 0 := by
  refine ⟨fun side => by cases side <;> decide, fun side Γ => Indist.of_eq ?_⟩
  by_cases h : Γ = 1
  · simp [Cipher.permutedKey, twoPoints, h]
  · simpa [Cipher.permutedKey, twoPoints, h] using law_id.trans (law_add_right (1 : Str 1)).symm

/-- A circuit sees a number below `2 ^ n` as exactly its `n` digits. -/
theorem isRenaming_binEquiv (n : ℕ) : IsRenaming (binEquiv n) := by
  have width : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n one_lt_two
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, ⟨⟩⟩
    exact .inl ⟨i.cast width.symm, funext fun x => (binDigit_eq_cast x i).symm⟩
  · intro (i : Fin _)
    exact .inl ⟨⟨i.cast width, ()⟩, funext fun x => (congrFun (bin_num x) (i.cast width)).symm.trans (binDigit_eq_cast (num x) i)⟩
  · change len (Str n) = Nat.card (Fin (Nat.clog 2 (2 ^ n)))
    simp [width]

/-- The converse of Theorem 1.1. By the switching lemma, the cipher on `n` bits is a pseudorandom function. -/
theorem PermutablePRPExists.oneWayFunctionExists (h : PermutablePRPExists Polynomially) : OneWayFunctionExists Polynomially := by
  obtain ⟨P, efficient, -, secure⟩ := h
  have strong := Trapdoor.on_blocks (L := Polynomially) secure (by monotonic)
  have tiny : Polynomially fun n _ ε => 1 / 2 ^ n ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
  suffices function : PRFExists Polynomially from function.generatorExists.oneWayFunctionExists
  refine ⟨fun n k => (P n (2 ^ n)).onStrings k, Trapdoor.efficient_onStrings efficient, ?_⟩
  refine Polynomially.of_reduces (Polynomially.and strong tiny)
    (.of_polynomial_loss (fun _ S => S) (fun _ S => 1 + S ^ 2) (.of_forall fun n S ε _ ⟨strong, tiny⟩ => ?_) (by ptime))
  have switching := (queryIndist_switching (X := Str n) S).oracleIndist
  refine (OracleIndist.trans (strong.rename (isRenaming_binEquiv n)).prp switching.symm).mono le_rfl ?_
  have pairs : (S.choose 2 : ℝ) ≤ S ^ 2 := mod_cast Nat.choose_le_pow S 2
  rw [show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp, div_eq_mul_one_div]
  push_cast
  linarith [mul_le_mul pairs tiny (by positivity) (by positivity)]

/-- Adaptive one-wayness includes the one-wayness of the shared library. -/
theorem TrapdoorPermutation.AdaptivelyOneWay.oneWayFamily {PK SK : Type} [Bits PK] {T : TrapdoorPermutation n PK SK}
    (h : T.AdaptivelyOneWay S ε) (correct : T.Correct) : OneWayFamily (T.gen.map Prod.fst) T.apply S ε := by
  refine fun A small => le_of_eq_of_le (T.gen.ex_congr_support fun k generated => ?_) (h _ small.hasOracleCirc)
  have inverse := correct k generated
  let π : Perm (Str n) := ⟨T.apply k.1, T.invert k.2, fun _ => (inverse _ _).1 rfl, fun _ => (inverse _ _).2 rfl⟩
  conv_rhs => rw [← law_bijective π.bijective]
  exact (unif (Str n)).pr_congr fun x => (inverse _ _).trans eq_comm

/-- It asks for more. If the inverse commutes with adding a fixed string, then one query to the oracle gives the preimage. -/
theorem TrapdoorPermutation.AdaptivelyOneWay.one_le {PK SK : Type} [Bits PK] {T : TrapdoorPermutation n PK SK} {d : Str n}
    (h : T.AdaptivelyOneWay (3 * n + 1) ε) (nonzero : d ≠ 0) (shift : ∀ sk y, T.invert sk (y + d) + d = T.invert sk y) :
    1 ≤ ε := by
  have question : HasCirc (fun p : PK × Str n => p.2 + d) n :=
    ((IsProj.id.snd.hasCirc (s := 0)).add ((IsProj.const d).hasCirc (s := 0))).mono (by simp)
  have content : IsProj fun answer : Option (Str n) => answer.getD 0 :=
    fun j => .inl ⟨.inr j, funext fun answer => by cases answer <;> rfl⟩
  have output : HasCirc (fun answer : Option (Str n) => answer.getD 0 + d) n :=
    ((content.hasCirc (s := 0)).add ((IsProj.const d).hasCirc (s := 0))).mono (by simp)
  have bound := h _ ((output.hasOracleCirc.comp (HasOracleCirc.query.comp question.hasOracleCirc)).mono (by simp; omega))
  simpa [oracle, nonzero, shift, Law.pr_eq] using bound

theorem TrapdoorPermutationExists.oneWayFunctionExists (h : TrapdoorPermutationExists Polynomially) :
    OneWayFunctionExists Polynomially := by
  obtain ⟨p, s, T, efficient, correct, secure⟩ := h
  have keys : Samplable fun n => (T n).gen.map Prod.fst := by efficient [efficient.gen.call]
  have length := keys.length
  exact .of_family keys efficient.apply (Polynomially.imp secure (.of_forall fun n _ _ h => h.oneWayFamily (correct n)))

end PermutablePRP
