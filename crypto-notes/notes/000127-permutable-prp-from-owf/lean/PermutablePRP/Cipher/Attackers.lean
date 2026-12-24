import PermutablePRP.Background.Digits
import PermutablePRP.QuantumDefinitions
import PermutablePRP.Tests
import Shared.Complexity.Classes.OracleCalculus
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-! # What the proof needs of an attacker that queries a permutation in both directions -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv

/-- `D π` is the probability that an attacker of size `S` accepts the oracle for `π`. What we use is that, whenever a circuit
answers its queries with the help of a second oracle, that oracle can be sampled lazily at a cost of degree `k`. -/
structure Tests.AttacksCipher (C : Tests) (k : ℕ) {N : ℕ} (D : Perm (Fin N) → ℝ) (S : ℕ) : Prop where
  between (π : Perm (Fin N)) : 0 ≤ D π ∧ D π ≤ 1
  lazy {Q R : Type} [Bits Q] [Finite Q] [Faithful Q] [Bits R] {π : (Q → R) → Perm (Fin N)} {c z : ℕ} :
    HasOracleCirc (fun O => cipherOracle (π O)) c → S + c + 2 * Nat.clog 2 N + len Q + len R + 3 ≤ z →
      C.PlaysLazily (fun O => D (π O)) (z ^ k) (z ^ k)

/-- A circuit for the oracle on strings is a circuit for the oracle on numbers. -/
private theorem hasOracleCirc_bothWays {Q R : Type} [Bits Q] [Bits R] {N c : ℕ} {π : (Q → R) → Perm (Fin N)}
    (h : HasOracleCirc (fun O => cipherOracle (π O)) c) : HasOracleCirc (fun O => bothWays (π O)) c := by
  have digits (x : Fin N) : bin (Nat.clog 2 N) x = fun i => bit (α := Fin N) i x := funext fun i => binDigit_eq_cast x i
  let write (q : Bool × Fin N) : Str (Nat.clog 2 N + 1) := Fin.cons (if q.1 then 1 else 0) (bin _ q.2)
  have wires : IsProj write := by
    rintro ⟨i, ⟨⟩⟩
    refine Fin.cases (.inl ⟨.inl (), rfl⟩) (fun i => .inl ⟨.inr i, funext fun q => ?_⟩) i
    exact (congrFun (digits q.2) i).symm
  have answer (σ : Perm (Fin N)) (q : Bool × Fin N) : cipherOracle σ (write q) = bin _ (bothWays σ q).val := by
    rcases q with ⟨_ | _, x⟩ <;> simp [cipherOracle, write, num_bin (x.2.trans_le (Nat.le_pow_clog one_lt_two N))]
  refine (h.comp_proj wires).of_readsOff fun i => ⟨_, .inl ⟨⟨i, ()⟩, rfl⟩, fun O q => ?_⟩
  dsimp only
  rw [answer, digits]
  rfl

/-- A Boolean circuit with oracle gates is such an attacker. -/
theorem Tests.AttacksCipher.of_circuit {N S : ℕ} {D : (Bool × Fin N → Fin N) → F2}
    (circuit : HasOracleCirc (fun O (_ : Unit) => D O) S) :
    Tests.classical.AttacksCipher 7 (fun π => if D (bothWays π) = 1 then 1 else 0) S where
  between π := by split_ifs <;> norm_num
  lazy {Q R} _ _ _ _ {π c z} answers large := by
    obtain ⟨t, few, B, small, plays⟩ := ((circuit.comp_oracle (hasOracleCirc_bothWays answers)).mono
      (Nat.mul_le_mul (by omega : S ≤ z) (by omega : c + 1 ≤ z))).exists_lazy
    have pos : 0 < z := by omega
    have size : lazySize (len Q) (len R) (z * z) ≤ z ^ 7 :=
      calc _ = (z * z + 1) * (z * z * (1 + 2 * len Q + 3 * len R)) := by unfold lazySize; ring
        _ ≤ z * z * z * (z * z * (z * z)) := by
          have := Nat.mul_le_mul_left z (by omega : 3 ≤ z)
          have := Nat.mul_le_mul_left (z * z) (by omega : 3 ≤ z)
          exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
        _ = z ^ 7 := by ring
    refine ⟨t, few.trans ((sq z).ge.trans (Nat.pow_le_pow_right pos (by omega))), _, ⟨fun r => B ((), r) (), ?_, rfl⟩,
      fun μ => congrArg (Law.ex · fun v : Unit → F2 => if v () = 1 then 1 else 0) (plays μ ())⟩
    exact (IsProj.comp_circ (g := fun v : Unit → F2 => v ()) (by fun_prop) (small.comp_proj (by fun_prop))).mono size

theorem Tests.AttacksCipher.monotonic_advantage {C : Tests} {k : ℕ} {advantage : ∀ (_ N : ℕ), (Perm (Fin N) → ℝ) → ℝ} :
    Monotonic fun lam S ε => ∀ N ≤ 2 ^ S, ∀ D, C.AttacksCipher k D S → advantage lam N D ≤ ε :=
  fun _ _ _ _ _ h hS hε N hN D attacks => (h N (hN.trans (Nat.pow_le_pow_right two_pos hS)) D
    ⟨attacks.between, fun answers large => attacks.lazy answers (by omega)⟩).trans hε

/-! ## Answering the queries -/

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {N : α → ℕ}

/-- Algorithms for a permutation and for its inverse answer the oracle. -/
theorem otime_cipherOracle {π : ∀ a, Perm (Fin (N a))} {query : ∀ a, Str (Nat.clog 2 (N a) + 1)} (hN : BTime e N)
    (hquery : PTime e query)
    (forward : OTime (ext e fun a => Binary (Fin (N a))) (fun p => Binary.mk (π p.1 p.2.val).val) fun p => O p.1)
    (backward : OTime (ext e fun a => Binary (Fin (N a))) (fun p => Binary.mk ((π p.1).symm p.2.val).val) fun p => O p.1) :
    OTime e (fun a => cipherOracle (π a) (query a)) O := by
  have hn : PTime e fun a => Nat.clog 2 (N a) := BTime.clog (.const 2) hN
  have number : BTime e fun a => num (Fin.tail (query a)) := btime_num hn hquery.finTail
  -- The list of the points that the query names has one member, or none if the number is too large.
  let asked (a : α) : List (Binary (Fin (N a))) := if h : num (Fin.tail (query a)) < N a then [⟨_, h⟩] else []
  have point : PTime (sub e fun a => num (Fin.tail (query a)) < N a) fun p => (⟨_, p.2⟩ : Binary (Fin (N p.1))) :=
    PTree.pull number Subtype.val ptree_sub
  have listed : PTime e asked := .dite (.ltBinary number hN) (point.cons .nil) .nil
  let answer (a : α) (x : Binary (Fin (N a))) : Binary ℕ := if query a 0 = 1 then ⟨(π a x.val).val⟩ else ⟨((π a).symm x.val).val⟩
  have one : OTime (ext e fun a => Binary (Fin (N a))) (fun p => answer p.1 p.2) fun p => O p.1 :=
    (forward.pair backward).apply (γ := fun _ => Binary ℕ) fun p both => if query p.1 0 = 1 then both.1 else both.2
  have answers := OTime.map (O := O) (f := answer) listed one
  have first : BTime (ext e fun _ => List (Binary ℕ)) fun p => (p.2.headD ⟨0⟩).val :=
    PTime.headD (β := fun _ => Binary ℕ) PTime.var (.const _)
  refine (answers.apply (fun a l => bin (Nat.clog 2 (N a)) (l.headD ⟨0⟩).val) (ptime_bin hn.weaken first)).congr fun a => ?_
  by_cases inside : num (Fin.tail (query a)) < N a
  · by_cases direction : query a 0 = 1 <;> simp [cipherOracle, asked, answer, bothWays, inside, direction]
  · exact funext fun i => by simp [cipherOracle, asked, inside, bin, binDigit]

end PermutablePRP
