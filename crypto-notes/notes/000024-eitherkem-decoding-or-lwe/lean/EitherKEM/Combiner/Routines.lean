import EitherKEM.Combiner.Reduction
import EitherKEM.Programs.Routines
/-!
# The work of the two attackers

They run the other component once for each challenge, hash the shared keys of the challenges, and answer Eve's
decapsulation queries. The challenges are kept in tables, so the cost of an answer does not grow with their number.
-/
noncomputable section
namespace EitherKEM.Combiner
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (IsProj len)
variable {P : Params} {Coins PK CT Coins' PK' CT' Aux State : Type} {J h d τ ν : ℕ} [Wired State]

/-- A routine may take its argument from the wires of the state and of the input. -/
theorem _root_.EitherKEM.Routine.reading {I : QuantumInterface} {X Y Z : Type} [Wired X] [Wired Y] [Wired Z] {c : Cost}
    {g : I.Oracles → State → Y → Z} (routine : Routine I g c) {w : State × X → Y} (wired : IsProj w) :
    Routine I (fun O s x => g O s (w (s, x))) c := routine.comp_proj (w := fun s x => w (s, x)) wired

variable [Fintype PK] [Fintype CT] [Fintype PK'] [Fintype CT']

/-! ## Views on wires -/

instance : Wired (View P PK CT J) := .comap fun a => (a.pk, a.ζ, a.ct, a.key)

theorem len_view :
    len (View P PK CT J) = Fintype.card PK + (320 + (J * Fintype.card CT + J * P.keyLength)) :=
  (Complexity.len_comap _).trans (by simp)

theorem isProj_view {a : State → View P PK CT J} : IsProj a ↔
    (IsProj fun s => (a s).pk) ∧ (IsProj fun s => (a s).ζ) ∧
      (∀ c, IsProj fun s => (a s).ct c) ∧ ∀ c, IsProj fun s => (a s).key c := by
  show (IsProj fun s => ((a s).pk, (a s).ζ, (a s).ct, (a s).key)) ↔ _
  exact ⟨fun h => ⟨h.fst, h.snd.fst, isProj_at h.snd.snd.fst, isProj_at h.snd.snd.snd⟩,
    fun ⟨pk, ζ, ct, key⟩ => pk.prodMk (ζ.prodMk ((IsProj.pi ct).prodMk (.pi key)))⟩

theorem isProj_ofInput : IsProj (View.ofInput : _ → View P PK CT J) :=
  isProj_view.2 ⟨isProj_comp .id inl, isProj_comp .id fun i => inr (inl i),
    fun c => isProj_comp .id fun i => inr (inr (c, inl i)), fun c => isProj_comp .id fun i => inr (inr (c, inr i))⟩

/-! ## Before Eve starts -/

/-- One circuit starts a run. It says whether key generation succeeds, and computes the view and a stored string. With
that string, a second circuit decapsulates. -/
theorem circuits_for_run {K : Component P Coins PK CT} (costs : K.Costs τ ν) (ω : Secrets Coins J) :
    ∃ (Stored : Type) (_ : Fintype Stored) (start : P.Hash → Bool × View P PK CT J × Bits Stored)
      (decaps : P.Hash → Bits Stored × Bits CT → Bits Unit × Key P),
      Fintype.card Stored ≤ 2 ^ 50 ∧ HashCircuit (fun H (_ : Unit) => start H) (2 ^ 55 + J * τ) (2 ^ 30 + J * ν) ∧
      HashCircuit decaps τ ν ∧
      ∀ H, K.run ω H = bif (start H).1 then some ⟨(start H).2.1, fun q => decaps H ((start H).2.2, q)⟩ else none := by
  obtain ⟨Stored, _, store, decaps, short, generate, decapsulate, correct⟩ := costs.decaps ω.1
  have challenges := HashCircuit.pi fun c : Fin J => costs.encaps (ω.2 c)
  rw [Fintype.card_fin] at challenges
  have arrange : IsProj fun p : (Bool × Bits PK × Seed × Bits Stored) × (Fin J → Bits CT × Key P) =>
      (p.1.1, (⟨p.1.2.1, p.1.2.2.1, fun c => (p.2 c).1, fun c => (p.2 c).2⟩ : View P PK CT J), p.1.2.2.2) :=
    IsProj.id.fst.fst.prodMk <| .prodMk (isProj_view.2 ⟨IsProj.id.fst.snd.fst, IsProj.id.fst.snd.snd.fst,
      fun c => (isProj_at IsProj.id.snd c).fst, fun c => (isProj_at IsProj.id.snd c).snd⟩) IsProj.id.fst.snd.snd.snd
  have start := ((challenges.comp_proj IsProj.id.snd.fst).andThen (arrange.hasCirc (s := 0))).comp generate
  refine ⟨Stored, _, _, decaps, short, start, decapsulate, fun H => ?_⟩
  specialize correct H
  rw [Component.run]
  generalize K.keyPair H ω.1 = generated at correct
  cases generated with
  | none => rfl
  | some pk => exact congrArg (fun decaps => some (Run.mk _ decaps)) (funext fun q => (correct q rfl).symm)

namespace Hybrid
variable (S : Hybrid P Coins PK CT Coins' PK' CT' Aux)

/-- Keys and ciphertexts have at most 4 MB, and the final hash with `aux` takes 2^32 gates and one hash query. -/
structure IsSmall : Prop where
  sizes : Fintype.card PK + Fintype.card PK' ≤ 2 ^ 25 ∧ Fintype.card CT + Fintype.card CT' ≤ 2 ^ 25 ∧
    P.keyLength ≤ 2 ^ 10
  final : HashCircuit (fun H (p : Key P × Key P × Bits (PK ⊕ PK') × Bits (CT ⊕ CT')) =>
    S.final.read H (p.1, p.2.1, S.aux p.2.2.1 p.2.2.2)) (2 ^ 32) 1

variable {S}

/-- The shared keys that Eve is given. -/
theorem circuit_for_keys (small : S.IsSmall) (strings : Option (Fin J → Key P)) :
    HashCircuit (fun H (p : View P PK CT J × View P PK' CT' J) =>
      strings.getD (keyed (S.final.read H) p.1.key ∘ S.challengeInput p.1 p.2)) (J * 2 ^ 32) J := by
  cases strings with
  | some strings => exact (HashCircuit.wires (.const strings)).mono (Nat.zero_le _) (Nat.zero_le _)
  | none =>
    have both := IsProj.id (α := View P PK CT J × View P PK' CT' J)
    obtain ⟨pk, -, ct, key⟩ := isProj_view.1 both.fst
    obtain ⟨pk', -, ct', key'⟩ := isProj_view.1 both.snd
    have all := HashCircuit.pi fun c => small.final.comp_proj <|
      (key c).prodMk ((key' c).prodMk ((pk.sumElim pk').prodMk ((ct c).sumElim (ct' c))))
    rwa [Fintype.card_fin, Nat.mul_one] at all

/-! ## Answering a decapsulation query -/

omit [Fintype PK] [Fintype PK'] in
/-- The staged answer in terms of tables. It reads the final hash once, whether or not the query is mixed. -/
theorem stagedAnswer_eq (hash) (a : Run P PK CT J) (b ct opened) :
    S.stagedAnswer hash (keyed hash a.key) a b ct opened =
      let own := (lookup (.finRange J) a.ct (fun c => (1, a.key c)) (ct ∘ inl)).getD (a.decaps (ct ∘ inl))
      if ∃ c, a.ct c ⧺ b.ct c = ct then 0
      else if ∃ c, (a.ct c, b.key c) = (ct ∘ inl, opened.2) then 0
      else (own.1 ⧺ opened.1) ⧺ hash (own.2, opened.2, S.aux (a.pk ⧺ b.pk) ct) := by
  have table {Y : Type} (word : Fin J → Y) :
      lookup (.finRange J) a.ct word (ct ∘ inl) = (firstMatch a.ct (ct ∘ inl)).map word := by
    rw [firstMatch, Fin.find?_eq_find?_finRange]
    rfl
  simp only [stagedAnswer, honestAnswer, table]
  split_ifs <;> cases firstMatch a.ct (ct ∘ inl) <;> rfl

/-- Once the second part of a query is decapsulated, the answer takes three look-ups, one query to the attacker's own
oracle, and the final hash. -/
theorem routine_for_answer (small : S.IsSmall) (few : J ≤ 2 ^ 20) {a : State → View P PK CT J}
    {b : State → View P PK' CT' J} (hard : IsProj a) (other : IsProj b) :
    Routine (queries P CT Unit h d) (fun O s (p : Bits (CT ⊕ CT') × Bits Unit × Key P) =>
      S.stagedAnswer (S.final.read (O .hash)) (keyed (S.final.read (O .hash)) (a s).key)
        ((a s).withOracle (O .decaps)) (b s) p.1 p.2)
      { steps := 2 ^ 33, hashes := 1, decaps := 1, stored := 2 ^ 49 } := by
  let I := queries P CT Unit h d
  obtain ⟨pk, -, ct, key⟩ := isProj_view.1 hard
  obtain ⟨pk', -, ct', key'⟩ := isProj_view.1 other
  have input := (IsProj.id (α := State × Bits (CT ⊕ CT') × Bits Unit × Key P)).snd
  have first := isProj_comp input.fst inl
  -- Is the query a challenge? Is it mixed, with the second key of the same challenge?
  have challenge := (Routine.member (I := I) (address := fun s c => (a s).ct c ⧺ (b s).ct c)
    fun c => (ct c).sumElim (ct' c)).reading input.fst
  have sameKey := (Routine.member (I := I) (address := fun s c => ((a s).ct c, (b s).key c))
    fun c => (ct c).prodMk (key' c)).reading (first.prodMk input.snd.snd)
  -- The key of the first part comes from a table or from the oracle.
  have own := ((Routine.table (I := I) (.finRange J) (address := fun s => (a s).ct)
    (word := fun s c => ((1 : Bits Unit), (a s).key c)) ct fun c => (IsProj.const _).prodMk (key c)).getD
    (Routine.decaps.proj ((isProj_comp .id inl).prodMk (isProj_comp .id inr)))).reading first
  have all := IsProj.id (α := State × (Bits (CT ⊕ CT') × Bits Unit × Key P) × Bits Unit × Key P)
  have valid := (Routine.input (I := I)).reading (all.snd.snd.fst.sumElim all.snd.fst.snd.fst)
  have shared := (small.final.routine (I := I) Routine.hash).reading <|
    all.snd.snd.snd.prodMk (all.snd.fst.snd.snd.prodMk (((pk.sumElim pk').comp all.fst).prodMk all.snd.fst.fst))
  have answer := own.share ((valid.prodMk shared).proj (IsProj.id.fst.sumElim IsProj.id.snd))
  refine ((challenge.ite (.state (.const 0)) (sameKey.ite (.state (.const 0)) answer)).congr fun O s p =>
    S.stagedAnswer_eq _ ((a s).withOracle (O .decaps)) ..).mono ?_
  obtain ⟨-, ciphertext, length⟩ := small.sizes
  have := Nat.mul_le_mul few ciphertext
  have := Nat.mul_le_mul few length
  simp [Nat.mul_add] at *
  omega

end Hybrid
end EitherKEM.Combiner
