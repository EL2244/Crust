import OneWayActions.OneOracle.Strings
import OneWayActions.Eve.Main
import OneWayActions.Models.CircuitProtocols

/-!
# In almost all worlds there is no key agreement

A protocol that queries the oracle on strings is also a protocol for the voting oracle, so it has an eavesdropper (`Eve/`).
There are few protocols of each length, so almost surely all long ones are broken.

The paper's machine `E` asks for her votes one by one. Here all her work is one of the oracle's services, and the machine
only supplies the coins and pays for the votes with padding. The parties may use that service too, but they can afford it
only for shorter protocols, so there is no circularity.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter

variable {Q R Q' R' C α : Type} {cost : Q → ℕ} {n : ℕ} {f g : Q → QueryAlg Q' R' R}

/-- An algorithm never asks a query that it cannot afford. -/
theorem subst_congr {A : QueryAlg Q R α} (cheap : A.CostsAtMost cost n) (same : ∀ q, cost q ≤ n → f q = g q) :
    A.subst f = A.subst g := by
  induction A with
  | ret a => rfl
  | ask q k ih => simp only [QueryAlg.subst, same q cheap.1, fun r => ih r ((cheap.2 r).mono (Nat.sub_le _ _))]

theorem QueryProtocol.Within.subst_congr {P : QueryProtocol Q R C} (within : P.Within cost n)
    (same : ∀ q, cost q ≤ n → f q = g q) : P.subst f = P.subst g := by
  simp only [QueryProtocol.subst, fun c t => OneWayActions.subst_congr (within.say c t) same,
    fun p c t => OneWayActions.subst_congr (within.key p c t) same]

namespace Hashing
variable {H : Hashing}

/-- A protocol costs no more in votes and encodings than it pays in the lengths of its strings. -/
theorem within_subst_behind {P : QueryProtocol (List Bool) Bool C} (within : P.Within (·.length + 1) n)
    (services : List H.Service) : (P.subst (behind services)).Within Query.size n :=
  have cheap (x) := (costsAtMost_behind services x).mono (Nat.le_succ _)
  ⟨within.messages, fun c t => (within.say c t).subst cheap, fun p c t => (within.key p c t).subst cheap⟩

/-- The eavesdropper `eve`, with uniform coins in `C`, breaks `P` if the parties usually agree. -/
def Breaks [Finite C] [Nonempty C] (O : Oracle) (P : CircuitProtocol) (eve : List Bool → C → Bool) : Prop :=
  0.98 ≤ (P.run O).pr (fun r => r.key alice = r.key bob) →
    0.6 < (P.run O).ex fun r => (unif C).pr fun coins => eve r.transcript coins = r.key bob

/-- What Eve is told: a bound `n` on the length of the protocol, the protocol, its transcript, and her coins. -/
abbrev Intercept (c : ℕ) : Type := Σ n : ℕ, CircuitProtocol × List Bool × Str ((2 * n) ^ c)

/-- It is enough to break the protocols of length at most `n` for all large `n`, since Eve can be told a generous bound. -/
theorem breaksEveryProtocol_of_large {O : Oracle} {c : ℕ} {eve : Intercept c → Bool} (efficient : OTime enc eve fun _ => O)
    (breaks : ∀ᶠ n in atTop, ∀ P, codeLength P ≤ n → Breaks O P fun t coins => eve ⟨n, P, t, coins⟩) :
    O.BreaksEveryProtocol := by
  obtain ⟨n₀, breaks⟩ := eventually_atTop.1 breaks
  refine ⟨fun a => law fun coins => eve ⟨codeLength a.1 + n₀, a.1, a.2, coins⟩,
    ⟨fun a => (2 * (codeLength a.1 + n₀)) ^ c, _, PTime.polyTime (by ptime), Oracle.efficient_iff.2 ?_, fun _ => rfl⟩,
    fun P => breaks _ (Nat.le_add_left _ _) P (Nat.le_add_right _ _)⟩
  exact efficient.pull (fun p : Σ a : CircuitProtocol × List Bool, Str ((2 * (codeLength a.1 + n₀)) ^ c) =>
    ⟨codeLength p.1.1 + n₀, p.1.1, p.1.2, p.2⟩) (show PTime _ _ by ptime)

variable (H) in
/-- Eavesdropping as a service of the oracle. -/
structure Eavesdropping (c : ℕ) where
  /-- Eve's algorithm, given the algorithms behind the strings that the parties may ask about. -/
  alg : (List Bool → H.Alg Bool) → Intercept c → H.Alg Bool
  cheap : ∀ f a, (alg f a).CostsAtMost Query.size ((2 * a.1) ^ c)
  /-- She refers only to short strings. -/
  shorter : ∀ f g a, (∀ y : List Bool, y.length < 2 * a.1 → f y = g y) → alg f a = alg g a
  /-- A protocol of length `n` survives her for at most a fraction `4 ^ (-n)` of the tables. -/
  breaks : ∀ services, ∀ᶠ n in atTop, ∀ P, codeLength P ≤ n →
    Unlikely (fun F => ¬Breaks (onStrings services F) P fun t coins =>
      (alg (behind services) ⟨n, P, t, coins⟩).run (oracle F)) (1 / 2 ^ (2 * n))

/-- There is such a service. It rewrites the list of gates as a protocol for the voting oracle, and runs its eavesdropper. -/
theorem exists_eavesdropping (predictable : H.Predictable) : ∃ c, Nonempty (H.Eavesdropping c) := by
  obtain ⟨c, large⟩ := exists_eavesdropper predictable
  obtain ⟨T₀, large⟩ := eventually_atTop.1 large
  choose eve cheap unlikely using large
  choose form pad within outcome using fun (n : ℕ) (P : CircuitProtocol) (short : codeLength P ≤ n) =>
    P.exists_queryProtocol (T := 2 * n) (by omega)
  let alg (f : List Bool → H.Alg Bool) : Intercept c → H.Alg Bool := fun ⟨n, P, t, coins⟩ =>
    if h : ∃ short : codeLength P ≤ n, T₀ ≤ 2 * n ∧ ((form n P short).subst f).Within Query.size (2 * n) then
      eve _ h.2.1 _ h.2.2 (pad n P h.1 t) coins
    else .ret false
  refine ⟨c, ⟨{ alg, cheap := ?cheap, shorter := ?shorter, breaks := ?breaks }⟩⟩
  case cheap =>
    rintro f ⟨n, P, t, coins⟩
    simp only [alg]
    split_ifs
    exacts [cheap .., trivial]
  case shorter =>
    rintro f g ⟨n, P, t, coins⟩ same
    simp only [alg, fun short => (within n P short).subst_congr same]
  case breaks =>
    refine fun services => (eventually_ge_atTop T₀).mono fun n large P short => ?_
    have le : T₀ ≤ 2 * n := by omega
    have within := within_subst_behind (within n P short) services
    refine (unlikely _ le _ within).mono (fun F _ fails => ?_) le_rfl
    unfold onStrings at fails
    simp only [Breaks, alg, le, within, short, and_self, exists_const, dite_true, Classical.not_imp, not_lt] at fails
    simp only [QueryProtocol.error, QueryProtocol.outcome_subst, outcome, Law.pr_map, Law.ex_map, Law.pr_not]
    exact ⟨by linarith [fails.1], fails.2⟩

/-- A union bound over the at most `2 ^ n` codes of length up to `n`, followed by the lemma of Borel and Cantelli. -/
theorem eventually_forall_short [Coded α] {good : ℕ → α → Table H.Query → Prop}
    (rare : ∀ᶠ n in atTop, ∀ a, codeLength a ≤ n → Unlikely (fun F => ¬good n a F) (1 / 2 ^ (2 * n))) :
    ∀ᶠ F in almostSurely H.Query, ∀ᶠ n in atTop, ∀ a, codeLength a ≤ n → good n a F := by
  suffices union : ∀ᶠ n in atTop, Unlikely (fun F => ∃ a : {a : α // codeLength a ≤ n}, ¬good n a F) (1 / 2 ^ n) from
    (borel_cantelli 1 union).mono fun F fine => fine.mono fun n fine a short => not_exists_not.1 fine ⟨a, short⟩
  filter_upwards [rare] with n rare
  have := Finite.of_injective _ (injective_firstBits α n)
  have few : (Nat.card {a : α // codeLength a ≤ n} : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.card_le_card_of_injective _ (injective_firstBits α n)).trans_eq (by simp)
  exact (Unlikely.exists fun a : {a : α // codeLength a ≤ n} => rare a a.2).mono (fun _ _ => id)
    ((mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by rw [two_mul, pow_add]; field_simp))

/-- **The universal eavesdropper** of Theorems 6.1 and 6.3. -/
theorem eventually_breaks (predictable : H.Predictable) : ∀ᶠ w in H.worlds, w.oracle.BreaksEveryProtocol := by
  obtain ⟨c, ⟨E⟩⟩ := exists_eavesdropping predictable
  have served := eventually_serves E.alg (budget := fun a => 2 * a.1 + (2 * a.1) ^ c) (by ptime)
    (fun f a => (E.cheap f a).mono (Nat.le_add_left _ _)) fun f g a same => E.shorter f g a fun y short => same y (by omega)
  have broken := eventually_worlds fun services => eventually_forall_short (E.breaks services)
  filter_upwards [served, broken] with w using breaksEveryProtocol_of_large

end Hashing
end OneWayActions
