import ShallowCiphers.Oracle.Join
import ShallowCiphers.Oracle.Programs
import ShallowCiphers.Oracle.Protocols

/-! # Protocols apart from their oracle

A protocol of size m is given by O(m) programs. So there are 2^poly(m) of them, and each makes few queries. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {m : ℕ} {β : Type} [Bits β] {O : Oracle}

/-! ## One step -/

/-- A program of size m for each number of earlier messages. -/
abbrev SmallStep (m : ℕ) (β : Type) [Bits β] : Type := (i : Fin (m + 1)) → Program (Str m × (Fin i → Str m)) β m

def SmallStep.run [Zero β] (C : SmallStep m β) (answers : Short m → F2) (coins : Str m) (seen : List (Str m)) : β :=
  if h : seen.length < m + 1 then (C ⟨seen.length, h⟩).run answers (coins, seen.get) else 0

theorem Oracle.ComputesStep.exists_smallStep [Zero β] [Faithful β] {step : Str m → List (Str m) → β}
    (h : O.ComputesStep step) :
    ∃ C : SmallStep m β, ∀ coins seen, seen.length ≤ m → C.run (O.below m) coins seen = step coins seen := by
  choose C computes using fun i : Fin (m + 1) => Oracle.HasCirc.exists_program (h i i.is_le)
  exact ⟨C, fun coins seen short => by
    rw [SmallStep.run, dite_eq_left (Nat.lt_succ_of_le short), computes]
    exact congrArg (step coins) seen.ofFn_get⟩

theorem SmallStep.hasQueries [Zero β] (C : SmallStep m β) (H : Oracle) (coins : Str m) (seen : List (Str m)) :
    HasQueries (fun ω : Short m → F2 => C.run ((Oracle.join (.extend ω) H).below m) coins seen) m := by
  unfold run
  split_ifs
  · exact (((C _).hasQueries _).comp fun q : Short m => Oracle.hasQueries_join H q.1 q.2).mono (mul_one m).le
  · exact .const 0

theorem SmallStep.card_le (short : len β ≤ m) :
    Fintype.card (SmallStep m β) ≤ ((m + m * m + 2 + m) ^ ((2 * m + 8) * m + m)) ^ (m + 1) := by
  refine Fintype.card_pi.trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => ?_).trans_eq (by rw [Finset.card_fin]))
  refine Program.card_le.trans ?_
  simp only [len_prod, len_fun, Fintype.card_fin, len_F2, mul_one]
  gcongr
  exacts [by omega, i.is_le]

/-! ## The whole protocol -/

/-- The number of messages, the steps that give the messages of Alice and Bob, and those that give their keys. -/
abbrev SmallProtocol (m : ℕ) : Type :=
  Fin (m + 1) × (SmallStep m (Str m) × SmallStep m (Str m)) × SmallStep m F2 × SmallStep m F2

def SmallProtocol.run (π : SmallProtocol m) (answers : Short m → F2) : Protocol (Str m) (Str m) (Str m) F2 :=
  let (messages, (sayA, sayB), keyA, keyB) := π
  ⟨unif _, unif _, messages, sayA.run answers, sayB.run answers, keyA.run answers, keyB.run answers⟩

theorem Oracle.Runs.exists_smallProtocol {P : Protocol (Str m) (Str m) (Str m) F2} (h : O.Runs P) :
    ∃ π : SmallProtocol m, ∀ eve, advantageOver (π.run (O.below m)) eve = advantageOver P eve := by
  obtain ⟨sayA, sameSayA⟩ := h.say.1.exists_smallStep
  obtain ⟨sayB, sameSayB⟩ := h.say.2.exists_smallStep
  obtain ⟨keyA, sameKeyA⟩ := h.key.1.exists_smallStep
  obtain ⟨keyB, sameKeyB⟩ := h.key.2.exists_smallStep
  refine ⟨(⟨P.messages, Nat.lt_succ_of_le h.short⟩, (sayA, sayB), keyA, keyB),
    advantageOver_congr rfl fun a b seen le => ?_⟩
  have short := le.trans h.short
  exact ⟨if_congr .rfl (sameSayA a seen short) (sameSayB b seen short), sameKeyA a seen short, sameKeyB b seen short⟩

/-- Whatever the helper H is, each step asks the random part at most m queries. -/
theorem SmallProtocol.makesFewQueries (π : SmallProtocol m) (H : Oracle) :
    MakesFewQueries (fun ω : Short m → F2 => π.run ((Oracle.join (.extend ω) H).below m)) π.1 m :=
  let (_, (sayA, sayB), keyA, keyB) := π
  ⟨fun _ => rfl, sayA.hasQueries H, sayB.hasQueries H, keyA.hasQueries H, keyB.hasQueries H⟩

theorem SmallProtocol.card_le : ∀ᶠ m : ℕ in atTop, Fintype.card (SmallProtocol m) ≤ 2 ^ m ^ 4 := by
  have numbers : ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ (m + 1) * (((m + m * m + 2 + m) ^ ((2 * m + 8) * m + m)) ^ (m + 1)) ^ 4 ≤ 2 ^ m ^ 4 := by growth
  filter_upwards [numbers] with m ⟨pos, few⟩
  have messages := SmallStep.card_le (m := m) (β := Str m) (by simp)
  have keys := SmallStep.card_le (m := m) (β := F2) (by simpa)
  generalize ((m + m * m + 2 + m) ^ ((2 * m + 8) * m + m)) ^ (m + 1) = steps at *
  simp only [Fintype.card_prod, Fintype.card_fin]
  grw [messages, keys, ← few]
  exact le_of_eq (by ring)

end ShallowCiphers
