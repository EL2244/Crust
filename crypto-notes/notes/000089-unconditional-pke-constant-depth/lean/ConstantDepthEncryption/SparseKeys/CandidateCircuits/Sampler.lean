import ConstantDepthEncryption.Background.Formulas
import ConstantDepthEncryption.SparseKeys.Basic

/-!
# The sampler SRSamp is in AC⁰

An entry of a list has logarithmically many bits, so a lookup table can compare it with a constant or with another entry. The rest
of the sampler is a few quantifiers over the lists and their entries.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Function

variable {ℓ κ ν : ℕ}

/-- The number `i` occurs in the first of the lists that has no repeated entry. -/
def InFirstList {Λ : ℕ} (lists : Fin κ → Fin κ → Fin Λ) (i : ℕ) : Prop :=
  ∃ r, (∀ r' < r, ¬Injective (lists r')) ∧ Injective (lists r) ∧ ∃ j, (lists r j).val = i

open Classical in
/-- The sampler, with its search through the lists spelled out by quantifiers. -/
theorem sparseVector_eq_inFirstList : sparseVector ℓ κ =
    law fun (lists : Fin κ → Fin κ → Fin (2 ^ Nat.clog 2 ℓ)) (i : Fin ℓ) => if InFirstList lists i then 1 else 0 := by
  refine law_congr fun lists => funext fun i => ?_
  have found : InFirstList lists i ↔
      ∃ list, (List.ofFn lists).find? (fun list => Injective list) = some list ∧ ∃ j, (list j).val = i := by
    simp only [InFirstList, List.find?_ofFn_eq_some, decide_eq_true_eq]
    constructor
    · exact fun ⟨r, first, distinct, occurs⟩ => ⟨_, ⟨distinct, r, rfl, first⟩, occurs⟩
    · rintro ⟨_, ⟨distinct, r, rfl, first⟩, occurs⟩
      exact ⟨r, first, distinct, occurs⟩
  simp only [found]
  cases (List.ofFn lists).find? fun list => Injective list <;> simp

/-- The coins of the sampler are the entries of its lists, written in binary. -/
abbrev SamplerCoins (ℓ κ : ℕ) : Type := Fin κ → Fin κ → Str (Nat.clog 2 ℓ)

/-- **The sampler has depth 8.** -/
theorem exists_shallow_sampler (short : ℓ ≤ 2 ^ ν) (few : κ ≤ ν ^ 2) :
    ∃ sample : SamplerCoins ℓ κ → Str ℓ, ShallowMap ((2 ^ ν) ^ 6) 8 sample ∧ sparseVector ℓ κ = law sample := by
  classical
  let number : Str (Nat.clog 2 ℓ) ≃ Fin (2 ^ Nat.clog 2 ℓ) := Fintype.equivOfCardEq (by simp)
  have square : (2 ^ ν) ^ 2 ≤ (2 ^ ν) ^ 6 := Nat.pow_le_pow_right (by positivity) (by omega)
  have entries : Nat.card (Fin κ) ≤ (2 ^ ν) ^ 6 := by
    simpa using few.trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans square)
  have table : 2 ^ (Nat.clog 2 ℓ + Nat.clog 2 ℓ) ≤ (2 ^ ν) ^ 6 := by
    have := Nat.clog_le_of_le_pow short
    exact pow_mul 2 ν 6 ▸ Nat.pow_le_pow_right two_pos (by omega)
  -- Any test of two entries is a lookup table.
  have compare (r j j' : Fin κ) (test : Fin _ → Fin _ → Prop) :
      Shallow ((2 ^ ν) ^ 6) 2 fun coins : SamplerCoins ℓ κ => test (number (coins r j)) (number (coins r j')) :=
    ShallowMap.lookup (d := 0) (f := fun coins : SamplerCoins ℓ κ => (coins r j, coins r j')) .wiring
      (by simpa [pow_add] using table) (by simpa using Nat.lt_two_pow_self.le.trans table) (by simp +contextual [FactorsThrough])
  -- Each quantifier and each connective in the definition of `InFirstList` is one gate.
  have distinct (r : Fin κ) : Shallow ((2 ^ ν) ^ 6) 4 fun coins : SamplerCoins ℓ κ => Injective fun j => number (coins r j) :=
    .all entries fun j => .all entries fun j' => compare r j j' (· = · → j = j')
  have output (i : ℕ) : Shallow ((2 ^ ν) ^ 6) 8 fun coins : SamplerCoins ℓ κ => InFirstList (fun r j => number (coins r j)) i :=
    .any entries fun r => .and (.all entries fun r' => .imp (.const _) (distinct r').not)
      (.and (distinct r).deeper (Shallow.any entries fun j => compare r j j fun entry _ => entry.val = i).deeper)
  refine ⟨fun coins i => if InFirstList (fun r j => number (coins r j)) i then 1 else 0,
    .pi fun i => shallowMap_F2.2 ((output i).congr (by simp)), ?_⟩
  rw [sparseVector_eq_inFirstList, ← law_equiv (.piCongrRight fun _ => .piCongrRight fun _ => number)]
  rfl

end ConstantDepthEncryption
