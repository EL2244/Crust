import RigidMatrices.Chain
import RigidMatrices.Halving.System

/-!
# Passing the tables along the chain

The paper hardwires what the prover has precomputed. Our verifier is a fixed formula, so it is given the tables as
polylog(N) matrices of bits, with one bit for each entry and each element of the field.
-/

noncomputable section

namespace RigidMatrices

open Data

/-- The elements of `ι n` are words of size polynomial in `n`. -/
def HasShortKeys (ι : ℕ → Type) [∀ n, Data (ι n)] : Prop := ∃ e, ∀ n (x : ι n), key x < (n + 2) ^ e

namespace HasShortKeys

theorem fin : HasShortKeys Fin := ⟨1, fun n x => show x.val < _ by rw [pow_one]; omega⟩

theorem finite {α : Type} [Data α] [Fintype α] : HasShortKeys fun _ => α :=
  ⟨Finset.univ.sup (key : α → ℕ), fun _ x => (Finset.le_sup (Finset.mem_univ x)).trans_lt (Nat.lt_pow_self (by omega))⟩

theorem prod {ι κ : ℕ → Type} [∀ n, Data (ι n)] [∀ n, Data (κ n)] :
    HasShortKeys ι → HasShortKeys κ → HasShortKeys fun n => ι n × κ n := by
  rintro ⟨e, h⟩ ⟨e', h'⟩
  refine ⟨(e + e') * 2, fun n x => ?_⟩
  have first : key x.1 < (n + 2) ^ (e + e') := (h n x.1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have second : key x.2 < (n + 2) ^ (e + e') := (h' n x.2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_mul]
  exact (Nat.pair_lt_max_add_one_sq (key x.1) (key x.2)).trans_le (Nat.pow_le_pow_left (max_lt first second) 2)

end HasShortKeys

namespace Tables

variable (K : Type) [Field K] [Fintype K] (φ : Format) {ν n n' a : ℕ}

/-- The positions in the tables, paired with a value, have short keys. -/
theorem exists_keys_lt : ∃ e, ∀ n : ℕ, n < (n + 2) ^ e ∧
    (∀ x : CodeName × (Fin φ.length × Fin n) × (Fin φ.length × Fin n) × K, key x < (n + 2) ^ e) ∧
    ∀ x : Fin φ.constants × Fin n × K, key x < (n + 2) ^ e := by
  have coordinate : HasShortKeys fun n => Fin φ.length × Fin n := .prod .finite .fin
  obtain ⟨e, checks⟩ : HasShortKeys fun n => CodeName × (Fin φ.length × Fin n) × (Fin φ.length × Fin n) × K :=
    .prod .finite (coordinate.prod (coordinate.prod .finite))
  obtain ⟨e', constants⟩ : HasShortKeys fun n => Fin φ.constants × Fin n × K := .prod .finite (.prod .fin .finite)
  refine ⟨e + e' + 1, fun n => ?_⟩
  have le {d} (h : d ≤ e + e' + 1) : (n + 2) ^ d ≤ (n + 2) ^ (e + e' + 1) := Nat.pow_le_pow_right (by omega) h
  exact ⟨lt_of_lt_of_le (by simp) (le (d := 1) (by omega)), fun x => (checks n x).trans_le (le (by omega)),
    fun x => (constants n x).trans_le (le (by omega))⟩

/-- The number of matrices of bits in which we store tables for up to `n` places. -/
def space (n : ℕ) : ℕ := 3 * (n + 2) ^ (exists_keys_lt K φ).choose

variable {K φ}

/-- The word `j` states the number of places, an entry of a parity check, or the entry `(u, v)` of a fixed matrix. -/
def States (T : Tables K φ (2 ^ ν) n) (j : ℕ) (u v : Fin (2 ^ ν)) : Prop :=
  j = 3 * n ∨ (∃ c r i, j = 3 * key (c, r, i, T.check c r i) + 1) ∨ ∃ c P, j = 3 * key (c, P, T.const c u v P) + 2

/-- The matrix number `j` of the advice says where the word `j` states the truth. -/
def StoredIn (T : Tables K φ (2 ^ ν) n) (advice : Advice a ν) : Prop := ∀ j u v, advice j u v = true ↔ T.States j u v

theorem exists_storedIn (T : Tables K φ (2 ^ ν) n) (a : ℕ) : ∃ advice : Advice a ν, T.StoredIn advice := by
  classical
  exact ⟨fun j => .of fun u v => T.States j u v, fun _ _ _ => decide_eq_true_iff⟩

variable {T : Tables K φ (2 ^ ν) n} {u v : Fin (2 ^ ν)} {x : K}

theorem States.places : T.States (3 * n') u v → n' = n := by rintro (_ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩) <;> omega

theorem States.check {c : CodeName} {r i : Fin φ.length × Fin n} :
    T.States (3 * key (c, r, i, x) + 1) u v → x = T.check c r i := by
  rintro (_ | ⟨c', r', i', same⟩ | ⟨_, _, _⟩)
  · omega
  · cases Word.key_injective (show key (c, r, i, x) = key (c', r', i', T.check c' r' i') by omega)
    rfl
  · omega

theorem States.const {c : Fin φ.constants} {P : Fin n} :
    T.States (3 * key (c, P, x) + 2) u v → x = T.const c u v P := by
  rintro (_ | ⟨_, _, _, _⟩ | ⟨c', P', same⟩)
  · omega
  · omega
  · cases Word.key_injective (show key (c, P, x) = key (c', P', T.const c' u v P') by omega)
    rfl

/-- The advice determines the tables. -/
theorem StoredIn.unique {most : ℕ} {advice : Advice (space K φ most) ν} (stored : T.StoredIn advice) (few : n ≤ most)
    {T' : Tables K φ (2 ^ ν) n'} (stored' : T'.StoredIn advice) : (⟨n, T⟩ : Σ n, Tables K φ (2 ^ ν) n) = ⟨n', T'⟩ := by
  obtain ⟨places, checks, constants⟩ := (exists_keys_lt K φ).choose_spec n
  have transfer {k} (short : k < (n + 2) ^ (exists_keys_lt K φ).choose) (tag : Fin 3) (u v)
      (h : T.States (3 * k + tag) u v) : T'.States (3 * k + tag) u v := by
    have := short.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right few 2) _)
    have within : 3 * k + tag < space K φ most := by unfold space; omega
    exact (stored' ⟨_, within⟩ u v).1 ((stored ⟨_, within⟩ u v).2 h)
  obtain rfl : n = n' := States.places (transfer places 0 0 0 (.inl rfl))
  refine congrArg _ (congrArg₂ Tables.mk ?_ ?_)
  · ext c r i
    exact (transfer (checks _) 1 0 0 (.inr (.inl ⟨c, r, i, rfl⟩))).check
  · ext c u v P
    exact (transfer (constants _) 2 u v (.inr (.inr ⟨c, P, rfl⟩))).const

end Tables

end RigidMatrices
