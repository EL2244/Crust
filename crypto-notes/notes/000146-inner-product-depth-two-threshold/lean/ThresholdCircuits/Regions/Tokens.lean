import ThresholdCircuits.Definitions

/-!
# Tokens, and strings of tokens

A *token* is a block of `N` bits; the paper calls a wire of that width a packet. The edges of our networks carry
strings of tokens, whose lengths vary from term to term. Several strings are packed into one by putting the length in
front of each. So a vertex can take apart what it receives, and we need none of the paper's labelled routes.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {A ι κ : Type} {B N : ℕ}

/-- The strings of at most `B` letters. -/
abbrev Str (A : Type) (B : ℕ) : Type := {l : List A // l.length ≤ B}

/-- A string is given by its length and its letters. -/
def Str.equiv (A : Type) (B : ℕ) : (Σ n : Fin (B + 1), Fin n → A) ≃ Str A B :=
  (Fin.equivSubtype.sigmaCongrLeft.trans (Equiv.subtypeSigmaEquiv (Fin · → A) (· < B + 1)).symm).trans
    (List.equivSigmaTuple.symm.subtypeEquiv (by simp))

instance [Fintype A] : Fintype (Str A B) := .ofEquiv _ (Str.equiv A B)

/-! ## Packing -/

/-- The token that holds the number `a` in binary. -/
def numeral (N a : ℕ) : Bits N := fun j => a.testBit j

theorem numeral_inj {a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) (e : numeral N a = numeral N b) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← Nat.ofBits_testBit, ← Nat.ofBits_testBit]
  exact congrArg Nat.ofBits e

section Pack

variable [Fintype ι]

/-- All the strings `x i`, each after a token that gives its length. -/
def pack (x : ι → List (Bits N)) : List (Bits N) := univ.toList.flatMap fun i => numeral N (x i).length :: x i

theorem length_pack (x : ι → List (Bits N)) : (pack x).length = ∑ i, ((x i).length + 1) := by
  simp only [pack, List.length_flatMap, List.length_cons, sum_map_toList]

theorem length_pack_le (x : ι → Str (Bits N) B) : (pack fun i => (x i).1).length ≤ Fintype.card ι * (B + 1) :=
  (length_pack _).trans_le ((sum_le_sum fun i _ => Nat.succ_le_succ (x i).2).trans (by simp))

/-- A pack determines its strings, if their lengths fit into a token. -/
theorem pack_inj (hB : B < N) {x y : ι → Str (Bits N) B} :
    pack (fun i => (x i).1) = pack (fun i => (y i).1) ↔ ∀ i, x i = y i := by
  refine ⟨fun e => ?_, fun e => by simp only [e]⟩
  have fits (l : Str (Bits N) B) : l.1.length < 2 ^ N := (l.2.trans_lt hB).trans N.lt_two_pow_self
  suffices ∀ i ∈ (univ : Finset ι).toList, x i = y i by simpa using this
  unfold pack at e
  generalize (univ : Finset ι).toList = l at e
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at e
    obtain ⟨first, rest⟩ := List.append_inj e.2 (numeral_inj (fits _) (fits _) e.1)
    exact List.forall_mem_cons.2 ⟨Subtype.ext first, ih rest⟩

end Pack

/-! ## Sums over strings -/

/-- **Kraft's inequality.** If each token costs `2 N` bits, and so does the end of a string, then the weights of all
strings add up to at most 1. -/
theorem kraft (hN : 0 < N) : ∑ l : Str (Bits N) B, ((2 : ℝ) ^ (2 * N * (l.1.length + 1)))⁻¹ ≤ 1 := by
  calc _ ≤ ∑ n : Fin (B + 1), (1 / 2 : ℝ) ^ (n.1 + 1) := ?_
    _ = (∑ n ∈ range (B + 1), (1 / 2) ^ n) * (1 / 2) := by simp only [Finset.sum_range, sum_mul, pow_succ]
    _ ≤ 1 := by linarith only [sum_geometric_two_le (B + 1)]
  rw [← (Str.equiv _ B).sum_comp, Fintype.sum_sigma]
  refine sum_le_sum fun n _ => ?_
  have length (y : Fin n → Bits N) : (Str.equiv _ B ⟨n, y⟩).1.length = n := List.length_ofFn
  simp only [length, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← div_eq_mul_inv, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  push_cast
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by linarith [Nat.le_mul_of_pos_left n hN])

variable [Fintype A] [Fintype κ] [DecidableEq κ]

/-- To sum over strings, sum over their lengths and then over their letters. -/
theorem sum_strings {R : Type} [AddCommMonoid R] (f : (κ → List A) → R) :
    ∑ z : κ → Str A B, f (fun k => (z k).1) =
      ∑ n : κ → Fin (B + 1), ∑ y : (Σ k, Fin (n k)) → A, f fun k => List.ofFn fun t => y ⟨k, t⟩ := by
  let e : (Σ n : κ → Fin (B + 1), (Σ k, Fin (n k)) → A) ≃ (κ → Σ n : Fin (B + 1), Fin n → A) :=
    { toFun p k := ⟨p.1 k, fun t => p.2 ⟨k, t⟩⟩
      invFun z := ⟨fun k => (z k).1, fun p => (z p.1).2 p.2⟩ }
  rw [← (e.trans ((Equiv.refl κ).arrowCongr (Str.equiv A B))).sum_comp, Fintype.sum_sigma]
  rfl

/-- A function that vanishes on strings of more than `ℓ` letters has few nonzero terms, however large `B` is. -/
theorem sum_abs_strings_le {ℓ : ℕ} {c : ℤ} (hA : Fintype.card A < 2 ^ N) {f : (κ → List A) → ℤ}
    (short : ∀ z, f z ≠ 0 → ∀ k, (z k).length ≤ ℓ) (h : ∀ z, |f z| ≤ c) :
    ∑ z : κ → Str A B, |f fun k => (z k).1| ≤ 2 ^ (Fintype.card κ * N * ℓ) * c := by
  classical
  rw [← sum_filter_ne_zero]
  refine (sum_le_sum fun z _ => h _).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (h fun _ => []))
  norm_cast
  -- A short string is determined by its first `ℓ` places, each of which holds a letter or nothing.
  refine (card_le_card_of_injOn (t := univ) (fun z k (t : Fin ℓ) => (z k).1[t.1]?) (fun _ _ => mem_univ _) ?_).trans ?_
  · intro z hz z' hz' e
    funext k
    have h₁ := short _ (abs_ne_zero.1 (mem_filter.1 hz).2) k
    have h₂ := short _ (abs_ne_zero.1 (mem_filter.1 hz').2) k
    refine Subtype.ext (List.ext_getElem? fun t => ?_)
    by_cases ht : t < ℓ
    · exact congrFun (congrFun e k) ⟨t, ht⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · simp only [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hA _) _).trans_eq (by ring)

theorem card_bits_lt (hN : 0 < N) : Fintype.card (Bits N) < 2 ^ (2 * N) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

end ThresholdCircuits
