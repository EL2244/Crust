import NodeHiding.BinaryFieldArithmetic
import NodeHiding.FieldTestsSampler
/-! The protocol's fields, points and code are an instance of Setup. -/
open Finset Classical Polynomial Module
noncomputable section
namespace NodeHiding.HidingResults
open NodeHiding

def f64 : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1
theorem f64_irreducible : Irreducible f64 := by
  have d : f64.natDegree = 64 := by unfold f64; compute_degree!
  have f0 : f64 ≠ 0 := fun e => by simp [e] at d
  obtain ⟨g, hg, dv⟩ := exists_irreducible_of_natDegree_pos (show 0 < f64.natDegree by omega)
  have := Fact.mk hg
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have r : ∀ n, g.natDegree ∣ n ↔ AdjoinRoot.root g ^ 2 ^ n = AdjoinRoot.root g := fun n => by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← AdjoinRoot.mk_eq_zero, Nat.card_zmod, map_sub, map_pow,
      AdjoinRoot.mk_X, sub_eq_zero]
  obtain ⟨p, w, q⟩ := Bits.rabin (a := AdjoinRoot.root g) (by simpa [f64] using AdjoinRoot.mk_eq_zero.mpr dv)
  obtain ⟨k, l, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 6)).mp ((r 64).mpr p)
  refine (associated_of_dvd_of_natDegree_le dv f0 ?_).irreducible hg
  by_contra n
  have : k ≤ 5 := by
    by_contra m
    obtain rfl : k = 6 := by omega
    omega
  rw [(r 32).mp (e ▸ pow_dvd_pow 2 this), CharTwo.add_self_eq_zero, zero_mul] at q
  exact zero_ne_one q

instance : Fact (Irreducible f64) := ⟨f64_irreducible⟩
/-- K -/
abbrev KT := AdjoinRoot f64
instance : CharP KT 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
def bK : Basis (Fin 64) (ZMod 2) KT := (AdjoinRoot.powerBasis f64_irreducible.ne_zero).basis.reindex
  (finCongr ((AdjoinRoot.powerBasis_dim _).trans (by unfold f64; compute_degree!)))
theorem KT_card : Nat.card KT = 2 ^ 64 := by simp [Nat.card_congr bK.equivFun.toEquiv]
instance : Finite KT := Finite.of_equiv _ bK.equivFun.toEquiv.symm

def g3 : KT[X] := X ^ 3 + X + 1
theorem g3_irreducible : Irreducible g3 := by
  have d : g3.natDegree = 3 := by unfold g3; compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [d]) fun r h => ?_
  have h : r ^ 3 + r + 1 = 0 := by simpa [g3] using h
  have two : (2 : KT) = 0 := CharTwo.two_eq_zero
  have a : r ^ 8 = r := by linear_combination (r ^ 5 + r ^ 3 + r ^ 2 + r) * h - (r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r) * two
  have b : ∀ n, r ^ 8 ^ n = r := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, a]
  have := Fintype.ofFinite KT
  have c := FiniteField.pow_card r
  rw [← Nat.card_eq_fintype_card, KT_card, show 2 ^ 64 = 8 ^ 21 * 2 by norm_num, pow_mul, b] at c
  exact one_ne_zero (show (1 : KT) = 0 by linear_combination h - (r + 1) * c - r * two)

instance : Fact (Irreducible g3) := ⟨g3_irreducible⟩
/-- F -/
abbrev FT := AdjoinRoot g3

def Cantor (β : ℕ → KT) : Prop := β 0 = 1 ∧ ∀ i < 63, β (i + 1) ^ 2 + β (i + 1) = β i
/-- ω(t) -/
def om (β : ℕ → KT) (t : ℕ) : KT := ∑ i ∈ range 64, if t.testBit i then β i else 0

theorem cantor_independent {β} (h : Cantor β) (n : ℕ) (l : n ≤ 64) (s t : ℕ → Bool)
    (e : (∑ i ∈ range n, if s i then β i else 0) = ∑ i ∈ range n, if t i then β i else 0) : ∀ i < n, s i = t i := by
  induction n generalizing s t with
  | zero => simp
  | succ n ih =>
    let A : KT →+ KT := AddMonoidHom.mk' (fun v => v ^ 2 + v) fun a b => by rw [CharTwo.add_sq]; ring
    have a : ∀ s : ℕ → Bool, A (∑ i ∈ range (n + 1), if s i then β i else 0)
        = ∑ i ∈ range n, if s (i + 1) then β i else 0 := fun s => by
      rw [map_sum, sum_range_succ', apply_ite A, map_zero, show A (β 0) = 0 by simp [A, h.1, CharTwo.add_self_eq_zero],
        ite_self, add_zero]
      exact sum_congr rfl fun i m => by
        rw [apply_ite A, map_zero, show A (β (i + 1)) = β i from h.2 i (by have := mem_range.mp m; omega)]
    have b := ih (by omega) _ _ ((a s).symm.trans ((congrArg A e).trans (a t)))
    rw [sum_range_succ', sum_range_succ', sum_congr rfl fun i m => by rw [b i (mem_range.mp m)], add_right_inj, h.1] at e
    rintro (_ | i) m
    · revert e; cases s 0 <;> cases t 0 <;> simp
    · exact b i (by omega)

/-- the fields, a Cantor basis, and Setup for every such basis and every code over 𝔽₂ -/
theorem setup_binary : Nat.card KT = 2 ^ 64 ∧ Nat.card FT = 2 ^ 192 ∧ CharP FT 2 ∧ (∃ β, Cantor β) ∧
    ∀ β, Cantor β → ∀ Xp : ℕ → (ZMod 2)[X], (∀ p, (Xp p).degree = p) → Xp 0 = 1 → ∃ S : Setup KT FT,
      S.x = AdjoinRoot.root f64 ∧ S.ω = om β ∧ S.X = fun p => (Xp p).map (algebraMap (ZMod 2) KT) := by
  have pb := (AdjoinRoot.powerBasis g3_irreducible.ne_zero).finite
  have r3 : finrank KT FT = 3 := (AdjoinRoot.powerBasis g3_irreducible.ne_zero).finrank.trans
    (show g3.natDegree = 3 by unfold g3; compute_degree!)
  refine ⟨KT_card, by rw [Module.natCard_eq_pow_finrank (K := KT), r3, KT_card, ← pow_mul],
    charP_of_injective_algebraMap (algebraMap KT _).injective 2,
    Bits.cantor (a := AdjoinRoot.root f64) ?_, fun β h Xp d d0 => ?_⟩
  · have := AdjoinRoot.mk_self (f := f64)
    rwa [show AdjoinRoot.mk f64 f64 = AdjoinRoot.mk f64 (X ^ 64 + X ^ 4 + X ^ 3 + X + 1) from rfl, map_add, map_add,
      map_add, map_add, map_pow, map_pow, map_pow, map_one, AdjoinRoot.mk_X] at this
  have hb : ∀ i : Fin 64, bK i = AdjoinRoot.root f64 ^ (i : ℕ) := fun i => by simp [bK]
  obtain ⟨col⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := KT) (M := (Fin 52 → KT) × FT)
    (M' := Fin 55 → KT) (by simp [r3])
  refine ⟨⟨AdjoinRoot.root f64, bK.equivFun.toAddEquiv, fun w => ?_, fun e => bK.ne_zero 1 (by rw [hb, e]; simp),
    fun e => absurd (bK.injective (a₁ := 0) (a₂ := 1) (by rw [hb, hb, e]; simp)) (by decide), om β,
    fun s hs t ht e => ?_, _, fun p => (degree_map _ _).trans (d p), by simp [d0], col.toAddEquiv⟩, rfl, rfl, rfl⟩
  · conv_lhs => rw [← bK.sum_equivFun w]
    refine sum_congr rfl fun i _ => ?_
    show _ = if bK.equivFun w i = 1 then _ else _
    generalize bK.equivFun w i = a
    rw [hb]
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl <;> simp
  · refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases l : i < 64
    · exact cantor_independent h 64 le_rfl _ _ e i l
    · have : n0 ≤ 2 ^ i := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (not_lt.mp l))
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- on these fields there are coins that pass every test -/
theorem binary_coins (S : Setup KT FT) : ∃ c, ∀ i, Cut S c i := by
  have := setup_binary.2.2.1
  have : Finite FT := Nat.finite_of_card_ne_zero (by rw [setup_binary.2.1]; positivity)
  exact passing_coins S setup_binary.1 setup_binary.2.1
end NodeHiding.HidingResults
