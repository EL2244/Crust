import ShiftConjugacy.Words.RelativeGroups.Commutation
/-!
# The commutator κ_k has order dividing k

If ab ≡ 0 modulo an ideal 𝔞, the commutator ⟨a, b⟩ of the opposite letters e_ij(a) and e_ji(b) is central modulo EL(𝔞).
The identity of Hall and Witt gives the Dennis–Stein relation ⟨ab, c⟩ = ⟨b, ca⟩ ⟨a, bc⟩. Hence ⟨t, t^(k-1)⟩^k = 1 when
t^k ≡ 0, which is Lemma 12.5.
-/
namespace ShiftConjugacy.WordGroups
open Matrix
open scoped commutatorElement
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {i j l : ι} {a b c : R} {φ : Matrix ι ι R → G} {f : R →+* R'}

/-- ⟨a, b⟩ at the places `i` and `j`. -/
def symbol (φ : Matrix ι ι R → G) (i j : ι) (a b : R) : G := ⁅φ (𝐞 i j a), φ (𝐞 j i b)⁆

theorem symbol_inv : (symbol φ i j a b)⁻¹ = symbol φ j i b a := commutatorElement_inv ..

theorem symbol_eq_one {p : R → Prop} (hk : Kills φ p) (hij : i ≠ j) (h : p a ∨ p b) : symbol φ i j a b = 1 := by
  rcases h with h | h
  · simp [symbol, hk i j a hij h]
  · simp [symbol, hk j i b hij.symm h]

variable (hφ : WordHom φ)
include hφ

theorem WordHom.commutator_eq (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ⁅φ (𝐞 i j a), φ (𝐞 j l b)⁆ = φ (𝐞 i l (a * b)) := by
  rw [commutatorElement_def, hφ.steinberg hij hjl hil]; group

variable [ThreeIndices ι] (hk : Kills φ (f · = 0))
include hk

/-- A symbol is congruent to I, and so is central. -/
theorem WordHom.symbol_central (hij : i ≠ j) (hab : f (a * b) = 0) {Q : Matrix ι ι R} (hQ : InEL Q) :
    Commute (symbol φ i j a b) (φ Q) := by
  have hji := hij.symm
  have h := hφ.central (P := 𝐞 i j a * (𝐞 j i b * (𝐞 i j (-a) * 𝐞 j i (-b)))) f hk (by in_EL) (by
    rw [map_mul] at hab
    simp only [Matrix.map_mul, letter_map, map_neg]
    refine Matrix.ext fun k m => ?_
    simp only [letter_mul_apply, letter_apply, Matrix.one_apply, hij, hji, ite_true, ite_false, true_and, false_and]
    grind) hQ
  rwa [hφ.mul (by in_EL) (by in_EL), hφ.mul (by in_EL) (by in_EL), hφ.mul (by in_EL) (by in_EL), hφ.neg hij, hφ.neg hji,
    ← mul_assoc, ← mul_assoc] at h

/-- The identity of Hall and Witt for e_ij(a), e_jl(b) and e_li(c). -/
theorem WordHom.symbol_cycle (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (h : f (a * b * c) = 0) :
    symbol φ i l (a * b) c * symbol φ j i (b * c) a * symbol φ l j (c * a) b = 1 := by
  have term {i j l : ι} {a b c : R} (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (h : f (a * b * c) = 0) :
      ⁅⁅φ (𝐞 i j a), φ (𝐞 j l b)⁆, φ (𝐞 j l b) * φ (𝐞 l i c) * (φ (𝐞 j l b))⁻¹⁆ = symbol φ i l (a * b) c := by
    have comm : Commute (φ (𝐞 i l (a * b))) (φ (𝐞 j i (b * c))) :=
      hφ.commute_of_not_opposite hk hli.symm hij.symm (fun e => hjl e.1.symm)
        (by rw [show a * b * (b * c) = a * b * c * b by ring, map_mul, h, zero_mul])
    rw [hφ.commutator_eq hij hjl hli.symm,
      mul_inv_eq_iff_eq_mul.1 (hφ.commutator_eq (a := b) (b := c) hjl hli hij.symm),
      ← mul_inv_eq_iff_eq_mul.2 (hφ.symbol_central hk hli.symm h (inEL_letter (a := b * c) hij.symm)).eq.symm]
    simp only [symbol, commutatorElement_def, _root_.mul_inv_rev, ← mul_assoc, comm.eq]
  rw [← term hij hjl hli h, ← term hjl hli hij (by rwa [← mul_rotate]), ← term hli hij hjl (by rwa [mul_rotate])]
  exact commutatorElement_commutatorElement_conj_mul ..

/-- A symbol does not depend on its first place. -/
theorem WordHom.symbol_left (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (h : f (a * b) = 0) :
    symbol φ l j a b = symbol φ i j a b := by
  have e := hφ.symbol_cycle (a := a) (b := b) (c := 1) hk hij hjl hli (by rwa [mul_one])
  rwa [symbol_eq_one hk hli.symm (.inl h), one_mul, one_mul, mul_one, mul_eq_one_iff_inv_eq, symbol_inv, eq_comm] at e

/-- The Dennis–Stein relation. -/
theorem WordHom.symbol_mul (hil : i ≠ l) (h : f (a * b * c) = 0) :
    symbol φ i l (a * b) c = symbol φ i l b (c * a) * symbol φ i l a (b * c) := by
  obtain ⟨j, hji, hjl⟩ := third i l
  have e := hφ.symbol_cycle hk hji.symm hjl hil.symm h
  rw [hφ.symbol_left hk hil.symm hji.symm hjl (a := b * c) (by rwa [← mul_rotate]), mul_assoc,
    mul_eq_one_iff_eq_inv] at e
  rw [e, _root_.mul_inv_rev, symbol_inv, symbol_inv,
    hφ.symbol_left hk hil hjl.symm hji (by rwa [← mul_assoc, ← mul_rotate])]

/-- **κ_(k+1) has order dividing k + 1.** -/
theorem WordHom.symbol_pow (hij : i ≠ j) {t : R} {k : ℕ} (h : f (t ^ (k + 1)) = 0) :
    symbol φ i j t (t ^ k) ^ (k + 1) = 1 := by
  have power (p n : ℕ) (e : p + n = k + 1) : symbol φ i j (t ^ p) (t ^ n) = symbol φ i j t (t ^ k) ^ p := by
    induction p generalizing n with
    | zero => rw [zero_add] at e; rw [e, symbol_eq_one hk hij (.inr h), pow_zero]
    | succ p ih =>
      rw [pow_succ, hφ.symbol_mul hk hij (by rwa [← pow_succ, ← pow_add, e]), ← pow_succ', ih (n + 1) (by omega),
        ← pow_add, show n + p = k by omega, pow_succ']
  rw [← power (k + 1) 0 rfl, symbol_eq_one hk hij (.inl h)]

end ShiftConjugacy.WordGroups
