import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding

/-! The XOR of copies under independent keys is a pseudorandom table that is still a short sum of products. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

theorem tb_opt {A B : Type} [Fintype A] [Fintype B] (h : Fintype.card A ≤ Fintype.card B) :
    ∃ o : B → Option A, ∀ g : A → F2, ∑ b, (o b).elim 0 g = ∑ a, g a := by
  obtain ⟨e⟩ : Nonempty (A ↪ B) := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun b => if h : ∃ a, e a = b then some h.choose else none, fun g => ?_⟩
  have k (b : B) : (if h : ∃ a, e a = b then some h.choose else none).elim 0 g = ∑ a, if e a = b then g a else 0 := by
    by_cases h : ∃ a, e a = b
    · rw [dite_eq_left h, sum_eq_single h.choose (fun a _ ne => ite_eq_right fun q => ne (e.injective (q.trans h.choose_spec.symm))) (fun q => (q (mem_univ _)).elim),
        ite_eq_left h.choose_spec]
      rfl
    · rw [dite_eq_right h, sum_eq_zero fun a _ => ite_eq_right fun q => h ⟨a, q⟩]
      rfl
  rw [sum_congr rfl fun b _ => k b, sum_comm]
  exact sum_congr rfl fun a _ => by simp

theorem tb_size {K z n γ c : ℕ} (hK : K ≤ 2 ^ z) (hz : z ≤ n) (hc : 8 ≤ c) :
    2 ^ n * (2 ^ (3 * z) * (K * (2 ^ z * (z + 2) + 1) + 1)) + 2 ^ (3 * z) * (2 ^ n * 2 ^ γ) ≤ 2 ^ (γ + c * (n + 1)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have m : 8 * (n + 1) ≤ c * (n + 1) := Nat.mul_le_mul_right _ hc
  have up {a i : ℕ} (h : a ≤ 2 ^ i) : a + 1 ≤ 2 ^ (i + 1) := by have := Nat.two_pow_pos i; rw [pow_succ]; omega
  have mul {a b i j : ℕ} (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) : a * b ≤ 2 ^ (i + j) := by rw [pow_add]; exact Nat.mul_le_mul h h'
  have a₀ : z + 2 ≤ 2 ^ (z + 2) := Nat.lt_two_pow_self.le
  have a₁ := (mul (le_refl (2 ^ n)) (mul (le_refl (2 ^ (3 * z))) (up (mul hK (up (mul (le_refl (2 ^ z)) a₀)))))).trans (pow (j := γ + 8 * n + 7) (by omega))
  have a₂ := (mul (le_refl (2 ^ (3 * z))) (mul (le_refl (2 ^ n)) (le_refl (2 ^ γ)))).trans (pow (j := γ + 8 * n + 7) (by omega))
  have a₃ := pow (show γ + 8 * n + 7 + 1 ≤ γ + c * (n + 1) by omega)
  rw [pow_succ] at a₃
  omega

theorem pseudorandomSumStep (xo : XorLemmaStep) : PseudorandomSumStep := by
  obtain ⟨c, xo⟩ := xo
  refine ⟨2 * c + 8, ?_⟩
  rintro K z n M γ E L L' K0 hK hz hM hE hL ⟨Ω, _, _, A, _, _, _, f, ⟨I, _, lo, ptr, T, cI, hlo, cp, ef⟩, unp⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have cV (m : ℕ) : Fintype.card (V m) = 2 ^ m := by simp
  have prf := xo Ω A (V n) f M (2 ^ z) (2 ^ (2 * z)) (2 * n) E L' L (by rwa [cV]) (by rw [cV]; exact pow (by omega)) (pow (by omega)) (Nat.two_pow_pos z)
    (by rw [two_mul z, pow_add]; exact Nat.mul_le_mul_left _ hE) (by
      have a : c * (E + 2 * n + 1) ≤ c * (2 * (E + n + 1)) := Nat.mul_le_mul_left _ (by omega)
      have b : (2 * c + 8) * (E + n + 1) = c * (2 * (E + n + 1)) + 8 * (E + n + 1) := by ring
      omega) unp
  obtain ⟨o, ho⟩ := tb_opt (A := Fin (2 ^ (2 * z)) × I) (B := Fin (2 ^ (3 * z))) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ cI).trans (by rw [← pow_add]; exact pow (by omega)))
  obtain ⟨pad, un, pp, back⟩ : ∃ (pad : V lo → V z) (un : V z → V lo), IsProj pad ∧ ∀ v, un (pad v) = v := by
    refine ⟨fun v j => if h : j.1 < lo then v ⟨j.1, h⟩ else 0, fun v j => v ⟨j.1, by have := j.2; omega⟩, IsProj.pi fun j => ?_, fun v => funext fun j => dite_eq_left j.2⟩
    by_cases h : j.1 < lo
    · simp only [dite_eq_left h]; fun_prop
    · simp only [dite_eq_right h]; fun_prop
  obtain ⟨P, eP⟩ : ∃ P : (Fin (2 ^ (2 * z)) → V n → A) → Fin (2 ^ (3 * z)) → V n → Fin K → V z,
    P = fun w j x a => (o j).elim 0 fun p => pad (ptr (w p.1 x) p.2 a) := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S : (Fin (2 ^ (2 * z)) → Ω) → Fin (2 ^ (3 * z)) → Fin K → V z → F2,
    S = fun y j a v => (o j).elim 0 fun p => T (y p.1) p.2 a (un v) := ⟨_, rfl⟩
  have cP : HasCirc P (2 ^ (3 * z) * (2 ^ n * 2 ^ γ)) := by
    have : HasCirc P (Fintype.card (Fin (2 ^ (3 * z))) * (Fintype.card (V n) * 2 ^ γ)) := by
      refine HasCirc.pi_const fun j => HasCirc.pi_const fun x => ?_
      rw [eP]
      beta_reduce
      rcases o j with _ | p
      · exact (IsProj.const (fun _ : Fin K => (0 : V z))).hasCirc
      · have g : IsProj fun (t : I → Fin K → V lo) (a : Fin K) => pad (t p.2 a) := IsProj.pi fun a => pp.comp (by fun_prop)
        exact g.comp_circ (cp.comp_proj (f := fun w : Fin (2 ^ (2 * z)) → V n → A => w p.1 x) (by fun_prop))
    rwa [cV, Fintype.card_fin] at this
  have size := tb_size (γ := γ) (c := 2 * c + 8) hK hz (by omega)
  refine ⟨Fin (2 ^ (2 * z)) → V n → A, inferInstance, inferInstance, inferInstance, Fin (2 ^ (2 * z)) → Ω, inferInstance, inferInstance, P, S,
    cP.mono (le_trans (Nat.le_add_left _ _) size), fun y => ?_, ?_⟩
  · have g : HasCirc (fun (t : Fin (2 ^ (3 * z)) → V n → Fin K → V z) (x : V n) => ∑ i, ∏ a, S y i a (t i x a)) _ :=
      HasCirc.pi_const fun x => HasCirc.sum univ fun i _ => HasCirc.prod univ fun a _ =>
        (HasCirc.table (S y i a)).comp_proj (f := fun t : Fin (2 ^ (3 * z)) → V n → Fin K → V z => t i x a) (by fun_prop)
    refine (g.comp cP).mono (le_trans (le_of_eq ?_) size)
    simp only [cV, card_univ, Fintype.card_fin, len_fun, len_F2, mul_one]
  · have e (w : Fin (2 ^ (2 * z)) → V n → A) (y : Fin (2 ^ (2 * z)) → Ω) (x : V n) : ∑ i, ∏ a, S y i a (P w i x a) = ∑ p, f (y p) (w p x) := by
      simp only [ef]
      rw [← Fintype.sum_prod_type' fun p i => ∏ a, T (y p) i a (ptr (w p x) i a), ← ho]
      refine sum_congr rfl fun j _ => ?_
      rw [eP, eS]
      beta_reduce
      rcases o j with _ | p
      · exact prod_eq_zero (mem_univ ⟨0, K0⟩) rfl
      · exact prod_congr rfl fun a _ => congrArg (T (y p.1) p.2 a) (back _)
    simp only [e]
    exact prf

end BlockCiphers.LargeSBoxes
