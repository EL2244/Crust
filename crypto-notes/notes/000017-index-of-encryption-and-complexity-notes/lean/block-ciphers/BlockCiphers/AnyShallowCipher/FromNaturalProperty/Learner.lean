import BlockCiphers.AnyShallowCipher.FromNaturalProperty.WeakLearner
import BlockCiphers.AnyShallowCipher.FromWitnesses.Learner
import BlockCiphers.Background.PolynomialBounds
import BlockCiphers.SchemeSecurity.Encryption.Ingredients

/-! The choice of the parameters for learning from a natural property, and the size of the learner. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Natural Pke.Asymp Classical

def weakLearnerSize (g n : ℕ) : ℕ := 2 * (2 ^ n + 2 ^ n * (n ^ g * (n + 1) * (2 ^ n * (n + 2) + 1))) + n ^ g + 4 * 2 ^ n * (n ^ g * (n + 1)) +
  (n + n ^ g * (n + 1) + 1 + n ^ g * (n + 1) * (n ^ g * (4 * n ^ g)) + 2 ^ n + 1)

theorem poly_bsize {lev U : ℕ → ℕ} (h : Asymp.Poly lev U) : Asymp.Poly lev fun n => boostedSize (U n) := by
  have c (k : ℕ) : Asymp.Poly lev fun _ => k := Asymp.Poly.const k
  have t : Asymp.Poly lev fun n => tt (U n) := ((c 4).mul h).pow 2
  have l : Asymp.Poly lev fun n => lam (U n) := (h.add (t.mul h)).add h
  have m : Asymp.Poly lev fun n => mm (U n) := ((c 32).mul (((c 4).mul h).pow 2)).mul (l.add (c 4))
  have p : Asymp.Poly lev fun n => pool (U n) := ((c 2).mul h).mul ((c 1).add l)
  have b : Asymp.Poly lev fun n => bb (U n) := (((m.mul ((c 4).mul h)).add t).add ((c 4).mul h)).add (c 2)
  have k : Asymp.Poly lev fun n => cc (U n) := ((((c 4).mul b).add (c 2)).pow 2).mul (((c 8).mul (((c 2).mul b).add (c 2))).add (c 8))
  exact (t.mul ((m.add (c 1)).mul (((h.mul p).add (c 1)).mul ((m.add (c 1)).mul (h.add ((c 7).mul k)))))).add k

theorem poly_size (g : ℕ) : Asymp.Poly (fun n : ℕ => n) fun n => boostedSize (weakLearnerSize g n) := by
  have c (k : ℕ) : Asymp.Poly (fun n : ℕ => n) fun _ => k := Asymp.Poly.const k
  have n : Asymp.Poly (fun n : ℕ => n) fun n => n := Poly.level
  have L : Asymp.Poly (fun n : ℕ => n) fun n => 2 ^ n := Poly.const_pow 2
  have P := n.pow g
  have κ := P.mul (n.add (c 1))
  exact poly_bsize (((((c 2).mul (L.add (L.mul (κ.mul ((L.mul (n.add (c 2))).add (c 1)))))).add P).add (((c 4).mul L).mul κ)).add
    (((((n.add κ).add (c 1)).add (κ.mul (P.mul ((c 4).mul P)))).add L).add (c 1)))

theorem learn_of_natural {n g v p E : ℕ} (n1 : 1 ≤ n) (hv : v ≤ n ^ g) (hp : p ≤ n ^ g) (hE : E ≤ n ^ g) (E0 : 0 < E) (φ : KeyedFormula v p)
    (deep : φ.depth ≤ g * (n.log2 + 1)) (nat : NaturalProperties.ExistsAt n ((4 * g + 7) * n.log2 + (4 * g + 7)) (2 ^ n)) :
    HasLearner φ E (boostedSize (weakLearnerSize g n)) := by
  obtain ⟨A, cA, dense, rej⟩ := natural_iff.1 (NaturalProperties.natural_iff.1 nat)
  have P0 : 0 < n ^ g := Nat.pow_pos n1
  obtain ⟨r, r1, r2, r3⟩ : ∃ r, 2 * p ≤ 2 ^ r ∧ 2 ^ r ≤ 4 * n ^ g ∧ r ≤ g * (n.log2 + 1) + 2 := by
    have a := Nat.log2_self_le P0.ne'
    have b := Nat.lt_log2_self (n := n ^ g)
    have c := (Nat.log2_lt P0.ne').2 ((pow_le_two_pow_log n g).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
    refine ⟨(n ^ g).log2 + 2, ?_, ?_, by omega⟩ <;> rw [pow_succ, pow_succ] at * <;> omega
  obtain ⟨M, des⟩ := design (n := n) r1
  let H (j : Fin p) (w : V n) : V r := ∑ q, w q • M j q
  have cardn : Fintype.card (V n) = 2 ^ n := by simp
  let e := Fintype.equivFinOfCardEq cardn
  have kap : E * (n + 1) ≤ n ^ g * (n + 1) := Nat.mul_le_mul_right _ hE
  have wk := weak H (T := cpt φ) (U := weakLearnerSize g n) dense E0 (fun key z => rej _ ?_) (rk := fun w => (e w).val)
    (fun w w' h => e.injective (Fin.ext h)) (fun w => (e w).2) (fun i hi => ⟨e.symm ⟨i, hi⟩, by simp⟩)
    (by have := Nat.mul_le_mul_left (4 * 2 ^ n) kap; unfold weakLearnerSize; omega)
  · generalize E * (n + 1) = κ at *
    have c1 : Fintype.card (V n × Fin κ × F2) = 2 ^ n * (κ * 2) := by simp
    obtain ⟨B, cB, hB⟩ := boost (by unfold weakLearnerSize; omega) (fun c => (circ_hyp H _ cA des c).mono (by
        have : 2 * (2 ^ n + 2 ^ n * (κ * (2 ^ n * (n + 2) + 1))) ≤ 2 * (2 ^ n + 2 ^ n * (n ^ g * (n + 1) * (2 ^ n * (n + 2) + 1))) := by gcongr
        unfold weakLearnerSize; omega))
      (by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (by unfold weakLearnerSize; omega))
      (by
        have c2 : Fintype.card (Seed κ p r × (V n → F2)) = 2 ^ (κ * (p * 2 ^ r) + 2 ^ n) := by
          simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, pow_add, mul_comm κ]
        have k2 : κ ≤ 2 ^ κ := Nat.lt_two_pow_self.le
        have c3 : 2 ^ n * (κ * 2) ≤ 2 ^ (n + κ + 1) := by rw [pow_succ, pow_add, mul_assoc]; gcongr
        have k3 : κ * (p * 2 ^ r) ≤ n ^ g * (n + 1) * (n ^ g * (4 * n ^ g)) := by gcongr
        rw [Fintype.card_option, Fintype.card_prod, c1, c2]
        have c4 := Nat.mul_le_mul_right (2 ^ (κ * (p * 2 ^ r) + 2 ^ n)) c3
        rw [← pow_add] at c4
        refine le_trans ?_ (Nat.pow_le_pow_right two_pos (show n + κ + 1 + (κ * (p * 2 ^ r) + 2 ^ n) + 1 ≤ _ by unfold weakLearnerSize; omega))
        have := Nat.two_pow_pos (n + κ + 1 + (κ * (p * 2 ^ r) + 2 ^ n))
        rw [pow_succ]; omega)
      (by
        have := Nat.mul_le_mul_left (2 ^ n) kap
        rw [c1, ← mul_assoc]; unfold weakLearnerSize; rw [mul_assoc 4]; omega) wk
    exact hasLearner_of_circuit φ cB hB
  · have lin (j : Fin p) (a : Fin r) : Dep (1 + (n.log2 + 1)) fun w : V n => H j w a :=
      (Dep.sum (g := fun q (w : V n) => w q * M j q a) (fun q => Dep.op (· * ·) (Dep.var 0 q) (Dep.const 0 _)) _ Finset.univ
        (by simpa using (Nat.lt_log2_self (n := n)).le)).congr fun w => by simp [H, Finset.sum_apply]
    have pt (l) (j : Fin p) : Dep (1 + (n.log2 + 1) + 2 * r) fun w : V n => pnt H z w l j :=
      (Dep.table r fun y => z l (j, y)).comp (lin j)
    have val (l) : Dep (1 + (n.log2 + 1) + 2 * r + φ.depth) fun w : V n => cpt φ key (pnt H z w l) :=
      (Dep.formula (g := Sum.elim (fun i _ => key i) fun j w => pnt H z w l j) (by rintro (i | i); exacts [Dep.const _ _, pt l i]) φ).congr
        fun w => congrArg φ.val (funext fun i => by rcases i with i | i <;> rfl)
    have card : E * (n + 1) ≤ 2 ^ ((g + 1) * (n.log2 + 1)) := by
      rw [Nat.add_mul, one_mul, pow_add]
      exact Nat.mul_le_mul (hE.trans (pow_le_two_pow_log n g)) Nat.lt_log2_self
    exact (Dep.sum val _ Finset.univ (by simpa using card)).mono (by nlinarith [Nat.zero_le n.log2])

end BlockCiphers.AnyShallowCipher
