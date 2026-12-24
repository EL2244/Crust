import NearLinearGoldreich.Identity.Referee.Merging

/-! # Removing coefficients (Lemma 13.4)

A constant number of levels of merging give a short digest that stands in for any one bit of a long string. A monomial
of degree D reads only D bits, so D copies of this digest stand in for it. -/
noncomputable section
namespace NearLinearGoldreich
open Filter Function Pke Pke.NormalForm

namespace Referee

/-- One level merges G lists, and multiplies their length by at most u⁴. -/
theorem serves_lists {u l f G : ℕ} (M : Masks u l f) (pos : 0 < G) (log : Nat.log 2 G + 2 ≤ u) :
    Serves f (2 * G * u) (l * u ^ 4) fun (b : Fin G) (q : Fin G → V l) => q b := by
  obtain ⟨e⟩ : Nonempty (Fin G ↪ V (Nat.log 2 G + 1)) :=
    Embedding.nonempty_of_card_le (by simpa using (Nat.lt_pow_succ_log_self one_lt_two G).le)
  refine (M.serves (Nat.log 2 G + 1)).comap (Nat.mul_le_mul ?_ M.k_le) ?_ (fun q => extend e q 0) fun b =>
    ⟨e b, fun p q eq => by simpa only [e.injective.extend_apply] using eq⟩
  · have := Nat.pow_log_le_self 2 pos.ne'
    rw [pow_succ]
    omega
  · have square : 0 < u * u := Nat.mul_pos (by omega) (by omega)
    calc _ ≤ l * u * (u * u) + l * u * u * u :=
          Nat.add_le_add (M.o_le.trans (Nat.le_mul_of_pos_right _ square)) (Nat.mul_le_mul (Nat.mul_le_mul M.o'_le log) M.k_le)
      _ = l * u ^ 3 * 2 := by ring
      _ ≤ l * u ^ 3 * u := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

/-- After t levels, the digest stands in for any one of G^t bits. -/
theorem serves_bits {f T G s : ℕ} (hf : 0 < f) :
    ∀ t, (∀ i < t, Serves f T (f * s ^ i * s) fun (b : Fin G) (q : Fin G → V (f * s ^ i)) => q b) →
      Serves f (t * T) (f * s ^ t) fun (a : Fin (G ^ t)) (p : V (G ^ t)) => p a
  | 0, _ => serves_self (fun p _ => p ⟨0, Nat.one_pos⟩) fun a p q eq => by
    rw [show a = ⟨0, Nat.one_pos⟩ from Fin.ext (Nat.lt_one_iff.1 a.2)]
    exact congrFun eq ⟨0, by simpa using hf⟩
  | t + 1, level =>
    ((serves_bits hf t fun i hi => level i (by omega)).tree (level t t.lt_succ_self)).comap (add_one_mul t T).ge (mul_assoc ..).le
      (fun p b a => p (finProdFinEquiv (a, b))) fun a => ⟨finProdFinEquiv.symm a, fun p q eq =>
        (congrArg p (finProdFinEquiv.apply_symm_apply a)).symm.trans (eq.trans (congrArg q (finProdFinEquiv.apply_symm_apply a)))⟩

/-- D copies of a digest for single bits stand in for any monomial of degree at most D. -/
theorem serves_monomials {f T m n : ℕ} (h : Serves f T m fun (a : Option (Fin n)) (p : V n) => a.elim 1 p) :
    ∀ D, Serves f (D * T) (D * m) fun (S : Fin D → Option (Fin n)) (p : V n) => monVal S p
  | 0 => serves_self 0 fun _ _ _ _ => by simp [monVal]
  | D + 1 => ((serves_monomials h D).pair h).comap (add_one_mul D T).ge (add_one_mul D m).ge id fun S =>
    ⟨(fun i => S i.succ, S 0), fun p q eq => by
      simp only [monVal, Fin.prod_univ_succ]
      exact congrArg (fun v : F2 × F2 => v.2 * v.1) eq⟩

/-- For large B, a digest as long as its B blocks stands in for any one of B^A bits. -/
theorem serves_one_bit (A : ℕ) : ∀ᶠ B : ℕ in atTop, ∀ n f, n ≤ B ^ A → 0 < f → f ≤ B ^ A →
    Serves f B (B * f) fun (a : Option (Fin n)) (p : V n) => a.elim 1 p := by
  -- There are 4A levels, and each merges u^a lists. This is between the fourth root and the square root of B.
  obtain ⟨a, ha⟩ : ∃ a, a = 8 * A + 2 := ⟨_, rfl⟩
  obtain ⟨u₀, masks⟩ := eventually_atTop.1 (exists_masks (2 * (2 * a) * (A + 1)))
  obtain ⟨u₁, log⟩ := log_pow_pow_le 1 a
  obtain ⟨B₀, root⟩ := exists_root (k := 2 * a) (by omega) (u₀ + u₁ + a)
  refine eventually_atTop.2 ⟨B₀, fun B hB n f hn pos hf => ?_⟩
  obtain ⟨u, large, low, high⟩ := root B hB
  have u_pos : 0 < u := by omega
  have small {e : ℕ} (he : e ≤ 2 * a) : u ^ e ≤ B := (Nat.pow_le_pow_right u_pos he).trans low
  have growth {i : ℕ} (hi : i ≤ 4 * A) : (u ^ 4) ^ i ≤ B := by rw [← pow_mul]; exact small (by omega)
  have bits := serves_bits (T := 2 * u ^ a * u) (G := u ^ a) (s := u ^ 4) pos (4 * A) fun i hi => by
    have s_pos : 0 < (u ^ 4) ^ i := by positivity
    obtain ⟨M⟩ := masks u (by omega) (f * (u ^ 4) ^ i) f (Nat.mul_pos pos s_pos)
      ((Nat.mul_le_mul hf (growth hi.le)).trans (pow_le_pow_mul high (A + 1))) (Nat.le_mul_of_pos_right _ s_pos)
    exact serves_lists M (by positivity) (by simpa using log u (by omega))
  have enough : n ≤ (u ^ a) ^ (4 * A) := hn.trans ((pow_le_pow_mul high A).trans_eq (by rw [← pow_mul]; congr 1; ring))
  refine bits.comap ?_ (by rw [mul_comm B]; exact Nat.mul_le_mul_left f (growth le_rfl)) (resize n _) ?_
  · calc _ = u ^ a * u * (8 * A) := by ring
      _ ≤ u ^ (a + 2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ B := small (by omega)
  · rintro (_ | i)
    · exact ⟨⟨0, by positivity⟩, fun _ _ _ => rfl⟩
    · exact ⟨i.castLE enough, fun p q eq => by simpa [resize_apply] using eq⟩

end Referee

/-- With T blocks y of f bits, a digest of m bits can stand in for every polynomial of degree D in a string p of n bits. -/
def RemovesCoefficients (n D T f m : ℕ) : Prop := ∃ ζ : V n → (Fin T → V f) → V m,
  ∀ (Ω : Type) (p : Ω → V n) (y : Ω → Fin T → V f),
    NormalForm.Poly D (bitsOf p) * Via y ≤ Via (fun ω => (ζ (p ω) (y ω), y ω)) ⊔ ⨆ i, Via fun ω => (p ω, update (y ω) i 0)

/-- **Lemma 13.4.** The digest is as long as the D B blocks together. -/
theorem removesCoefficients (A : ℕ) : ∀ᶠ B : ℕ in atTop, ∀ n D f, n ≤ B ^ A → 0 < f → f ≤ B ^ A →
    RemovesCoefficients n D (D * B) f (D * B * f) := by
  refine (Referee.serves_one_bit A).mono fun B one_bit n D f hn pos hf => ?_
  rw [mul_assoc]
  obtain ⟨ζ, standsIn⟩ := Referee.serves_monomials (one_bit n f hn pos hf) D
  refine ⟨ζ, fun Ω p y => ?_⟩
  rw [mul_comm (NormalForm.Poly D _)]
  refine mul_poly_le fun g hg S hS => ?_
  obtain ⟨F, hF⟩ := Via.exists_eq hg
  obtain ⟨T, hT⟩ := exists_monVal_eq_monom S hS
  obtain ⟨R, Ψ, split⟩ := Referee.standsIn_iff.1 (standsIn T) fun b y => F y * b
  rw [show (g * fun ω => monom S (p ω)) = (fun ω => R (ζ (p ω) (y ω)) (y ω)) + ∑ i, fun ω => Ψ i (p ω) (update (y ω) i 0) from
    funext fun ω => by rw [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, hF, ← hT]; exact split _ _]
  exact Submodule.add_mem_sup (fun ω ω' eq => congrArg (uncurry R) eq)
    (sum_mem fun i _ => Submodule.mem_iSup_of_mem i fun ω ω' eq => congrArg (uncurry (Ψ i)) eq)

end NearLinearGoldreich
