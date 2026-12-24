import Game
/-! Corollary 4(i): m real items and two dummies, factors uniform in A_(m+2), fixed permutations between stages. -/
namespace ShuffleMix
open Finset Equiv

/-- x = s_B c_B ⋯ s_1 c_1 s_0 -/
def spaced {n : ℕ} (c : ℕ → Perm (Fin n)) : (B : ℕ) → (Fin (B + 1) → alternatingGroup (Fin n)) → Perm (Fin n)
  | 0, s => s 0
  | B + 1, s => s (Fin.last _) * c (B + 1) * spaced c B (Fin.init s)

/-- the positions of the first m items -/
def positions {m : ℕ} (x : Perm (Fin (m + 2))) : Fin m ↪ Fin (m + 2) :=
  (Fin.castAddEmb 2).trans x.toEmbedding

/-- p if all tests pass, and the factors and results otherwise -/
def outputD {G X : Type*} {k : ℕ} (s : Fin k → G) (r : Fin k → Bool) (p : X) :
    ((Fin k → G) × (Fin k → Bool)) ⊕ X :=
  if r = fun _ => true then .inr p else .inl (s, r)

variable {m : ℕ}

open Classical in
/-- Real shows where the real items went -/
noncomputable def realD (f : ℕ → alternatingGroup (Fin (m + 2)) → ℝ) (c : ℕ → Perm (Fin (m + 2))) (B : ℕ)
    (o : ((Fin (B + 1) → alternatingGroup (Fin (m + 2))) × (Fin (B + 1) → Bool)) ⊕ (Fin m ↪ Fin (m + 2))) : ℝ :=
  ∑ s, ∑ r, if outputD s r (positions (spaced c B s)) = o then weight f s r else 0

open Classical in
/-- Ideal shows a uniform injection u of the real items into the positions -/
noncomputable def idealD (f : ℕ → alternatingGroup (Fin (m + 2)) → ℝ) (B : ℕ)
    (o : ((Fin (B + 1) → alternatingGroup (Fin (m + 2))) × (Fin (B + 1) → Bool)) ⊕ (Fin m ↪ Fin (m + 2))) : ℝ :=
  ∑ s, ∑ r, ∑ u : Fin m ↪ Fin (m + 2),
    if outputD s r u = o then weight f s r / Fintype.card (Fin m ↪ Fin (m + 2)) else 0

/-- c_B ⋯ c_1 -/
def shift {n : ℕ} (c : ℕ → Perm (Fin n)) : ℕ → Perm (Fin n)
  | 0 => 1
  | B + 1 => c (B + 1) * shift c B

lemma spaced_eq {n : ℕ} (c : ℕ → Perm (Fin n)) (B : ℕ) (s : Fin (B + 1) → alternatingGroup (Fin n)) :
    spaced c B s = (product (fun t => (MulAut.conjNormal (c t)).toEquiv) B s : alternatingGroup _) * shift c B := by
  induction B with
  | zero => simp [spaced, product, shift]
  | succ B ih => simp [spaced, product, shift, ih, mul_assoc]

lemma positions_bijective (C : Perm (Fin (m + 2))) :
    Function.Bijective fun x : alternatingGroup (Fin (m + 2)) => positions ((x : Perm (Fin (m + 2))) * C) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    set z : Perm (Fin (m + 2)) := ((y : Perm _) * C)⁻¹ * (x * C) with hz
    have fixes : ∀ i : Fin m, z (Fin.castAdd 2 i) = Fin.castAdd 2 i := fun i => by
      have : ((x : Perm (Fin (m + 2))) * C) (Fin.castAdd 2 i) = ((y : Perm (Fin (m + 2))) * C) (Fin.castAdd 2 i) :=
        DFunLike.congr_fun h i
      rw [hz, Perm.mul_apply, this]; exact Equiv.symm_apply_apply _ _
    have small : z.support.card ≤ 2 := by
      have sub : z.support ⊆ (univ.map (Fin.castAddEmb 2))ᶜ := fun j hj => by
        rw [mem_compl, mem_map]
        rintro ⟨i, -, rfl⟩
        exact Perm.mem_support.1 hj (fixes i)
      simpa [card_compl] using card_le_card sub
    have even : Perm.sign z = 1 := by
      have hx : Perm.sign (x : Perm (Fin (m + 2))) = 1 := x.2
      have hy : Perm.sign (y : Perm (Fin (m + 2))) = 1 := y.2
      simp [hz, hx, hy]
    have one : z = 1 := by
      rcases small.eq_or_lt with e | l
      · rw [(Perm.card_support_eq_two.1 e).sign_eq] at even; exact absurd even (by decide)
      · exact Perm.card_support_le_one.1 (by omega)
    exact Subtype.ext (mul_right_cancel (inv_mul_eq_one.1 one)).symm
  · have a := two_mul_card_alternatingGroup (α := Fin (m + 2))
    have b := Nat.factorial_mul_descFactorial (n := m + 2) (k := m) (by omega)
    rw [Fintype.card_perm, Fintype.card_fin] at a
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [show m + 2 - m = 2 by omega, Nat.factorial_two] at b
    omega

/-- hiding the two dummies turns the game on A_(m+2) into the game on arrangements -/
theorem distance_dummies (f : ℕ → alternatingGroup (Fin (m + 2)) → ℝ) (c : ℕ → Perm (Fin (m + 2))) (B : ℕ) :
    distance (realD f c B) (idealD f B) =
      distance (real f (fun t => (MulAut.conjNormal (c t)).toEquiv) B) (ideal f B) := by
  let φ := Equiv.ofBijective _ (positions_bijective (shift c B))
  have out : ∀ (s : Fin (B + 1) → alternatingGroup (Fin (m + 2))) r x o,
      outputD s r (φ x) = (Equiv.refl _).sumCongr φ o ↔ output s r x = o := fun s r x o => by
    have : outputD s r (φ x) = (Equiv.refl _).sumCongr φ (output s r x) := by
      unfold outputD output; split_ifs <;> rfl
    rw [this, Equiv.apply_eq_iff_eq]
  unfold distance
  rw [← ((Equiv.refl _).sumCongr φ).sum_comp]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  congr 2
  · refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => if_congr ?_ rfl rfl
    rw [spaced_eq]; exact out s r _ o
  · refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    rw [← φ.sum_comp, ← Fintype.card_congr φ]
    exact sum_congr rfl fun u _ => if_congr (out s r u o) rfl rfl

/-- Corollary 4(i), given Quasi for the alternating group -/
theorem dummies_bound (D : ℝ) (hD : 0 < D) (H : Quasi (alternatingGroup (Fin (m + 2))) D)
    (f : ℕ → alternatingGroup (Fin (m + 2)) → ℝ) (hf : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1)
    (c : ℕ → Perm (Fin (m + 2))) (B : ℕ) :
    distance (realD f c B) (idealD f B) ^ 2 ≤ 1 / (4 ^ (B + 2) * D ^ B) := by
  rw [distance_dummies]; exact game_bound D hD H f hf _ B

/-- 1,022 real items, two dummies and eight stages reach 2^-40. -/
theorem eight_stages_dummies (f : ℕ → alternatingGroup (Fin (1022 + 2)) → ℝ)
    (hf : ∀ t x, 0 ≤ f t x ∧ f t x ≤ 1) (c : ℕ → Perm (Fin (1022 + 2))) :
    distance (realD f c 7) (idealD f 7) ≤ 1 / 2 ^ 40 := by
  rw [distance_dummies]; exact eight_stages f hf _
end ShuffleMix
#print axioms ShuffleMix.dummies_bound
#print axioms ShuffleMix.eight_stages_dummies
