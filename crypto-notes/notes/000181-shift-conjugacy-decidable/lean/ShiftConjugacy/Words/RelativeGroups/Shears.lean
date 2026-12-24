import ShiftConjugacy.Background.Letters
/-!
# Conjugates of letters

Over any commutative ring, a conjugate of a letter is a shear I + v w, where the column v is unimodular and w v = 0.
Suslin's identity cuts the row w into rows with two entries each, which leaves a third index free for a commutator.
This proves Lemma 7.1(a) (`suslin`). The cutting is done for any monoid of matrices (`ShearRules`), because `OneLevel`
needs it again.
-/
namespace ShiftConjugacy.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {u v v' w w' : ι → R} {P P' Q : Matrix ι ι R} {i j l : ι} {a b c d : R} {p : R → Prop}

/-- There are at least three indices. -/
class ThreeIndices (ι : Type) : Prop where
  third : ∀ i j : ι, ∃ l, l ≠ i ∧ l ≠ j
export ThreeIndices (third)

/-- I + v w. -/
def shear (v w : ι → R) : Matrix ι ι R := 1 + vecMulVec v w

theorem shear_apply : shear v w i j = (if i = j then 1 else 0) + v i * w j := rfl

@[simp] theorem shear_zero : shear v 0 = 1 := by simp [shear]

theorem shear_mul (h : w ⬝ᵥ v' = 0) : shear v w * shear v' w' = 1 + vecMulVec v w + vecMulVec v' w' := by
  simp [shear, mul_add, add_mul, vecMulVec_mul_vecMulVec, h]

theorem shear_add_right (h : w ⬝ᵥ v = 0) : shear v (w + w') = shear v w * shear v w' := by
  rw [shear_mul h, shear, vecMulVec_add, add_assoc]

theorem shear_add_left (h : w ⬝ᵥ v' = 0) : shear (v + v') w = shear v w * shear v' w := by
  rw [shear_mul h, shear, add_vecMulVec, add_assoc]

theorem shear_mul_neg (h : w ⬝ᵥ v = 0) : shear v w * shear v (-w) = 1 := by
  rw [← shear_add_right h]; simp

theorem shear_conj (h : P * P' = 1) : P * shear v w * P' = shear (P *ᵥ v) (w ᵥ* P') := by
  rw [shear, mul_add, add_mul, mul_one, h, mul_vecMulVec, vecMulVec_mul, shear]

theorem shear_conj_shear (h : w' ⬝ᵥ v' = 0) :
    shear v' w' * shear v w * (shear v' w')⁻¹ = shear (v + (w' ⬝ᵥ v) • v') (w - (w ⬝ᵥ v') • w') := by
  rw [inv_eq_right_inv (shear_mul_neg h), shear_conj (shear_mul_neg h)]
  congr 1
  · rw [shear, add_mulVec, one_mulVec, vecMulVec_mulVec]; ext i; simp [mul_comm]
  · rw [shear, vecMul_add, vecMul_one, vecMul_vecMulVec, smul_neg, sub_eq_add_neg]

/-- Evaluates vectors and shears at indices and finishes with grind. -/
macro "entries" : tactic => `(tactic|
  (simp only [shear_apply, letter_apply, letter_mul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.single_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, Function.update_apply,
    Matrix.one_apply, add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct] <;>
    grind (splits := 30) (ematch := 0)))

theorem letter_eq_shear (i j : ι) (a : R) : 𝐞 i j a = shear (Pi.single i 1) (Pi.single j a) := by
  ext k l; entries

/-- If v and w have disjoint supports, then I + v w is a product of letters, one for each entry. -/
theorem shear_word (h : ∀ i, v i = 0 ∨ w i = 0) (hp : ∀ i j, p (v i * w j)) : WordWith p (shear v w) :=
  Separated.word ⟨fun i => v i ≠ 0, fun i j => by rw [vecMulVec_apply]; have := h j; grind⟩ hp

theorem dot_of_disjoint (h : ∀ i, v i = 0 ∨ w i = 0) : w ⬝ᵥ v = 0 :=
  sum_eq_zero fun i _ => by rcases h i with h | h <;> simp [h]

/-- Read `M v w` as "I + v w lies in a given monoid of matrices". The monoid is to contain the shears whose
row and column have disjoint supports. -/
structure ShearRules (M : (ι → R) → (ι → R) → Prop) : Prop where
  separated : ∀ {v w}, (∀ i, v i = 0 ∨ w i = 0) → M v w
  add_left : ∀ {v v' w}, w ⬝ᵥ v' = 0 → M v w → M v' w → M (v + v') w
  add_right : ∀ {v w w'}, w ⬝ᵥ v = 0 → M v w → M v w' → M v (w + w')
  neg : ∀ {v w}, M v (-w) → M (-v) w

/-- The rules hold for I + d v w, in any monoid that contains the letters with entries in an ideal that contains d. -/
theorem shearRules {A : Matrix ι ι R → Prop} {q : Ideal R} (hd : d ∈ q) (hL : ∀ P, WordWith (· ∈ q) P → A P)
    (hm : ∀ P Q, A P → A Q → A (P * Q)) : ShearRules fun v w => A (shear v (d • w)) where
  separated h := hL _ (shear_word (fun i => (h i).imp id fun h => by simp [h])
    fun i j => q.mul_mem_left _ (q.mul_mem_right _ hd))
  add_left h h1 h2 := by rw [shear_add_left (by simp [h])]; exact hm _ _ h1 h2
  add_right h h1 h2 := by rw [smul_add, shear_add_right (by simp [h])]; exact hm _ _ h1 h2
  neg h := by convert h using 1; ext i j; simp [shear_apply]

section
variable {M : (ι → R) → (ι → R) → Prop} (hM : ShearRules M)
include hM

/-- The column may be changed wherever the row is 0. -/
theorem ShearRules.change (h' : M v' w) (h : ∀ i, v i = v' i ∨ w i = 0) : M v w := by
  have h0 : ∀ i, (v - v') i = 0 ∨ w i = 0 := fun i => (h i).imp sub_eq_zero.2 id
  simpa using hM.add_left (dot_of_disjoint h0) h' (hM.separated h0)

theorem ShearRules.sum {f : ι → ι → R} (h : ∀ i, f i ⬝ᵥ v = 0 ∧ M v (f i)) :
    (∑ i, f i) ⬝ᵥ v = 0 ∧ M v (∑ i, f i) :=
  sum_induction f (fun w => w ⬝ᵥ v = 0 ∧ M v w) (fun _ _ h h' => ⟨by simp [h.1, h'.1], hM.add_right h.1 h.2 h'.2⟩)
    ⟨by simp, hM.separated fun _ => .inr rfl⟩ fun i _ => h i

/-- **Suslin's decomposition.** If u v = 1 and w v = 0, then w is a sum of rows with two entries that kill v. For
each of them a third entry of v may be given any value `c`, so it is enough to treat such pairs. -/
theorem ShearRules.of_unimodular [ThreeIndices ι] (c : R) (h : ∀ v w l, v l = c → w l = 0 → w ⬝ᵥ v = 0 → M v w)
    (hu : u ⬝ᵥ v = 1) (hw : w ⬝ᵥ v = 0) : M v w := by
  have e : w = ∑ i, ∑ j, (Pi.single i (w i * (u j * v j)) - Pi.single j (w i * v i * u j) : ι → R) := by
    ext k
    simp only [Finset.sum_apply, Pi.sub_apply, sum_sub_distrib]
    rw [sum_comm]
    simp only [sum_pi_single, mem_univ, ite_true, ← mul_sum, ← sum_mul]
    change w k = w k * (u ⬝ᵥ v) - (w ⬝ᵥ v) * u k
    rw [hu, hw]; ring
  rw [e]
  refine (hM.sum fun i => hM.sum fun j => ⟨by entries, ?_⟩).2
  obtain ⟨l, hi, hj⟩ := third i j
  exact hM.change (h (Function.update v l c) _ l (by simp) (by simp [hi, hj]) (by entries)) fun k => by entries

omit hM in
/-- The pairs that come from conjugating a letter by the opposite letter with entry c. -/
def OppositePairs (M : (ι → R) → (ι → R) → Prop) (c : R) : Prop :=
  ∀ i j v b, i ≠ j → v j = 1 → v i = c → M v (Pi.single i b - Pi.single j (b * c))

/-- If v has an entry 1, then I + v w is a product of conjugates of letters by opposite letters. -/
theorem ShearRules.of_oppositePairs (hl : v l = 1) (h : ∀ i, OppositePairs M (v i)) (hw : w ⬝ᵥ v = 0) : M v w := by
  have e : w = ∑ i, (Pi.single i (w i) - Pi.single l (w i * v i) : ι → R) := by
    ext k
    simp only [Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, sum_pi_single, mem_univ, ite_true]
    have : ∑ i, w i * v i = 0 := hw
    by_cases hk : k = l <;> simp [hk, this]
  rw [e]
  refine (hM.sum fun i => ⟨by simp [hl], ?_⟩).2
  by_cases hi : i = l
  · exact hM.separated fun k => .inr (by simp [hi, hl])
  · exact h i i l v _ hi hl rfl

theorem ShearRules.oppositePairs_zero : OppositePairs M 0 :=
  fun i j v b _ _ _ => hM.separated fun k => by entries

/-- If conjugation by the opposite letter with entry 1 is allowed, the allowed entries form a group. -/
theorem ShearRules.oppositePairs_sub [ThreeIndices ι] (h1 : OppositePairs M 1) (hc : OppositePairs M c)
    (hd : OppositePairs M d) : OppositePairs M (c - d) := by
  intro i j v b hij hj hi
  obtain ⟨l, li, lj⟩ := third i j
  have h0 := hM.oppositePairs_zero
  have m1 : M (fun k => if k = i then c else 1) (Pi.single i b - Pi.single j (b * (c - d)) - Pi.single l (b * d)) :=
    hM.of_oppositePairs (l := l) (by simp [li]) (fun k => by split_ifs <;> assumption) (by entries)
  have m2 : M (fun k => if k = i then d else if k = j then 0 else 1)
      (-(Pi.single i b - Pi.single j (b * (c - d)) - Pi.single l (b * d))) :=
    hM.of_oppositePairs (l := l) (by simp [li, lj]) (fun k => by split_ifs <;> assumption) (by entries)
  have m3 := hM.add_right (w' := Pi.single l (b * d)) (by entries) (hM.add_left (by entries) m1 (hM.neg m2))
    (hM.separated fun k => by entries)
  rw [sub_add_cancel] at m3
  exact hM.change m3 fun k => by entries

end

/-- A conjugate of a letter is a shear along a unimodular column. -/
theorem conj_letter_eq_shear (h : P * P' = 1) (hij : i ≠ j) (d : R) :
    ∃ u v w : ι → R, u ⬝ᵥ v = 1 ∧ w ⬝ᵥ v = 0 ∧ P * 𝐞 i j d * P' = shear v (d • w) := by
  have h' : P' * P = 1 := mul_eq_one_comm.1 h
  refine ⟨P' i, fun k => P k i, P' j, ?_, ?_, ?_⟩
  · exact (congrFun (congrFun h' i) i).trans (one_apply_eq i)
  · exact (congrFun (congrFun h' j) i).trans (one_apply_ne hij.symm)
  · rw [letter_eq_shear, shear_conj h, mulVec_single_one, single_vecMul]; rfl

/-- If v and w vanish at `l`, then I + ab v w is the commutator of I + a v e_l and I + b e_lᵀ w. -/
theorem shear_commutator {q : Ideal R} (ha : a ∈ q) (hb : b ∈ q) (hv : v l = 0) (hw : w l = 0)
    (orthogonal : w ⬝ᵥ v = 0) : WordWith (· ∈ q) (shear v ((a * b) • w)) := by
  have column : WordWith (· ∈ q) (shear v (a • (Pi.single l 1 : ι → R))) :=
    shear_word (fun k => by entries) fun _ _ => q.mul_mem_left _ (q.mul_mem_right _ ha)
  have row (c) : WordWith (· ∈ q) (shear (Pi.single l c) (b • w)) :=
    shear_word (fun k => by entries) fun _ _ => q.mul_mem_left _ (q.mul_mem_right _ hb)
  have commutator := ((column.mul (row 1)).mul (column.inv' fun _ => neg_mem)).mul (row (-1))
  rw [shear_conj_shear (by simp [hv]), smul_dotProduct b w v, orthogonal, smul_zero, zero_smul, sub_zero,
    ← shear_add_left (by simp [hw])] at commutator
  convert commutator using 1
  ext k m; entries

/-- **Lemma 7.1(a).** A conjugate of a letter with entry ab, for a and b in an ideal, is a product of letters with
entries in the ideal. -/
theorem suslin [ThreeIndices ι] {q : Ideal R} (h : P * P' = 1) (hij : i ≠ j) (ha : a ∈ q) (hb : b ∈ q) :
    WordWith (· ∈ q) (P * 𝐞 i j (a * b) * P') := by
  obtain ⟨u, v, w, hu, hw, e⟩ := conj_letter_eq_shear h hij (a * b)
  have rules := shearRules (ι := ι) (A := WordWith (· ∈ q)) (q.mul_mem_left a hb) (fun _ => id)
    fun _ _ => WordWith.mul
  rw [e]
  exact rules.of_unimodular 0 (fun _ _ _ => shear_commutator ha hb) hu hw

end
end ShiftConjugacy.WordGroups
