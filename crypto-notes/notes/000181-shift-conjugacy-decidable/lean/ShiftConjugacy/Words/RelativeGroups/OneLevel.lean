import ShiftConjugacy.Words.RelativeGroups.Commutation
/-!
# One level of the filtration by the groups EL(t^k)

This file has the algebra of Lemma 7.2, over any commutative ring. Pass to a quotient of EL that kills EL(t^(k+1)) and
in which opposite letters e_ij(tx) and e_ji(t^k y) commute. We show that an element of EL(t^k) is then determined by its
matrix modulo t^(k+1).

The paper counts generators. Here there is a normal form: a word in letters divisible by t^k, which accounts for the
entries off the diagonal, times a shear I + 𝟙 w along the column of ones, which accounts for the diagonal.
-/
namespace ShiftConjugacy.WordGroups
open Matrix Finset
noncomputable section
variable {R R' G ι : Type} [CommRing R] [CommRing R'] [Group G] [Fintype ι] [DecidableEq ι]
  {w : ι → R} {P Q L : Matrix ι ι R} {i j k l : ι} {a b c d : R} {q m : Ideal R} {N : Matrix ι ι R → Prop}
  {φ : Matrix ι ι R → G} {f : R →+* R'}

/-- What is needed of the quotient φ. In the application m = (t), q = (t^k), and f is reduction modulo t^(k+1). -/
structure Layer (φ : Matrix ι ι R → G) (f : R →+* R') (m q : Ideal R) : Prop extends WordHom φ where
  kills : Kills φ (f · = 0)
  ker : ∀ P, InEL P → φ P = 1 → P.map f = 1
  le : ∀ {a}, a ∈ q → a ∈ m
  mul_vanishes : ∀ {a b}, a ∈ m → b ∈ q → f (a * b) = 0
  exists_int : ∀ c : R, ∃ n : ℤ, c - n ∈ m
  opposite : ∀ {i j a b}, i ≠ j → a ∈ m → b ∈ q → Commute (φ (𝐞 i j a)) (φ (𝐞 j i b))

theorem sub_one_mem (h : WordWith (· ∈ q) L) (k l : ι) : L k l - (if k = l then 1 else 0) ∈ q := by
  induction h with
  | one => simp [Matrix.one_apply]
  | step _ ha _ ih =>
    rw [letter_mul_apply, add_sub_right_comm]
    refine add_mem ih ?_
    split_ifs
    exacts [q.mul_mem_right _ ha, zero_mem _]

/-! ## Shears along the column of ones -/

/-- A word that takes the basis vector at o to the vector of ones. -/
def spread (R : Type) [CommRing R] (o : ι) : Matrix ι ι R := shear (1 - Pi.single o 1) (Pi.single o 1)

theorem inEL_spread (o : ι) : InEL (spread R o) := shear_word (fun k => by entries) fun _ _ => trivial

/-- I + 𝟙 w is conjugate to a word whose letters have entries among those of w. -/
theorem ones_conj (o : ι) (hw : w ⬝ᵥ 1 = 0) (hq : ∀ i, w i ∈ q) :
    ∃ L, WordWith (· ∈ q) L ∧ shear 1 w = spread R o * L * (spread R o)⁻¹ := by
  refine ⟨shear (Pi.single o 1) (w - Pi.single o (w o)),
    shear_word (fun k => by entries) fun i j => q.mul_mem_left _ ?_, ?_⟩
  · by_cases h : j = o <;> simp [h, hq]
  · rw [spread, shear_conj_shear (by simp), sub_dotProduct, dotProduct_sub w, hw, dotProduct_single w]
    congr 1 <;> ext k <;> entries

theorem inEL_ones [Nonempty ι] (hw : w ⬝ᵥ 1 = 0) : InEL (shear 1 w) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨L, hL, e⟩ := ones_conj (q := ⊤) o hw fun _ => trivial
  exact e ▸ ((inEL_spread o).mul (inEL_of hL)).mul (inEL_spread o).inv

/-- Modulo the kernel of φ, the element P is a word in letters of `q` times a shear I + 𝟙 w with w over `q`. -/
def HasNormalForm (φ : Matrix ι ι R → G) (q : Ideal R) (P : Matrix ι ι R) : Prop :=
  InEL P ∧ ∃ (L : Matrix ι ι R) (w : ι → R),
    WordWith (· ∈ q) L ∧ w ⬝ᵥ 1 = 0 ∧ (∀ i, w i ∈ q) ∧ φ P = φ L * φ (shear 1 w)

section
variable (H : Layer φ f m q)
include H

/-! ## The factors of a normal form commute, and can be read off their matrices -/

theorem Layer.commute_words (hP : WordWith (· ∈ q) P) (hQ : WordWith (· ∈ q) Q) : Commute (φ P) (φ Q) :=
  H.toWordHom.commute hQ fun i j a hij ha => (H.toWordHom.commute hP fun k l b hkl hb => by
    by_cases h : j = k ∧ i = l
    · rw [← h.1, ← h.2]; exact H.opposite hij (H.le ha) hb
    · exact H.toWordHom.commute_of_not_opposite H.kills hij hkl h (H.mul_vanishes (H.le ha) hb)).symm

theorem Layer.commute_ones [ThreeIndices ι] (hw : w ⬝ᵥ 1 = 0) (hq : ∀ i, w i ∈ q) (hP : WordWith (· ∈ q) P) :
    Commute (φ (shear 1 w)) (φ P) := by
  refine H.toWordHom.commute hP fun i j a hij ha => ?_
  obtain ⟨o, oi, oj⟩ := third i j
  obtain ⟨L, hL, e⟩ := ones_conj o hw hq
  have h1 : WordWith (· ∈ q) (𝐞 i j a * 𝐞 i o a) := (WordWith.letter oi.symm ha).step hij ha
  have e' : 𝐞 i j a = spread R o * (𝐞 i j a * 𝐞 i o a) * (spread R o)⁻¹ := by
    rw [letter_eq_shear i j, letter_eq_shear i o, ← shear_add_right (by entries), spread, shear_conj_shear (by simp)]
    congr 1 <;> ext k <;> entries
  rw [e, e', H.toWordHom.conj (inEL_spread o) (inEL_of hL), H.toWordHom.conj (inEL_spread o) (inEL_of h1)]
  exact (H.commute_words hL h1).conj _

/-- Modulo the next level, multiplying by a letter adds its entry. -/
theorem Layer.entry (hL : WordWith (· ∈ q) L) (ha : a ∈ q) (k l : ι) :
    f ((𝐞 i j a * L) k l) = f (L k l) + if k = i ∧ l = j then f a else 0 := by
  have := H.mul_vanishes (H.le ha) (sub_one_mem hL j l)
  simp only [letter_mul_apply, map_add, map_mul, map_sub, apply_ite f, map_zero, map_one] at this ⊢
  grind

theorem Layer.diag (hL : WordWith (· ∈ q) L) (k : ι) : f (L k k) = 1 := by
  induction hL with
  | one => simp
  | step hij ha hL ih => rw [H.entry hL ha, ih, ite_eq_right fun h => hij (h.1.symm.trans h.2), add_zero]

/-- Turn the entries of a matrix at the places `u` into letters, and multiply their images. Putting one more letter in
front of the matrix puts it in front of the product, since the factors commute. -/
theorem Layer.prod_entries (hL : WordWith (· ∈ q) L) (hij : i ≠ j) (ha : a ∈ q) {u : List (ι × ι)} (nodup : u.Nodup)
    (off : ∀ x ∈ u, x.1 ≠ x.2) : (u.map fun x => φ (𝐞 x.1 x.2 ((𝐞 i j a * L) x.1 x.2))).prod =
      (if (i, j) ∈ u then φ (𝐞 i j a) else 1) * (u.map fun x => φ (𝐞 x.1 x.2 (L x.1 x.2))).prod := by
  have hφ := H.toWordHom
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨k, l⟩ := x
    have hkl : k ≠ l := off (k, l) (by simp)
    rw [List.nodup_cons] at nodup
    simp only [List.map_cons, List.prod_cons, List.mem_cons]
    rw [ih nodup.2 fun x hx => off x (by simp [hx])]
    by_cases here : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := here
      rw [hφ.congr (b := a + L k l) H.kills hkl (by rw [map_sub, H.entry hL ha]; simp [add_comm]), hφ.add hkl]
      simp [nodup.1, mul_assoc]
    · rw [hφ.congr (b := L k l) H.kills hkl (by rw [map_sub, H.entry hL ha, ite_eq_right here]; simp)]
      simp only [show (i, j) ≠ (k, l) by grind, false_or]
      split_ifs
      · exact (H.commute_words (.letter hkl (by simpa [hkl] using sub_one_mem hL k l)) (.letter hij ha)).left_comm _
      · simp

/-- A word in letters of `q` equals the product of the letters that are read off its matrix. So it is trivial if the
matrix is. -/
theorem Layer.word_eq_one (hL : WordWith (· ∈ q) L) (congruent : L.map f = 1) : φ L = 1 := by
  obtain ⟨u, nodup, mem⟩ : ∃ u : List (ι × ι), u.Nodup ∧ ∀ x, x ∈ u ↔ x.1 ≠ x.2 :=
    ⟨(univ.filter fun x : ι × ι => x.1 ≠ x.2).toList, nodup_toList _, by simp⟩
  have read (L : Matrix ι ι R) (h : L.map f = 1) : (u.map fun x => φ (𝐞 x.1 x.2 (L x.1 x.2))).prod = 1 :=
    List.prod_eq_one <| List.forall_mem_map.2 fun x hx =>
      H.kills _ _ _ ((mem x).1 hx) ((congrFun₂ h x.1 x.2).trans (one_apply_ne ((mem x).1 hx)))
  rw [← read L congruent]
  clear congruent
  induction hL with
  | one => rw [read 1 (map_one_matrix f), H.toWordHom.one]
  | step hij ha hL ih =>
    rw [H.prod_entries hL hij ha nodup fun x => (mem x).1, ite_eq_left ((mem _).2 hij), ← ih,
      H.mul (inEL_letter hij) (inEL_of hL)]

theorem Layer.ones_eq_one [Nonempty ι] (hw : w ⬝ᵥ 1 = 0) (zero : ∀ i, f (w i) = 0) : φ (shear 1 w) = 1 := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨L, hL, e⟩ := ones_conj (q := RingHom.ker f) o hw fun i => RingHom.mem_ker.2 (zero i)
  rw [e, H.toWordHom.conj (inEL_spread o) (inEL_of hL), H.toWordHom.eq_one H.kills (hL.mono fun _ => RingHom.mem_ker.1),
    mul_one, mul_inv_cancel]

/-! ## Every element of EL(q) has a normal form -/

theorem Layer.normalForm_of_word (hP : InEL P) (hL : WordWith (· ∈ q) L) (e : φ P = φ L) : HasNormalForm φ q P :=
  ⟨hP, L, 0, hL, by simp, fun _ => zero_mem q, by rw [shear_zero, H.toWordHom.one, mul_one, e]⟩

variable [ThreeIndices ι] [Nonempty ι]

theorem Layer.normalForm_mul : HasNormalForm φ q P → HasNormalForm φ q Q → HasNormalForm φ q (P * Q) := by
  rintro ⟨hP, L, w, hL, hw, hq, e⟩ ⟨hQ, L', w', hL', hw', hq', e'⟩
  refine ⟨hP.mul hQ, L * L', w + w', hL.mul hL', by rw [add_dotProduct, hw, hw', add_zero],
    fun i => add_mem (hq i) (hq' i), ?_⟩
  rw [H.mul hP hQ, e, e', shear_add_right hw, H.mul (inEL_ones hw) (inEL_ones hw'),
    H.mul (inEL_of hL) (inEL_of hL'), (H.commute_ones hw hq hL').mul_mul_mul_comm]

/-- A conjugate of a letter has a normal form. By Suslin's decomposition it is enough to conjugate by an opposite
letter. Its entry is an integer plus an element of `m`. -/
theorem Layer.normalForm_conj (hP : InEL P) (hij : i ≠ j) (hd : d ∈ q) : HasNormalForm φ q (P * 𝐞 i j d * P⁻¹) := by
  have hφ := H.toWordHom
  let M (v w : ι → R) : Prop := HasNormalForm φ q (shear v (d • w))
  have hM : ShearRules M :=
    shearRules hd (fun L hL => H.normalForm_of_word (inEL_of hL) hL rfl) fun _ _ => H.normalForm_mul
  -- The entry 1 gives a shear along the column of ones, up to letters.
  have one : OppositePairs M 1 := fun i j v b hij hj hi => by
    have sum : (d • (Pi.single i b - Pi.single j (b * 1) : ι → R)) ⬝ᵥ 1 = 0 := by entries
    exact hM.change (v' := 1) ⟨inEL_ones sum, 1, _, .one, sum, fun _ => q.mul_mem_right _ hd, by rw [hφ.one, one_mul]⟩
      fun k => by entries
  have integer (n : ℤ) : OppositePairs M (n : R) := by
    induction n using Int.induction_on with
    | zero => simpa using hM.oppositePairs_zero
    | succ n ih => simpa using hM.oppositePairs_sub one ih (hM.oppositePairs_sub one hM.oppositePairs_zero one)
    | pred n ih => simpa using hM.oppositePairs_sub one ih one
  -- An entry in m gives a letter that commutes.
  have small (c) (hc : c ∈ m) : OppositePairs M c := fun i j v b hij hj hi => by
    have hb := q.mul_mem_right b hd
    have conjugate := H.normalForm_of_word (P := 𝐞 i j c * 𝐞 j i (d * b) * (𝐞 i j c)⁻¹) (by in_EL)
      (.letter hij.symm hb) (by rw [hφ.conj (by in_EL) (by in_EL), (H.opposite hij hc hb).eq, mul_inv_cancel_right])
    refine hM.change (v' := Pi.single j 1 + Pi.single i c) (cast (congrArg (HasNormalForm φ q) ?_) conjugate)
      fun k => by entries
    rw [letter_eq_shear i j, letter_eq_shear j i, shear_conj_shear (by entries)]
    congr 1 <;> ext k <;> entries
  have all (c : R) : OppositePairs M c := by
    obtain ⟨n, hn⟩ := H.exists_int c
    simpa using hM.oppositePairs_sub one (small _ hn) (integer (-n))
  obtain ⟨u, v, w, hu, hw, e⟩ := conj_letter_eq_shear hP.mul_inv hij d
  rw [e]
  exact hM.of_unimodular 1 (fun v w l hl _ => hM.of_oppositePairs hl fun i => all (v i)) hu hw

theorem Layer.normalForm (hN : ∀ P, N P → InEL P ∧ φ P = 1) (hP : JoinEL N q P) : HasNormalForm φ q P := by
  induction hP with
  | base h => exact H.normalForm_of_word (hN _ h).1 .one (by rw [(hN _ h).2, H.toWordHom.one])
  | conj hP hij hd => exact H.normalForm_conj hP hij hd
  | mul _ _ h h' => exact H.normalForm_mul h h'

/-- **An element of EL(q) whose matrix is trivial modulo the next level is trivial in the quotient.** The diagonal of
its normal form shows that the shear is trivial, and then the word is trivial too. -/
theorem Layer.eq_one_of_congruent (hN : ∀ P, N P → InEL P ∧ φ P = 1) (hP : JoinEL N q P) (congruent : P.map f = 1) :
    φ P = 1 := by
  have hφ := H.toWordHom
  obtain ⟨hP, L, w, hL, hw, -, e⟩ := H.normalForm hN hP
  have product := hφ.map_eq H.ker hP ((inEL_of hL).mul (inEL_ones hw)) (by rw [e, hφ.mul (inEL_of hL) (inEL_ones hw)])
  have inverse : L.map f = (shear 1 (-w)).map f := by
    rw [← mul_one L, ← shear_mul_neg hw, ← mul_assoc, Matrix.map_mul, ← product, congruent, one_mul]
  have diagonal (i) : f (w i) = 0 := by simpa [H.diag hL, shear_apply] using congrFun₂ inverse i i
  rw [H.ones_eq_one hw diagonal, mul_one] at e
  exact e.trans (H.word_eq_one hL ((hφ.map_eq H.ker hP (inEL_of hL) e).symm.trans congruent))

end

end
end ShiftConjugacy.WordGroups
