import Theorems.Rfc9380.Isogeny
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Real.Cardinality

/-!
Section 6.6.3: the isogeny maps are homomorphisms of groups. A computation shows that the images of three points on a
line lie on a line. So their sum is zero unless two of them are equal. Over an uncountable field that is rare enough
for every sum to be reached through a further point.
-/
namespace Standards.Rfc9380
open Poly Weierstrass

/-! ## Groups -/

private theorem countable_of_pairs {G : Type} {B : Set G} {L : G → Set G} (finite : ∀ x, (L x).Finite)
    (h : ∀ x ∈ B, ∀ y ∈ B, x ∈ L y ∨ y ∈ L x) : B.Countable := by
  obtain hB | hB := B.finite_or_infinite
  · exact hB.countable
  let e := hB.natEmbedding
  refine (Set.countable_iUnion fun i => (finite (e i)).countable).mono fun x hx => by_contra fun n => ?_
  refine Set.infinite_range_of_injective (Subtype.val_injective.comp e.injective) ((finite x).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact (h x hx _ (e i).2).resolve_left fun m => n (Set.mem_iUnion.2 ⟨i, m⟩)

private theorem additive {G H : Type} [AddCommGroup G] [AddCommGroup H] [Uncountable G] {f : G → H}
    (odd : ∀ P, f (-P) = -f P) (fibre : ∀ T, {P | f P = T}.Finite) (torsion : {T : H | T + T = 0}.Finite)
    (line : ∀ P Q R, P + Q + R = 0 → f P + f Q + f R = 0 ∨ f P = f Q ∨ f Q = f R ∨ f R = f P) (P Q : G) :
    f (P + Q) = f P + f Q := by
  let D (Q : G) := ⋃ T ∈ {T : H | T + T = 0}, {P | f P = f Q + T} ∪ {P | f P = -f Q + T}
  have hD (Q) : (D Q).Finite := torsion.biUnion fun _ _ => (fibre _).union (fibre _)
  have mem {P Q} (T : H) (e : T + T = 0) (h : f P = f Q + T ∨ f P = -f Q + T) : P ∈ D Q := Set.mem_biUnion e h
  have bad (P) : {Q | f (P + Q) ≠ f P + f Q}.Countable := by
    have : {Q | f (P + Q) = -f Q}.Countable := countable_of_pairs (L := fun Q => D Q ∪ (· - Q) ⁻¹' D Q)
      (fun Q => (hD Q).union ((hD Q).preimage sub_left_injective.injOn)) fun Q hQ S hS => by
        have e : f (Q - S) = -f (S - Q) := by rw [← odd, neg_sub]
        have h₁ := line Q (-S) (S - Q) (by abel)
        have h₂ := line (P + Q) (-(P + S)) (S - Q) (by abel)
        rw [odd] at h₁ h₂
        rw [hQ, hS] at h₂
        have zero {P Q} (h : f P = f Q ∨ f P = -f Q) : P ∈ D Q := mem 0 (add_zero 0) (by simpa)
        obtain h₁ | h₁ | h₁ | h₁ := h₁
        · obtain h₂ | h₂ | h₂ | h₂ := h₂
          · exact .inl (.inl (mem (f Q - f S) (by rw [← sub_self (0 : H)]; nth_rw 1 [← h₁, ← h₂]; abel) (.inl (by abel))))
          · exact .inl (.inl (zero (.inr (by rw [← neg_neg (f Q), h₂, neg_neg]))))
          · exact .inl (.inr (zero (.inr (by rw [e, ← h₂, neg_neg]))))
          · exact .inr (.inr (zero (.inr h₂)))
        · exact .inl (.inl (zero (.inr h₁)))
        · exact .inl (.inr (zero (.inl (by rw [e, ← h₁, neg_neg]))))
        · exact .inr (.inr (zero (.inl h₁)))
    refine (((fibre (f P)).countable.union this).union
      ((fibre (-f P)).preimage (add_right_injective P).injOn).countable).mono fun Q hQ => ?_
    have := line P Q (-(P + Q)) (by abel)
    rw [odd] at this
    obtain h | h | h | h := this
    · exact absurd (add_neg_eq_zero.1 h).symm hQ
    · exact .inl (.inl h.symm)
    · exact .inl (.inr (neg_eq_iff_eq_neg.1 h.symm))
    · exact .inr (neg_eq_iff_eq_neg.1 h)
  obtain ⟨R, hR⟩ := (Set.ne_univ_iff_exists_notMem _).1 fun e => Set.not_countable_univ <| (congrArg _ e).mp <|
    ((bad (P + Q)).union (bad Q)).union ((bad P).preimage_of_injOn (add_right_injective Q).injOn)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hR
  have := hR.1.1
  rw [add_assoc, hR.2, hR.1.2, ← add_assoc] at this
  exact (add_right_cancel this).symm

/-! ## Lines -/

section
variable {K : Type} [Field K] [DecidableEq K] {E : Weierstrass K} [E.Smooth]

/-- `(X : Y : Z)` are projective coordinates of the point. -/
private def Has (P : E.Point) (X Y Z : K) : Prop :=
  P.1 = none ∧ X = 0 ∧ Y ≠ 0 ∧ Z = 0 ∨ Z ≠ 0 ∧ P.1 = some (X / Z, Y / Z)

private theorem same_x {P Q : E.Point} {x y y' : K} (h : P.1 = some (x, y)) (h' : Q.1 = some (x, y')) :
    P = Q ∨ P + Q = 0 := by
  have e := h ▸ P.2; have e' := h' ▸ Q.2
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (Eq.trans e e'.symm)
  · exact .inl (Subtype.ext (h.trans h'.symm))
  · exact .inr (Subtype.ext (by simp [Point.val_add, Point.val_zero, h, h', Weierstrass.add]))

private theorem collinear {P Q R : E.Point} {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : K} (h₁ : Has P X₁ Y₁ Z₁) (h₂ : Has Q X₂ Y₂ Z₂)
    (h₃ : Has R X₃ Y₃ Z₃) (det : Y₁ * (X₂ * Z₃ - X₃ * Z₂) + Y₂ * (X₃ * Z₁ - X₁ * Z₃) + Y₃ * (X₁ * Z₂ - X₂ * Z₁) = 0) :
    P + Q + R = 0 ∨ P = Q ∨ Q = R ∨ R = P := by
  have zero {P : E.Point} (h : P.1 = none) : P = 0 := Subtype.ext h
  obtain ⟨h₁, rfl, _, rfl⟩ | ⟨_, h₁⟩ := h₁ <;> obtain ⟨h₂, rfl, _, rfl⟩ | ⟨_, h₂⟩ := h₂ <;>
    obtain ⟨h₃, rfl, _, rfl⟩ | ⟨_, h₃⟩ := h₃
  iterate 2 simp [zero h₁, zero h₂]
  · simp [zero h₁, zero h₃]
  · have := same_x h₂ (h₃.trans (congrArg (fun x => some (x, _)) (by grind : _ = X₂ / Z₂)))
    rw [zero h₁, zero_add]; tauto
  · simp [zero h₂, zero h₃]
  · have := same_x h₃ (h₁.trans (congrArg (fun x => some (x, _)) (by grind : _ = X₃ / Z₃)))
    rw [zero h₂, add_zero, add_comm]; tauto
  · have := same_x h₁ (h₂.trans (congrArg (fun x => some (x, _)) (by grind : _ = X₁ / Z₁)))
    rw [zero h₃, add_zero]; tauto
  have det : Y₁ / Z₁ * (X₂ / Z₂ - X₃ / Z₃) + Y₂ / Z₂ * (X₃ / Z₃ - X₁ / Z₁) + Y₃ / Z₃ * (X₁ / Z₁ - X₂ / Z₂) = 0 := by
    field_simp; linear_combination det
  generalize X₁ / Z₁ = x₁, Y₁ / Z₁ = y₁, X₂ / Z₂ = x₂, Y₂ / Z₂ = y₂, X₃ / Z₃ = x₃, Y₃ / Z₃ = y₃ at h₁ h₂ h₃ det
  have e₁ := h₁ ▸ P.2; have e₂ := h₂ ▸ Q.2; have e₃ := h₃ ▸ R.2
  rw [add_eq_zero_iff_eq_neg]
  simp only [Subtype.ext_iff, Point.val_add, Point.val_neg, h₁, h₂, h₃, Weierstrass.add, Weierstrass.neg, OnCurve] at *
  clear zero
  by_cases hx : x₁ = x₂
  · subst hx
    have := sq_eq_sq_iff_eq_or_eq_neg.1 (e₂.trans e₁.symm)
    have : x₃ = x₁ → y₃ = y₁ ∨ y₃ = -y₁ := fun e => sq_eq_sq_iff_eq_or_eq_neg.1 (e₃.trans (e ▸ e₁.symm))
    simp only [Option.some.injEq, Prod.mk.injEq]
    right; clear e₁ e₂ e₃; grind
  simp only [hx, false_and, ite_false, Option.some.injEq, Prod.mk.injEq, false_or]
  have := sub_ne_zero.2 (Ne.symm hx)
  generalize hl : (y₂ - y₁) / (x₂ - x₁) = l
  obtain ⟨rfl, rfl⟩ : y₂ = y₁ + l * (x₂ - x₁) ∧ y₃ = y₁ + l * (x₃ - x₁) := by clear e₁ e₂ e₃; grind
  have : (x₃ - x₁) * (x₃ - x₂) * (l ^ 2 - x₁ - x₂ - x₃) = 0 := by grind
  simp only [mul_eq_zero, sub_eq_zero] at this
  obtain (rfl | rfl) | rfl := this
  exacts [by simp, by simp, .inl ⟨rfl, by ring⟩]

end

/-! ## The computation -/

section
variable {R S : Type} [Add R] [Mul R] [Zero R] [Add S] [Mul S] [Zero S]

/-- The slope and the intercept of a line, and what stands for `-A`, `-B` and `-1`. -/
private structure Line (R : Type) where
  (l n a b m : R)

/-- The product of `x` and a polynomial of degree two, where `(l x + n)^2 = x^3 + A x + B`. -/
private def shift (c : Line R) : R × R × R → R × R × R
  | (r, s, t) => ((c.n * c.n + c.b) * t, r + (c.l * c.n + c.l * c.n + c.a) * t, s + c.l * c.l * t)

private def remainder (c : Line R) (k : List R) : R × R × R :=
  k.foldr (fun a s => (a + (shift c s).1, (shift c s).2)) (0, 0, 0)

/-- The determinant of the remainders of `(l X + n) y`, `x` and `z`. -/
private def det (c : Line R) (y x z : List R) : R :=
  let (r, s, t) := (remainder c y, remainder c x, remainder c z)
  let u := shift c r
  (c.l * u.1 + c.n * r.1) * (s.2.1 * t.2.2 + c.m * s.2.2 * t.2.1) +
    (c.l * u.2.1 + c.n * r.2.1) * (s.2.2 * t.1 + c.m * s.1 * t.2.2) +
    (c.l * u.2.2 + c.n * r.2.2) * (s.1 * t.2.1 + c.m * s.2.1 * t.1)

private theorem map_det {f : R → S} (h : Hom f) (c : Line R) (y x z : List R) :
    f (det c y x z) = det ⟨f c.l, f c.n, f c.a, f c.b, f c.m⟩ (y.map f) (x.map f) (z.map f) := by
  have (k : List R) : remainder ⟨f c.l, f c.n, f c.a, f c.b, f c.m⟩ (k.map f) =
      (f (remainder c k).1, f (remainder c k).2.1, f (remainder c k).2.2) := by
    induction k with
    | nil => simp [remainder, h.zero]
    | cons a k ih => simp only [remainder, List.map, List.foldr] at ih ⊢; rw [ih]; simp only [shift, h.add, h.mul]
  simp only [det, this, shift, h.add, h.mul]

end

section
variable {F K : Type} [Field F] [DecidableEq F] [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- If the determinant vanishes, so does that of the values at three points on the line. -/
private theorem det_eq_zero {A B l n x₁ x₂ x₃ : K} {y x z : List K} (d : det ⟨l, n, -A, -B, -1⟩ y x z = 0)
    (c : ∀ t ∈ [x₁, x₂, x₃], (l * t + n) ^ 2 = t ^ 3 + A * t + B) :
    let X := polynomial x; let Y (t : K) := (l * t + n) * polynomial y t; let Z := polynomial z
    Y x₁ * (X x₂ * Z x₃ - X x₃ * Z x₂) + Y x₂ * (X x₃ * Z x₁ - X x₁ * Z x₃) + Y x₃ * (X x₁ * Z x₂ - X x₂ * Z x₁) = 0 := by
  generalize hL : Line.mk l n (-A) (-B) (-1) = L at d
  have shift (t) (ht : t ∈ [x₁, x₂, x₃]) (s) :
      t * (s.1 + s.2.1 * t + s.2.2 * t ^ 2) = (shift L s).1 + (shift L s).2.1 * t + (shift L s).2.2 * t ^ 2 := by
    simp only [← hL, Rfc9380.shift]
    linear_combination -s.2.2 * c t ht
  have value (t) (ht : t ∈ [x₁, x₂, x₃]) (k : List K) :
      polynomial k t = (remainder L k).1 + (remainder L k).2.1 * t + (remainder L k).2.2 * t ^ 2 := by
    induction k with
    | nil => simp [polynomial, remainder]
    | cons a k ih => change a + t * polynomial _ t = (a + _) + _ + _; rw [ih, shift t ht]; simp only [add_assoc]; rfl
  simp only [value x₁ (by simp), value x₂ (by simp), value x₃ (by simp), add_mul, mul_assoc l, shift x₁ (by simp),
    shift x₂ (by simp), shift x₃ (by simp)]
  simp only [det] at d
  subst hL
  linear_combination (x₂ - x₁) * (x₃ - x₁) * (x₃ - x₂) * d

/-- The determinant vanishes for every line over every larger field. -/
private def Vanishes (A B : F) (y x z : List F) : Prop := ∀ (K : Type) [Field K] (σ : F →+* K) (l n : K),
  det ⟨l, n, -σ A, -σ B, -1⟩ (y.map σ) (x.map σ) (z.map σ) = 0

omit [DecidableEq F] in
/-- It is enough that it vanishes as a polynomial in `l` and `n`, with coefficients that represent those of `F`. -/
private theorem Vanishes.of_lists {R : Type} [Add R] [Mul R] [Zero R] [One R] {up : F → R} {down : R → F} (h : Hom down)
    (one : down 1 = 1) (e : ∀ a, down (up a) = a) {A B : F} {y x z : List F}
    (d : ∀ k ∈ det ⟨[[0, 1]], [[], [1]], [[up (-A)]], [[up (-B)]], [[up (-1)]]⟩ (y.map ([[up ·]])) (x.map ([[up ·]]))
      (z.map ([[up ·]])), ∀ a ∈ k, down a = 0) : Vanishes A B y x z := fun K _ σ l n => by
  have H := ((show Hom (σ ∘ down) from ⟨by simp [h.zero], by simp [h.add], by simp [h.mul]⟩).eval l).eval n
  have zero {α} (f : α → K) (t) (k : List α) (h : ∀ a ∈ k, f a = 0) : polynomial (k.map f) t = 0 := by
    induction k <;> simp_all [polynomial]
  have := (map_det H _ _ _ _).symm.trans
    (zero _ _ _ fun k hk => zero _ _ _ fun a ha => (congrArg σ (d k hk a ha)).trans (map_zero σ))
  simpa [polynomial, h.zero, one, e, Function.comp_def] using this

/-- All digits of `N` in the base `b` are multiples of `p`, and there are at most `i`. -/
private def digits (p b : ℕ) : ℕ → ℕ → Bool
  | 0, N => N = 0
  | i + 1, N => N % b % p = 0 && digits p b i (N / b)

private theorem dvd_of_digits {p b i : ℕ} {k : List ℕ} (lt : ∀ a ∈ k, a < b) (h : digits p b i (polynomial k b)) :
    ∀ a ∈ k, p ∣ a := by
  induction k generalizing i with
  | nil => simp
  | cons a k ih =>
    have := lt a (by simp)
    change digits p b i (a + b * polynomial k b) at h
    cases i with
    | zero => simp [digits] at h; simpa [h.1] using ih (i := 0) (by simp_all) (by simp [digits]; omega)
    | succ i =>
      simp only [digits, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (show 0 < b by omega), Nat.mod_eq_of_lt this,
        Nat.div_eq_of_lt this, zero_add, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using ⟨Nat.dvd_of_mod_eq_zero h.1, ih (by simp_all) h.2⟩

/-- In a prime field, a polynomial in `l` with natural coefficients less than `b` can be held as its value at `b`. -/
private theorem Vanishes.of_numbers {p : ℕ} [NeZero p] [GF.OddPrime p] (b i : ℕ) {A B : GF p} {y x z : List (GF p)}
    (bound : det ⟨1, 1, (-A).val, (-B).val, (-1 : GF p).val⟩ (y.map (·.val)) (x.map (·.val)) (z.map (·.val)) < b)
    (d : ∀ N ∈ det ⟨[b], [0, 1], [(-A).val], [(-B).val], [(-1 : GF p).val]⟩ (y.map ([·.val])) (x.map ([·.val]))
      (z.map ([·.val])), digits p b i N) : Vanishes A B y x z := by
  refine .of_lists (up := GF.val) (down := Nat.cast) ⟨Nat.cast_zero, Nat.cast_add, Nat.cast_mul⟩ Nat.cast_one
    GF.ofNat_val fun k hk a ha => (CharP.cast_eq_zero_iff _ p _).2 ?_
  have id : Hom (id : ℕ → ℕ) := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have le (k : List ℕ) (a) (h : a ∈ k) : a ≤ polynomial k 1 := by
    induction k with
    | nil => cases h
    | cons c k ih => change a ≤ c + 1 * polynomial k 1; have := (List.mem_cons.1 h).imp_right ih; omega
  have H₁ := (id.eval b).map; have H₂ := (id.eval 1).eval 1
  simp only [List.map_id] at H₁ H₂
  have m₁ := List.mem_map_of_mem (f := (polynomial · b)) hk
  have m₂ := le _ _ (List.mem_map_of_mem (f := (polynomial · 1)) hk)
  rw [map_det H₁] at m₁; rw [map_det H₂] at m₂
  refine dvd_of_digits (fun a ha => ((le k a ha).trans m₂).trans_lt ?_) (d _ ?_) a ha
  · simpa [polynomial, Function.comp_def] using bound
  · simpa [polynomial, Function.comp_def] using m₁

/-- What the kernel checks, given the roots of the denominators. -/
private abbrev Checked (k : IsogenyMap F) (E' : Weierstrass F) (roots ψ : List F) : Prop :=
  roots.foldr (fun r s => [-r, 1] * s) [1] = ψ ∧ k.k2 ++ [1] = ψ * ψ ∧ k.k4 ++ [1] = ψ * ψ * ψ ∧ roots ≠ [] ∧
    roots.all fun r => (r ^ 3 + E'.a * r + E'.b) * polynomial k.k3 r * polynomial k.k1 r ≠ 0

omit [DecidableEq K] in
private theorem exists_polynomial (k : List K) : ∃ f : Polynomial K, ∀ x, polynomial k x = f.eval x := by
  induction k with
  | nil => exact ⟨0, fun _ => Polynomial.eval_zero.symm⟩
  | cons a k ih => exact let ⟨f, e⟩ := ih; ⟨.C a + .X * f, fun x => by simp [← e, polynomial]⟩

open Polynomial in
omit [DecidableEq K] in
private theorem finite_points {E : Weierstrass K} {S : Set K} (h : S.Finite) :
    {P : E.Point | ∀ x y, P.1 = some (x, y) → x ∈ S}.Finite := by
  refine .of_finite_image (f := Subtype.val) (((h.biUnion fun x _ => (finite_setOfPred_isRoot (X_pow_sub_C_ne_zero two_pos
    (x ^ 3 + E.a * x + E.b))).image fun y => some (x, y)).insert none).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨⟨_ | ⟨x, y⟩, e⟩, m, rfl⟩
  · exact .inl rfl
  · exact .inr (Set.mem_biUnion (m x y rfl) ⟨y, by simpa [sub_eq_zero, OnCurve] using e, rfl⟩)

variable {k : IsogenyMap F} {E' E : Weierstrass F} [hE' : E'.Smooth] [hE : E.Smooth] {roots ψ : List F}

private instance (σ : F →+* K) : (E.map σ).Smooth :=
  ⟨map_ofNat σ 2 ▸ (map_ne_zero σ).2 hE.two, by simpa [Weierstrass.map, map_ofNat] using (map_ne_zero σ).2 hE.disc⟩

private def image (maps : k.Maps E' E) (σ : F →+* K) (P : (E'.map σ).Point) : (E.map σ).Point :=
  ⟨P.1.bind (k.map σ).iso_map, match P with | ⟨none, _⟩ => trivial | ⟨some P, h⟩ => maps.onCurve σ P h⟩

open Polynomial in
private theorem image_add [IsAlgClosed K] [Uncountable K] (maps : k.Maps E' E) (c : Checked k E' roots ψ)
    (det : Vanishes E'.a E'.b k.k3 (k.k1 * ψ) (ψ * ψ * ψ)) (σ : F →+* K) :
    ∀ P Q, image maps σ (P + Q) = image maps σ P + image maps σ Q := by
  obtain ⟨rfl, c₂, c₄, ne, nonzero⟩ := c
  simp only [List.all_eq_true, decide_eq_true_eq] at nonzero
  have hom : Hom σ := ⟨map_zero σ, map_add σ, map_mul σ⟩
  have at_root (l : List F) (r) : polynomial (l.map σ) (σ r) = σ (polynomial l r) := by
    induction l <;> simp_all [polynomial]
  have root (x) : polynomial ((roots.foldr (fun r s => [-r, 1] * s) [1]).map σ) x = 0 ↔ ∃ r ∈ roots, σ r = x := by
    clear * - hom
    induction roots with
    | nil => simp [polynomial]
    | cons r l ih => rw [List.foldr_cons, (hom.eval x).mul, mul_eq_zero, ih]; simp [polynomial, neg_add_eq_zero]
  generalize roots.foldr _ _ = ψ at *
  have has {P : (E'.map σ).Point} {x y} (h : P.1 = some (x, y)) : Has (image maps σ P) (polynomial ((k.k1 * ψ).map σ) x)
      (y * polynomial (k.k3.map σ) x) (polynomial ((ψ * ψ * ψ).map σ) x) := by
    have e₂ := congrArg (fun l => polynomial (l.map σ) x) c₂; have e₄ := congrArg (fun l => polynomial (l.map σ) x) c₄
    simp only [List.map_append, List.map, map_one, (hom.eval x).mul] at e₂ e₄
    simp only [Has, image, h, Option.bind_some, IsogenyMap.iso_map, IsogenyMap.map, e₂, e₄, (hom.eval x).mul]
    by_cases z : polynomial (ψ.map σ) x = 0
    · obtain ⟨r, hr, rfl⟩ := (root x).1 z
      have := (map_ne_zero σ).2 (nonzero r hr)
      have e : y ^ 2 = σ r ^ 3 + σ E'.a * σ r + σ E'.b := (h ▸ P.2 :)
      simp only [map_mul, map_add, map_pow, ← e, ← at_root, mul_ne_zero_iff, pow_ne_zero_iff two_pos.ne'] at this
      simp [z, this]
    · right; simp [z]; field_simp
  have zero {P : (E'.map σ).Point} (h : P.1 = none) : P = 0 := Subtype.ext h
  have odd (P) : image maps σ (-P) = -image maps σ P := Subtype.ext <| by
    obtain ⟨_ | ⟨x, y⟩, _⟩ := P
    · rfl
    · simp only [image, Point.val_neg, Weierstrass.neg, Option.bind_some, IsogenyMap.iso_map]
      split_ifs <;> simp [neg_div]
  choose y hy using fun x : K => IsAlgClosed.exists_pow_nat_eq (x ^ 3 + σ E'.a * x + σ E'.b) two_pos
  have : Uncountable (E'.map σ).Point := Function.Injective.uncountable (f := fun x => ⟨some (x, y x), hy x⟩)
    fun _ _ e => congrArg Prod.fst (Option.some.inj (congrArg Subtype.val e))
  refine additive odd (fun T => ?_) ?_ fun P Q R e => ?_
  · obtain ⟨f, hf⟩ := exists_polynomial ((k.k1).map σ); obtain ⟨g, hg⟩ := exists_polynomial (ψ.map σ)
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ ne
    have (X : K) : f - C X * g * g ≠ 0 := fun e => by
      have := congrArg (eval (σ r)) e
      simp [← hf, ← hg, (root _).2 ⟨r, hr, rfl⟩, at_root, right_ne_zero_of_mul (nonzero r hr)] at this
    refine (finite_points (((roots.map σ).finite_toSet).union (finite_setOfPred_isRoot (this (T.1.elim 0 (·.1)))))).subset ?_
    rintro P rfl x y h
    obtain ⟨-, -, -, z⟩ | ⟨z, e⟩ := has h <;> simp only [(hom.eval x).mul] at *
    · exact .inl (by simpa [root] using z)
    · right; simp [e, ← hf, ← hg] at z ⊢; field_simp; ring
  · have : (X ^ 3 + C (σ E.a) * X + C (σ E.b) : K[X]) ≠ 0 := Monic.ne_zero (by monicity!)
    refine (finite_points (finite_setOfPred_isRoot this)).subset fun T e x y h => ?_
    have e := congrArg Subtype.val (add_eq_zero_iff_eq_neg.1 e)
    have c : y ^ 2 = x ^ 3 + σ E.a * x + σ E.b := (h ▸ T.2 :)
    have := (inferInstance : (E.map σ).Smooth).two
    simp [Point.val_neg, h, Weierstrass.neg] at e ⊢
    grind
  have f0 : image maps σ 0 = 0 := rfl
  obtain h₁ | ⟨⟨x₁, y₁⟩, h₁⟩ := P.1.eq_none_or_eq_some
  · rw [zero h₁, zero_add, add_eq_zero_iff_eq_neg] at e; simp [zero h₁, e, odd, f0]
  obtain h₂ | ⟨⟨x₂, y₂⟩, h₂⟩ := Q.1.eq_none_or_eq_some
  · rw [zero h₂, add_zero, add_eq_zero_iff_eq_neg] at e; simp [zero h₂, e, odd, f0]
  obtain h₃ | ⟨⟨x₃, y₃⟩, h₃⟩ := R.1.eq_none_or_eq_some
  · rw [zero h₃, add_zero, add_eq_zero_iff_eq_neg] at e; simp [zero h₃, e, odd, f0]
  by_cases hx : x₁ = x₂
  · obtain rfl | h := same_x h₁ (hx ▸ h₂)
    · simp
    · rw [h, zero_add] at e; rw [e] at h₃; cases h₃
  have e := congrArg Subtype.val (add_eq_zero_iff_eq_neg.1 e)
  simp only [Point.val_add, Point.val_neg, h₁, h₂, h₃, Weierstrass.add, Weierstrass.neg, hx, false_and, ite_false,
    Option.some.injEq, Prod.mk.injEq] at e
  have := sub_ne_zero.2 (Ne.symm hx)
  obtain ⟨l, hl⟩ : ∃ l, l = (y₂ - y₁) / (x₂ - x₁) := ⟨_, rfl⟩
  obtain ⟨n, e₁, e₂, e₃⟩ : ∃ n, y₁ = l * x₁ + n ∧ y₂ = l * x₂ + n ∧ y₃ = l * x₃ + n := ⟨y₁ - l * x₁, by grind⟩
  clear hl e; subst e₁ e₂ e₃
  exact collinear (has h₁) (has h₂) (has h₃)
    (det_eq_zero (det K σ l n) (by simpa using ⟨(h₁ ▸ P.2 :), (h₂ ▸ Q.2 :), (h₃ ▸ R.2 :)⟩))

/-- 6.6.3: `iso_map`, extended to the identity, is a homomorphism. -/
def IsogenyMap.IsHomomorphism (k : IsogenyMap F) (E' E : Weierstrass F) [E'.Smooth] [E.Smooth] : Prop :=
  ∃ φ : E'.Point →+ E.Point, ∀ P, (φ P).1 = P.1.bind k.iso_map

private theorem isHomomorphism (maps : k.Maps E' E) (roots : List F)
    (c : Checked k E' roots (roots.foldr (fun r s => [-r, 1] * s) [1]))
    (det : let ψ := roots.foldr (fun r s => [-r, 1] * s) [1]; Vanishes E'.a E'.b k.k3 (k.k1 * ψ) (ψ * ψ * ψ)) :
    k.IsHomomorphism E' E := by
  classical
  let K := AlgebraicClosure (FractionRing (MvPolynomial ℝ F))
  let σ := algebraMap F K
  have : Uncountable K := ((algebraMap (FractionRing (MvPolynomial ℝ F)) K).injective.comp ((IsFractionRing.injective _ (FractionRing (MvPolynomial ℝ F))).comp
    (MvPolynomial.X_injective (σ := ℝ) (R := F)))).uncountable
  let f (P : E'.Point) : E.Point :=
    ⟨P.1.bind k.iso_map, by simpa [image, IsogenyMap.map, Weierstrass.map] using (image maps (.id F) ⟨P.1, P.2⟩).2⟩
  let up (E : Weierstrass F) [E.Smooth] : E.Point →+ (E.map σ).Point := Point.map σ 1 1 (by simp [Weierstrass.map])
  have val (E : Weierstrass F) [E.Smooth] (P) : (up E P).1 = P.1.map fun (x, y) => (σ x, σ y) := by simp [up, Point.map]
  have square (P) : up E (f P) = image maps σ (up E' P) := Subtype.ext <| by
    have (l : List F) (r) : polynomial (l.map σ) (σ r) = σ (polynomial l r) := by induction l <;> simp_all [polynomial]
    have one (l : List F) : l.map σ ++ [1] = (l ++ [1]).map σ := by simp
    obtain ⟨_ | ⟨x, y⟩, _⟩ := P <;> simp only [val, image, f, Option.map, Option.bind, IsogenyMap.iso_map, IsogenyMap.map,
      one, this, map_eq_zero]
    split_ifs <;> simp
  have inj : Function.Injective (up E) := fun P Q e => Subtype.ext <| Option.map_injective
    (σ.injective.prodMap σ.injective) ((val E P).symm.trans ((congrArg Subtype.val e).trans (val E Q)))
  exact ⟨.mk' f fun P Q => inj (by rw [map_add, square, square, square, map_add, image_add maps c det]), fun _ => rfl⟩

end

/-- E.1. -/
theorem secp256k1.isHomomorphism : isogeny.IsHomomorphism E' E :=
  Rfc9380.isHomomorphism (by decide +kernel) [0x89291c84de3e11f1041da6957255eed5fc964a4df050df221d6ad4ce6ab9c5a5]
    (by decide +kernel) (.of_numbers (2 ^ 2000) 30 (by decide +kernel) (by decide +kernel))

/-- E.2. -/
theorem BLS12381G1.isHomomorphism : isogeny.IsHomomorphism E' E :=
  Rfc9380.isHomomorphism (by decide +kernel) [
    0x10ef325dd1e98bdf0d97a4c6b7f968ed7f31f2fbff088acb39d5319cfc261ea18773405f325612742f0c5d90634bcf4,
    0xd7f2d0d03ae035321eed4c1479d13251abf0e9a96479623eb5380b575e319851fb5e5a8b43b9c1a46880f54bf2b2f7c,
    0x105249b4cac630ce5aa18e6c1189a18c82019b4e12e491fbac012c259ca3a67f638560b8bb416af02a4724385ed0fc8e,
    0x140d41735b10ce710727cd9356905701a2b866b803baa468948b7f423ddcc560c9a8f1cd5f8ed4297c37464fb8bfe4a7,
    0x1665a9c648e78314490a94f654d9b1039ab85847223bfaed9aa54f0f07736d122d1ceca1ac0e9123e753fde16e97c3d7]
    (by decide +kernel) (.of_numbers (2 ^ 9200) 100 (by decide +kernel) (by decide +kernel))

/-- E.3. -/
theorem BLS12381G2.isHomomorphism : isogeny.IsHomomorphism E' E :=
  Rfc9380.isHomomorphism (by decide +kernel) [-6 + 6 * I] (by decide +kernel)
    (.of_lists (up := id) (down := id) ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩ rfl (fun _ => rfl) (by decide +kernel))

end Standards.Rfc9380
