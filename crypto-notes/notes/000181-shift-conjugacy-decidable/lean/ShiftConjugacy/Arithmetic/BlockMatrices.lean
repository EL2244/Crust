import ShiftConjugacy.Arithmetic.Orders
/-!
# Shift equivalences as elements of an order

The ring ℛ of Lemma 14.2 consists here of the matrices in a pattern that commute with A ⊕ B. The shift equivalences from
A to B are the isomorphisms between its two obvious idempotents: the pair (R, S) is the matrix with the blocks 0, R and
S, 0.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Sum
variable {V ι κ μ : Type} {n p l : ℕ}

theorem supportedIn_mul [Fintype κ] {P : ι → κ → Prop} {Q : κ → μ → Prop} {T : ι → μ → Prop} {X : Matrix ι κ ℤ}
    {Y : Matrix κ μ ℤ} (trans : ∀ i j k, P i j → Q j k → T i k) (hX : SupportedIn P X) (hY : SupportedIn Q Y) :
    SupportedIn T (X * Y) := fun i k ne =>
  let ⟨j, _, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  trans i j k (hX i j (left_ne_zero_of_mul ne)) (hY j k (right_ne_zero_of_mul ne))

variable [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section
variable (M : Matrix V V ℤ) (p : ℕ) {P : V → V → Prop} (refl : ∀ v, P v v) (trans : ∀ u v w, P u v → P v w → P u w)
  (supported : SupportedIn P (M ^ p))

/-- The matrices in the pattern that commute with `M`, with the central element M^p. -/
def patternOrder : Order V where
  ring :=
    { carrier := {X | Commute M X ∧ SupportedIn P X}
      zero_mem' := ⟨.zero_right M, fun _ _ ne => absurd rfl ne⟩
      one_mem' := ⟨.one_right M, fun u _ ne => not_not.1 (mt one_apply_ne ne) ▸ refl u⟩
      neg_mem' := fun h => ⟨h.1.neg_right, fun u v ne => h.2 u v (neg_ne_zero.1 ne)⟩
      add_mem' := fun h h' => ⟨h.1.add_right h'.1, fun u v ne => by
        have := h.2 u v; have := h'.2 u v; rw [Matrix.add_apply] at ne; grind⟩
      mul_mem' := fun h h' => ⟨h.1.mul_right h'.1, supportedIn_mul trans h.2 h'.2⟩ }
  a := ⟨M ^ p, .self_pow M p, supported⟩
  central x := Subtype.ext (Commute.pow_left x.2.1 p)

def patternBound (n : ℕ) : ℕ := n + (n * n + 1) ^ n + (n * n + n * n) + 1

/-- The order is cut out by small equations: MX = XM, and X_uv = 0 outside the pattern. -/
theorem patternOrder_size (hV : Fintype.card V ≤ n) (hM : EntriesLE n M) (hp : p ≤ n) :
    (patternOrder M p refl trans supported).SizeLE (patternBound n) := by
  unfold patternBound
  have power : (n * n) ^ p ≤ (n * n + 1) ^ n := by gcongr <;> omega
  refine ⟨by omega, entriesLE_mono (entriesLE_pow hV hM p) (by omega),
    {L | L = (fun X => M * X - X * M) ∨ ∃ u v, ¬ P u v ∧ L = fun X => of fun _ _ => X u v},
    ?_, fun X => ⟨?_, fun h => ?_⟩⟩
  · rintro _ (rfl | ⟨u, v, -, rfl⟩)
    exacts [((Tame.mul_left hV hM).sub (Tame.mul_right hV hM)).mono (by omega), (Tame.entry u v).mono (by omega)]
  · rintro ⟨commute, support⟩ _ (rfl | ⟨u, v, outside, rfl⟩)
    exacts [sub_eq_zero.2 commute, Matrix.ext fun _ _ => not_not.1 (mt (support u v) outside)]
  · exact ⟨sub_eq_zero.1 (h _ (.inl rfl)), fun u v ne => by_contra fun outside =>
      ne (congrFun₂ (h _ (.inr ⟨u, v, outside, rfl⟩)) u v)⟩

end

theorem isPair_val {Λ : Subring (Matrix V V ℤ)} {a e e' x y : Λ} :
    IsPair a e e' x y l ↔ IsPair a.val e.val e'.val x.val y.val l :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨congrArg (·.val) h₁, congrArg (·.val) h₂, congrArg (·.val) h₃, congrArg (·.val) h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨Subtype.ext h₁, Subtype.ext h₂, Subtype.ext h₃, Subtype.ext h₄⟩⟩

variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {X Y : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ}

/-- The projections onto the vertices of A and of B. -/
def first : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ := fromBlocks 1 0 0 0

@[inherit_doc first] def second : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ := fromBlocks 0 0 0 1

omit [DecidableEq κ] in
theorem corner_mul (h : first * X = X * first) : (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← X.fromBlocks_toBlocks, ← Y.fromBlocks_toBlocks]
  rw [← X.fromBlocks_toBlocks] at h
  simp_all [first, fromBlocks_multiply]

/-- The first block of an automorphism is a shift equivalence from A to itself. -/
theorem IsPair.diagonal (h : IsPair (fromBlocks A 0 0 B ^ p) first first X Y l) (hX : Commute (fromBlocks A 0 0 B) X)
    (hY : Commute (fromBlocks A 0 0 B) Y) : IsShiftEquivalence A A X.toBlocks₁₁ Y.toBlocks₁₁ (p * l) := by
  have commute : first * fromBlocks A 0 0 B = fromBlocks A 0 0 B * first := by simp [first, fromBlocks_multiply]
  exact ⟨by simpa [corner_mul commute, corner_mul h.forth] using congrArg toBlocks₁₁ hX.eq,
    by simpa [corner_mul commute, corner_mul h.back] using congrArg toBlocks₁₁ hY.eq,
    by simp [← corner_mul h.forth, h.mul, fromBlocks_diagonal_pow, pow_mul],
    by simp [← corner_mul h.back, h.mul', fromBlocks_diagonal_pow, pow_mul]⟩

/-- An isomorphism between the two idempotents gives a shift equivalence from A to B. -/
theorem IsPair.antidiagonal (h : IsPair (fromBlocks A 0 0 B ^ p) first second X Y l)
    (hX : Commute (fromBlocks A 0 0 B) X) (hY : Commute (fromBlocks A 0 0 B) Y) :
    IsShiftEquivalence A B X.toBlocks₁₂ Y.toBlocks₂₁ (p * l) := by
  rw [← X.fromBlocks_toBlocks] at h hX
  rw [← Y.fromBlocks_toBlocks] at h hY
  obtain ⟨forth, back, mul, mul'⟩ := h
  simp [first, second, commute_iff_eq, fromBlocks_diagonal_pow, fromBlocks_multiply, ← pow_mul]
    at forth back mul mul' hX hY
  exact ⟨hX.2.1, hY.2.2.1, by simpa [forth.1] using mul.1, by simpa [back.2] using mul'.2.2.2⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem entriesLE_first : EntriesLE 1 (first : Matrix (ι ⊕ κ) _ ℤ) := by
  rintro (i | i) (j | j); exacts [entriesLE_one i j, zero_le_one, zero_le_one, zero_le_one]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem entriesLE_second : EntriesLE 1 (second : Matrix (ι ⊕ κ) _ ℤ) := by
  rintro (i | i) (j | j); exacts [zero_le_one, zero_le_one, zero_le_one, entriesLE_one i j]

variable {H : Matrix ι ι ℤ → Prop}

/-- The automorphisms whose first block lies in `H` form a subgroup of no greater index. -/
theorem exists_subgroup_of_first_blocks {P : ι ⊕ κ → ι ⊕ κ → Prop} {O : Order (ι ⊕ κ)} {e : O.ring}
    (ring : ∀ x : O.ring, Commute (fromBlocks A 0 0 B) x.val ∧ SupportedIn P x.val)
    (ha : O.a.val = fromBlocks A 0 0 B ^ p) (he : e.val = first)
    (hH : HasIndexLE A p (fun i j => P (inl i) (inl j)) H n) :
    ∃ K : Submonoid O.ring, IndexLE O.a e K n ∧ ∀ x ∈ K, H x.val.toBlocks₁₁ := by
  have aut {x y l} (h : IsPair O.a e e x y l) :
      IsPatternAut A p (fun i j => P (inl i) (inl j)) x.val.toBlocks₁₁ y.val.toBlocks₁₁ := by
    rw [isPair_val, ha, he] at h
    exact ⟨fun _ _ => (ring x).2 _ _, fun _ _ => (ring y).2 _ _, l, h.diagonal (ring x).1 (ring y).1⟩
  have corner {x : O.ring} (h : Commute e x) (y : O.ring) :
      (x * y).val.toBlocks₁₁ = x.val.toBlocks₁₁ * y.val.toBlocks₁₁ :=
    corner_mul (by rw [← he]; exact congrArg Subtype.val h.eq)
  have delay (k) (x : O.ring) : H (O.a ^ k * x).val.toBlocks₁₁ ↔ H x.val.toBlocks₁₁ := by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', mul_assoc, corner (O.central e).symm, ← ih, ha, fromBlocks_diagonal_pow]; exact hH.delay _
  have one : H (1 : O.ring).val.toBlocks₁₁ := by
    show H (1 : Matrix _ _ ℤ).toBlocks₁₁
    rw [← fromBlocks_one]; exact hH.one
  let K : Submonoid O.ring :=
    { carrier := {x | ∃ y l, IsPair O.a e e x y l ∧ H x.val.toBlocks₁₁}
      one_mem' := ⟨_, _, .powers O.central e 0 0, one⟩
      mul_mem' := fun ⟨_, _, h, mem⟩ ⟨_, _, h', mem'⟩ =>
        ⟨_, _, h.trans O.central h', corner h.forth _ ▸ hH.mul (aut h) (aut h') mem mem'⟩ }
  refine ⟨K, ?_, fun _ ⟨_, _, _, mem⟩ => mem⟩
  exact
    { central := O.central
      a_mem := ⟨1, 1, by simpa using IsPair.powers O.central e 1 0,
        by simpa only [pow_one, mul_one] using (delay 1 1).2 one⟩
      cancel := fun {x k} commute ⟨y, l, h, mem⟩ =>
        ⟨_, _, .of_inverses (y := O.a ^ k * y) (y' := y * O.a ^ k) (l := l) O.central commute
          (by rw [← mul_assoc, ← (O.central x).pow_left, h.mul]) (by rw [mul_assoc, h.mul']), (delay k x).1 mem⟩
      inverse := fun x ⟨y, l, h, mem⟩ => ⟨y, ⟨x, l, h.symm, hH.inv (aut h) mem⟩, l, h⟩
      pigeonhole := fun x y h => by
        choose l h using h
        obtain ⟨i, j, ne, mem⟩ := hH.pigeonhole _ _ fun i => aut (h i)
        exact ⟨i, j, ne, _, _, (h i).trans O.central (h j).symm, corner (h i).forth _ ▸ mem⟩ }

/-- `exists_small_equivalence`, for a pattern that is also reflexive. -/
theorem exists_small_of_reflexive {P : ι ⊕ κ → ι ⊕ κ → Prop} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {index : ℕ}
    (hV : Fintype.card ι + Fintype.card κ ≤ n) (hA : EntriesLE n A) (hB : EntriesLE n B) (hp : p ≤ n)
    (le : index ≤ n) (refl : ∀ v, P v v) (trans : ∀ u v w, P u v → P v w → P u w)
    (pA : SupportedIn (fun i j => P (inl i) (inl j)) (A ^ p)) (pB : SupportedIn (fun i j => P (inr i) (inr j)) (B ^ p))
    (hH : HasIndexLE A p (fun i j => P (inl i) (inl j)) H index) (h : IsShiftEquivalence A B R S (p * l))
    (pR : SupportedIn (fun i j => P (inl i) (inr j)) R) (pS : SupportedIn (fun j i => P (inr j) (inl i)) S) :
    let bound := orderBound (patternBound n)
    ∃ R' S' l', IsShiftEquivalence A B R' S' (p * l') ∧
      SupportedIn (fun i j => P (inl i) (inr j)) R' ∧ SupportedIn (fun j i => P (inr j) (inl i)) S' ∧
      EntriesLE bound R' ∧ EntriesLE bound S' ∧ l' ≤ bound ∧ H (R' * S) := by
  -- The order, its two idempotents, and the given equivalence u between them.
  have supported : SupportedIn P (fromBlocks A 0 0 B ^ p) := by
    rw [fromBlocks_diagonal_pow]; rintro (i | i) (j | j); exacts [pA i j, absurd rfl, absurd rfl, pB i j]
  let O := patternOrder (fromBlocks A 0 0 B) p refl trans supported
  have size : O.SizeLE (patternBound n) := patternOrder_size _ p refl trans supported (by rwa [Fintype.card_sum])
    (by rintro (i | i) (j | j); exacts [hA i j, by simp, by simp, hB i j]) hp
  let e : O.ring := ⟨first, by simp [first, commute_iff_eq, fromBlocks_multiply],
    by rintro (i | i) (j | j) <;> simp +contextual [first, Matrix.one_apply, refl]⟩
  let e' : O.ring := ⟨second, by simp [second, commute_iff_eq, fromBlocks_multiply],
    by rintro (i | i) (j | j) <;> simp +contextual [second, Matrix.one_apply, refl]⟩
  let u : O.ring := ⟨fromBlocks 0 R S 0, by simp [commute_iff_eq, fromBlocks_multiply, h.AR, h.BS],
    by rintro (i | i) (j | j); exacts [absurd rfl, pR i j, pS i j, absurd rfl]⟩
  have pair : IsPair O.a e e' u u l := isPair_val.2 <| by
    constructor <;>
      simp [O, patternOrder, e, e', u, first, second, fromBlocks_diagonal_pow, fromBlocks_multiply, h.RS, h.SR, pow_mul]
  have idem : IsIdempotentElem e := Subtype.ext (by simp [e, first, fromBlocks_multiply])
  have idem' : IsIdempotentElem e' := Subtype.ext (by simp [e', second, fromBlocks_multiply])
  -- Take a small pair in the coset of u, and read off its blocks.
  obtain ⟨K, finite, first_block⟩ := exists_subgroup_of_first_blocks (O := O) (e := e) (fun x => x.2) rfl rfl hH
  obtain ⟨x, y, l', pair', hx, hy, lag, mem⟩ := size.exists_small_pair (finite.mono (by unfold patternBound; omega))
    idem idem' (entriesLE_mono entriesLE_first (Nat.le_add_left ..))
    (entriesLE_mono entriesLE_second (Nat.le_add_left ..)) pair
  refine ⟨_, _, l', (isPair_val.1 pair').antidiagonal x.2.1 y.2.1, fun _ _ => x.2.2 _ _, fun _ _ => y.2.2 _ _,
    fun _ _ => hx _ _, fun _ _ => hy _ _, lag, ?_⟩
  replace mem := first_block _ mem
  rw [Subring.coe_mul, ← x.val.fromBlocks_toBlocks] at mem
  simpa [u, fromBlocks_multiply] using mem

/-- Adding the diagonal to the pattern does not change the group, since a factor A^p brings a matrix back into the
pattern. -/
theorem hasIndexLE_of_absorb {P Q : ι → ι → Prop} (hH : HasIndexLE A p P H n)
    (supported : SupportedIn P (A ^ p)) (absorb : ∀ i j k, P i j → Q j k → P i k) : HasIndexLE A p Q H n := by
  have aut {X Y} : IsPatternAut A p Q X Y → IsPatternAut A p P (A ^ p * X) (A ^ p * Y) := fun ⟨hX, hY, l, h⟩ =>
    ⟨supportedIn_mul absorb supported hX, supportedIn_mul absorb supported hY, l + 2,
      by convert h.delay p p using 1; ring⟩
  have product {X Y} (h : IsPatternAut A p Q X Y) (X') : H (A ^ p * X * (A ^ p * X')) ↔ H (X * X') := by
    obtain ⟨-, -, _, h⟩ := h
    rw [mul_assoc, hH.delay, ← mul_assoc, ← pow_intertwine h.AR, mul_assoc, hH.delay]
  refine ⟨hH.one, hH.delay, fun h h' mem mem' => ?_, fun h mem => ?_, fun X Y h => ?_⟩
  · exact (product h _).1 (hH.mul (aut h) (aut h') ((hH.delay _).2 mem) ((hH.delay _).2 mem'))
  · exact (hH.delay _).1 (hH.inv (aut h) ((hH.delay _).2 mem))
  · obtain ⟨i, j, ne, mem⟩ := hH.pigeonhole _ _ fun i => aut (h i)
    exact ⟨i, j, ne, (product (h i) _).1 mem⟩

end ShiftConjugacy.Arithmetic
