import PolynomialFactoring.Rank.OneClass

/-!
# A closed configuration has no matchings of tuples

(No matchings) is about permutations that move the last entry of a tuple. Here (Large index) rules out the others: two
tuples of one class that are definable over each other are equal. Otherwise they would lie in a large block of such
tuples, whereas a tuple singles out only a few points.

Lemma 10.7 implies this for tuples up to one particular length. The schemes conjecture needs it for every constant
length, with an `η` that depends on the length.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Finset

/-- The tuple `v` is definable over the tuple `u`. -/
def Likeness.Defines {Ω : Type} {s t : ℕ} (R : Likeness Ω) (u : Fin s → Ω) (v : Fin t → Ω) : Prop :=
  ∀ v', R (Sum.elim u v) (Sum.elim u v') → v = v'

namespace Configuration

variable {Ω P : Type} [Fintype Ω] [Fintype P] {w m s t l : ℕ} {X : Configuration Ω w} {e : P → Ω} {η : ℝ}

/-! ## Definable tuples -/

theorem IsPart.defines_comp (part : X.IsPart e) (fits : shortLength < w) (u : Fin s → P) (π : Fin t → Fin s) :
    (X.on e).Defines u (u ∘ π) := fun _ r =>
  funext fun i => (part.isCoherent fits).equalities r (i := .inl (π i)) (j := .inr i) rfl

theorem IsPart.defines_trans (part : X.IsPart e) (fits : s + t + l + shortLength < w) {u : Fin s → P} {v : Fin t → P}
    {x : Fin l → P} (h : (X.on e).Defines u v) (k : (X.on e).Defines v x) : (X.on e).Defines u x := fun x' r => by
  have hR := part.isCoherent (by omega)
  obtain ⟨v', r⟩ := part.extend (by simp; omega) r v
  obtain rfl : v = v' := h _ (hR.of_entries r (by clear * -; find_entries))
  exact k _ (hR.of_entries r (by clear * -; find_entries))

theorem IsPart.defines_conjugate (part : X.IsPart e) (fits : s + t + t + shortLength < w) {u x : Fin s → P}
    {v y : Fin t → P} (h : (X.on e).Defines u v) (r : X.on e (Sum.elim u v) (Sum.elim x y)) :
    (X.on e).Defines x y := fun y' ry => by
  have hR := part.isCoherent (by omega)
  have E := hR.equivalence (Fin s ⊕ Fin t)
  obtain ⟨v', back⟩ := part.extend (by simp; omega) (E.symm r) y'
  obtain rfl : v = v' := h _ (E.trans r (E.trans ry (hR.of_entries back (by clear * -; find_entries))))
  exact funext fun i => hR.equalities ((hR.equivalence _).symm back) (i := .inl (.inr i)) (j := .inr i) rfl

theorem IsPart.named_of_defines (part : X.IsPart e) (fits : s + t + shortLength < w) {u : Fin s → P} {v : Fin t → P}
    (h : (X.on e).Defines u v) (i : Fin t) : v i ∈ ((X.on e).given u).named := Likeness.mem_named.2 fun a r => by
  have hR := part.isCoherent (by omega)
  obtain ⟨v', r⟩ := part.extend (by simp; omega) ((hR.equivalence (Fin s ⊕ Fin 1)).symm r) v
  obtain rfl : v = v' := h _ (hR.of_entries r (by clear * -; find_entries))
  exact hR.equalities r (i := .inl (.inr 0)) (j := .inr i) rfl

/-! ## Many definable points, and few -/

/-- If two distinct tuples of one class are definable over each other, then each singles out many points. -/
theorem IsClosed.many_named (closed : X.IsClosed η) (part : X.IsPart e) (fits : 3 * s + shortLength < w)
    {u v : Fin s → P} (r : X.on e v u) (ne : u ≠ v) (forth : (X.on e).Defines u v) (back : (X.on e).Defines v u) :
    (Fintype.card Ω : ℝ) ^ (1 - η) ≤ (#((X.on e).given u).named : ℝ) ^ s := by
  have hR := part.isCoherent (by omega)
  have blocks : (X.on e).IsBlocks fun x y : Fin s → P => (X.on e).Defines x y ∧ (X.on e).Defines y x :=
    { symm := And.symm
      trans h k := ⟨part.defines_trans (by omega) h.1 k.1, part.defines_trans (by omega) k.2 h.2⟩
      invariant r h := ⟨part.defines_conjugate (by omega) h.1 r,
        part.defines_conjugate (by omega) h.2 (hR.of_entries r (by clear * -; find_entries))⟩ }
  have index := closed.index_given (fun x : (∅ : Finset P) => x.1) part (by simp; omega) (l := s) (by simp; omega)
    (E₁ := Eq) (E₂ := fun x y => (X.on e).Defines x y ∧ (X.on e).Defines y x) (u := u) (v₁ := u) (v₂ := v)
  rw [show (X.on e).given (fun x : (∅ : Finset P) => x.1) = X.on e from hR.fixing_empty] at index
  have self : (X.on e).Defines u u := part.defines_comp (by omega) u id
  have index := index hR.isBlocks_eq blocks ((hR.equivalence _).refl u) r rfl ⟨self, self⟩ ⟨forth, back⟩ ne
  rw [← Nat.cast_pow, ← Fintype.card_piFinset_const]
  refine le_trans (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_)
    (index.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)))
  · exact Nat.one_le_cast.2 (card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, (hR.equivalence _).refl _⟩⟩)
  · simp only [mem_filter] at hx
    exact Fintype.mem_piFinset.2 (part.named_of_defines (by omega) hx.2.2.1)

/-- With many points and a small `η`, tuples of one class that are definable over each other are equal. -/
theorem IsUnsplit.eq_of_defines (unsplit : X.IsUnsplit e) (closed : X.IsClosed ((2 * m + 3 : ℕ) : ℝ)⁻¹)
    (many : (m + 1) ^ (2 * m + 3) < Fintype.card Ω) (fits : 3 * (m + shortLength) ≤ w) (hs : s ≤ m) {u v : Fin s → P}
    (r : X.on e v u) (forth : (X.on e).Defines u v) (back : (X.on e).Defines v u) : u = v := by
  by_contra ne
  have := shortLength_pos
  have hR := unsplit.isCoherent (by omega)
  -- In terms of `q = n ^ η`, there are `q ^ (2m + 3)` points, and a large index is at least `q ^ (2m + 2)`.
  have n0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 (by omega)
  obtain ⟨q, q0, points, large⟩ : ∃ q : ℝ, 0 < q ∧ Fintype.card Ω = q ^ (2 * m + 3) ∧
      (Fintype.card Ω : ℝ) ^ (1 - ((2 * m + 3 : ℕ) : ℝ)⁻¹) = q ^ (2 * m + 2) := by
    have root := Real.rpow_inv_natCast_pow (n := 2 * m + 3) n0.le (by omega)
    refine ⟨_, Real.rpow_pos_of_pos n0 _, root.symm, ?_⟩
    rw [Real.rpow_sub n0, Real.rpow_one, div_eq_iff (Real.rpow_pos_of_pos n0 _).ne', ← pow_succ, root]
  have big : (m + 1 : ℝ) < q := lt_of_pow_lt_pow_left₀ (2 * m + 3) q0.le (points ▸ by exact_mod_cast many)
  have q1 : 1 < q := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have size_le : size P ≤ q ^ (2 * m + 3) := points ▸ Nat.cast_le.2 (Fintype.card_le_of_injective e unsplit.injective)
  -- By Lemma 10.1, `u` singles out at most `m q ≤ q ^ 2` points.
  have few : #((X.on e).given u).named ≤ q ^ 2 := by
    have entries : #(univ.image u) ≤ m := card_image_le.trans (by simpa using hs)
    have few := hR.few_named (unsplit.named_eq_empty (by omega)) (pow_pos q0 (2 * m + 2))
      (size_le.trans_lt (pow_add q _ _ ▸ pow_lt_pow_right₀ q1 (by omega))) (univ.image u)
      fun F _ => large ▸ closed.fixing unsplit.toIsPart F (by omega)
    rw [← hR.fixing_given (F := ∅) (W := u) (by simp), hR.fixing_empty] at few
    have entries : (#(univ.image u) : ℝ) ≤ q := (Nat.cast_le.2 entries).trans (by linarith)
    exact le_of_mul_le_mul_right (few.trans ((mul_le_mul entries size_le (Nat.cast_nonneg _) q0.le).trans_eq (by ring)))
      (pow_pos q0 (2 * m + 2))
  refine (closed.many_named unsplit.toIsPart (by omega) r ne forth back).not_gt ?_
  calc _ ≤ (q ^ 2) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) few s
    _ < _ := by rw [large, ← pow_mul]; exact pow_lt_pow_right₀ q1 (by omega)

end Configuration

end PolynomialFactoring
