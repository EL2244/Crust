import LossyFunctions.Hybrids.Tactic

/-!
# Numbering strings

A small circuit cannot list exponentially many objects in order, but a threshold in that order is one short number.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-! ## Strings -/

section
variable {m n a b : ℕ}

theorem fit_eq_iff {x x' : Str n} : fit m x = fit m x' ↔ ∀ j : Fin n, j.val < m → x j = x' j := by
  refine ⟨fun h j hj => by simpa [fit] using congrFun h ⟨j, hj⟩, fun h => funext fun j => ?_⟩
  simp only [fit]
  split_ifs
  exacts [h _ j.2, rfl]

/-- The first `a` bits of a string, and the next `b`. -/
def cut (a b : ℕ) (x : Str n) : Str a × Str b := (Complexity.left (fit (a + b) x), Complexity.right (fit (a + b) x))

theorem cut_bijective (h : n = a + b) : Bijective (cut a b : Str n → _) := by
  subst h
  unfold cut
  simp only [fit_self]
  exact (Fin.appendEquiv a b).symm.bijective

theorem ncard_num_lt (h : a ≤ 2 ^ n) : {x : Str n | num x < a}.ncard = a :=
  (Set.ncard_preimage_of_injective_subset_range (s := Set.Iio a) num_injective
    fun j lt => ⟨bin n j, num_bin (lt_of_lt_of_le lt h)⟩).trans (Set.ncard_Iio_nat a)

end

/-! ## Small circuits -/

variable [Regime] {s : Scale} {X : Index → Type} [∀ i, Bits (X i)] {m N : Index → ℕ}

/-- Objects that exist for large parameters form a family, and so can be wired into a circuit. -/
theorem choose_two_families {J : Index → Type} [∀ i, Nonempty (J i)] {P : ∀ i, J i → J i → Prop}
    (h : ∀* i, ∃ a b, P i a b) : ∃ a b : ∀ i, J i, ∀* i, P i (a i) (b i) :=
  (Filter.skolem.1 h).imp fun _ => Filter.skolem.1

theorem Small.reverse {y : ∀ i, X i → Str (m i)} (hy : Small s y) : Small s fun i x (j : Fin (m i)) => y i x j.rev :=
  hy.wires (Z := fun i => Str (m i)) (fun _ y j => y j.rev) (fun _ => .pi fun _ => .apply _) hy.cod

@[small_rule] theorem Small.number {y : ∀ i, X i → Str (m i)} (hy : Small s y) :
    SmallNat s fun i x => LossyFunctions.number (y i x) := (SmallNat.num hy.reverse).congr fun _ _ => number_eq_num _

@[small_rule] theorem SmallNat.ofNumber {f : ∀ i, X i → ℕ} (hm : Poly s m) (hf : SmallNat s f) :
    Small s fun i x => LossyFunctions.ofNumber (m i) (f i x) := (hf.bin hm).reverse

theorem Small.of_number {y : ∀ i, X i → Str (m i)} (hm : Poly s m)
    (hy : SmallNat s fun i x => LossyFunctions.number (y i x)) : Small s y :=
  (hy.ofNumber hm).congr fun _ _ => (ofNumber_number _).symm

theorem Short.exp_ncard [∀ i, Data (X i)] (hX : Short s X) (A : ∀ i, Set (X i)) : Exp s fun i => (A i).ncard := by
  refine ⟨_, hX.poly, .of_forall fun i => (A i).ncard_le_card.trans ?_⟩
  have := Fintype.ofFinite (X i)
  exact Nat.card_eq_fintype_card.trans_le card_le_two_pow_len

/-- The bits of an element can be written into any string that has room for them. -/
theorem Short.exists_string [∀ i, Data (X i)] (hX : Short s X) (hN : Poly s N) :
    ∃ e : ∀ i, X i → Str (N i), Small s e ∧ ∀ i, len (X i) ≤ N i → Injective (e i) := by
  have order (i) : Idx (X i) ≃ Fin (len (X i)) := Fintype.equivFinOfCardEq card_idx
  refine ⟨fun i x => fit (N i) fun j => bit ((order i).symm j) x,
    .fit hN (.of_isProj (fun _ => .pi fun _ => .bit _ .id) hX (.tuple hX.poly .const)),
    fun i room x x' e => Faithful.inj (funext fun j => ?_)⟩
  simpa [bits] using congrFun (fit_injective room e) (order i j)

/-- The elements can be numbered by their bits. -/
theorem Short.exists_key [∀ i, Data (X i)] (hX : Short s X) :
    ∃ key : ∀ i, X i → ℕ, SmallNat s key ∧ (∀ i, Injective (key i)) ∧ ∀ i x, key i x < 2 ^ len (X i) := by
  obtain ⟨e, he, inj⟩ := hX.exists_string hX.poly
  exact ⟨_, .num he, fun i => num_injective.comp (inj i le_rfl), fun _ _ => num_lt _⟩

/-- **A threshold is short.** An initial segment of an order is easy to recognize, however hard it may be to find where
it ends. -/
theorem SmallNat.initialSegment [∀ i, Data (X i)] {key : ∀ i, X i → ℕ} (hkey : SmallNat s key) {A : ∀ i, X i → Prop}
    (down : ∀ i x x', key i x ≤ key i x' → A i x' → A i x) : Small s A := by
  classical
  have finite (i) := Fintype.ofFinite (X i)
  refine (hkey.lt_const (c := fun i => (Finset.univ.filter (A i)).sup (key i · + 1))).congr fun i x => propext ?_
  simp only [Finset.lt_sup_iff, Finset.mem_filter_univ, Nat.lt_add_one_iff]
  exact ⟨fun h => ⟨x, h, le_rfl⟩, fun ⟨x', h, le⟩ => down i x x' le h⟩

end LossyFunctions
