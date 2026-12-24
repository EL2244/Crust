import PlainMinRank.Rules.Regime

/-! # Sorting the cells of a grid into classes (Lemma 8.2) -/

noncomputable section
namespace PlainMinRank

/-- A way to sort the cells of a grid into classes and levels, such that the cross term of two cells of one class, which falls
in the row of one and the column of the other, is on a lower level than both. -/
structure Tiling (H H' C : Type) where
  class_ : H → H' → C
  level : H → H' → ℕ
  row (u : H) : Function.Injective (class_ u)
  column (u' : H') : Function.Injective (class_ · u')
  cross {u u₂ : H} {u' u₁ : H'} : class_ u u₁ = class_ u₂ u' →
    u₂ = u ∧ u₁ = u' ∨ level u u' < level u u₁ ∧ level u u' < level u₂ u'

theorem Tiling.of_card_le {H₀ H₀' C₀ : Type} [Fintype H₀] [Fintype H₀'] [Fintype C₀] (t : Tiling H₀ H₀' C₀) (H H' C : Type)
    [Fintype H] [Fintype H'] [Fintype C] (rows : Fintype.card H ≤ Fintype.card H₀)
    (columns : Fintype.card H' ≤ Fintype.card H₀') (classes : Fintype.card C₀ ≤ Fintype.card C) :
    Nonempty (Tiling H H' C) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le rows
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le columns
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le classes
  exact ⟨fun u u' => c (t.class_ (e u) (e' u')), fun u u' => t.level (e u) (e' u'),
    fun _ _ _ h => e'.injective (t.row _ (c.injective h)), fun _ _ _ h => e.injective (t.column _ (c.injective h)),
    fun h => (t.cross (c.injective h)).imp_left fun h => ⟨e.injective h.1, e'.injective h.2⟩⟩

/-- A grid with `h` rows and columns can be sorted into `C` classes. -/
def HasTiling (h C : ℕ) : Prop := Nonempty (Tiling (Fin h) (Fin h) (Fin C))

theorem HasTiling.tiling {h C : ℕ} (t : HasTiling h C) (H H' C' : Type) [Fintype H] [Fintype H'] [Fintype C']
    (rows : Fintype.card H ≤ h) (columns : Fintype.card H' ≤ h) (classes : C ≤ Fintype.card C') :
    Nonempty (Tiling H H' C') :=
  t.elim fun t => t.of_card_le H H' C' (by simpa using rows) (by simpa using columns) (by simpa using classes)

/-- Rows and columns are the integer points of a box. The level of a cell is the squared distance of its two points, and its
class consists of their sum and that level. This works because the midpoint of two points of a sphere lies inside the sphere. -/
def Tiling.ofBox {D : ℕ} (side : Fin D → ℕ) :
    Tiling (∀ i, Fin (side i)) (∀ i, Fin (side i)) ((∀ i, Fin (2 * side i)) × Fin (∑ i, side i ^ 2 + 1)) :=
  let level (u u' : ∀ i, Fin (side i)) : ℕ := ∑ i, ((u i : ℤ) - u' i).natAbs ^ 2
  have cast (u u') : (level u u' : ℤ) = ∑ i, ((u i : ℤ) - u' i) ^ 2 := by simp [level]
  { level
    class_ := fun u u' => (fun i => ⟨u i + u' i, by omega⟩,
      ⟨level u u', Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega) 2)⟩)
    row := fun u a b h => funext fun i => Fin.ext (by simpa using congrFun (congrArg Prod.fst h) i)
    column := fun u a b h => funext fun i => Fin.ext (by simpa using congrFun (congrArg Prod.fst h) i)
    cross := fun {u u₂ u' u₁} h => by
      have sums (i) : (u i : ℕ) + u₁ i = u₂ i + u' i := by simpa using congrFun (congrArg Prod.fst h) i
      have same : level u u₁ = level u₂ u' := congrArg (·.2.1) h
      have midpoint : (level u u₁ + level u₂ u' : ℤ) = 2 * level u u' + 2 * level u u₂ := by
        simp only [cast, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (u₁ i : ℤ) = u₂ i + u' i - u i by have := sums i; omega]
        ring
      by_cases zero : level u u₂ = 0
      · have eq (i) : (u i : ℕ) = u₂ i := by
          have := (Nat.pow_eq_zero.1 (Finset.sum_eq_zero_iff.1 zero i (Finset.mem_univ i))).1
          omega
        exact .inl ⟨funext fun i => Fin.ext (eq i).symm, funext fun i => Fin.ext (by have := sums i; have := eq i; omega)⟩
      · exact .inr (by omega) }

/-- **Lemma 8.2.** There are not many more classes than rows. -/
theorem hasTiling_two_pow (n : ℕ) : HasTiling (2 ^ n) (2 ^ (n + 4 * (Nat.sqrt n + 2))) := by
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.sqrt n + 1 := ⟨_, rfl⟩
  have groups (k : ℕ) : ∑ i : Fin k, min D (n - i * D) = min n (k * D) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, Nat.succ_mul]; omega
  have points : ∏ i : Fin D, 2 ^ min D (n - i * D) = 2 ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, groups, min_eq_left (hD ▸ (Nat.lt_succ_sqrt n).le)]
  have levels : ∑ i : Fin D, (2 ^ min D (n - i * D)) ^ 2 < 2 ^ D * (2 ^ D) ^ 2 :=
    calc _ ≤ ∑ _i : Fin D, (2 ^ D) ^ 2 :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (min_le_left _ _)) 2
      _ = D * (2 ^ D) ^ 2 := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  refine (Tiling.ofBox fun i : Fin D => 2 ^ min D (n - i * D)).of_card_le _ _ _ (by simp [points]) (by simp [points]) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_mul_distrib, points, Finset.prod_const,
    Finset.card_univ]
  refine (Nat.mul_le_mul_left _ levels).trans ?_
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

theorem Regime.hasTiling (l : Filter Scale) [Regime l] (n : ℕ) : ∀ᶠ s in l, HasTiling (s.q ^ n) (s.q ^ (n + 1)) := by
  obtain ⟨N₀, h₀⟩ : ∃ N₀, 64 * n + 16 ≤ N₀ := ⟨_, le_rfl⟩
  filter_upwards [Regime.power_of_two (l := l), Regime.large (l := l) (2 ^ N₀)] with s ⟨N, hN⟩ large
  rw [hN, ← pow_mul, ← pow_mul]
  have big : 64 * n + 16 ≤ N := h₀.trans ((Nat.pow_le_pow_iff_right one_lt_two).1 (large.trans_eq hN))
  have root : 8 * Nat.sqrt (N * n) ≤ N := Nat.mul_self_le_mul_self_iff.1 (by nlinarith [Nat.sqrt_le (N * n)])
  refine (hasTiling_two_pow (N * n)).tiling _ _ _ (by simp) (by simp) ?_
  rw [Fintype.card_fin, Nat.mul_succ N]
  exact Nat.pow_le_pow_right two_pos (by omega)

end PlainMinRank
