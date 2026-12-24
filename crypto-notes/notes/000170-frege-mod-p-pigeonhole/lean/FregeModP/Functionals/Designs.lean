import FregeModP.Matchings.Expansion
/-!
# The designs of Beame and Riis: doubling the degree

The construction treats rows and columns alike, so here a board is any set of vertices with two sides. A matching gives
each vertex its partner, and an unmatched vertex is its own partner. An unordered pair of vertices then stands for a
cell or, if the two are equal, for a vertex: these are the paper's κ.
-/
noncomputable section
namespace FregeModP
open Finset Function Classical
variable {p : ℕ}

/-- The paper's y_κ: the pair `κ` is a cell of the matching, or an unmatched vertex. -/
def Partners {V : Type} (partner : V → V) (κ : Sym2 V) : Prop := ∃ v, κ = s(v, partner v)

theorem partners_iff {V : Type} {partner : V → V} (h : Involutive partner) {v w : V} :
    Partners partner s(v, w) ↔ partner v = w := by
  refine ⟨?_, fun eq => ⟨v, by rw [eq]⟩⟩
  rintro ⟨u, eq⟩
  rcases Sym2.eq_iff.1 eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, h _]

/-- A design of degree `D` for `a` rows and `b` columns: a list of matchings, indexed by `X`, on vertices `V`. -/
structure Design (p a b D : ℕ) where
  (V X : Type)
  [finiteV : Fintype V]
  [finiteX : Fintype X]
  isRow : V → Bool
  rows : #{v | isRow v = true} = a
  columns : #{v | isRow v = false} = b
  partner : X → V → V
  involutive : ∀ x, Involutive (partner x)
  opposite : ∀ x v, isRow (partner x v) = isRow v → partner x v = v
  /-- The sum of 1 over the list is 1. -/
  mass : (Fintype.card X : ZMod p) = 1
  /-- The sum of a test is 0: of a product of at most `D` factors x_e and u_v, one of which is a u_v. -/
  tests : ∀ v (S : Finset (Sym2 V)), #S ≤ D → s(v, v) ∈ S → ∑ x, ∏ κ ∈ S, indicator p (Partners · κ) (partner x) = 0

attribute [instance] Design.finiteV Design.finiteX

namespace Design
variable {V K : Type} {a b D : ℕ}

abbrev Color (p : ℕ) := Fin (p + 1)

/-- Suppose that `T` forbids some colors to each κ. If it forbids exactly one color to some κ, then `p` are left, and
the number of colorings is zero modulo `p`. -/
theorem colors_cancel [Fintype K] [DecidableEq K] {T : Finset (K × Color p)} {t : K × Color p} (ht : t ∈ T)
    (alone : ∀ u ∈ T, u.1 = t.1 → u = t) : p ∣ #{χ : K → Color p | ∀ u ∈ T, χ u.1 ≠ u.2} := by
  have factors : univ.filter (fun χ : K → Color p => ∀ u ∈ T, χ u.1 ≠ u.2) =
      Fintype.piFinset fun κ => {c | (κ, c) ∉ T} := by
    ext χ
    simp only [Fintype.mem_piFinset, mem_filter_univ]
    exact ⟨fun h κ mem => h _ mem rfl, fun h u hu eq => h u.1 (eq ▸ hu)⟩
  have forbidden (c : Color p) : (t.1, c) ∈ T ↔ c = t.2 :=
    ⟨fun h => congrArg Prod.snd (alone _ h rfl), fun h => h ▸ ht⟩
  rw [factors, Fintype.card_piFinset]
  exact dvd_trans (by simp [forbidden, filter_ne']) (dvd_prod_of_mem _ (mem_univ t.1))

/-- The matching ν^χ. The vertex v_0 is `(v, none)`, and v_i is `(v, some i)`. If v has the partner w, and their pair
has the color c, then v_0 is matched to v_c and every other v_i to w_i. -/
def colored (partner : V → V) (χ : Sym2 V → Color p) : V × Option (Color p) → V × Option (Color p)
  | (v, none) => (v, some (χ s(v, partner v)))
  | (v, some i) => if χ s(v, partner v) = i then (v, none) else (partner v, some i)

theorem colored_involutive {partner : V → V} (h : Involutive partner) (χ : Sym2 V → Color p) :
    Involutive (colored partner χ) := by
  rintro ⟨v, _ | i⟩
  · simp [colored]
  · by_cases hi : χ s(v, partner v) = i <;> simp [colored, hi, h v, Sym2.eq_swap (a := partner v)]

/-- The vertex v_0 lies on the other side than v, and the v_i lie on the same side. -/
def newSide (p : ℕ) (isRow : V → Bool) : V × Option (Color p) → Bool
  | (v, none) => !isRow v
  | (v, some _) => isRow v

theorem card_newSide [Fintype V] (isRow : V → Bool) (side : Bool) :
    #{u | newSide p isRow u = side} = #{v | isRow v = !side} + (p + 1) * #{v | isRow v = side} := by
  have other (v) : newSide p isRow (v, none) = side ↔ isRow v = !side := by simp [newSide]
  have same (v i) : newSide p isRow (v, some i) = side ↔ isRow v = side := by simp [newSide]
  rw [card_filter, Fintype.sum_prod_type_right, Fintype.sum_option]
  simp only [other, same, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

variable (d : Design p a b D)

/-- The new list has a matching for each old matching and each coloring. -/
abbrev Colored := d.X × (Sym2 d.V → Color p)

/-- The factor y_κ z_(κ,i), as an event. -/
def Factor (t : Sym2 d.V × Color p) (z : d.Colored) : Prop := Partners (d.partner z.1) t.1 ∧ z.2 t.1 ≠ t.2

/-- A new variable or equation, as an event. -/
def NewPartners (κ : Sym2 (d.V × Option (Color p))) (z : d.Colored) : Prop := Partners (colored (d.partner z.1) z.2) κ

theorem newPartners_some_some (v w : d.V) (i j : Color p) (z : d.Colored) :
    d.NewPartners s((v, some i), (w, some j)) z ↔ i = j ∧ d.Factor (s(v, w), i) z := by
  simp only [NewPartners, Factor, partners_iff (colored_involutive (d.involutive _) _), partners_iff (d.involutive _),
    colored]
  split <;> grind

/-- Each new variable has degree 1 in the factors. -/
theorem newPartners_affine (κ : Sym2 (d.V × Option (Color p))) :
    indicator p (d.NewPartners κ) ∈ affineIn p d.Factor .univ := by
  have factor (t) : indicator p (d.Factor t) ∈ affineIn p d.Factor .univ := indicator_mem_affineIn trivial
  have hub (v u z) : d.NewPartners s((v, none), u) z ↔ (v, some (z.2 s(v, d.partner z.1 v))) = u :=
    partners_iff (colored_involutive (d.involutive _) _)
  have from_hub (v u) : indicator p (d.NewPartners s((v, none), u)) ∈ affineIn p d.Factor .univ := by
    by_cases possible : ∃ i, (v, some i) = u
    · obtain ⟨i, rfl⟩ := possible
      refine mem_of_eq (sub_mem one_mem_affineIn (sum_mem fun w (_ : w ∈ univ) => factor (s(v, w), i))) ?_
      funext z
      simp only [Pi.sub_apply, Pi.one_apply, Finset.sum_apply, indicator_apply, Factor, partners_iff (d.involutive _)]
      by_cases color : z.2 s(v, d.partner z.1 v) = i <;> simp [hub, ite_and, color]
    · exact mem_of_eq (zero_mem _) (indicator_eq_zero fun z h => possible ⟨_, (hub ..).1 h⟩)
  revert κ
  rw [Sym2.forall]
  rintro ⟨v, _ | i⟩ ⟨w, j⟩
  · exact from_hub v _
  obtain _ | j := j
  · exact Sym2.eq_swap (a := (w, none)) (b := (v, some i)) ▸ from_hub w _
  by_cases same : i = j
  · exact mem_of_eq (factor (s(v, w), i)) (indicator_congr fun z => by simp [newPartners_some_some, same])
  · exact mem_of_eq (zero_mem _) (indicator_eq_zero fun z => by simp [newPartners_some_some, same])

/-- A product of at most 2 D + 1 factors, one of which belongs to a vertex, has sum zero. If some κ occurs only once,
then its colors cancel. Otherwise at most `D` different κ occur, and the old design passes the test. -/
theorem factors_cancel {v : d.V} {i : Color p} {T : Finset (Sym2 d.V × Color p)} (few : #T ≤ 2 * D + 1)
    (vertex : (s(v, v), i) ∈ T) : ∑ z, indicator p (fun z => ∀ t ∈ T, d.Factor t z) z = 0 := by
  have split : ∑ z, indicator p (fun z => ∀ t ∈ T, d.Factor t z) z =
      (∑ x, ∏ κ ∈ T.image Prod.fst, indicator p (Partners · κ) (d.partner x)) *
        ∑ χ : Sym2 d.V → Color p, if ∀ t ∈ T, χ t.1 ≠ t.2 then 1 else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun χ _ => ?_
    simp only [indicator_apply, prod_boole, ite_zero_mul_ite_zero, forall_mem_image, Factor, forall₂_and, mul_one]
  rw [split]
  by_cases once : ∃ t ∈ T, ∀ u ∈ T, u.1 = t.1 → u = t
  · obtain ⟨t, ht, alone⟩ := once
    refine mul_eq_zero_of_right _ ?_
    rw [sum_boole, ZMod.natCast_eq_zero_iff]
    convert colors_cancel ht alone
  · have twice : 2 * #(T.image Prod.fst) ≤ #T := by
      refine mul_card_image_le_card T 2 (forall_mem_image.2 fun t ht => Nat.lt_of_not_le fun one => once ⟨t, ht, ?_⟩)
      exact fun u hu eq => card_le_one.1 one u (mem_filter.2 ⟨hu, eq⟩) t (mem_filter.2 ⟨ht, rfl⟩)
    rw [d.tests v (T.image Prod.fst) (by omega) (mem_image_of_mem _ vertex), zero_mul]

/-- The new list passes the tests of degree 2 D + 1: expand the test into products of factors. -/
theorem new_tests (u : d.V × Option (Color p)) (S : Finset (Sym2 (d.V × Option (Color p)))) (few : #S ≤ 2 * D + 1)
    (mem : s(u, u) ∈ S) : ∑ z, ∏ κ ∈ S, indicator p (d.NewPartners κ) z = 0 := by
  obtain ⟨v, _ | i⟩ := u
  · refine sum_eq_zero fun z _ => prod_eq_zero mem ?_
    simp [NewPartners, partners_iff (colored_involutive (d.involutive _) _), colored]
  let sumZero := LinearMap.ker (∑ z, LinearMap.proj z : (d.Colored → ZMod p) →ₗ[ZMod p] ZMod p)
  have mem_sumZero (f) : f ∈ sumZero ↔ ∑ z, f z = 0 := by simp [sumZero]
  have expanded := mul_prod_mem_of_affineIn (M := sumZero) (S := S.erase s((v, some i), (v, some i)))
    (g := indicator p (d.Factor (s(v, v), i))) (fun κ _ => d.newPartners_affine κ) fun T _ size => by
      have := card_erase_add_one mem
      have cancel := d.factors_cancel ((card_insert_le (s(v, v), i) T).trans (by omega)) (mem_insert_self _ T)
      simpa only [mem_sumZero, forall_mem_insert, indicator_and] using cancel
  simp only [← mul_prod_erase S _ mem, indicator_congr (d.newPartners_some_some v v i i), true_and]
  simpa only [mem_sumZero, Pi.mul_apply, Finset.prod_apply] using expanded

/-- **The inductive step of Lemma 9.1.** Each vertex v becomes v_0 on the other side and `p + 1` vertices on its own. -/
def double : Design p (b + (p + 1) * a) (a + (p + 1) * b) (2 * D + 1) where
  V := d.V × Option (Color p)
  X := d.Colored
  isRow := newSide p d.isRow
  rows := by rw [card_newSide, Bool.not_true, d.rows, d.columns]
  columns := by rw [card_newSide, Bool.not_false, d.rows, d.columns]
  partner z := colored (d.partner z.1) z.2
  involutive z := colored_involutive (d.involutive z.1) z.2
  opposite := by
    rintro ⟨x, χ⟩ ⟨v, _ | i⟩
    · simp [colored, newSide]
    · by_cases hi : χ s(v, d.partner x v) = i
      · simp [colored, newSide, hi]
      · simpa [colored, newSide, hi] using d.opposite x v
  mass := by simp [d.mass]
  tests := d.new_tests

end Design
end FregeModP
