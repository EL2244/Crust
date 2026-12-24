import ThreeXors.Pads.Splitting.ExpansionOverCopies
import ThreeXors.Pads.Splitting.SpaceOfRemainders

/-! # One level of the expansion

The induction step of Lemma 18.19. A `Stage` describes the terms that are left after m levels of expansion, those whose
copies are distinct at each level. Consecutive stages differ by at most 2^g merged products plus a leftover
(`value_add_value_succ_mem`). The last stage is itself a leftover if the factors are jointly blind
(`value_last_mem`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Node

open Finset Function

variable {X I₀ : Type} {g h : ℕ} (Y : Finset X) (G : Fin (h + 1) → Finset X)

theorem filter_lt_succ {n : ℕ} (i : Fin n) :
    (univ.filter fun i' : Fin n => i'.1 < i + 1) = insert i (univ.filter fun i' : Fin n => i'.1 < i) := by
  ext i'
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

/-- The binary logarithm of the bound on the number of terms once `m` levels are expanded. -/
def logCard (g a m : ℕ) : ℕ := a + g * ∑ i : Fin (h + 1) with i.1 < m, #(G i)

theorem logCard_succ (g a : ℕ) (i : Fin (h + 1)) : logCard G g a (i + 1) = logCard G g a i + g * #(G i) := by
  rw [logCard, logCard, filter_lt_succ, sum_insert (by simp)]
  ring

theorem logCard_mono (g a : ℕ) : Monotone (logCard G g a) := fun _ _ hm =>
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum_of_subset fun _ hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega)) _

/-- The terms that are left after `m` levels of expansion, starting from at most `2 ^ a` products indexed by `I₀`. A
term is one of these products with a coefficient, and with each factor read at a point in which copies have replaced the
first `m` sets. -/
structure Stage (I₀ : Type) (g a m : ℕ) where
  /-- The set by which the terms are indexed. -/
  I : Type
  [fintype : Fintype I]
  /-- The level-zero term that a given term comes from. -/
  label : I → I₀
  /-- The coefficient of a term. -/
  coeff : I → Table X
  /-- The evaluation point of a factor. -/
  view : I → (Fin h → Fin g) → (X → F2) → X → F2
  card_le : Fintype.card I ≤ 2 ^ logCard G g a m
  /-- Coefficients do not read the set in which the cuts lie. -/
  coeff_low : ∀ io, coeff io ∈ Bl Y
  /-- Coefficients do not read the sets that have not been expanded yet. -/
  coeff_high : ∀ io (i : Fin (h + 1)), m ≤ i → coeff io ∈ Bl (G i)
  /-- A change of the point changes the evaluation point at most in the same coordinates. -/
  view_congr : ∀ io l (W : Finset X) x x', (∀ c ∉ W, x c = x' c) → ∀ c ∉ W, view io l x c = view io l x' c
  /-- On the sets that have not been expanded yet, a factor sees the point itself. -/
  view_high : ∀ io l x (i : Fin (h + 1)), m ≤ i → ∀ c ∈ G i, view io l x c = x c
  /-- On each expanded set, the factor `l` sees the copy `l i`, and the copies are distinct. -/
  view_low : ∀ io, coeff io ≠ 0 → ∀ i : Fin h, i < m → ∃ b : Fin g → G i.castSucc → F2, Injective b ∧
    ∀ l x (c : G i.castSucc), view io l x c = b (l i) c

attribute [instance] Stage.fintype

namespace Stage

variable {Y G} {a m : ℕ}

/-- The factors that make up a term. -/
def factor (st : Stage Y G I₀ g a m) (φ : I₀ → (Fin h → Fin g) → Table X) (io : st.I) (l : Fin h → Fin g) :
    Table X := fun x => φ (st.label io) l (st.view io l x)

/-- The sum of the terms of a stage, if the original sum is `∑ i, r i * ∏ l, φ i l`. -/
def value (st : Stage Y G I₀ g a m) (r : I₀ → Table X) (φ : I₀ → (Fin h → Fin g) → Table X) : Table X :=
  ∑ io, r (st.label io) * st.coeff io * ∏ l, st.factor φ io l

theorem factor_mem_Bl (st : Stage Y G I₀ g a m) {φ : I₀ → (Fin h → Fin g) → Table X} {W : Finset X}
    (hφ : ∀ i l, φ i l ∈ Bl W) (io : st.I) (l : Fin h → Fin g) : st.factor φ io l ∈ Bl W :=
  fun x x' e => hφ _ _ _ _ (st.view_congr io l W x x' e)

/-- The stage at level zero. -/
def zero (Y : Finset X) (G : Fin (h + 1) → Finset X) (g : ℕ) [Fintype I₀] (hI : Fintype.card I₀ ≤ 2 ^ a) :
    Stage Y G I₀ g a 0 where
  I := I₀
  label := id
  coeff := 1
  view _ _ := id
  card_le := by simpa [logCard] using hI
  coeff_low _ := one_mem_Bl
  coeff_high _ _ _ := one_mem_Bl
  view_congr _ _ _ _ _ e := e
  view_high _ _ _ _ _ _ _ := rfl
  view_low _ _ _ hi := absurd hi (Nat.not_lt_zero _)

/-- Before any expansion, the value is the original sum. -/
theorem value_zero [Fintype I₀] (hI : Fintype.card I₀ ≤ 2 ^ a) (r : I₀ → Table X)
    (φ : I₀ → (Fin h → Fin g) → Table X) : (zero Y G g hI).value r φ = ∑ i, r i * ∏ l, φ i l :=
  sum_congr rfl fun _ _ => congrArg (· * _) (mul_one _)

/-- After the last level only a leftover remains, if the factors are jointly blind (`hφ`): at distinct copies, they are
all blind to the same `t` columns of the last set. -/
theorem value_last_mem [DecidableEq X] {K : Fin (h + 1) → ℕ} {col : ∀ i, X → Fin (K i)} {t : ℕ}
    (st : Stage Y G I₀ g a h) {r : I₀ → Table X} (hr : ∀ i, r i ∈ Bl (G (Fin.last h)))
    {φ : I₀ → (Fin h → Fin g) → Table X}
    (hφ : ∀ b : ∀ i : Fin h, Fin g → G i.castSucc → F2, (∀ i, Injective (b i)) → ∃ T, #T = t ∧ ∀ i₀ l z z',
      (∀ (i : Fin h) (c : G i.castSucc), z c = b i (l i) c) →
      (∀ c ∉ columns (G (Fin.last h)) (col (Fin.last h)) T, z c = z' c) → φ i₀ l z = φ i₀ l z') :
    st.value r φ ∈ thin ∅ G col t := by
  refine Submodule.sum_mem _ fun io _ => ?_
  by_cases h0 : st.coeff io = 0
  · rw [h0, mul_zero, zero_mul]
    exact Submodule.zero_mem _
  choose b hb hview using fun i : Fin h => st.view_low io h0 i i.2
  obtain ⟨T, hT, hφ⟩ := hφ b hb
  refine mem_thin (Fin.last h) hT ?_
  refine Bl.mul (Bl.mono (Bl.mul (hr _) (st.coeff_high io _ le_rfl)) (filter_subset _ _)) ?_
  exact Bl.prod fun l _ x x' e => hφ _ l _ _ (fun i c => hview i l x c) (st.view_congr io l _ x x' e)

variable [DecidableEq X] (hY : ∀ i, Disjoint Y (G i)) (hG : Pairwise fun i i' => Disjoint (G i) (G i'))
  {i : Fin h} (st : Stage Y G I₀ g a i) (part : st.I → X → Fin g) (E : EqSplit g (G i.castSucc → F2))

/-- The stage at the next level, formed by the terms in which the copies of the coordinates in `G i` are distinct. -/
def succ : Stage Y G I₀ g a (i + 1) where
  I := st.I × (Fin g → G i.castSucc → F2)
  label p := st.label p.1
  coeff p := st.coeff p.1 * (E.δ p.2 • check _ (part p.1) univ p.2)
  view p l x := st.view p.1 l (updateFinset x _ (p.2 (l i)))
  card_le := by
    rw [Fintype.card_prod, show logCard G g a (i + 1) = _ from logCard_succ G g a i.castSucc, pow_add]
    refine Nat.mul_le_mul st.card_le (le_of_eq ?_)
    simp [← pow_mul, mul_comm]
  coeff_low p := Bl.mul (st.coeff_low _) <| Submodule.smul_mem _ _ <|
    check_mem_Bl _ fun c hc hc' => absurd hc' (disjoint_left.1 (hY _) hc)
  coeff_high p i' hi := Bl.mul (st.coeff_high _ _ (by omega)) <| Submodule.smul_mem _ _ <|
    check_mem_Bl _ fun c hc hc' => absurd hc' (disjoint_left.1 (hG (Fin.ne_of_val_ne (by simp; omega))) hc)
  view_congr p l W x x' e := st.view_congr _ l W _ _ fun c hc => by
    simp only [updateFinset, e c hc]
  view_high p l x i' hi c hc := by
    have : c ∉ G i.castSucc := disjoint_left.1 (hG (Fin.ne_of_val_ne (by simp; omega))) hc
    rw [st.view_high _ l _ i' (by omega) c hc, updateFinset, dite_eq_right this]
  view_low p hp i' hi := by
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with e | lt
    · obtain rfl := Fin.ext e
      refine ⟨p.2, E.injective _ fun h0 => hp (by simp [h0]), fun l x c => ?_⟩
      rw [st.view_high _ l _ _ le_rfl c c.2, updateFinset, dite_eq_left c.2]
    · obtain ⟨b, hb, hview⟩ := st.view_low p.1 (left_ne_zero_of_mul hp) i' lt
      exact ⟨b, hb, fun l x c => hview l _ c⟩

/-- The next stage collects the first summand of equation (18.1) from every term. -/
theorem value_succ (r : I₀ → Table X) (φ : I₀ → (Fin h → Fin g) → Table X) :
    (st.succ hY hG part E).value r φ =
      ∑ io, r (st.label io) * st.coeff io * expand _ (part io) (· i) univ E.δ (st.factor φ io) := by
  funext x
  simp only [value, succ, factor, expand, Finset.sum_apply, Finset.prod_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul, mem_univ, not_true, IsEmpty.forall_iff, implies_true, filter_true, mul_sum,
    mul_assoc]
  exact Fintype.sum_prod_type _

/-- The first factor P of the merged product `j` at the level `i`. It adds up the first factors in equation (18.1) of
all terms, with the multipliers `p`. -/
def left (j : Split g) (p : I₀ → Table X) (φ : I₀ → (Fin h → Fin g) → Table X) : Table X :=
  ∑ io, p (st.label io) * expand _ (part io) (· i) (E.S j) (E.α j) (st.factor φ io)

/-- The second factor Q of the merged product `j` at the level `i`, with the multipliers `q`. It also carries the
coefficients of the terms. -/
def right (j : Split g) (q : I₀ → Table X) (φ : I₀ → (Fin h → Fin g) → Table X) : Table X :=
  ∑ io, q (st.label io) * st.coeff io * expand _ (part io) (· i) (E.S j)ᶜ (E.β j) (st.factor φ io)

include hY in
/-- Inside `Y`, the first factor depends on the point only through its multipliers. So these decide the cut. -/
theorem left_mem_Bl (j : Split g) {p : I₀ → Table X} {φ : I₀ → (Fin h → Fin g) → Table X} {W : Finset X} (hW : W ⊆ Y)
    (hp : ∀ i₀, p i₀ ∈ Bl W) (hφ : ∀ i₀ l, φ i₀ l ∈ Bl Y) : st.left part E j p φ ∈ Bl W :=
  Submodule.sum_mem _ fun _ _ => Bl.mul (hp _) (Bl.mono (expand_mem_Bl (hY _) (st.factor_mem_Bl hφ _)) hW)

include hY in
/-- Inside `Y`, the second factor depends on the point only through its multipliers. -/
theorem right_mem_Bl (j : Split g) {q : I₀ → Table X} {φ : I₀ → (Fin h → Fin g) → Table X} {W : Finset X} (hW : W ⊆ Y)
    (hq : ∀ i₀, q i₀ ∈ Bl W) (hφ : ∀ i₀ l, φ i₀ l ∈ Bl Y) : st.right part E j q φ ∈ Bl W :=
  Submodule.sum_mem _ fun _ _ =>
    Bl.mul (Bl.mul (hq _) (Bl.mono (st.coeff_low _) hW)) (Bl.mono (expand_mem_Bl (hY _) (st.factor_mem_Bl hφ _)) hW)

/-- Circuit size bound for a sum of multiples of expansions. -/
theorem hasCirc_sum_expand {Key : Type} [Bits Key] {φ : Key → I₀ → (Fin h → Fin g) → Table X} {s : ℕ}
    (hφ : ∀ i₀ l x, HasCirc (fun y => φ y i₀ l x) s) (p : st.I → Table X) (U : Finset (Fin g))
    (γ : (Fin g → G i.castSucc → F2) → F2) (x : X → F2) :
    HasCirc (fun y => (∑ io, p io * expand _ (part io) (· i) U γ (st.factor (φ y) io)) x)
      (2 ^ logCard G g a (i + 1) * (g ^ h * (s + 1) + 3)) := by
  have := HasCirc.sum univ fun io _ => ((IsProj.const (p io x)).hasCirc (s := 0)).mul
    (hasCirc_expand (part := part io) (colour := (· i)) (U := U) (γ := γ) (φ := fun y => st.factor (φ y) io)
      (fun l x => hφ _ l _) x)
  refine (this.congr fun y => by simp only [Finset.sum_apply, Pi.mul_apply]).mono ?_
  rw [show logCard G g a (i + 1) = _ from logCard_succ G g a i.castSucc, pow_add, mul_assoc]
  refine Nat.mul_le_mul st.card_le ?_
  have := Nat.one_le_two_pow (n := g * #(G i.castSucc))
  simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, len_F2, mul_add]
  omega

/-- Consecutive stages differ by the merged products plus a leftover. Each term has its own partition `C` of the
columns, and parts of different partitions share `t` columns, so all cross terms are leftovers. -/
theorem value_add_value_succ_mem [NeZero g] {K : Fin (h + 1) → ℕ} {col : ∀ i, X → Fin (K i)} {t : ℕ}
    {C : st.I → Fin (K i.castSucc) → Fin g}
    (hC : ∀ io io', io ≠ io' → ∀ u v, ∃ T : Finset (Fin _), #T = t ∧ ∀ k ∈ T, C io k = u ∧ C io' k = v)
    {p q : Split g → I₀ → Table X} {r : I₀ → Table X} (hp : ∀ j i₀, p j i₀ ∈ Bl (G i.castSucc))
    (hq : ∀ j i₀, q j i₀ ∈ Bl (G i.castSucc)) (hr : ∀ j i₀, p j i₀ * q j i₀ = r i₀)
    (φ : I₀ → (Fin h → Fin g) → Table X) :
    st.value r φ + (st.succ hY hG (fun io c => C io (col _ c)) E).value r φ +
      ∑ j, st.left (fun io c => C io (col _ c)) E j (p j) φ * st.right (fun io c => C io (col _ c)) E j (q j) φ ∈
        thin ∅ G col t := by
  -- Apply equation (18.1) to every term. The parts with distinct copies are the next stage, and cancel.
  rw [value_succ, value]
  simp only [fun io => prod_eq_expand (part := fun c => C io (col _ c)) (colour := (· i)) (φ := st.factor φ io) E,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_right_comm (∑ io, _), CharTwo.add_self_eq_zero, zero_add, sum_comm, ← sum_add_distrib]
  -- What remains are the matching terms of the merged products, so only cross terms are left.
  refine Submodule.sum_mem _ fun j _ => ?_
  have diag (io : st.I) (u v : Table X) : r (st.label io) * st.coeff io * (u * v) =
      p j (st.label io) * u * (q j (st.label io) * st.coeff io * v) := by
    rw [← hr j]
    ring
  rw [add_comm (∑ io, _), sum_congr rfl fun io _ => diag io _ _]
  refine sum_mul_sum_add_diag_mem fun io io' hne => ?_
  -- The two factors of a cross term are blind to parts u and v of different partitions, which share t columns.
  obtain ⟨u, hu⟩ := E.compl_nonempty j
  obtain ⟨v, hv⟩ := E.nonempty j
  obtain ⟨T, hT, hC⟩ := hC io io' hne u v
  have sub : columns (G i.castSucc) (col _) T ⊆ G i.castSucc := filter_subset _ _
  refine mem_thin i.castSucc hT (Bl.mul (Bl.mul (Bl.mono (hp j _) sub) (expand_mem_Bl_part sub fun c hc => ?_))
    (Bl.mul (Bl.mono (Bl.mul (hq j _) (st.coeff_high _ _ le_rfl)) sub) (expand_mem_Bl_part sub fun c hc => ?_)))
  · simpa only [(hC _ (mem_filter.1 hc).2).1] using mem_compl.1 hu
  · simpa only [(hC _ (mem_filter.1 hc).2).2] using notMem_compl.2 hv

end Stage

end Pke.Keys.Node
