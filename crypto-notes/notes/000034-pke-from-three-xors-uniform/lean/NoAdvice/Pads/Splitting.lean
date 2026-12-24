import NoAdvice.Pads.Stages
import NoAdvice.Pads.FewerFactors
import ThreeXors.AnyPredicate.NoisyParities.ProductsModuloSubspace

/-! # Splitting at a prescribed cut

An array of sums of blind products becomes a short sum of products P(α) Q(β), plus a remainder. The windows of the blind
products must move with the point in a suitable way (`Opens`). They are fixed first, and then serve every array and
every cut. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.Keys.Node Pke.BiasedNoise.Node Pke.LocalGenerators.Nd Unif Finset Function

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {A : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)]
  {Y : ∀ a, Finset (Fin (n a))} {T T' : ∀ a, (A a × A a) × V (n a) → F2}

section Splits
variable {J J' : Type} [Coded J] [Fintype J] [Coded J'] [Fintype J'] {M M' : ∀ a, Submodule F2 (Table (Fin (n a)))}

/-- Modulo M, the array T is a sum of computed products. Within Y, the factor `P j` reads only `S j`, and `Q j` only the
rest. -/
def Splits (e : α → Unif.Tree) (Y : ∀ a, Finset (Fin (n a))) (S : ∀ a, J → Finset (Fin (n a)))
    (M : ∀ a, Submodule F2 (Table (Fin (n a)))) (T : ∀ a, (A a × A a) × V (n a) → F2) : Prop :=
  ∃ P Q : ∀ a, J → A a → Table (Fin (n a)), PTime e P ∧ PTime e Q ∧ (∀ a j x, P a j x ∈ Bl (Y a \ S a j)) ∧
    (∀ a j y, Q a j y ∈ Bl (Y a ∩ S a j)) ∧ ∀ a x y, (fun z => T a ((x, y), z)) + ∑ j, P a j x * Q a j y ∈ M a

theorem Splits.mono {S : ∀ a, J → Finset (Fin (n a))} (h : Splits e Y S M T) (le : ∀ a, M a ≤ M' a) :
    Splits e Y S M' T :=
  let ⟨P, Q, hP, hQ, left, right, rest⟩ := h
  ⟨P, Q, hP, hQ, left, right, fun a x y => le a (rest a x y)⟩

theorem Splits.of_remainder {S : ∀ a, J → Finset (Fin (n a))} (h : Splits e Y S M T)
    (near : ∀ a r, (fun z => T' a (r, z) + T a (r, z)) ∈ M a) : Splits e Y S M T' := by
  obtain ⟨P, Q, hP, hQ, left, right, rest⟩ := h
  refine ⟨P, Q, hP, hQ, left, right, fun a x y => ?_⟩
  convert add_mem (near a (x, y)) (rest a x y) using 1
  have cancel : ∀ p q s : F2, p + s = p + q + (q + s) := by decide
  exact funext fun z => cancel ..

theorem Splits.add {S : ∀ a, J ⊕ J' → Finset (Fin (n a))} (h : Splits e Y (fun a j => S a (.inl j)) M T)
    (h' : Splits e Y (fun a j => S a (.inr j)) M T') : Splits e Y S M fun a p => T a p + T' a p := by
  obtain ⟨P, Q, hP, hQ, left, right, rest⟩ := h
  obtain ⟨P', Q', hP', hQ', left', right', rest'⟩ := h'
  refine ⟨fun a => Sum.elim (P a) (P' a), fun a => Sum.elim (Q a) (Q' a), hP.sumElimTable hP', hQ.sumElimTable hQ',
    fun a => Sum.rec (left a) (left' a), fun a => Sum.rec (right a) (right' a), fun a x y => ?_⟩
  convert add_mem (rest a x y) (rest' a x y) using 1
  rw [Fintype.sum_sum_type, add_add_add_comm]
  rfl

end Splits

variable {g h : ℕ} [NeZero g] {G : ∀ a, Fin (h + 1) → Finset (Fin (n a))} {t w : α → ℕ}

/-- Take g distinct copies of each of the first h levels. Then t columns of the last level lie in the window of every
player l, at all points that consist of that player's copies. -/
def Opens {n K : ℕ} (G : Fin (h + 1) → Finset (Fin n)) (col : Fin n → Fin K) (t : ℕ)
    (Z : (Fin h → Fin g) → V n → Finset (Fin n)) : Prop :=
  ∀ b : ∀ i : Fin h, Fin g → G i.castSucc → F2, (∀ i, Injective (b i)) → ∃ T, #T = t ∧
    ∀ l z, (∀ (i : Fin h) (c : G i.castSucc), z c = b i (l i) c) → columns (G (Fin.last h)) col T ⊆ Z l z

/-- **Lemma 10.2(a), the rule.** Such windows are computed. Each column has a map that reads the name of a player off
the point. -/
theorem HasPatterns.exists_opens (patterns : HasPatterns e n g) {K : α → ℕ} {col : ∀ a, Fin (n a) → Fin (K a)}
    {R : ∀ a, Finset (Fin (n a))} (two : 2 ≤ g) (levels : h ≤ 2) (hn : LogSize e n) (hG : PTime e G) (ht : PTime e t)
    (hK : PTime e K) (hcol : PTime e col) (reads : ∀ a (i : Fin h), G a i.castSucc ⊆ R a) (small : ∀ a, K a ≤ n a)
    (long : ∀ a, 4 * g ^ ((g + 1) * h + 2) * (logCard (G a) g (w a) h + g + t a + 1) ≤ K a) :
    ∃ Z : ∀ a, (Fin h → Fin g) → V (n a) → Finset (Fin (n a)), PTime e Z ∧
      (∀ a, IsRule (R a) (G a (Fin.last h)) (Z a)) ∧ ∀ a, Opens (G a) (col a) (t a) (Z a) := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne g)
  have ⟨_, _, _, _⟩ := hn
  have le (a) : ∑ i : Fin h, #(G a i.castSucc) ≤ logCard (G a) g (w a) h :=
    le_add_left (le_trans (by simp [sum_filter, Fin.sum_univ_castSucc]) (Nat.le_mul_of_pos_left _ pos))
  obtain ⟨f, hf, shows⟩ := patterns.exists_maps (D := fun a => Σ i : Fin h, G a i.castSucc → F2)
    (w := fun a => ∑ i : Fin h, #(G a i.castSucc) + 1) (Fin h × Fin g) (by simpa using Nat.mul_le_mul_right g levels) hn
    (.sigma (.const _) ((hn.pull _ ptree_ext).words (by ptime))) (by ptime) ht hK (fun a => by
      rw [Fintype.card_sigma, pow_succ']
      refine (sum_le_sum (g := fun _ => 2 ^ ∑ i : Fin h, #(G a i.castSucc)) fun i _ => ?_).trans
        (by simpa using Nat.mul_le_mul_right (2 ^ ∑ i : Fin h, #(G a i.castSucc)) levels)
      simpa using Nat.pow_le_pow_right two_pos
        (single_le_sum (f := fun i : Fin h => #(G a i.castSucc)) (fun _ _ => Nat.zero_le _) (mem_univ i)))
    (fun a => by
      have := (Nat.le_mul_of_pos_left _ (by positivity)).trans (long a)
      have := small a
      have := le a
      omega)
    fun a => by
      have := le a
      refine le_trans ?_ (long a)
      generalize sum : logCard (G a) g (w a) h + g + t a + 1 = M
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have factor : h * g + 1 ≤ 2 * g ^ (h + 2) := by
        have := Nat.mul_le_mul_right g levels
        have : 2 * g ≤ g ^ (h + 2) :=
          ((Nat.mul_le_mul_right g two).trans (sq g).ge).trans (Nat.pow_le_pow_right pos (Nat.le_add_left ..))
        omega
      calc _ ≤ 2 * g ^ (h * g) * ((h * g + 1) * M) := Nat.mul_le_mul_left _ (by
              have := Nat.mul_le_mul_left (h * g) (show ∑ i : Fin h, #(G a i.castSucc) + 1 + g ≤ M by omega)
              rw [add_mul (h * g), one_mul]
              omega)
        _ ≤ 2 * g ^ (h * g) * (2 * g ^ (h + 2) * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ factor)
        _ = _ := by ring
  refine ⟨fun a l x => {y ∈ G a (Fin.last h) | ∀ i, f a (col a y) ⟨i, fun c => x c⟩ = l i}, by ptime,
    fun a => ⟨fun l x x' same => ?_, fun _ _ => filter_subset ..,
      fun x l l' ne => disjoint_filter.2 fun _ _ eq eq' => ne (funext fun i => (eq i).symm.trans (eq' i))⟩,
    fun a b distinct => ?_⟩
  · have (i : Fin h) : (fun c : G a i.castSucc => x c) = fun c : G a i.castSucc => x' c :=
      funext fun c => same c (reads a i c.2)
    simp only [this]
  · obtain ⟨T, size, values⟩ := shows a (fun ρ => ⟨ρ.1, b ρ.1 ρ.2⟩) (fun ⟨i, u⟩ ⟨i', u'⟩ same => by
      obtain rfl : i = i' := congrArg Sigma.fst same
      exact congrArg _ (distinct i (sigma_mk_injective same))) (·.2)
    refine ⟨T, size, fun l z copies y mem => mem_filter.2 ⟨(mem_filter.1 mem).1, fun i => ?_⟩⟩
    rw [funext (copies i)]
    exact values _ (mem_filter.1 mem).2 (i, l i)

/-- **Lemma 10.2(a), the factors.** An array of sums of products that are blind to such windows splits at any cuts. -/
theorem BlindSum.splits {Pl : Type} [Coded Pl] [Fintype Pl] {player : Pl → Fin h → Fin g} {N : α → ℕ}
    {Z : ∀ a, (Fin h → Fin g) → V (n a) → Finset (Fin (n a))}
    (hT : BlindSum e (fun a => Moving fun l => Z a (player l)) N T) (patterns : HasPatterns e n g)
    {K : α → Fin (h + 1) → ℕ} {col : ∀ a i, Fin (n a) → Fin (K a i)} {S : ∀ a, Index g h → Finset (Fin (n a))}
    (opens : ∀ a, Opens (G a) (col a (Fin.last h)) (t a) (Z a)) (hn : LogSize e n) (hA : Listed e A) (hY : PTime e Y)
    (hS : PTime e S) (hG : PTime e G) (hw : PTime e w) (ht : PTime e t) (hK : PTime e K) (hcol : PTime e col)
    (low : ∀ a i, Disjoint (Y a) (G a i)) (apart : ∀ a, Pairwise fun i i' => Disjoint (G a i) (G a i'))
    (few : ∀ a, Fintype.card (A a × A a) * N a * 2 ^ #(Y a) ≤ 2 ^ w a) (small : ∀ a i, K a i ≤ n a)
    (long : ∀ a (i : Fin (h + 1)), 4 * g ^ ((g + 1) * h + 2) * (logCard (G a) g (w a) i + g + t a + 1) ≤ K a i) :
    Splits e Y S (fun a => thin ∅ (G a) (col a) (t a)) T := by
  classical
  obtain ⟨I, f, -, hf, terms, blind, eq⟩ := hT.relabel (R' := fun a => Moving (Z a)) player fun _ _ _ _ => id
  have ⟨_, _, _, _⟩ := hn
  have := hf.listed
  have := hn.words hY
  -- There is one term for each table, each product and each value of the coordinates in Y.
  let φ (a) (i : (A a × A a) × I.T a × (Y a → F2)) (l : Fin h → Fin g) (z : V (n a)) : F2 :=
    f a i.2.1 l (i.1, updateFinset z (Y a) i.2.2)
  have count (a) : Fintype.card ((A a × A a) × I.T a × (Y a → F2)) ≤ 2 ^ w a := by
    rw [Fintype.card_prod, Fintype.card_prod (I.T a), ← mul_assoc]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (terms a)) (by simp)) (few a)
  have outside (a i) (c : Prop) [Decidable c] (W) (b : Y a → F2) : agree c W b ∈ Bl (G a i) :=
    agree_mem_Bl _ _ fun _ mem mem' => absurd mem (disjoint_left.1 (low a i) mem')
  obtain ⟨st, P, Q, -, hP, hQ, left, right, rest⟩ := exists_computed_stage (φ := φ) (t := t) (col := col)
    (p := fun a j x i => agree (i.1.1 = x) (S a j) i.2.2) (q := fun a j y i => agree (i.1.2 = y) (Y a \ S a j) i.2.2)
    (U := fun a j => Y a \ S a j) (U' := fun a j => Y a ∩ S a j) patterns hn hA hG hw ht hK hcol
    (by unfold φ; ptime [ptime_updateFinset]) (by unfold agree; ptime) (by unfold agree; ptime) low apart count small
    (fun a i => le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne g)) (Nat.le_add_left ..)))) (long a i.castSucc))
    (fun a i l z z' same =>
      congrArg (fun z => f a i.2.1 l (i.1, z)) (funext fun c => dite_congr rfl (fun _ => rfl) (same c)))
    (fun _ _ => sdiff_subset) (fun _ _ => inter_subset_left)
    (fun a _ _ _ => ⟨agree_mem_Bl _ _ fun _ mem _ => (mem_sdiff.1 mem).2, fun _ => outside _ _ _ _ _⟩)
    (fun a _ _ _ =>
      ⟨agree_mem_Bl _ _ fun _ mem _ => notMem_sdiff_of_mem_right (mem_inter.1 mem).2, fun _ => outside _ _ _ _ _⟩)
    (fun _ _ _ _ _ => agree_mul_agree ..) le_rfl
  refine ⟨P, Q, hP, hQ, left, right, fun a x y => ?_⟩
  -- The first stage is the array, and the last stage is a remainder.
  have first : ∑ i : (A a × A a) × I.T a × (Y a → F2), agree (i.1.1 = x ∧ i.1.2 = y) (Y a) i.2.2 *
      ∏ l, φ a i l = fun z => T a ((x, y), z) := by
    funext z
    have unique (b : Y a → F2) : (∀ c : Y a, z c = b c) ↔ b = fun c : Y a => z c := by simp [funext_iff, eq_comm]
    have same : updateFinset z (Y a) (fun c => z c) = z := by funext c; simp [updateFinset]
    simp only [agree, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, coe_mem, true_imp_iff, unique]
    simp [Fintype.sum_prod_type, ite_and, eq, φ, same]
  have last := (st a).value_last_mem (col := col a) (t := t a) (φ := φ a)
    (r := fun i => agree (i.1.1 = x ∧ i.1.2 = y) (Y a) i.2.2) (fun _ => outside _ _ _ _ _) fun b distinct =>
    (opens a b distinct).imp fun T ⟨size, sub⟩ => ⟨size, fun i l z z' copies same => blind a _ l _ _ ⟨rfl,
    fun c out => by
      have := same c fun mem => out (sub l _ (fun k c => by
        show updateFinset z (Y a) i.2.2 c = _
        rw [updateFinset, dite_eq_right (disjoint_right.1 (low a _) c.2), copies]) mem)
      simp only [updateFinset, this]⟩⟩
  have := add_mem (rest a x y) last
  rwa [Stage.value_zero, first, add_right_comm, add_add_cancel_right, filter_true_of_mem fun i _ => i.2,
    ← Fintype.sum_prod_type'] at this

end NoAdvice
