import GraphIsomorphism.Configurations.Base.RandomDigraph
import GraphIsomorphism.Configurations.Homogeneity

/-!
# A color of 7-tuples is a random digraph

If all 6-tuples of distinct points look alike and the 7-tuples do not, then a color that at most half of the 7-tuples
have assigns a nearly regular digraph to each 5-tuple. This is Step 1 in the proof of Theorem 8.1.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset

variable {V C : Type} [Fintype V] [DecidableEq V] {w : ℕ} {χ : List V → C}

/-- `D` is a union of color classes over `u` (Definition 5.8). -/
def Definable (χ : List V → C) (u : List V) (D : Finset V) : Prop := ∀ a b, χ (a :: u) = χ (b :: u) → (a ∈ D ↔ b ∈ D)

variable (V) in
/-- The 5-tuples of distinct points. -/
def fives : Finset (List V) := {z ∈ tuples V 5 | z.Nodup}

theorem mem_fives {z : List V} : z ∈ fives V ↔ z.length = 5 ∧ z.Nodup := by simp [fives]

variable [DecidableEq C]

/-- There is an edge from `a` to `b` if they complete `z` to a tuple of color `c`. -/
def digraph (χ : List V → C) (c : C) (z : List V) (a b : V) : ℚ := if χ (b :: a :: z) = c then 1 else 0

omit [DecidableEq V] in
/-- **(Counting)** The number of out-neighbors in a definable set is determined by the color of a point. -/
theorem Definable.sum_digraph {u z : List V} {D : Finset V} {a a' : V} (hD : Definable χ u D) (hχ : IsCoherent w χ)
    (c : C) (e : χ (a :: (z ++ u)) = χ (a' :: (z ++ u))) (len : z.length + u.length + 2 ≤ w) :
    ∑ b ∈ D, digraph χ c z a b = ∑ b ∈ D, digraph χ c z a' b := by
  obtain ⟨σ, hσ⟩ := hχ.exists_perm e
  have zip : (z ++ u).zip (z ++ u) = z.zip z ++ u.zip u := List.zip_append rfl
  refine sum_equiv σ (fun b => hD _ _ (hχ.sub (hσ b) (by simp only [List.zip_cons_cons, zip]; entries))) fun b _ => ?_
  rw [digraph, digraph,
    show χ (b :: a :: z) = χ (σ b :: a' :: z) from hχ.sub (hσ b) (by simp only [List.zip_cons_cons, zip]; entries)]

/-- **(Symmetry)** Any six points span the same random digraph. -/
theorem digraph_symmetric (hχ : IsCoherent 11 χ) (alike : Homogeneous χ 6 univ) (c : C) (π : Perm V) (S : List V) (F)
    (len : S.length ≤ 6) (dep : DependsOnEdges S F) :
    ∑ z : {z // z ∈ fives V}, F (fun a b => digraph χ c z (π a) (π b)) =
      ∑ z : {z // z ∈ fives V}, F (digraph χ c z) := by
  rw [sum_coe_sort _ fun z => F fun a b => digraph χ c z (π a) (π b), sum_coe_sort _ fun z => F (digraph χ c z), fives,
    sum_filter, sum_filter]
  refine alike.sum_eq hχ le_rfl π S.toFinset (S.toFinset_card_le.trans len) (by simp) fun z z' hz hz' same => ?_
  refine if_congr (hχ.nodup_iff (same [] (by simp) (by simp)) (by omega)) (dep _ _ fun a ha b hb => ?_) rfl
  rw [digraph, digraph, show χ (π b :: π a :: z) = χ (b :: a :: z') from same [b, a] (by simp [ha, hb]) (by simp)]

/-- The digraphs of the color of a 7-tuple of distinct points are regular, apart from five isolated points. -/
theorem randomDigraph (hχ : IsCoherent 11 χ) (alike : Homogeneous χ 6 univ) {a₀ b₀ : V} {z₀ : List V}
    (hz₀ : z₀ ∈ fives V) (ha₀ : a₀ ∉ z₀) (hb₀ : b₀ ∉ a₀ :: z₀) {c : C} (hc : χ (b₀ :: a₀ :: z₀) = c)
    (sparse : 2 * ∑ b, digraph χ c z₀ a₀ b + 6 ≤ Fintype.card V) (many : 10 ≤ Fintype.card V) :
    RandomDigraph (fun z : {z // z ∈ fives V} => digraph χ c z) (∑ b, digraph χ c z₀ a₀ b) := by
  have len₀ := (mem_fives.1 hz₀).1
  have nonneg (z a b) : 0 ≤ digraph χ c z a b := by unfold digraph; split_ifs <;> norm_num
  -- A tuple with a repeated entry does not have the color `c`.
  have zero {z a b} (hz : z ∈ fives V) (repeats : a ∈ z ∨ b ∈ a :: z) : digraph χ c z a b = 0 := ite_eq_right fun e => by
    have := (mem_fives.1 hz).1
    have e := e.trans hc.symm
    have e' : χ (a :: z) = χ (a₀ :: z₀) := hχ.sub e
    exact repeats.elim (fun h => ha₀ ((hχ.mem_iff e').1 h)) fun h => hb₀ ((hχ.mem_iff e).1 h)
  -- All 6-tuples look alike, so the points outside `z` have one out-degree `ρ` and one in-degree `ρ'`.
  have matched {z a a'} (hz : z ∈ fives V) (ha : a ∉ z) (ha' : a' ∉ z₀) :
      ∃ σ : Perm V, ∀ b, χ (b :: a :: z) = χ (σ b :: a' :: z₀) :=
    have := (mem_fives.1 hz).1
    hχ.exists_perm (alike (a :: z) (a' :: z₀) (List.nodup_cons.2 ⟨ha, (mem_fives.1 hz).2⟩)
      (List.nodup_cons.2 ⟨ha', (mem_fives.1 hz₀).2⟩) (by simp) (by simp) (by lengths) (by lengths))
  have outward {z} (hz : z ∈ fives V) (a) : ∑ b, digraph χ c z a b = if a ∈ z then 0 else ∑ b, digraph χ c z₀ a₀ b := by
    split_ifs with ha
    · exact sum_eq_zero fun b _ => zero hz (.inl ha)
    · obtain ⟨σ, hσ⟩ := matched hz ha ha₀
      exact Fintype.sum_equiv σ _ _ fun b => by rw [digraph, digraph, hσ]
  have inward {z} (hz : z ∈ fives V) (b) : ∑ a, digraph χ c z a b = if b ∈ z then 0 else ∑ a, digraph χ c z₀ a b₀ := by
    have := (mem_fives.1 hz).1
    split_ifs with hb
    · exact sum_eq_zero fun a _ => zero hz (.inr (.tail _ hb))
    · obtain ⟨σ, hσ⟩ := matched hz hb (List.not_mem_of_not_mem_cons hb₀)
      exact Fintype.sum_equiv σ _ _ fun a => by
        rw [digraph, digraph, show χ (b :: a :: z) = χ (b₀ :: σ a :: z₀) from hχ.sub (hσ a)]
  have one : 1 ≤ ∑ b, digraph χ c z₀ a₀ b :=
    le_trans (by rw [digraph, ite_eq_left hc]) (single_le_sum (fun b _ => nonneg z₀ a₀ b) (mem_univ b₀))
  generalize ∑ b, digraph χ c z₀ a₀ b = ρ, ∑ a, digraph χ c z₀ a b₀ = ρ' at *
  -- Counting the edges in two ways shows that the two degrees are equal.
  have total {z} (hz : z ∈ fives V) (r : ℚ) : ∑ a, (if a ∈ z then 0 else r) = (Fintype.card V - 5) * r := by
    have split (a) : (if a ∈ z then 0 else r) = r - if a ∈ z.toFinset then r else 0 := by
      by_cases h : a ∈ z <;> simp [h]
    simp only [split, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul,
      List.toFinset_card_of_nodup (mem_fives.1 hz).2, (mem_fives.1 hz).1]
    push_cast
    ring
  obtain rfl : ρ = ρ' := mul_left_cancel₀ (a := (Fintype.card V : ℚ) - 5) (ne_of_gt (by linarith)) <| by
    simp only [← total hz₀, ← outward hz₀, ← inward hz₀]
    exact sum_comm
  refine ⟨fun z a b => by unfold digraph; split_ifs <;> simp, fun z a => zero z.2 (.inr (.head _)),
    fun z a => (outward z.2 a).trans_le (by split_ifs <;> linarith),
    fun z b => (inward z.2 b).trans_le (by split_ifs <;> linarith), fun z => ?_, one, sparse,
    digraph_symmetric hχ alike c⟩
  simp only [outward z.2, total z.2]
  linarith [mul_le_mul_of_nonneg_right (show (10 : ℚ) ≤ Fintype.card V by exact_mod_cast many) (zero_le_one.trans one)]

/-- **Step 1.** Some color of 7-tuples gives digraphs of density at most one half. -/
theorem exists_randomDigraph (hχ : IsCoherent 11 χ) (alike : Homogeneous χ 6 univ) (differ : ¬Homogeneous χ 7 univ)
    (many : 10 ≤ Fintype.card V) :
    (fives V).Nonempty ∧ ∃ c ρ, RandomDigraph (fun z : {z // z ∈ fives V} => digraph χ c z) ρ := by
  obtain ⟨_ | ⟨_, _ | ⟨a, z⟩⟩, nodup, len⟩ := alike.exists_nodup differ <;> simp at len
  have nodup := (List.nodup_cons.1 nodup).2
  have hz : z ∈ fives V := mem_fives.2 ⟨len, (List.nodup_cons.1 nodup).2⟩
  obtain ⟨b, b', hb, hb', ne⟩ := alike.exists_ne hχ differ (by decide) nodup (by lengths)
  -- Of two different colors, one has at most half of the completions.
  have disjoint (x) : digraph χ (χ (b :: a :: z)) z a x + digraph χ (χ (b' :: a :: z)) z a x +
      (if x ∈ (a :: z).toFinset then 1 else 0) ≤ 1 := by
    have fresh {y} (e : χ (x :: a :: z) = χ (y :: a :: z)) : x ∈ a :: z ↔ y ∈ a :: z := hχ.mem_iff e
    simp only [digraph, List.mem_toFinset]
    split_ifs <;> first | (exfalso; grind) | norm_num
  have total := sum_le_sum (s := univ) fun x _ => disjoint x
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul, mul_one,
    List.toFinset_card_of_nodup nodup, List.length_cons, len] at total
  push_cast at total
  refine ⟨⟨z, hz⟩, ?_⟩
  by_cases sparse : 2 * ∑ x, digraph χ (χ (b :: a :: z)) z a x + 6 ≤ Fintype.card V
  · exact ⟨_, _, randomDigraph hχ alike hz (List.nodup_cons.1 nodup).1 hb rfl sparse many⟩
  · exact ⟨_, _, randomDigraph hχ alike hz (List.nodup_cons.1 nodup).1 hb' rfl (by linarith [not_le.1 sparse]) many⟩

end GraphIsomorphism
