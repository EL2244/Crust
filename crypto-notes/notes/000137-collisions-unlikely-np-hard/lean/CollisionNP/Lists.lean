import CollisionNP.Samplers

/-!
# Ninety-nine heads are evidence of a tail (Lemma 9.2)

Merlin can prove that the level of a point is at least `k`, but not that it is at most `k`. To claim the latter, he puts the
point in a list of `t` entries and proves that all the others are *heads*: they lie above level `k`, or are dummies. If the
point is not a head, the list is good: it can be presented in one way only, and that way is honest. If every entry is a head,
the list is bad. A good list has its tail in any of `t` places, so when the good lists get the right weight, the bad ones
get only about `1 / t`.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-! ## Counting lists -/

section Counting

variable {U : Type} [Fintype U] [DecidableEq U] {S : Finset U} {x y : U} {t : ℕ} {u : Fin t → U}

/-- The lists that have `x` in one place and members of `S` in all the others. -/
def listsAround (S : Finset U) (x : U) (t : ℕ) : Finset (Fin t → U) := {u | ∃ i, u i = x ∧ ∀ j, j ≠ i → u j ∈ S}

theorem mem_listsAround : u ∈ listsAround S x t ↔ ∃ i, u i = x ∧ ∀ j, j ≠ i → u j ∈ S := by simp [listsAround]

/-- An entry that has no proof must be the one that Merlin presents. -/
theorem eq_of_mem_listsAround (hx : u ∈ listsAround S x t) (hy : u ∈ listsAround S y t) (tail : x ∉ S) : x = y := by
  obtain ⟨i, rfl, -⟩ := mem_listsAround.1 hx
  obtain ⟨j, rfl, others⟩ := mem_listsAround.1 hy
  exact congrArg u (not_not.1 fun ne => tail (others i ne))

/-- A tail can stand in any of `t` places. -/
theorem card_listsAround (tail : x ∉ S) : #(listsAround S x t) = t * #S ^ (t - 1) := by
  let place (i : Fin t) : Finset (Fin t → U) := Fintype.piFinset fun j => if j = i then {x} else S
  have mem_place (i u) : u ∈ place i ↔ u i = x ∧ ∀ j, j ≠ i → u j ∈ S := by
    refine Fintype.mem_piFinset.trans ⟨fun h => ⟨by simpa using h i, fun j ne => by simpa [ne] using h j⟩, fun h j => ?_⟩
    split_ifs with same
    exacts [mem_singleton.2 (same ▸ h.1), h.2 j same]
  have card_place (i) : #(place i) = #S ^ (t - 1) := by
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i),
      prod_congr rfl fun j hj => congrArg card (ite_eq_right (ne_of_mem_erase hj))]
    simp
  rw [show listsAround S x t = univ.biUnion place by ext u; simp [mem_listsAround, mem_place], card_biUnion]
  · simp [card_place]
  · exact fun i _ j _ ne => disjoint_left.2 fun u hi hj => tail (((mem_place i u).1 hi).1 ▸ ((mem_place j u).1 hj).2 i ne)

end Counting

/-! ## The weight of a list -/

/-- The weight (9.1) of a list of length `t`, when there are `N` points and Merlin has proved that the share above the level
is at most `τ`. -/
def listWeight (N t : ℕ) (τ : ℚ) : ℚ := 1 / (t * (1 + τ) ^ (t - 1) * (N : ℚ) ^ t)

section Weight

variable {N t : ℕ} {τ τ' : ℚ}

theorem listWeight_nonneg (h : 0 ≤ τ) : 0 ≤ listWeight N t τ := by unfold listWeight; positivity

/-- Overstating the share only lowers the weight. -/
theorem listWeight_le (hN : 0 < N) (ht : 0 < t) (h : 0 ≤ τ) (le : τ ≤ τ') : listWeight N t τ' ≤ listWeight N t τ := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  gcongr

/-- If the true share is `s`, then there are `(1 + s) N` heads. This is the weight of all the lists around one tail. -/
theorem total_listWeight (hN : 0 < N) (ht : 0 < t) (h : 0 ≤ τ) (s : ℝ) :
    t * ((1 + s) * N) ^ (t - 1) * listWeight N t τ = ((1 + s) / (1 + τ)) ^ (t - 1) / N := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one.2 ht
  have : (0 : ℝ) ≤ τ := by exact_mod_cast h
  simp only [listWeight, Nat.add_sub_cancel, mul_pow, div_pow]
  push_cast
  field_simp
  ring

/-- A share that is overstated by `γ` costs the good lists at most a fraction `t γ` of their weight. -/
theorem ratio_pow_bounds {s τ γ : ℝ} (nonneg : 0 ≤ s) (le : s ≤ τ) (near : τ ≤ s + γ) (t : ℕ) :
    1 - t * γ ≤ ((1 + s) / (1 + τ)) ^ (t - 1) ∧ ((1 + s) / (1 + τ)) ^ (t - 1) ≤ 1 := by
  have pos : 0 < 1 + τ := by linarith
  have zero : 0 ≤ (1 + s) / (1 + τ) := by positivity
  have one : (1 + s) / (1 + τ) ≤ 1 := (div_le_one pos).2 (by linarith)
  have close : 1 - γ ≤ (1 + s) / (1 + τ) :=
    (le_div_iff₀ pos).2 (by linarith [mul_nonneg (show 0 ≤ γ by linarith) (nonneg.trans le)])
  refine ⟨le_trans ?_ (pow_le_pow_of_le_one zero one (Nat.sub_le t 1)), pow_le_one₀ zero one⟩
  have bernoulli := one_add_mul_le_pow (a := (1 + s) / (1 + τ) - 1) (by linarith) t
  rw [add_sub_cancel] at bernoulli
  linarith [mul_le_mul_of_nonneg_left close (Nat.cast_nonneg (α := ℝ) t)]

end Weight

/-! ## The sampler -/

/-- A token is a level and a list. The entry `(false, z)` stands for the point `z`, and `(true, z)` is a dummy. -/
abbrev ListToken (Ω : Type) (L t : ℕ) : Type := Fin (L + 1) × (Fin t → Bool × Ω)

section Sampler

variable {Ω : Type} [Fintype Ω] {L t : ℕ} (K : Ω → Fin (L + 1))

/-- The paper's `S_k`: the points above level `k`, and the dummies, which keep this set from being small. -/
def heads (k : Fin (L + 1)) : Finset (Bool × Ω) := {u | u.1 = true ∨ k < K u.2}

theorem notMem_heads (z : Ω) : (false, z) ∉ heads K (K z) := by simp [heads]

/-- The paper's `τ_k`: the share of the points that lie above level `k`. -/
abbrev shareAbove [Nonempty Ω] (k : Fin (L + 1)) : ℝ := (unif Ω).pr (k < K ·)

theorem card_heads [Nonempty Ω] (k : Fin (L + 1)) : #(heads K k) = (1 + shareAbove K k) * Fintype.card Ω := by
  rw [add_mul, shareAbove, pr_unif, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), heads, card_filter,
    Fintype.sum_prod_type]
  simp

variable [DecidableEq Ω]

/-- What Merlin proves in order to present the list `a` as the point `b.1` of level `b.2`. These are all lower bounds on
levels. -/
def Presents (a : ListToken Ω L t) (b : Ω × Fin (L + 1)) : Prop :=
  b.2 = a.1 ∧ a.1 ≤ K b.1 ∧ a.2 ∈ listsAround (heads K a.1) (false, b.1) t

/-- The good lists, with their answers: those around a point, at its true level. -/
def goodLists (t : ℕ) : Finset (ListToken Ω L t × Ω × Fin (L + 1)) :=
  univ.biUnion fun z => (listsAround (heads K (K z)) (false, z) t).image fun u => ((K z, u), z, K z)

/-- The bad lists: those in which every entry is a head. -/
def badLists (t : ℕ) : Finset (ListToken Ω L t) := {a | a.2 ∈ Fintype.piFinset fun _ => heads K a.1}

variable {K}

theorem mem_goodLists {x : ListToken Ω L t × Ω × Fin (L + 1)} :
    x ∈ goodLists K t ↔ ∃ z, ∃ u ∈ listsAround (heads K (K z)) (false, z) t, ((K z, u), z, K z) = x := by
  simp only [goodLists, mem_biUnion, mem_univ, true_and, mem_image]

/-- Merlin can understate a level only with a list of all heads. -/
theorem Presents.good_or_bad {a : ListToken Ω L t} {b : Ω × Fin (L + 1)} (h : Presents K a b) :
    (a, b) ∈ goodLists K t ∨ a ∈ badLists K t := by
  obtain ⟨k, u⟩ := a
  obtain ⟨z, k'⟩ := b
  obtain ⟨rfl : k' = k, le : k' ≤ K z, around⟩ := h
  obtain rfl | lt := le.eq_or_lt
  · exact .inl (mem_goodLists.2 ⟨z, u, around, rfl⟩)
  · obtain ⟨i, hi, others⟩ := mem_listsAround.1 around
    refine .inr (mem_filter.2 ⟨mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩)
    obtain rfl | ne := eq_or_ne j i
    exacts [hi ▸ mem_filter.2 ⟨mem_univ _, .inr lt⟩, others j ne]

variable [Nonempty Ω] {τ : Fin (L + 1) → ℚ}

/-- The good lists give each point, with its true level, nearly its true probability. -/
theorem sum_goodLists (ht : 0 < t) (nonneg : ∀ k, 0 ≤ τ k) (φ : Ω × Fin (L + 1) → ℝ) :
    ∑ x ∈ goodLists K t, listWeight (Fintype.card Ω) t (τ x.1.1) * φ x.2 =
      (unif Ω).ex fun z => ((1 + shareAbove K (K z)) / (1 + τ (K z))) ^ (t - 1) * φ (z, K z) := by
  rw [goodLists, sum_biUnion, ex_unif, sum_div]
  · refine sum_congr rfl fun z _ => ?_
    rw [sum_image fun _ _ _ _ h => congrArg (·.1.2) h, mul_div_right_comm,
      ← total_listWeight Fintype.card_pos ht (nonneg _), ← card_heads]
    simp only [sum_const, card_listsAround (notMem_heads K z), nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  · refine fun z _ z' _ ne => disjoint_left.2 fun x hx hx' => ne ?_
    obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    obtain ⟨u', -, same⟩ := mem_image.1 hx'
    exact (congrArg (·.2.1) same).symm

/-- The bad lists of each level have total weight at most `2 / t`. -/
theorem sum_badLists (ht : 0 < t) (nonneg : ∀ k, 0 ≤ τ k) (above : ∀ k, shareAbove K k ≤ τ k) :
    ∑ a ∈ badLists K t, (listWeight (Fintype.card Ω) t (τ a.1) : ℝ) ≤ 2 * (L + 1) / t := by
  have points : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have level (k) : (#(heads K k) : ℝ) ^ t * listWeight (Fintype.card Ω) t (τ k) ≤ 2 / t := by
    have share : 0 ≤ shareAbove K k := Law.pr_nonneg _ _
    rw [le_div_iff₀ (Nat.cast_pos.2 ht), card_heads, ← pow_sub_one_mul ht.ne']
    calc _ = (1 + shareAbove K k) * (Fintype.card Ω *
          (t * ((1 + shareAbove K k) * Fintype.card Ω) ^ (t - 1) * listWeight (Fintype.card Ω) t (τ k))) := by ac_rfl
      _ = (1 + shareAbove K k) * ((1 + shareAbove K k) / (1 + τ k)) ^ (t - 1) := by
        rw [total_listWeight Fintype.card_pos ht (nonneg k), mul_div_cancel₀ _ points.ne']
      _ ≤ 1 + shareAbove K k := mul_le_of_le_one_right (by linarith)
        (ratio_pow_bounds share (above k) (add_sub_cancel _ _).ge t).2
      _ ≤ 2 := by linarith [show shareAbove K k ≤ 1 from Law.pr_le_one _ _]
  calc _ = ∑ k, (#(heads K k) : ℝ) ^ t * listWeight (Fintype.card Ω) t (τ k) := by
        rw [badLists, sum_filter, Fintype.sum_prod_type]
        simp [-Fintype.mem_piFinset, Fintype.card_piFinset]
    _ ≤ ∑ _k : Fin (L + 1), 2 / (t : ℝ) := sum_le_sum fun k _ => level k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **Lemma 9.2**, apart from the running time. If the shares are overstated by at most `ε / 2t`, then the lists are a
certified sampler for a uniform point with its exact level. -/
def listSampler {ε : ℝ} (ht : 0 < t) (long : 2 * (L + 1) ≤ ε * t) (nonneg : ∀ k, 0 ≤ τ k)
    (shares : ∀ k, shareAbove K k ≤ τ k ∧ τ k ≤ shareAbove K k + ε / (2 * t)) :
    Sampler (fun (a : ListToken Ω L t) b v => Presents K a b ∧ v ≤ listWeight (Fintype.card Ω) t (τ a.1))
      (law fun z => (z, K z)) ε :=
  have length : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have ratio (k) := ratio_pow_bounds (Law.pr_nonneg _ _) (shares k).1 (shares k).2 t
  { good := goodLists K t
    bad := badLists K t
    weight a := listWeight (Fintype.card Ω) t (τ a.1)
    weight_nonneg a := by exact_mod_cast listWeight_nonneg (nonneg a.1)
    complete x hx v le := by
      obtain ⟨z, u, hu, rfl⟩ := mem_goodLists.1 hx
      exact ⟨⟨rfl, le_rfl, hu⟩, by exact_mod_cast le⟩
    sound a b v h := ⟨by exact_mod_cast h.2, h.1.good_or_bad⟩
    unique x hx y hy same := by
      obtain ⟨z, u, hu, rfl⟩ := mem_goodLists.1 hx
      obtain ⟨z', u', hu', rfl⟩ := mem_goodLists.1 hy
      obtain ⟨level, rfl⟩ := Prod.mk.inj same
      obtain ⟨-, rfl⟩ := Prod.mk.inj (eq_of_mem_listsAround hu (level ▸ hu') (notMem_heads K z))
      rfl
    dominated φ pos := (sum_goodLists ht nonneg φ).trans_le
      ((unif Ω).ex_mono fun z => mul_le_of_le_one_left (pos _) (ratio (K z)).2)
    good_weight := by
      have total := sum_goodLists (K := K) ht nonneg fun _ => 1
      simp only [mul_one] at total
      have half : t * (ε / (2 * t)) = ε / 2 := by field_simp
      have : 0 ≤ ε := le_trans (by positivity) ((div_le_iff₀ length).2 long)
      exact total ▸ (unif Ω).const_le_ex fun z => by linarith [(ratio (K z)).1]
    bad_weight := (sum_badLists ht nonneg fun k => (shares k).1).trans ((div_le_iff₀ length).2 long) }

end Sampler

/-! ## Merlin's proofs -/

variable {α : Type} {e : α → Tree}

/-- To present a list, Merlin needs only lower bounds on levels. -/
theorem provable_presents {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)] {L t : α → ℕ}
    {K : ∀ a, Ω a → Fin (L a + 1)} {token : ∀ a, ListToken (Ω a) (L a) (t a)} {b : ∀ a, Ω a × Fin (L a + 1)}
    (hK : LowerCertified (ext e Ω) fun x => K x.1 x.2) (ht : PTime e t) (htoken : PTime e token) (hb : PTime e b) :
    Provable e fun a => Presents (K a) (token a) (b a) := by
  have level : Provable (ext (ext e Ω) fun _ => ℕ) fun x => x.2 ≤ (K x.1.1 x.1.2).val := hK
  refine Provable.congr (p := fun a => (b a).2 = (token a).1 ∧ (token a).1.val ≤ (K a (b a).1).val ∧
    ∃ i, (token a).2 i = (false, (b a).1) ∧
      ∀ j, j ≠ i → ((token a).2 j).1 = true ∨ (token a).1.val + 1 ≤ (K a ((token a).2 j).2).val) (by polytime) fun a => ?_
  simp only [Presents, mem_listsAround, heads, mem_filter, mem_univ, true_and]
  rfl

/-- To prove that a list has a large weight, Merlin proves an upper bound `m / G` on the share. -/
theorem provable_le_listWeight {N t G u : α → ℕ} {v : α → ℚ} (hu : UpperCertified e u) (hN : BTime e N) (ht : PTime e t)
    (hG : PTime e G) (hv : BTime e v) (points : ∀ a, 0 < N a) (length : ∀ a, 0 < t a) (small : ∀ a, u a ≤ 2 * G a) :
    Provable e fun a => v a ≤ listWeight (N a) (t a) (u a / G a) := by
  have share : Provable (ext e fun _ => ℕ) fun x => u x.1 ≤ x.2 := hu
  refine Provable.congr (p := fun a => ∃ m : Fin (2 * G a + 1), u a ≤ m.val ∧ v a ≤ listWeight (N a) (t a) (m.val / G a))
    (by polytime) fun a => ⟨fun h => ⟨⟨u a, Nat.lt_succ_of_le (small a)⟩, le_rfl, h⟩, fun ⟨m, le, h⟩ => h.trans ?_⟩
  exact listWeight_le (points a) (length a) (by positivity) (by gcongr)

/-- **Lemma 9.2.** Merlin can prove lower bounds on the level of each point, and upper bounds `u k / G` on the share of the
points above each level `k`. Then there is a certified sampler for a uniform point with its exact level. -/
theorem hasSampler_level {α : Type} {e : α → Tree} {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)]
    [∀ a, Nonempty (Ω a)] {L t G : α → ℕ} {ε : α → ℝ} {K : ∀ a, Ω a → Fin (L a + 1)} {u : ∀ a, Fin (L a + 1) → ℕ}
    (domain : Domain e Ω) (hL : PTime e L) (ht : PTime e t) (hG : PTime e G)
    (hK : LowerCertified (ext e Ω) fun x => K x.1 x.2)
    (hu : UpperCertified (ext e fun a => Fin (L a + 1)) fun x => u x.1 x.2)
    (pos : ∀ a, 0 < G a) (small : ∀ a, ε a ≤ 1) (long : ∀ a, 2 * (L a + 1) ≤ ε a * t a)
    (shares : ∀ a k, (unif (Ω a)).pr (k < K a ·) ≤ u a k / G a ∧
      u a k / G a ≤ (unif (Ω a)).pr (k < K a ·) + ε a / (2 * t a)) :
    HasSampler e (fun a => law fun z => (z, K a z)) ε := by
  obtain ⟨short, hΩ, card⟩ := domain
  have (a : α) : DecidableEq (Ω a) := Classical.decEq _
  have length (a) : 0 < t a := Nat.pos_of_ne_zero fun zero => (long a).not_gt <| by
    rw [zero, Nat.cast_zero, mul_zero]
    positivity
  have bounded (a k) : u a k ≤ 2 * G a := by
    have one : (1 : ℝ) ≤ t a := Nat.one_le_cast.2 (length a)
    have slack : ε a / (2 * t a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [small a])
    have : (u a k / G a : ℝ) ≤ 2 := by linarith [(shares a k).2, (unif (Ω a)).pr_le_one (k < K a ·)]
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.2 (pos a))).1 this
  refine .of_tokens (T := fun a => ListToken (Ω a) (L a) (t a)) _ (by ptime) (by ptime) (.and ?_ ?_) fun a _ =>
    listSampler (τ := fun k => u a k / G a) (length a) (long a) (fun _ => by positivity) fun k => by
      push_cast
      exact shares a k
  · exact provable_presents (hK.pull _ (ptree_ext.ext_map Ω)) ht.weaken PTime.var.fst PTime.var.snd.fst
  · exact provable_le_listWeight (hu.pull (fun x : Σ a, ListToken (Ω a) (L a) (t a) × _ => ⟨x.1, x.2.1.1⟩)
      (ptree_ext.node PTime.var.fst.fst)) card.weaken ht.weaken hG.weaken (.val PTime.var.snd.snd)
      (fun _ => Fintype.card_pos) (fun _ => length _) fun _ => bounded _ _

end CollisionNP
