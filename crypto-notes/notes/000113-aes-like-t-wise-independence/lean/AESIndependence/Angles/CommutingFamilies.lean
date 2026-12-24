import AESIndependence.Angles.Families

/-!
# Two commuting families

Take two families of subgroups, each of which commutes within itself, such as the vertical and the horizontal steps of
the rook's tour. If a member commutes with all but `d` members of the other family, and has cosine at most `e` with
those, then the two families have cosine at most `d e`, however large they are (Lemma 8.4(c)).

Let `f` be fixed by the second family and let `g` be its average over the first. By Lemma 8.4(a), the members of the
second family together move `g` by almost its whole length. But each of them moves `g` only by a small fraction of what
its neighbours have removed from `f`.
-/

noncomputable section
namespace AESIndependence
open Subgroup (normalizer)
open scoped RealInnerProductSpace
open Finset

variable {G E I J : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : I → Subgroup G} {Y : J → Subgroup G} {Z : Subgroup G} {e : ℝ}

/-- Every element of `X` commutes with every element of `Y`. -/
def Commutes (X Y : Subgroup G) : Prop := ∀ x ∈ X, ∀ y ∈ Y, Commute x y

theorem Commutes.symm {X Y : Subgroup G} (h : Commutes X Y) : Commutes Y X := fun y hy x hx => (h x hx y hy).symm

private theorem commutes_sup {s : Finset I} (h : ∀ u ∈ s, Commutes Z (X u)) : Commutes Z (s.sup X) := fun z hz _ hx =>
  Finset.sup_le (a := Subgroup.centralizer (Z : Set G)) (fun u hu x hx z hz => h u hu z hz x hx) hx z hz

variable [Finite G] [Fintype I] [Fintype J]

/-- Lemma 8.4(a) for two commuting families, when the matrix `w` of cosines has squared norm at most `m`. -/
private theorem far_from_fixed (ρ : OrthRep G E) {w : I → J → ℝ} {m : ℝ} {g : E}
    (hX : ∀ u u', u ≠ u' → Commutes (X u) (X u')) (hY : ∀ v v', v ≠ v' → Commutes (Y v) (Y v'))
    (pairs : ∀ u v, CosLE (X u ⊔ Y v) (X u) (Y v) (w u v))
    (norm : ∀ y : J → ℝ, ∑ u, (∑ v, w u v * y v) ^ 2 ≤ m * ∑ v, y v ^ 2)
    (fixed : ρ.Fixed (⨆ u, X u) g) (h0 : ρ.avg ((⨆ u, X u) ⊔ ⨆ v, Y v) g = 0) :
    (1 - m) * ‖g‖ ^ 2 ≤ ∑ v, ‖g - ρ.avg (Y v) g‖ ^ 2 := by
  obtain ⟨y, -, short, large⟩ := ρ.exists_lengths (X := Sum.elim X Y) (g := g)
    (e := Sum.elim (fun u => Sum.elim (fun _ => 0) (w u)) fun v => Sum.elim (w · v) fun _ => 0)
    (by
      rintro (u | v) (u' | v') ne
      exacts [.of_commute (hX u u' (by simpa using ne)), pairs u v', (pairs u' v).swap,
        .of_commute (hY v v' (by simpa using ne))])
    (by rintro (u | v) <;> exact le_rfl)
    (by rwa [iSup_sum])
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, (OrthRep.fixed_iSup.1 fixed _).avg_eq, sub_self,
    norm_zero, mul_zero, zero_mul, sum_const_zero, zero_add, add_zero] at short large
  refine mul_le_sum_sq (sq_nonneg _) ?_ large
  have cross : ∑ u, ∑ v, w u v * (y (.inl u) * y (.inr v)) + ∑ u, ∑ v, w u v * (y (.inr v) * y (.inl u)) ≤
      ∑ u, y (.inl u) ^ 2 + ∑ u, (∑ v, w u v * y (.inr v)) ^ 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    simp only [mul_comm (y (.inl u)), ← mul_assoc, ← sum_mul]
    linarith [sq_nonneg (y (.inl u) - ∑ v, w u v * y (.inr v))]
  rw [sum_comm (f := fun u v => w u v * (y (.inr v) * y (.inl u)))] at cross
  linarith [norm fun v => y (.inr v)]

/-- Lemma 8.4(b) for a commuting family: the squared cosines add up. -/
private theorem cosLE_star (hX : ∀ u u', u ≠ u' → Commutes (X u) (X u')) (pairs : ∀ u, CosLE (X u ⊔ Z) (X u) Z e) :
    CosLE ((⨆ u, X u) ⊔ Z) (⨆ u, X u) Z √(Fintype.card I * e ^ 2) := by
  refine .of_sq_norm_avg_le le_sup_left le_sup_right (Real.sqrt_nonneg _) fun ρ g fixed h0 => ?_
  have far := far_from_fixed ρ (Y := fun _ : Unit => Z) (w := fun _ _ => e) (m := Fintype.card I * e ^ 2) hX
    (fun _ _ h => absurd rfl h) (fun u _ => pairs u) (fun y => by simp [mul_pow, mul_assoc]) fixed (by rwa [iSup_const])
  rw [Fintype.sum_unique, (ρ.isProjection Z).sq_norm_sub] at far
  rw [Real.sq_sqrt (by positivity)]
  linarith

variable {adj : I → J → Prop} [∀ u v, Decidable (adj u v)] {d : ℕ}

omit [Fintype I] in
/-- For each `v`, take the part of `f` that only the neighbours of `v` remove. These parts overlap at most `d` times. -/
private theorem sum_removed_le (ρ : OrthRep G E) (hX : ∀ u u', u ≠ u' → Commutes (X u) (X u'))
    (degree : ∀ u, #{v | adj u v} ≤ d) (s : Finset I) (f : E) :
    ∑ v, (‖ρ.avg ({u ∈ s | ¬adj u v}.sup X) f‖ ^ 2 - ‖ρ.avg (s.sup X) f‖ ^ 2) ≤
      d * (‖f‖ ^ 2 - ‖ρ.avg (s.sup X) f‖ ^ 2) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert u s hu ih =>
    have normal (t : Finset I) (ht : t ⊆ s) : X u ≤ normalizer (t.sup X : Subgroup G) :=
      le_normalizer_of_commute (commutes_sup fun u' h => hX u u' fun eq => hu (eq ▸ ht h)).symm
    have first (t : Finset I) (ht : t ⊆ s) : ρ.avg ((insert u t).sup X) f = ρ.avg (t.sup X) (ρ.avg (X u) f) := by
      rw [sup_insert, sup_comm (X u), ρ.avg_sup (normal t ht)]
    have P := ρ.isProjection (X u)
    have term (v : J) : ‖ρ.avg ({u' ∈ insert u s | ¬adj u' v}.sup X) f‖ ^ 2 ≤
        ‖ρ.avg ({u' ∈ s | ¬adj u' v}.sup X) (ρ.avg (X u) f)‖ ^ 2 + if adj u v then ‖f - ρ.avg (X u) f‖ ^ 2 else 0 := by
      by_cases h : adj u v
      · have shorter := (ρ.isProjection ({u' ∈ s | ¬adj u' v}.sup X)).sq_norm_le (f - ρ.avg (X u) f)
        rw [map_sub, ρ.avg_comm (normal _ (filter_subset _ s)), P.sq_norm_sub] at shorter
        rw [filter_insert, ite_eq_right (not_not.2 h), ite_eq_left h, ρ.avg_comm (normal _ (filter_subset _ s))]
        linarith
      · rw [filter_insert, ite_eq_left h, ite_eq_right h, first _ (filter_subset _ s), add_zero]
    have total := sum_le_sum fun v (_ : v ∈ univ) => term v
    have rest := ih (ρ.avg (X u) f)
    have few := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.2 (degree u)) (sq_nonneg ‖f - ρ.avg (X u) f‖)
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at total
    rw [P.sq_norm_sub] at total few
    rw [first s subset_rfl]
    rw [sum_sub_distrib] at rest ⊢
    linarith

/-- A graph with degrees at most `d` has norm at most `d`. -/
private theorem sum_sq_neighbours_le (left : ∀ u, #{v | adj u v} ≤ d) (right : ∀ v, #{u | adj u v} ≤ d) (y : J → ℝ) :
    ∑ u, (∑ v with adj u v, y v) ^ 2 ≤ d * (d * ∑ v, y v ^ 2) :=
  calc ∑ u, (∑ v with adj u v, y v) ^ 2
      ≤ ∑ u, d * ∑ v with adj u v, y v ^ 2 := sum_le_sum fun u _ => sq_sum_le_card_mul_sum_sq.trans <|
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (left u)) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = d * ∑ v, ∑ u with adj u v, y v ^ 2 := by simp only [← mul_sum, sum_filter]; rw [sum_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ d.cast_nonneg
      simp only [sum_const, nsmul_eq_mul, mul_sum]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (right v)) (sq_nonneg _)

/-- **Lemma 8.4(c).** -/
theorem CosLE.of_commuting_families (he : 0 ≤ e) (hX : ∀ u u', u ≠ u' → Commutes (X u) (X u'))
    (hY : ∀ v v', v ≠ v' → Commutes (Y v) (Y v')) (far : ∀ u v, ¬adj u v → Commutes (X u) (Y v))
    (near : ∀ u v, adj u v → CosLE (X u ⊔ Y v) (X u) (Y v) e)
    (left : ∀ u, #{v | adj u v} ≤ d) (right : ∀ v, #{u | adj u v} ≤ d) :
    CosLE ((⨆ u, X u) ⊔ ⨆ v, Y v) (⨆ u, X u) (⨆ v, Y v) (d * e) := by
  classical
  refine CosLE.symm <| .of_sq_norm_avg_le le_sup_right le_sup_left (by positivity) fun ρ f fixed h0 => ?_
  have all : univ.sup X = ⨆ u, X u := sup_univ_eq_iSup X
  have moved := far_from_fixed ρ (w := fun u v => if adj u v then e else 0) (m := (d * e) ^ 2) hX hY
    (fun u v => by split_ifs with h; exacts [near u v h, .of_commute (far u v h)])
    (fun y => by
      have := sum_sq_neighbours_le left right fun v => e * y v
      simp only [sum_filter] at this
      simp only [mul_pow, ← mul_sum] at this
      simp only [ite_mul, zero_mul]
      linarith)
    (ρ.fixed_avg _ f) (by rwa [ρ.avg_avg_of_ge le_sup_left])
  have little (v : J) : ‖ρ.avg (⨆ u, X u) f - ρ.avg (Y v) (ρ.avg (⨆ u, X u) f)‖ ^ 2 ≤
      d * e ^ 2 * (‖ρ.avg ((univ.filter (¬adj · v)).sup X) f‖ ^ 2 - ‖ρ.avg (⨆ u, X u) f‖ ^ 2) := by
    -- Average first over the members that commute with `Y v`, and then over its neighbours.
    set distant := (univ.filter (¬adj · v)).sup X
    have star := cosLE_star (X := fun u : {u // adj u v} => X u) (fun u u' h => hX u u' (Subtype.coe_injective.ne h))
      fun u => near u v u.2
    rw [Fintype.card_subtype, show ⨆ u : {u // adj u v}, X u = (univ.filter (adj · v)).sup X from
      eq_of_forall_ge_iff fun U => by simp] at star
    have steps : ρ.avg ((univ.filter (adj · v)).sup X) (ρ.avg distant f) = ρ.avg (⨆ u, X u) f := by
      rw [← ρ.avg_sup, ← sup_union, filter_union_filter_not_eq, all]
      exact le_normalizer_of_commute <| commutes_sup fun u hu => .symm <| commutes_sup fun u' hu' =>
        hX u u' fun eq => (mem_filter.1 hu).2 (eq ▸ (mem_filter.1 hu').2)
    have still : ρ.Fixed (Y v) (ρ.avg distant f) := (OrthRep.fixed_iSup.1 fixed v).avg <|
      le_normalizer_of_commute (commutes_sup fun u hu => (far u v (mem_filter.1 hu).2).symm).symm
    rw [← steps, ← (ρ.isProjection _).sq_norm_sub]
    refine (pow_le_pow_left₀ (norm_nonneg _) (star.symm.norm_avg_sub_le ρ still) 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (right v)) (sq_nonneg e)) (sq_nonneg _)
  have total := sum_le_sum fun v (_ : v ∈ univ) => little v
  have overlap := mul_le_mul_of_nonneg_left (sum_removed_le ρ hX left univ f) (by positivity : 0 ≤ d * e ^ 2)
  rw [← mul_sum] at total
  rw [all] at overlap
  linarith

end AESIndependence
