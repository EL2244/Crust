import CollisionMemory.Permutations.HybridStep
import CollisionMemory.Permutations.Pool

/-!
# Step 3: adding pairs to a permutation

A function with `p` pairs leaves `p` values unused. That is room for a pool of `O(p)` values, in which we form about `p/2` more
pairs. The first few pairs have no room to hide in, and we add them by the polynomial method.
-/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {Y : Type} [Fintype Y] [DecidableEq Y] {M T S p w : ℕ} {ζ : ℝ} {a : Multiset Y → ℝ}

/-- **Lemma 9.4(b).** One more pair changes little, since the acceptance probability has low degree in the number of pairs. -/
theorem add_one_pair (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S M a)
    (blind : IgnoresLabels a) (hp : p < M / 2) : |profile a (p + 1) (M - (p + 1)) - profile a p (M - p)| ≤ ζ := by
  obtain ⟨R, -, half⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := M / 2) (by rw [card_univ]; omega)
  have rest := card_add_card_compl R
  obtain ⟨partner⟩ : Nonempty (R ↪ (Rᶜ : Finset Y)) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; omega)
  -- A bit for each value in `R` says whether it is replaced by its partner.
  have bits : Accepts T S fun b : R → Bool => (fun p => profile a p (M - p)) #{j | b j} := by
    refine ((accepts.fix (n := #R) (by omega) Rᶜ.val (rest.trans card) R (Fintype.card_coe R)).substitute id
      fun j (b : Bool) => if b then (partner j).val else j.val).of_eq fun b => ?_
    obtain ⟨B, hB⟩ : ∃ B : Finset R, B = univ.filter fun j => b j = true := ⟨_, rfl⟩
    have sizes := card_add_card_compl B
    rw [Fintype.card_coe] at sizes
    have apart : Disjoint (Bᶜ.map (Embedding.subtype _)) Rᶜ := disjoint_left.2 fun y hy out => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hy
      exact mem_compl.1 out j.2
    have := blind.eq_profile (P := B.map (partner.trans (Embedding.subtype _))) (Q := disjUnion _ _ apart) fun y hy => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hy
      exact mem_disjUnion.2 (.inr (partner j).2)
    rw [card_disjUnion, card_map, card_map, show #Bᶜ + #Rᶜ = M - #B by omega] at this
    beta_reduce
    rw [← hB, bag_eq_add B, add_assoc]
    refine Eq.trans (congrArg₂ (fun x y => a (x + (y + Rᶜ.val))) ?_ ?_) this
    · exact Multiset.map_congr rfl fun j (hj : j ∈ B) => ite_eq_left (by simpa [hB] using hj)
    · exact Multiset.map_congr rfl fun j hj => ite_eq_right fun h => mem_compl.1 hj (hB ▸ mem_filter.2 ⟨mem_univ _, h⟩)
  obtain ⟨q, degree, values⟩ := exists_polynomial (d := fun p => profile a p (M - p)) bits.degreeIn
  rw [Fintype.card_coe, half] at values
  have bounded (r : ℕ) (hr : r ≤ M / 2) : q.eval (r : ℝ) ∈ Set.Icc 0 1 := by
    obtain ⟨B, -, size⟩ := exists_subset_card_eq (s := (univ : Finset R)) (n := r) (by rwa [card_univ, Fintype.card_coe, half])
    have ones : #{j | decide (j ∈ B)} = r := (congrArg Finset.card (Finset.ext fun j => by simp)).trans size
    rw [values r hr, ← ones]
    exact ⟨bits.nonneg _, bits.le_one _⟩
  have jump := Polynomial.ehlich_zeller_of_jump degree bounded hp (abs_nonneg _) le_rfl
  have before := bounded p hp.le
  have after := bounded (p + 1) hp
  rw [← Nat.cast_add_one] at jump
  have one : |q.eval ((p + 1 : ℕ) : ℝ) - q.eval (p : ℝ)| ≤ 1 :=
    abs_sub_le_of_nonneg_of_le after.1 after.2 before.1 before.2
  have n0 : (0 : ℝ) < (M / 2 : ℕ) := Nat.cast_pos.2 (by omega)
  have third : (M : ℝ) ≤ 3 * (M / 2 : ℕ) := by exact_mod_cast (by omega : M ≤ 3 * (M / 2))
  rw [← values p hp.le, ← values (p + 1) hp]
  rw [Nat.cast_mul, Nat.cast_ofNat] at jump
  refine le_of_mul_le_mul_right ?_ n0
  linarith [u.few_queries, mul_le_mul_of_nonneg_left one (sq_nonneg (T : ℝ)), mul_le_mul_of_nonneg_left third u.nonneg,
    sq_nonneg (T : ℝ)]

/-- Outside the pool `U`, let the values `Q` be taken, those in `P` twice. The single values, with a few unused ones, are the
fixed values among which the free positions hide. -/
theorem pool_of_room (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S M a)
    (blind : IgnoresLabels a) {U P Q : Finset Y} [Nonempty U] (size : #U = 5 * w) (sub : P ⊆ Q) (outside : Q ⊆ Uᶜ)
    (total : #P + #Q + 4 * w = M) (room : 2 * w + 2 ≤ #P) (few : 8 * #P ≤ M) :
    Pool (fun m : Multiset U => a (m.map Subtype.val + (P.val + Q.val))) w ζ := by
  refine ⟨(Fintype.card_coe U).trans size, u.nonneg, fun σ m => ?_, fun r hr m count C hC => ?_⟩
  · refine Eq.trans (congrArg a ?_) (blind (Equiv.Perm.ofSubtype σ) _)
    rw [Multiset.map_add _ _ (P.val + Q.val), Multiset.map_map, Multiset.map_map]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun y _ => (Equiv.Perm.ofSubtype_apply_coe σ y).symm)
      ((Multiset.map_congr rfl fun y hy => ?_).trans (Multiset.map_id _)).symm
    exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (mem_compl.1 (outside ((Multiset.mem_add.1 hy).elim (fun h => sub h) id)))
  have singles := card_sdiff_add_card_eq_card sub
  have available := card_sdiff_add_card_eq_card (sub.trans outside)
  have rest := card_add_card_compl U
  obtain ⟨R, lower, upper, hiding_places⟩ := exists_subsuperset_card_eq (sdiff_subset_sdiff outside (Subset.refl P))
    (n := #(Q \ P) + r + 2) (by omega) (by omega)
  let b (v : Multiset Y) : ℝ := a (v + (m.map Subtype.val + (P.val + P.val)))
  let effect (r : ℕ) (s : Finset Y) : ℝ :=
    pairEffect (unifOn C hC) (withFree (unif U) r fun v => a (s.val + (v.map Subtype.val + (P.val + P.val)))) m
  have exchange (r : ℕ) {s t : Finset Y} (hs : s ⊆ R) (ht : t ⊆ R) (card : #t = #s) : effect r t = effect r s := by
    refine congrArg (fun φ => pairEffect _ (withFree _ r φ) m) (funext fun v => blind.exchange card fun y hy => ?_)
    have : y ∉ R := fun mem => (Multiset.mem_add.1 hy).elim (fun h => by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h
      exact mem_compl.1 (mem_sdiff.1 (upper mem)).1 x.2) fun h => (mem_sdiff.1 (upper mem)).2 ((Multiset.mem_add.1 h).elim id id)
    exact ⟨fun h => this (hs h), fun h => this (ht h)⟩
  choose kept kept_sub kept_card using fun r : ℕ => exists_subset_card_eq (Nat.sub_le #R (r + 2))
  have same : IsEffectWithFree (Law.pure ()) (fun _ => b) (fun _ (y : R) => y.val) (Subtype.val : U → Y)
      ((unifOn C hC).map Subtype.val) fun r => effect r (kept r) := by
    intro s r total
    rw [Fintype.card_coe] at total
    refine Eq.trans ?_ (exchange r (kept_sub r) (t := s.map (Embedding.subtype _)) (fun y hy => by
      obtain ⟨x, -, rfl⟩ := mem_map.1 hy
      exact x.2) (by rw [card_map, kept_card]; omega))
    have term (y y' : U) : withFree ((unif U).map Subtype.val) r b (y.val ::ₘ y'.val ::ₘ s.val.map fun y : R => y.val) =
        withFree (unif U) r (fun v => a (s.val.map (fun y : R => y.val) + (v.map Subtype.val + (P.val + P.val))))
          (y ::ₘ y' ::ₘ m) := by
      rw [withFree_map]
      refine Law.ex_congr _ fun v => congrArg a ?_
      simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
      abel
    simp only [Law.ex_pure, pairEffect, Law.ex_map, term]
    rfl
  have bound := same.le u (Fintype.card_coe R) (by omega) (by omega) (by rw [Fintype.card_coe]; omega) (r := r)
    (fun _ => accepts.fix (by omega) _ (by simp only [Multiset.card_add, Multiset.card_map, card_val]; omega)) (by omega)
  rw [exchange r lower (kept_sub r) (by rw [kept_card]; omega)] at bound
  have regroup (v : Multiset Y) : v + (P.val + Q.val) = (Q \ P).val + (v + (P.val + P.val)) := by
    have : Q.val = (Q \ P).val + P.val :=
      congrArg val ((disjUnion_eq_union (Q \ P) P sdiff_disjoint).trans (sdiff_union_of_subset sub)).symm
    rw [this]
    abel
  simpa only [regroup] using bound

theorem add_pairs (u : Unnoticed M T S ζ) (card : Fintype.card Y = M) (accepts : AcceptsBag T S M a) (blind : IgnoresLabels a)
    (pos : 0 < w) (room : 2 * w + 2 ≤ p) (few : 8 * p ≤ M) :
    |profile a (p + w) (M - (p + w)) - profile a p (M - p)| ≤ ζ * Real.logb 2 M := by
  obtain ⟨U, -, size⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := 5 * w) (by rw [card_univ]; omega)
  have rest := card_add_card_compl U
  obtain ⟨P, Q, sub, outside, rfl, taken⟩ := exists_nested (s := Uᶜ) (p := p) (q := M - p - 4 * w) (by omega) (by omega)
  have : Nonempty U := Fintype.card_pos_iff.1 (by rw [Fintype.card_coe]; omega)
  have pool := pool_of_room u card accepts blind size sub outside (by omega) room few
  have together {t q : ℕ} (ht : t ≤ q) (total : t + q = 4 * w) :
      profile (fun m : Multiset U => a (m.map Subtype.val + (P.val + Q.val))) t q = profile a (#P + t) (M - (#P + t)) := by
    obtain ⟨P', Q', sub', -, rfl, rfl⟩ := exists_nested (s := (univ : Finset U)) ht (by rw [card_univ, Fintype.card_coe]; omega)
    have apart {s : Finset Y} (hs : s ⊆ Uᶜ) (s' : Finset U) : Disjoint s (s'.map (Embedding.subtype _)) :=
      disjoint_left.2 fun y hy mem => by
        obtain ⟨x, -, rfl⟩ := mem_map.1 mem
        exact mem_compl.1 (hs hy) x.2
    have whole := blind.eq_profile (P := disjUnion _ _ (apart (sub.trans outside) P')) (Q := disjUnion _ _ (apart outside Q'))
      fun y hy => mem_disjUnion.2 ((mem_disjUnion.1 hy).imp (fun h => sub h) fun h => map_subset_map.2 sub' h)
    rw [card_disjUnion, card_disjUnion, card_map, card_map, show #Q + #Q' = M - (#P + #P') by omega] at whole
    rw [← pool.blind.eq_profile sub', ← whole]
    refine congrArg a (show _ = P.val + P'.val.map Subtype.val + (Q.val + Q'.val.map Subtype.val) from ?_)
    rw [Multiset.map_add]
    abel
  have := pool.add_pairs (M := M) (by omega) (by omega)
  rwa [together (by omega) (by omega), together (by omega) (by omega)] at this

end CollisionMemory
