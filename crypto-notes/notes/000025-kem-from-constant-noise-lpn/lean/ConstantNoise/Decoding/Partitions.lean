import ConstantNoise.Decoding.Merging

/-!
# How often a partition is good

A partition says which row of the instance plays each role. It is good if the group and the guesses hold one hidden
row each, and null if one of them holds an even number. In the remaining cases one of them holds at least three.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Finset Equiv

/-! ## Uniform sets -/

section Subsets
variable {α : Type} [Fintype α] [DecidableEq α] {S T : Finset α} {w : ℕ}

/-- A uniform set of `w + 2` elements meets each of two disjoint sets once with at least this probability. -/
theorem le_pr_one_each (disjoint : Disjoint S T) (h : ((univ : Finset α).powersetCard (w + 2)).Nonempty) :
    (#S * #T * (#(S ∪ T)ᶜ).choose w / (Fintype.card α).choose (w + 2) : ℝ) ≤
      (unifOn _ h).pr fun u => #(u ∩ S) = 1 ∧ #(u ∩ T) = 1 := by
  rw [pr_unifOn, card_powersetCard, card_univ]
  gcongr
  norm_cast
  refine le_trans (b := #(S.powersetCard 1 ×ˢ T.powersetCard 1 ×ˢ (S ∪ T)ᶜ.powersetCard w)) ?_
    (card_le_card_of_surjOn (fun u => (u ∩ S, u ∩ T, u \ (S ∪ T))) ?_)
  · simp only [card_product, card_powersetCard, Nat.choose_one_right, mul_assoc, le_refl]
  rintro ⟨s, t, rest⟩ mem
  simp only [mem_coe, mem_product, mem_powersetCard, card_eq_one] at mem
  obtain ⟨⟨hs, a, rfl⟩, ⟨ht, b, rfl⟩, outside, size⟩ := mem
  rw [singleton_subset_iff] at hs ht
  have apart := Finset.disjoint_left.1 disjoint
  have out (c) (hc : c ∈ rest) : c ∉ S ∧ c ∉ T := by simpa using outside hc
  have inS : insert a (insert b rest) ∩ S = {a} := by ext; simp only [mem_inter, mem_insert, mem_singleton]; grind
  have inT : insert a (insert b rest) ∩ T = {b} := by ext; simp only [mem_inter, mem_insert, mem_singleton]; grind
  have others : insert a (insert b rest) \ (S ∪ T) = rest := by ext; simp only [mem_sdiff, mem_insert, mem_union]; grind
  refine ⟨insert a (insert b rest), ?_, by simp only [inS, inT, others]⟩
  have : #(insert a (insert b rest)) = w + 2 := by
    rw [card_insert_of_notMem (by simp only [mem_insert]; grind), card_insert_of_notMem (by grind), size]
  simp only [mem_coe, mem_filter, mem_powersetCard, subset_univ, this, inS, inT, card_singleton, and_self]

/-- A union bound for meeting one set at all and the other three times. -/
theorem pr_one_and_three_le (disjoint : Disjoint S T) (h : ((univ : Finset α).powersetCard w).Nonempty) :
    ((unifOn _ h).pr fun u => 1 ≤ #(u ∩ S) ∧ 3 ≤ #(u ∩ T)) ≤ #S * (#T ^ 3 / 6) * (w / Fintype.card α : ℝ) ^ 4 := by
  have each : ∀ p ∈ S ×ˢ T.powersetCard 3, (unifOn _ h).pr (insert p.1 p.2 ⊆ ·) ≤ (w / Fintype.card α : ℝ) ^ 4 := by
    intro p hp
    obtain ⟨ha, sub, size⟩ : p.1 ∈ S ∧ p.2 ⊆ T ∧ #p.2 = 3 := by simpa using hp
    have := pr_powersetCard_superset_le h (subset_univ (insert p.1 p.2))
    rwa [card_insert_of_notMem fun mem => Finset.disjoint_left.1 disjoint ha (sub mem), size] at this
  refine (Law.pr_mono _ fun u hu => ?_).trans ((Law.pr_exists_mem_le_card_mul _ _ each).trans ?_)
  · obtain ⟨a, ha⟩ := card_pos.1 hu.1
    obtain ⟨three, sub, size⟩ := le_card_iff_exists_subset_card.1 hu.2
    rw [mem_inter] at ha
    exact ⟨(a, three), mem_product.2 ⟨ha.2, mem_powersetCard.2 ⟨sub.trans inter_subset_right, size⟩⟩,
      insert_subset ha.1 (sub.trans inter_subset_left)⟩
  · rw [card_product, card_powersetCard, Nat.cast_mul]
    gcongr
    simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 3 #T

theorem le_choose_div_choose {m N : ℕ} (le : w + 2 ≤ N) :
    ((w + 2) * (w + 1) * (m + 1 - w : ℕ) ^ w / N ^ (w + 2) : ℝ) ≤ m.choose w / N.choose (w + 2) := by
  have pos : 0 < N := by omega
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (Nat.choose_pos le))]
  norm_cast
  calc _ ≤ (w + 2) * (w + 1) * m.descFactorial w * N.choose (w + 2) := by gcongr; exact Nat.pow_sub_le_descFactorial m w
    _ = m.choose w * N.descFactorial (w + 2) := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

end Subsets

/-! ## Partitions -/

variable {g J m w N : ℕ}

/-- The roles of the group, with the first row. -/
def groupRoles (g J m : ℕ) : Finset (Role g J m) := disjSum univ (disjSum univ ∅)

/-- The roles of the guesses. -/
def guessRoles (g J m : ℕ) : Finset (Role g J m) := disjSum ∅ (disjSum ∅ (disjSum univ ∅))

theorem card_groupRoles : #(groupRoles g J m) = g + 1 := by simp [groupRoles]

theorem card_guessRoles : #(guessRoles g J m) = J := by simp [guessRoles]

theorem disjoint_roles : Disjoint (groupRoles g J m) (guessRoles g J m) := by
  rw [Finset.disjoint_left]
  rintro (_ | _ | _) <;> simp [groupRoles, guessRoles]

/-- Whether a partition is null depends on the numbers of hidden rows in the group and among the guesses. -/
theorem parities_eq (u : Finset (Role g J m)) : mergedSet (indicator u) first = #(u ∩ groupRoles g J m) ∧
    ∑ j, mergedSet (indicator u) (guess j) = #(u ∩ guessRoles g J m) := by
  have count (S : Finset (Role g J m)) : (#(u ∩ S) : F2) = ∑ s ∈ S, indicator u s := by simp [indicator_apply, inter_comm]
  simp only [count, groupRoles, guessRoles, sum_disjSum]
  simp [add_comm]

/-- One hidden row in the group and one among the guesses leave `w` inner ones. -/
theorem good_of_one_each {u : Finset (Role g J m)} (size : #u = w + 2) (group : #(u ∩ groupRoles g J m) = 1)
    (guesses : #(u ∩ guessRoles g J m) = 1) : Good w (mergedSet (indicator u)) := by
  have one : mergedSet (indicator u) first = 1 := by rw [(parities_eq u).1, group, Nat.cast_one]
  have parts (u : Finset (Role g J m)) :
      #u = #u.toLeft + (#u.toRight.toLeft + (#u.toRight.toRight.toLeft + #u.toRight.toRight.toRight)) := by
    simp only [card_toLeft_add_card_toRight]
  have empty {α β : Type} : (∅ : Finset (α ⊕ β)).toLeft = ∅ ∧ (∅ : Finset (α ⊕ β)).toRight = ∅ := by
    constructor <;> ext <;> simp
  rw [parts] at size group guesses
  simp only [groupRoles, guessRoles, toLeft_inter, toRight_inter, toLeft_disjSum, toRight_disjSum, inter_univ, inter_empty,
    empty, card_empty] at group guesses
  obtain ⟨j, hj⟩ := card_eq_one.1 (show #u.toRight.toRight.toLeft = 1 by omega)
  let list := (u.toRight.toRight.toRight.equivFinOfCardEq (n := w) (by omega)).symm
  have inj : Function.Injective fun i => (list i).val := Subtype.val_injective.comp list.injective
  refine ⟨one, ⟨j, funext fun i => ?_⟩, _, inj, funext fun i => ?_⟩
  · have : .inr (guess i) ∈ u ↔ i = j := by simpa using Finset.ext_iff.1 hj i
    simp only [mergedSet_inr, indicator_apply, this, Pi.single_apply]
  · have : i ∈ univ.image (fun i => (list i).val) ↔ .inr (inner i) ∈ u := by
      rw [mem_image, list.symm.surjective.exists]
      simp
    simp only [marks_eq_indicator inj, mergedSet_inr, indicator_apply, this]

/-- A uniform partition. The numbering `e` only shows that there are as many roles as rows. -/
def randomPartition (e : Role g J m ≃ Fin N) : Law (Role g J m → Fin N) := law fun (π : Perm (Fin N)) s => π (e s)

theorem bijective_of_mem {e : Role g J m ≃ Fin N} {ρ} (h : ρ ∈ (randomPartition e).support) : ρ.Bijective := by
  obtain ⟨π, rfl⟩ := mem_support_law.1 h
  exact (e.trans π).bijective

/-- The roles of the hidden rows form a uniform set. -/
theorem pr_randomPartition (e : Role g J m ≃ Fin N) {x : Finset (Fin N)} (size : #x = w) :
    ∃ h : ((univ : Finset (Role g J m)).powersetCard w).Nonempty, ∀ event : (Role g J m → F2) → Prop,
      ((randomPartition e).pr fun ρ => event fun s => indicator x (ρ s)) = (unifOn _ h).pr fun u => event (indicator u) := by
  obtain rfl : #(x.image e.symm) = w := by rw [card_image_of_injective _ e.symm.injective, size]
  have nonempty : ((univ : Finset (Role g J m)).powersetCard #(x.image e.symm)).Nonempty := ⟨x.image e.symm, by simp⟩
  refine ⟨nonempty, fun event => ?_⟩
  rw [← law_perm_image, randomPartition, ← law_comp law_inv, ← law_equiv e.permCongr, pr_law, pr_law]
  refine Law.pr_congr _ fun π => iff_of_eq (congrArg event (funext fun s => ?_))
  simp only [indicator_apply]
  refine if_congr ?_ rfl rfl
  show e (π.symm (e.symm (e s))) ∈ x ↔ _
  simp [← π.eq_symm_apply, e.symm_apply_eq]

/-- **The probability of a good partition.** -/
theorem le_pr_good (e : Role g J m ≃ Fin N) {x : Finset (Fin N)} (size : #x = w + 2) :
    ((g + 1) * J * ((w + 2) * (w + 1) * (m + 1 - w : ℕ) ^ w / N ^ (w + 2)) : ℝ) ≤
      (randomPartition e).pr fun ρ => Good w (mergedSet fun s => indicator x (ρ s)) := by
  obtain ⟨h, same⟩ := pr_randomPartition e size
  have rest : #(groupRoles g J m ∪ guessRoles g J m)ᶜ = m := by
    rw [card_compl, card_union_of_disjoint disjoint_roles, card_groupRoles, card_guessRoles]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have count := le_pr_one_each disjoint_roles h
  rw [rest, card_groupRoles, card_guessRoles, Fintype.card_congr e, Fintype.card_fin, mul_div_assoc, Nat.cast_succ] at count
  rw [same fun x => Good w (mergedSet x)]
  refine (mul_le_mul_of_nonneg_left (le_choose_div_choose (by simpa [size] using card_le_univ x)) (by positivity)).trans
    (count.trans (Law.pr_mono_support _ fun u hu ones => good_of_one_each ?_ ones.1 ones.2))
  exact (mem_powersetCard.1 (support_unifOn _ h ▸ hu)).2

/-- **The probability of an exceptional partition**, one that is neither good nor null. -/
theorem pr_exceptional_le (e : Role g J m ≃ Fin N) {x : Finset (Fin N)} (size : #x = w + 2) :
    ((randomPartition e).pr fun ρ =>
      ¬Good w (mergedSet fun s => indicator x (ρ s)) ∧ ¬Null (mergedSet fun s => indicator x (ρ s))) ≤
      ((g + 1) * J ^ 3 + J * (g + 1) ^ 3) / 6 * ((w + 2) / N : ℝ) ^ 4 := by
  obtain ⟨h, same⟩ := pr_randomPartition e size
  have both := (Law.pr_or_le _ _ _).trans
    (add_le_add (pr_one_and_three_le disjoint_roles h) (pr_one_and_three_le disjoint_roles.symm h))
  rw [card_groupRoles, card_guessRoles, Fintype.card_congr e, Fintype.card_fin] at both
  rw [same fun x => ¬Good w (mergedSet x) ∧ ¬Null (mergedSet x)]
  refine (Law.pr_mono_support _ fun u hu neither => ?_).trans (both.trans (le_of_eq (by push_cast; ring)))
  have notOnes := mt (good_of_one_each (mem_powersetCard.1 (support_unifOn _ h ▸ hu)).2 |> and_imp.2) neither.1
  have odd {c : ℕ} (h : (c : F2) ≠ 0) : c ≠ 0 ∧ c ≠ 2 := ⟨fun e => h (by rw [e]; rfl), fun e => h (by rw [e]; rfl)⟩
  have group := odd ((parities_eq u).1 ▸ fun h => neither.2 (.inl h))
  have guesses := odd ((parities_eq u).2 ▸ fun h => neither.2 (.inr h))
  omega

end ConstantNoise.Decoding
