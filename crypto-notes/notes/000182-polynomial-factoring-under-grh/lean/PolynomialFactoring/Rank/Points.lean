import PolynomialFactoring.Rank.Counting

/-!
# A closed configuration has few classes of points (Lemmas 8.3 and 10.1)

By (Large index), a class of points is a single point or is large. By (No matchings), each point that is fixed singles
out at most one point of each large class. So a closed configuration in which no point is definable satisfies the
standing assumption.
-/

noncomputable section

namespace PolynomialFactoring.Likeness

open Classical Finset

/-- Finds each pair of entries of two tuples among the pairs of entries of two others. -/
macro "find_entries" : tactic =>
  `(tactic| (simp only [Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_one, Fin.exists_fin_one,
               Matrix.cons_val_zero] <;> grind))

variable {Ω κ μ : Type} {R R' : Likeness Ω} {N : ℝ} {a c : Ω}

theorem IsCoherent.given_given (hR : R.IsCoherent) (W : κ → Ω) (W' : μ → Ω) :
    (R.given W).given W' = R.given (Sum.elim W W') := by
  funext ι u v
  exact propext ⟨fun r => hR.of_entries r (by find_entries), fun r => hR.of_entries r (by find_entries)⟩

theorem IsCoherent.given_mono (hR : R.IsCoherent) {W : κ → Ω} {W' : μ → Ω} (h : ∀ j, ∃ i, W i = W' j) {ι : Type}
    {u v : ι → Ω} (r : R.given W u v) : R.given W' u v :=
  hR.of_entries r (Sum.rec (fun j => let ⟨i, e⟩ := h j; ⟨.inl i, e, e⟩) fun i => ⟨.inr i, rfl, rfl⟩)

theorem IsCoherent.isBlocks_eq (hR : R.IsCoherent) {l : ℕ} : R.IsBlocks (l := l) Eq :=
  ⟨Eq.symm, Eq.trans, fun r e => funext fun i => hR.equalities r (i := .inl i) (j := .inr i) (congrFun e i)⟩

/-- Lying in one class when the points of `F` are fixed. -/
def fixing (R : Likeness Ω) (F : Finset Ω) : Likeness Ω := R.given fun x : F => x.1

theorem IsCoherent.fixing_empty (hR : R.IsCoherent) : R.fixing ∅ = R := by
  funext ι u v
  exact propext ⟨fun r => hR.parts r Sum.inr,
    fun r => hR.of_entries r (Sum.rec (fun x => absurd x.2 (notMem_empty _)) fun i => ⟨i, rfl, rfl⟩)⟩

theorem IsCoherent.fixing_given (hR : R.IsCoherent) {F F' : Finset Ω} {W : κ → Ω}
    (h : ∀ x, x ∈ F' ↔ x ∈ F ∨ ∃ i, W i = x) : (R.fixing F).given W = R.fixing F' := by
  rw [fixing, hR.given_given]
  funext ι u v
  refine propext ⟨hR.given_mono fun x => ?_, hR.given_mono ?_⟩
  · rcases (h x).1 x.2 with mem | ⟨i, e⟩
    exacts [⟨.inl ⟨x, mem⟩, rfl⟩, ⟨.inr i, e⟩]
  · rintro (x | i)
    exacts [⟨⟨x, (h x).2 (.inl x.2)⟩, rfl⟩, ⟨⟨W i, (h _).2 (.inr ⟨i, rfl⟩)⟩, rfl⟩]

theorem IsCoherent.fixing_insert (hR : R.IsCoherent) (F : Finset Ω) (a : Ω) :
    (R.fixing F).given ![a] = R.fixing (insert a F) :=
  hR.fixing_given fun x => by rw [mem_insert, Fin.exists_fin_one, or_comm, eq_comm]; rfl

variable [Fintype Ω]

/-- The definable points. -/
def named (R : Likeness Ω) : Finset Ω := {a | ∀ a', R ![a'] ![a] → a' = a}

theorem mem_named : a ∈ R.named ↔ ∀ a', R ![a'] ![a] → a' = a := by simp [named]

/-- What the two conditions of Definition 8.2 give: (No matchings) over the empty tuple, and (Large index) for short
tuples, in the form of `IsRegular.index`. An index is large if it is at least `N`. -/
structure IsClosed (R : Likeness Ω) (N : ℝ) : Prop extends R.IsCoherent where
  noMatchings : ∀ {a a'}, R ![a'] ![a] → a' ∈ (R.given ![a]).named → a' = a
  index : ∀ {l} {E₁ E₂ : (Fin l → Ω) → (Fin l → Ω) → Prop} {u v₁ v₂}, l ≤ shortLength → R.IsBlocks E₁ → R.IsBlocks E₂ →
    R v₁ u → R v₂ u → E₁ u v₁ → E₂ u v₁ → E₂ u v₂ → ¬ E₁ u v₂ → N * #{v | R.given u v v₁} ≤ #{v | R v u ∧ E₂ u v}

/-- Whatever is definable over a definable point is definable. -/
theorem IsCoherent.named_trans (hR' : R'.IsCoherent) (finer : ∀ ⦃ι⦄ ⦃u v : ι → Ω⦄, R' u v → R u v) (ha : a ∈ R'.named)
    (hc : c ∈ (R.given ![a]).named) : c ∈ R'.named := by
  refine mem_named.2 fun c' r => mem_named.1 hc c' (finer ?_)
  obtain ⟨σ, hσ⟩ := hR'.counts (ι := Fin 1) (Nat.succ_le_of_lt shortLength_pos) r
  have r := hσ (σ.symm a)
  rw [Equiv.apply_symm_apply] at r
  rw [mem_named.1 ha _ (hR'.parts r Sum.inr)] at r
  exact hR'.of_entries r (by find_entries)

/-- The argument of Lemma 8.3: if the configuration stays closed whichever points are fixed, all points are
definable. -/
theorem IsCoherent.named_of_wide (hR : R.IsCoherent) (closed : ∀ F, (R.fixing F).IsClosed N) : ∀ a, a ∈ R.named := by
  suffices ∀ F, (∀ a, a ∈ (R.fixing F).named) → ∀ a, a ∈ R.named from this univ fun a => mem_named.2 fun a' r =>
    hR.equalities r (i := .inl ⟨a', mem_univ _⟩) (j := .inr 0) rfl
  intro F
  induction F using Finset.induction_on with
  | empty => rw [hR.fixing_empty]; exact id
  | insert a F _ ih =>
    rw [← hR.fixing_insert]
    exact fun all => ih fun c => (closed F).named_trans (fun _ _ _ => id)
      (mem_named.2 fun a' r => (closed F).noMatchings r (all a')) (all c)

/-- The first assertion of Lemma 10.1: a class of points that is not a single point is large. -/
theorem IsClosed.large (hR : R.IsClosed N) (pos : 0 < N) (ha : a ∉ R.named) : N ≤ #{a' | R ![a'] ![a]} := by
  obtain ⟨a', r, ne⟩ : ∃ a', R ![a'] ![a] ∧ a' ≠ a := by simpa [mem_named] using ha
  have index := hR.index (E₁ := Eq) (E₂ := fun _ _ => True) (u := ![a]) (Nat.succ_le_of_lt shortLength_pos)
    hR.isBlocks_eq ⟨id, fun _ => id, fun _ => id⟩ ((hR.equivalence _).refl _) r rfl trivial trivial
    fun e => ne (congrFun e 0).symm
  refine le_trans (le_mul_of_one_le_right pos.le ?_) (index.trans (Nat.cast_le.2 ?_))
  · exact Nat.one_le_cast.2 (card_pos.2 ⟨![a], mem_filter.2 ⟨mem_univ _, (hR.equivalence _).refl _⟩⟩)
  · have one (v : Fin 1 → Ω) : ![v 0] = v := funext fun i => Subsingleton.elim 0 i ▸ rfl
    exact card_le_card_of_injOn (· 0) (fun v h => by simpa [one] using h) fun v _ v' _ e => by
      rw [← one v, ← one v']; exact congrArg (![·]) e

private theorem card_mul_le {T : Finset Ω} (B : Ω → Finset Ω) (large : ∀ t ∈ T, N ≤ #(B t))
    (disjoint : ∀ s ∈ T, ∀ t ∈ T, ∀ x ∈ B s, x ∈ B t → s = t) : #T * N ≤ size Ω :=
  calc #T * N ≤ ∑ t ∈ T, (#(B t) : ℝ) := by simpa using card_nsmul_le_sum T _ N large
    _ = #(T.biUnion B) := by
      rw [card_biUnion fun s hs t ht ne => disjoint_left.2 fun x h k => ne (disjoint s hs t ht x h k), Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.2 (card_le_univ _)

/-- There are few large classes. -/
theorem IsClosed.few_large (hR : R.IsClosed N) (pos : 0 < N) {T : Finset Ω} (large : ∀ t ∈ T, t ∉ R.named)
    (distinct : ∀ s ∈ T, ∀ t ∈ T, R ![s] ![t] → s = t) : #T * N ≤ size Ω :=
  card_mul_le _ (fun t ht => hR.large pos (large t ht)) fun s hs t ht _ h k => distinct s hs t ht
    ((hR.equivalence _).trans ((hR.equivalence _).symm (mem_filter.1 h).2) (mem_filter.1 k).2)

/-- Besides the definable points, there are at most `n / N` classes of points. -/
theorem IsClosed.few_classes (hR : R.IsClosed N) (pos : 0 < N) :
    ∃ T : Finset Ω, #T * N ≤ #R.named * N + size Ω ∧ ∀ a, ∃ t ∈ T, R ![a] ![t] := by
  have E := hR.equivalence (Fin 1)
  let s : Setoid Ω := ⟨fun x y => R ![x] ![y], fun _ => E.refl _, E.symm, E.trans⟩
  let T : Finset Ω := univ.image fun x => (Quotient.mk s x).out
  refine ⟨T, ?_, fun a => ⟨_, mem_image_of_mem _ (mem_univ a), Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm⟩⟩
  have large : #(T \ R.named) * N ≤ size Ω := by
    refine hR.few_large pos (fun _ h => (mem_sdiff.1 h).2) fun x hx y hy r => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_sdiff.1 hx).1
    obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_sdiff.1 hy).1
    exact congrArg _ (((Quotient.out_eq _).symm.trans (Quotient.sound (s := s) r)).trans (Quotient.out_eq _))
  have total : (#T : ℝ) ≤ #(T \ R.named) + #R.named := by exact_mod_cast card_le_card_sdiff_add_card
  linarith [mul_le_mul_of_nonneg_right total pos.le]

/-- Exchange: if `a` singles out a new point `c`, then `c` singles out `a`. Otherwise each of the many conjugates of
`c` would be singled out by many points. -/
theorem IsClosed.exchange (hR : R.IsClosed N) (hRc : (R.given ![c]).IsClosed N) (pos : 0 < N) (big : size Ω < N * N)
    (new : c ∉ R.named) (hc : c ∈ (R.given ![a]).named) : a ∈ (R.given ![c]).named := by
  by_contra ha
  have E := hR.equivalence (Fin 1 ⊕ Fin 1)
  refine big.not_ge (le_trans (mul_le_mul_of_nonneg_right (hR.large pos new) pos.le)
    (card_mul_le (fun c' => {a' | R (Sum.elim ![c'] ![a']) (Sum.elim ![c] ![a])}) (fun c' h => ?_) ?_))
  · obtain ⟨σ, hσ⟩ := hR.counts (ι := Fin 1) (Nat.succ_le_of_lt shortLength_pos) (mem_filter.1 h).2
    refine (hRc.large pos ha).trans (Nat.cast_le.2 (card_equiv σ fun x => ?_).ge)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨E.trans (E.symm (hσ x)), E.trans (hσ x)⟩
  · intro s _ t _ x hs ht
    obtain ⟨σ, hσ⟩ := hR.counts (ι := Fin 1 ⊕ Fin 1) (two_pow_le_shortLength (h := 1) (by omega)) (mem_filter.1 hs).2
    have r : R (Sum.elim ![t] ![x]) (Sum.elim ![σ t] ![a]) := hR.of_entries (hσ t) (by find_entries)
    have e : σ t = c := mem_named.1 hc _ (hR.of_entries (E.trans (E.symm r) (mem_filter.1 ht).2) (by find_entries))
    exact hR.equalities ((hR.equivalence _).symm (hσ t)) (i := .inl (.inl 0)) (j := .inr 0) e.symm

/-- **Lemma 10.1,** when no point is definable at first: each point that is fixed makes at most `n / N` points
definable. -/
theorem IsCoherent.few_named (hR : R.IsCoherent) (none : R.named = ∅) (pos : 0 < N) (big : size Ω < N * N)
    (F : Finset Ω) (closed : ∀ F' : Finset Ω, #F' ≤ #F → (R.fixing F').IsClosed N) :
    #(R.fixing F).named * N ≤ #F * size Ω := by
  induction F using Finset.induction_on with
  | empty => simp [hR.fixing_empty, none]
  | insert a F fresh ih =>
    rw [card_insert_of_notMem fresh] at closed ⊢
    have ih := ih fun F' h => closed F' (by omega)
    have old := closed F (by omega)
    have given (c : Ω) : ((R.fixing F).given ![c]).IsClosed N := hR.fixing_insert F c ▸ closed _ (card_insert_le _ _)
    have new : #(((R.fixing F).given ![a]).named \ (R.fixing F).named) * N ≤ size Ω :=
      old.few_large pos (fun _ h => (mem_sdiff.1 h).2) fun s hs t ht r => old.noMatchings r <|
        (given t).named_trans (fun _ _ _ r => old.parts r Sum.inr)
          (old.exchange (given t) pos big (mem_sdiff.1 ht).2 (mem_sdiff.1 ht).1) (mem_sdiff.1 hs).1
    rw [hR.fixing_insert] at new
    have : (#(R.fixing (insert a F)).named : ℝ) ≤
        #((R.fixing (insert a F)).named \ (R.fixing F).named) + #(R.fixing F).named := by
      exact_mod_cast card_le_card_sdiff_add_card
    push_cast
    nlinarith

/-- A closed configuration with no definable point is regular, also when a few points are fixed. -/
theorem IsCoherent.isRegular (hR : R.IsCoherent) (none : R.named = ∅) (pos : 0 < N) (big : size Ω < N * N) {m : ℕ}
    (closed : ∀ F : Finset Ω, #F ≤ m → (R.fixing F).IsClosed N) (room : (m + 1) * size Ω ≤ pointSlack Ω * N)
    {F : Finset Ω} (hF : #F + shortLength ≤ m) : (R.fixing F).IsRegular := by
  have n : 0 ≤ size Ω := Nat.cast_nonneg _
  have le : size Ω ≤ pointSlack Ω * N := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have κ : 0 ≤ pointSlack Ω := Real.rpow_nonneg (Real.rpow_nonneg n _) _
  have given {l : ℕ} (W : Fin l → Ω) (hl : l ≤ shortLength) :
      ∃ F' : Finset Ω, #F' ≤ m ∧ (R.fixing F).given W = R.fixing F' :=
    have : #(univ.image W) ≤ l := card_image_le.trans (by simp)
    ⟨F ∪ univ.image W, (card_union_le _ _).trans (by omega), hR.fixing_given fun x => by simp⟩
  refine ⟨(closed F (by omega)).toIsCoherent, fun W a hl => ?_, fun W hl => ?_, ?_⟩
  · obtain ⟨F', hF', e⟩ := given W hl
    rw [e, ← mem_named]
    exact (Classical.em _).imp_right fun h => le.trans (mul_le_mul_of_nonneg_left ((closed F' hF').large pos h) κ)
  · obtain ⟨F', hF', e⟩ := given W hl
    rw [e]
    obtain ⟨T, classes, all⟩ := (closed F' hF').few_classes pos
    have single := hR.few_named none pos big F' fun F'' h => closed F'' (h.trans hF')
    have : #F' * size Ω ≤ m * size Ω := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hF') n
    exact ⟨T, le_of_mul_le_mul_right (by linarith) pos, all⟩
  · intro l E₁ E₂ u v₁ v₂ hl b₁ b₂ r₁ r₂ h₁ h₂ h₃ h₄
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((closed F (by omega)).index hl b₁ b₂ r₁ r₂ h₁ h₂ h₃ h₄) κ)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)

/-- A wide closed configuration with no definable point satisfies the standing assumption. -/
theorem IsCoherent.staysRegular (hR : R.IsCoherent) (none : R.named = ∅) (pos : 0 < N) (big : size Ω < N * N) {m d : ℕ}
    (closed : ∀ F : Finset Ω, #F ≤ m → (R.fixing F).IsClosed N) (room : (m + 1) * size Ω ≤ pointSlack Ω * N)
    (wide : (d + 1) * shortLength ≤ m) : R.StaysRegular d := by
  suffices ∀ (d : ℕ) (F : Finset Ω), #F + (d + 1) * shortLength ≤ m → (R.fixing F).StaysRegular d from
    hR.fixing_empty ▸ this d ∅ (by simpa using wide)
  intro d
  induction d with
  | zero => exact fun F h => hR.isRegular none pos big closed room (by omega)
  | succ d ih =>
    intro F h
    rw [Nat.succ_mul] at h
    refine ⟨hR.isRegular none pos big closed room (by omega), fun l hl W => ?_⟩
    rw [hR.fixing_given (F' := F ∪ univ.image W) fun x => by simp]
    have : #(univ.image W) ≤ l := card_image_le.trans (by simp)
    have := card_union_le F (univ.image W)
    exact ih _ (by omega)

end PolynomialFactoring.Likeness
