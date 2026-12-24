import BraidConjugacy.Braids.Permutation

/-!
# Artin's description of braids

Loops around single pegs whose product is a round loop are the image of the generators under a braid. Indeed, whenever
the middle letter of one of them would cancel against a neighbour, an Artin generator shortens the list. Once no middle
letter cancels, the product shows that the loops are the generators themselves.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {lo hi k i j : ℕ} {β : Braid} {a b y : F} {c d : Word} {l p q : List F}

/-- The images under `β` of the `k` generators from `lo` on. -/
def starOf (β : Braid) (lo k : ℕ) : List F := (List.range' lo k).map fun i => β • (of i : F)

theorem starOf_succ : starOf β lo (k + 1) = β • of lo :: starOf β (lo + 1) k := rfl

/-- A braid on two adjacent strands changes two adjacent members of a star. -/
theorem starOf_mul (h : starOf β lo k = p ++ a :: b :: q) (hj : j = lo + p.length) {γ : Braid} (hγ : γ ∈ Br j (j + 2)) :
    a = β • of j ∧ b = β • of (j + 1) ∧ starOf (β * γ) lo k = p ++ β • γ • of j :: β • γ • of (j + 1) :: q := by
  induction p generalizing lo k with
  | nil =>
    obtain rfl : j = lo := hj
    obtain _ | _ | k := k
    · cases h
    · cases h
    simp only [starOf_succ, List.nil_append, List.cons.injEq, mul_smul, true_and] at h ⊢
    refine ⟨h.1.symm, h.2.1.symm, Eq.trans (List.map_congr_left fun i hi => ?_) h.2.2⟩
    rw [mul_smul, smul_of_of_outside hγ (.inr (List.mem_range'_1.1 hi).1)]
  | cons x p ih =>
    obtain _ | k := k
    · cases h
    simp only [starOf_succ, List.cons_append, List.cons.injEq, List.length_cons] at h hj ⊢
    obtain ⟨ha, hb, e⟩ := ih h.2 (by omega)
    exact ⟨ha, hb, by rw [mul_smul, smul_of_of_outside hγ (by omega), h.1], e⟩

/-- The reduced word of `a` runs along `c` to peg `i`, around it and back. -/
def HasStem (a : F) (c : Word) (i : ℕ) : Prop := a.toWord = c ++ (i, true) :: invRev c

theorem mk_lasso (c : Word) (i : ℕ) : mk (c ++ (i, true) :: invRev c) = mk c * of i * (mk c)⁻¹ := by simp [of]

theorem HasStem.eq (h : HasStem a c i) : a = mk c * of i * (mk c)⁻¹ := by rw [← mk_lasso, ← h, mk_toWord]

theorem Encircles.exists_stem (h : Encircles a i) : ∃ c, HasStem a c i := by
  obtain ⟨c, rfl⟩ := encircles_iff.1 h
  clear h
  obtain ⟨c, hc, rfl⟩ := exists_isReduced c
  induction c using List.reverseRecOn with
  | nil => exact ⟨[], rfl⟩
  | append_singleton c l ih =>
    by_cases e : l.1 = i
    · convert ih (List.isChain_append.1 hc).1 using 3
      rw [← mul_mk, mk_cons, e, ← one_eq_mk]
      cases l.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> group
    · refine ⟨c ++ [l], ?_⟩
      have back := isReduced_toWord (x := (mk (c ++ [l]))⁻¹)
      rw [toWord_inv, toWord_mk, hc.reduce_eq] at back
      rw [HasStem, ← mk_lasso]
      refine FreeGroup.IsReduced.reduce_eq (List.isChain_append.2 ⟨hc, List.isChain_cons.2 ⟨?_, back⟩, ?_⟩)
      · rw [invRev_append]
        rintro _ ⟨⟩ h
        exact (e h.symm).elim
      · rw [List.getLast?_concat]
        rintro _ ⟨⟩ _ ⟨⟩ h
        exact (e h).elim

theorem HasStem.norm_eq (h : HasStem a c i) : a.norm = 2 * c.length + 1 := by
  rw [FreeGroup.norm, h]; simp; omega

theorem norm_lasso_le (c : Word) (i : ℕ) : (mk c * of i * (mk c)⁻¹).norm ≤ 2 * c.length + 1 := by
  rw [← mk_lasso]
  exact norm_mk_le.trans (by simp; omega)

/-- If the stem of `b` cancels the middle letter of `a`, then conjugating by `a` shortens `b`. -/
theorem HasStem.shorten_right (ha : HasStem a c i) (hb : HasStem b d j) (h : c ++ [(i, false)] <+: d) :
    (a * b * a⁻¹).norm < b.norm := by
  obtain ⟨e, rfl⟩ := h
  have : a * b * a⁻¹ = mk (c ++ e) * of j * (mk (c ++ e))⁻¹ := by
    rw [ha.eq, hb.eq]
    simp only [← mul_mk, show mk [(i, false)] = (of i)⁻¹ from rfl]
    group
  rw [this, hb.norm_eq]
  exact (norm_lasso_le ..).trans_lt (by simp)

/-- If the stem of `a` cancels the middle letter of `b`, then conjugating by `b⁻¹` shortens `a`. -/
theorem HasStem.shorten_left (ha : HasStem a c i) (hb : HasStem b d j) (h : d ++ [(j, true)] <+: c) :
    (b⁻¹ * a * b).norm < a.norm := by
  obtain ⟨e, rfl⟩ := h
  have : b⁻¹ * a * b = mk (d ++ e) * of i * (mk (d ++ e))⁻¹ := by
    rw [ha.eq, hb.eq]
    simp only [← mul_mk, show mk [(j, true)] = of j from rfl]
    group
  rw [this, ha.norm_eq]
  exact (norm_lasso_le ..).trans_lt (by simp)

/-- Unless `y` cancels the middle letter of `a`, the product `a * y` keeps the first half of `a`. -/
theorem HasStem.toWord_mul (ha : HasStem a c i) (h : ¬ c ++ [(i, false)] <+: y.toWord) :
    ∃ z, (a * y).toWord = c ++ (i, true) :: z ∧ y = mk (c ++ z) := by
  obtain ⟨z, hz, e⟩ := exists_isReduced ((mk c)⁻¹ * y)
  obtain rfl : y = mk (c ++ z) := by rw [← mul_mk, e, mul_inv_cancel_left]
  have half (s : Bool) {z : Word} (hz : FreeGroup.IsReduced ((i, s) :: z)) :
      FreeGroup.IsReduced (c ++ (i, s) :: z) := by
    have : FreeGroup.IsReduced (c ++ (i, s) :: invRev c) := by
      cases s
      · have := isReduced_toWord (x := a⁻¹)
        rwa [toWord_inv, ha, invRev_append, invRev_cons, invRev_invRev, List.append_assoc] at this
      · exact ha ▸ isReduced_toWord
    obtain ⟨h₁, -, h₂⟩ := List.isChain_append.1 this
    exact List.isChain_append.2 ⟨h₁, hz, h₂⟩
  refine ⟨z, ?_, rfl⟩
  have : a * mk (c ++ z) = mk (c ++ (i, true) :: z) := by
    rw [ha.eq, ← mul_mk, ← mul_mk, mk_cons, Bool.cond_true]; group
  rw [this]
  refine (half true ?_).reduce_eq
  obtain _ | ⟨⟨j, _ | _⟩, z⟩ := z
  · exact .singleton
  · refine isReduced_cons_cons.2 ⟨?_, hz⟩
    rintro (rfl : i = j)
    exact (h ⟨z, by rw [toWord_mk, (half false hz).reduce_eq]; simp⟩).elim
  · exact isReduced_cons_cons.2 ⟨fun _ => rfl, hz⟩

/-- No Artin generator shortens the list. -/
def Taut (l : List F) : Prop :=
  ∀ p a b q, l = p ++ a :: b :: q → b.norm ≤ (a * b * a⁻¹).norm ∧ a.norm ≤ (b⁻¹ * a * b).norm

theorem Taut.tail (h : Taut (a :: l)) : Taut l := fun p x y q e => h (a :: p) x y q (by rw [e]; rfl)

/-- In the product of a taut list, the middle letter of the first member survives. -/
theorem Taut.toWord_prod (h : Taut (a :: l)) (hl : ∀ x ∈ l, ∃ i, Encircles x i) (ha : HasStem a c i) :
    ∃ z, (a * l.prod).toWord = c ++ (i, true) :: z ∧ l.prod = mk (c ++ z) := by
  induction l generalizing a c i with
  | nil => exact ha.toWord_mul (by simp)
  | cons b l ih =>
    obtain ⟨⟨j, hb⟩, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨d, hb⟩ := hb.exists_stem
    obtain ⟨z, e, -⟩ := ih h.tail hl hb
    refine ha.toWord_mul fun pre => ?_
    have pre' : d ++ [(j, true)] <+: (b :: l).prod.toWord := ⟨z, by simp [e]⟩
    obtain ⟨right, left⟩ := h [] a b l rfl
    rcases List.prefix_or_prefix_of_prefix pre pre' with pre | pre <;>
      rcases List.prefix_concat_iff.1 pre with eq | pre
    · simp at eq
    · exact right.not_gt (ha.shorten_right hb pre)
    · simp at eq
    · exact left.not_gt (ha.shorten_left hb pre)

/-- If the product of a taut list is a positive word, then the list consists of its letters. -/
theorem Taut.eq_letters (h : Taut l) (hl : ∀ x ∈ l, ∃ i, Encircles x i) {w : Word} (pos : ∀ s ∈ w, s.2 = true)
    (e : l.prod = mk w) : l = w.map fun s => of s.1 := by
  replace e := (congrArg toWord e).trans (isReduced_of_positive pos).reduce_eq
  induction l generalizing w with
  | nil => subst e; rfl
  | cons a l ih =>
    obtain ⟨⟨i, ha⟩, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨c, ha⟩ := ha.exists_stem
    obtain ⟨z, e₁, e₂⟩ := h.toWord_prod hl ha
    obtain rfl : c ++ (i, true) :: z = w := e₁.symm.trans e
    have pos' : ∀ s ∈ c ++ z, s.2 = true := fun s hs => pos s (by simp at hs ⊢; tauto)
    obtain rfl := ih h.tail hl pos' (e₂ ▸ (isReduced_of_positive pos').reduce_eq)
    obtain _ | ⟨⟨j, s⟩, c⟩ := c
    · rw [ha.eq]; rfl
    obtain rfl : s = true := pos (j, s) (by simp)
    exact ((h [] a (of j) _ rfl).2.not_gt (ha.shorten_left (d := []) (j := j) rfl ⟨c, rfl⟩)).elim

/-- **Artin's theorem.** Loops around single pegs whose product is a round loop are the star of a braid. -/
theorem exists_starOf_eq (hl : ∀ x ∈ l, ∃ i, Encircles x i) (e : l.prod = around lo hi) :
    ∃ β ∈ Br lo hi, starOf β lo (hi - lo) = l := by
  induction hN : (l.map FreeGroup.norm).sum using Nat.strong_induction_on generalizing l with | _ N ih => ?_
  by_cases taut : Taut l
  · refine ⟨1, one_mem _, ?_⟩
    rw [taut.eq_letters hl (fun _ h => (mem_aroundWord.1 h).2.2) e]
    simp [starOf, aroundWord]
  simp only [Taut, not_forall, not_and_or, not_le] at taut
  obtain ⟨p, a, b, q, rfl, shorter⟩ := taut
  obtain ⟨i, ha⟩ := hl a (by simp)
  obtain ⟨i', hb⟩ := hl b (by simp)
  -- Shorten two neighbours, find a braid for the new list by induction, and undo the move with a generator `γ`.
  have move (a' b' : F) (ha' : ∃ i, Encircles a' i) (hb' : ∃ i, Encircles b' i) (prod : a' * b' = a * b)
      (lt : a'.norm + b'.norm < a.norm + b.norm) (γ : Braid) (hγ : γ ∈ Br (lo + p.length) (lo + p.length + 2))
      (undo : ∀ β : Braid, a' = β • of (lo + p.length) → b' = β • of (lo + p.length + 1) →
        β • γ • of (lo + p.length) = a ∧ β • γ • of (lo + p.length + 1) = b) :
      ∃ β ∈ Br lo hi, starOf β lo (hi - lo) = p ++ a :: b :: q := by
    simp only [List.forall_mem_append, List.forall_mem_cons] at hl
    obtain ⟨β, hβ, star⟩ := ih _ (by rw [← hN]; simp; omega) (l := p ++ a' :: b' :: q)
      (by simpa only [List.forall_mem_append, List.forall_mem_cons] using ⟨hl.1, ha', hb', hl.2.2.2⟩)
      (by rw [← e]; simp only [List.prod_append, List.prod_cons]; rw [← mul_assoc a', prod, mul_assoc]) rfl
    obtain ⟨e₁, e₂, e₃⟩ := starOf_mul star rfl hγ
    have len := congrArg List.length star
    simp only [starOf, List.length_map, List.length_range', List.length_append, List.length_cons] at len
    exact ⟨β * γ, mul_mem hβ (Br_mono (by omega) (by omega) hγ), by rw [e₃, (undo β e₁ e₂).1, (undo β e₁ e₂).2]⟩
  have mem : σ (lo + p.length) ∈ Br (lo + p.length) (lo + p.length + 2) := σ_mem_Br le_rfl (by omega)
  rcases shorter with lt | lt
  · exact move (a * b * a⁻¹) a ⟨_, hb.conj a⟩ ⟨_, ha⟩ (by simp) (by omega) _ (inv_mem mem) fun β e₁ e₂ => by
      simp [σ_inv_smul_of, smul_mul', smul_inv', ← e₁, ← e₂, mul_assoc]
  · exact move b (b⁻¹ * a * b) ⟨_, hb⟩ ⟨i, by simpa using ha.conj b⁻¹⟩ (by simp [mul_assoc]) (by omega) _ mem
      fun β e₁ e₂ => by simp [σ_smul_of, smul_mul', smul_inv', ← e₁, ← e₂, mul_assoc]

theorem prod_starOf (β : Braid) (lo k : ℕ) : (starOf β lo k).prod = β • around lo (lo + k) := by
  induction k generalizing lo with
  | zero => simp [starOf]
  | succ k ih =>
    rw [starOf_succ, List.prod_cons, ih, ← smul_mul', ← around_eq_of_mul (by omega), Nat.add_right_comm, Nat.add_assoc]

/-- A braid that fixes a round loop restricts to a braid of the pegs inside it. -/
theorem exists_restriction (h : β • around lo hi = around lo hi) : ∃ γ ∈ Br lo hi, ∀ x ∈ Fr lo hi, γ • x = β • x := by
  obtain ⟨γ, hγ, e⟩ := exists_starOf_eq (l := starOf β lo (hi - lo)) (lo := lo) (hi := hi)
    (List.forall_mem_map.2 fun i _ => ⟨_, (encircles_of i).smul β⟩) <| by
      rw [prod_starOf, ← h, around, aroundWord, Nat.add_sub_cancel_left]; rfl
  exact ⟨γ, hγ, fun x hx => eq_on_Fr (γ • ·) (β • ·) hx fun i _ _ =>
    List.map_inj_left.1 e i (List.mem_range'_1.2 (by omega))⟩

end BraidConjugacy
