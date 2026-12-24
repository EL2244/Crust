import PolynomialFactoring.Algorithm.Rules

/-!
# Naming the blocks

Two classes of pairs of tuples generate an equivalence relation. The machine computes it by composing pairs until
nothing changes, and then names each block by a combination of the power sums of its keys.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Relation Classical

namespace Family

variable {K : Type} [Field K] (F : Family K) (W : ℕ) (col : List K → ℕ) (s k₁ k₂ : ℕ)

/-- The pairs of `s`-tuples, written one after the other, that are known to be equivalent after `j` rounds. A round
concludes `y ∼ z` from `x ∼ y` and `x ∼ z`. -/
def Reached : ℕ → List K → Prop
  | 0, t => t.length = s + s ∧ (t.take s = t.drop s ∨ col t = k₁ ∨ col t = k₂)
  | j + 1, t => Reached j t ∨
      ∃ v ∈ F.tuples W, (Reached j (v.take (s + s)) ∧ Reached j (v.take s ++ v.drop (s + s))) ∧ v.drop s = t

variable {F W col s k₁ k₂} {i j : ℕ} {t u v : List K}

theorem Reached.mono (h : F.Reached W col s k₁ k₂ i t) (le : i ≤ j) : F.Reached W col s k₁ k₂ j t := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

/-- Only equivalent pairs are reached. -/
theorem Reached.sound (h : F.Reached W col s k₁ k₂ j t) (ht : t ∈ F.tuples W) :
    t.length = s + s ∧ F.Joined W col s k₁ k₂ (t.take s) (t.drop s) := by
  induction j generalizing t with
  | zero =>
    obtain ⟨len, eq | color⟩ := h
    · exact ⟨len, eq ▸ .refl _⟩
    · exact ⟨len, .rel _ _ (by simp [Linked, len, ht, color])⟩
  | succ j ih =>
    obtain h | ⟨v, hv, ⟨first, second⟩, rfl⟩ := h
    · exact ih h ht
    obtain ⟨len₁, first⟩ := ih first (mem_tuples_of_sublist hv (List.take_sublist ..))
    obtain ⟨len₂, second⟩ := ih second (mem_tuples_of_sublist hv (by
      simpa using (List.drop_sublist s (v.drop s)).append_left (v.take s)))
    simp only [List.length_append, List.length_take, List.length_drop] at len₁ len₂
    have len : (v.take s).length = s := by rw [List.length_take]; omega
    rw [List.take_take, min_eq_left (by omega), ← List.take_drop] at first
    rw [List.take_left' len, List.drop_left' len, ← List.drop_drop] at second
    exact ⟨by rw [List.length_drop]; omega, (first.symm _ _).trans _ _ _ second⟩

variable (F W col s k₁ k₂) in
/-- Some early round reaches nothing new. -/
theorem exists_last_round : ∃ j ≤ #(F.tuples W), ∀ t ∈ F.tuples W,
    F.Reached W col s k₁ k₂ (j + 1) t → F.Reached W col s k₁ k₂ j t := by
  by_contra! grows
  have (j : ℕ) (le : j ≤ #(F.tuples W) + 1) : j ≤ #((F.tuples W).filter (F.Reached W col s k₁ k₂ j)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      obtain ⟨t, ht, new, old⟩ := grows j (by omega)
      exact (ih (by omega)).trans_lt (card_lt_card ⟨fun u hu => mem_filter.2 ((mem_filter.1 hu).imp_right .inl),
        fun sub => old (mem_filter.1 (sub (mem_filter.2 ⟨ht, new⟩))).2⟩)
  exact Nat.not_succ_le_self _ ((this _ le_rfl).trans (card_filter_le ..))

/-- Every equivalent pair is reached, because after that round the pairs reached form an equivalence relation. -/
theorem reached_of_joined (room : 3 * s ≤ W) (hu : u ∈ F.tuples W) (len : u.length = s)
    (h : F.Joined W col s k₁ k₂ u v) :
    v.length = s ∧ u ++ v ∈ F.tuples W ∧ F.Reached W col s k₁ k₂ #(F.tuples W) (u ++ v) := by
  obtain ⟨j, le, last⟩ := F.exists_last_round W col s k₁ k₂
  let A (x y : List K) := x.length = s ∧ y.length = s ∧ x ++ y ∈ F.tuples W ∧ F.Reached W col s k₁ k₂ j (x ++ y)
  have refl {x : List K} (hx : x ∈ F.tuples W) (len : x.length = s) : A x x :=
    ⟨len, len, mem_tuples_of_subset hx (by simp) (by simp; omega), .mono (i := 0) (by simp [Reached, ← len]) j.zero_le⟩
  have link {x y : List K} (h : F.Linked W col s k₁ k₂ x y) : A x y :=
    ⟨h.1, h.2.1, h.2.2.1, .mono (i := 0) ⟨by simp [h.1, h.2.1], .inr h.2.2.2⟩ j.zero_le⟩
  have compose {x y z : List K} : A x y → A x z → A y z := by
    rintro ⟨hx, hy, xy, first⟩ ⟨-, hz, xz, second⟩
    have triple : x ++ y ++ z ∈ F.tuples W := by
      obtain ⟨-, p, hp, inside⟩ := mem_tuples.1 xy
      refine mem_tuples.2 ⟨by simp; omega, p, hp, fun b hb => (List.mem_append.1 hb).elim (inside b) fun hb => ?_⟩
      obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := x) (by have := List.length_pos_of_mem hb; omega)
      exact fiber_eq (inside a (by simp [ha])) ▸ mem_fiber_of_mem xz (by simp [ha]) (by simp [hb])
    have yz : y ++ z ∈ F.tuples W := mem_tuples_of_sublist triple (by simp)
    refine ⟨hy, hz, yz, last _ yz (.inr ⟨_, triple, ⟨?_, ?_⟩, ?_⟩)⟩
    · rwa [List.take_left' (by simp [hx, hy])]
    · rwa [List.drop_left' (by simp [hx, hy]), List.append_assoc, List.take_left' hx]
    · rw [List.append_assoc, List.drop_left' hx]
  have symm {x y : List K} (h : A x y) : A y x := compose h (refl (mem_tuples_of_sublist h.2.2.1 (by simp)) h.1)
  obtain ⟨-, len, mem, reached⟩ := (iff_along_eqvGen (P := A u) (fun x y r =>
    ⟨fun h => compose (symm h) (link r), fun h => compose (symm h) (symm (link r))⟩) h).1 (refl hu len)
  exact ⟨len, mem, reached.mono le⟩

end Family

/-- A subset of `S` is determined by the first `#S` power sums of its keys: they give the sum over it of the polynomial
that is one at a chosen key and zero at the others. -/
theorem subset_of_powerSums_eq {K σ : Type} [Field K] {S B B' : Finset σ} {key : σ → K} (inj : Set.InjOn key S)
    (hB : B ⊆ S) (hB' : B' ⊆ S) (eq : ∀ j < #S, ∑ v ∈ B, key v ^ j = ∑ v ∈ B', key v ^ j) : B ⊆ B' := by
  intro x hx
  by_contra out
  have low := (Lagrange.natDegree_basis inj (hB hx)).trans_lt (Nat.sub_one_lt (card_ne_zero_of_mem (hB hx)))
  have : ∑ y ∈ B, (Lagrange.basis S key x).eval (key y) = ∑ y ∈ B', (Lagrange.basis S key x).eval (key y) := by
    simp only [eval_eq_sum_range' low]
    rw [sum_comm, sum_comm (s := B')]
    exact sum_congr rfl fun j hj => by rw [← mul_sum, ← mul_sum, eq j (mem_range.1 hj)]
  rw [sum_eq_single_of_mem x hx fun y hy ne => Lagrange.eval_basis_of_ne ne.symm (hB hy),
    Lagrange.eval_basis_self inj (hB hx),
    sum_eq_zero fun y hy => Lagrange.eval_basis_of_ne (by rintro rfl; exact out hy) (hB' hy)] at this
  exact one_ne_zero this

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)]

/-- Subsets `B u` whose power sums are known can be named by field elements. The power sums are the coefficients of a
polynomial `Q u`, and the name is its value at a number that tells these polynomials apart. -/
theorem ImplicitSet.exists_names {σ : α → Type} {S : ∀ a, Finset (σ a)} {key : ∀ a, σ a → K a}
    (h : ImplicitSet e S key) (large : ∀ a, CountsTo (K a) (#(S a) ^ 3)) (B : ∀ a, σ a → Finset (σ a))
    (inside : ∀ a u, B a u ⊆ S a)
    (sums : ImplicitFun (ext e fun _ => ℕ) (fun p => S p.1) (fun p => key p.1) fun p u =>
      ∑ v ∈ B p.1 u, key p.1 v ^ p.2) :
    ∃ name, ImplicitFun e S key name ∧ ∀ a, ∀ u ∈ S a, ∀ v ∈ S a, (name a u = name a v ↔ B a u = B a v) := by
  let Q (a : α) (u : σ a) : (K a)[X] := ∑ j ∈ range #(S a), C (∑ v ∈ B a u, key a v ^ j) * X ^ j
  have inj (a : α) (u v : σ a) (eq : Q a u = Q a v) : B a u ⊆ B a v :=
    subset_of_powerSums_eq (h.injOn a) (inside a u) (inside a v) fun j hj => by
      simpa only [Q, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, hj, ite_true] using
        congrArg (coeff · j) eq
  have values : ImplicitFun (ext e fun _ => ℕ) (fun p => S p.1) (fun p => key p.1) fun p u =>
      (Q p.1 u).eval (p.2 : K p.1) :=
    (ImplicitFun.sum_range h.weaken h.weaken.card ((sums.pull _ (ptree_ext.ext_map _)).mul
      ((h.weaken.natCast PTime.var).weaken.pow PTime.var))).congr fun p u _ => by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have spec (a : α) := separator_spec (Q := (S a).image (Q a)) (large a) card_image_le <| forall_mem_image.2 fun _ _ =>
    natDegree_sum_le_of_forall_le _ _ fun _ hj => (natDegree_C_mul_X_pow_le ..).trans (mem_range.1 hj).le
  have hc := ptime_separator h.card spec (values.image.card.congr fun _ => by rw [image_image]; rfl)
  refine ⟨_, values.pull (fun a => ⟨a, separator ((S a).image (Q a))⟩) hc.ptree_ext, fun a u hu v hv =>
    ⟨fun eq => ?_, fun eq => by simp only [Q, eq]⟩⟩
  have := (spec a).2 (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) eq
  exact Subset.antisymm (inj a u v this) (inj a v u this.symm)

variable {F : ∀ a, Family (K a)} {W n s k₁ k₂ : α → ℕ} {col : ∀ a, List (K a) → ℕ}

/-- The machine can carry out the rounds. -/
theorem ImplicitColoring.reached (h : ImplicitColoring e F W col) (hs : PTime e s) (h₁ : PTime e k₁) (h₂ : PTime e k₂)
    (hn : PTime e n) : TuplePred e F W fun a => (F a).Reached (W a) (col a) (s a) (k₁ a) (k₂ a) (n a) := by
  have diagonal := ((h.family.take hs).key.eq (h.family.drop hs).key).congr fun a u hu =>
    (h.family.take hs).key_eq hu ((h.family.drop hs).mem a u hu)
  refine ImplicitPred.induction (fun a => (F a).Reached (W a) (col a) (s a) (k₁ a) (k₂ a)) hn
    ((h.family.length_eq (hs.addNat hs)).and (diagonal.or ((h.color_eq h₁).or (h.color_eq h₂)))) fun ρ j hρ ih => ?_
  have hF := h.family.pull ρ hρ
  have hs := hs.pull ρ hρ
  exact ih.or ((hF.drop hs).image (((hF.take (hs.addNat hs)).preimage ih).and ((hF.skip hs hs).preimage ih)))

/-- **The blocks that two classes generate can be named.** -/
theorem ImplicitColoring.exists_block_names (h : ImplicitColoring e F W col) (hs : PTime e s) (h₁ : PTime e k₁)
    (h₂ : PTime e k₂) : ∃ name, TupleFun e F W name ∧ ∀ a, 3 * s a ≤ W a →
      ∀ u ∈ (F a).tuples (W a), ∀ v ∈ (F a).tuples (W a), u.length = s a → v.length = s a →
        (name a u = name a v ↔ (F a).Joined (W a) (col a) (s a) (k₁ a) (k₂ a) u v) := by
  have pairs := (h.reached hs h₁ h₂ h.card).weaken
  have first := h.weaken.family.take hs.weaken
  have second := h.weaken.family.drop hs.weaken
  -- `B u` is the block of `u`. Its power sums are sums over the pairs that begin with `u`.
  let B (a : α) (u : List (K a)) := ((((F a).tuples (W a)).filter
    ((F a).Reached (W a) (col a) (s a) (k₁ a) (k₂ a) #((F a).tuples (W a)))).filter
      (·.take (s a) = u)).image (·.drop (s a))
  obtain ⟨name, implicit, iff⟩ := h.family.tuples.exists_names h.family.large B
    (fun a u => image_subset_iff.2 fun t ht => (h.family.drop hs).mem a t (mem_filter.1 (mem_filter.1 ht).1).1) <|
    (((second.key.pow PTime.var).restrict pairs).fiberSum (first.key.restrict pairs) pairs.set.self).congr
    fun p u hu => by
      rw [filter_congr fun t ht => first.key_eq (mem_filter.1 ht).1 hu]
      refine (sum_image (f := fun v => (F p.1).key (W p.1) v ^ p.2) fun t ht t' ht' eq => ?_).symm
      rw [← List.take_append_drop (s p.1) t, ← List.take_append_drop (s p.1) t', (mem_filter.1 ht).2,
        (mem_filter.1 ht').2]
      exact congrArg _ eq
  refine ⟨name, implicit, fun a room u hu v hv lu lv => ?_⟩
  have block {u} (hu : u ∈ (F a).tuples (W a)) (len : u.length = s a) :
      (B a u : Set _) = {x | (F a).Joined (W a) (col a) (s a) (k₁ a) (k₂ a) u x} := by
    ext x
    simp only [B, mem_coe, mem_image, mem_filter]
    refine ⟨?_, fun joined => ⟨u ++ x, ⟨(Family.reached_of_joined room hu len joined).2, List.take_left' len⟩,
      List.drop_left' len⟩⟩
    rintro ⟨t, ⟨⟨ht, reached⟩, rfl⟩, rfl⟩
    exact (reached.sound ht).2
  rw [iff a u hu v hv, ← coe_inj, block hu lu, block hv lv, block_eq_iff]

end PolynomialFactoring
