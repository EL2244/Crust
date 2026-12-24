import PolynomialFactoring.Background.Index
import PolynomialFactoring.Rank.Points

/-!
# A closed configuration, seen on one class of points

This file translates Definitions 8.1 and 8.2 into the form that the proof uses. The points are those of one class, and
tuples may have any shape. The configuration stays closed when a tuple is fixed, as one sees by applying the two
conditions to tuples that begin with it.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Finset Relation

namespace Configuration

/-! ## Tuples of any shape -/

variable {Ω P ι κ : Type} [Fintype Ω] {w s : ℕ} (X : Configuration Ω w) (e : P → Ω)

/-- All parts of the two tuples that fit the width lie in the same classes. -/
def on : Likeness P := fun ι u v => ∀ s ≤ w, ∀ π : Fin s → ι, X.color (e ∘ u ∘ π) = X.color (e ∘ v ∘ π)

/-- `e` lists the points of a union of classes. -/
structure IsPart : Prop where
  injective : e.Injective
  whole : ∀ {a x}, X.color ![e a] = X.color ![x] → ∃ a', e a' = x

variable {X e} {u v : ι → P} {q : Fin s → ι}

/-- For tuples that fit the width, it is enough to compare the whole tuples. -/
theorem on_iff (hs : s ≤ w) (onto : q.Surjective) : X.on e u v ↔ X.color (e ∘ u ∘ q) = X.color (e ∘ v ∘ q) := by
  refine ⟨fun h => h s hs q, fun h t ht π => ?_⟩
  choose ρ hρ using onto
  simpa [Function.comp_def, hρ] using X.parts hs ht h (ρ ∘ π)

private def snocIndex (q : Fin s → ι) : Fin (s + 1) → ι ⊕ Fin 1 :=
  Fin.snoc (α := fun _ => ι ⊕ Fin 1) (.inl ∘ q) (.inr 0)

private theorem snocIndex_surjective (onto : q.Surjective) : (snocIndex q).Surjective := by
  rintro (i | i)
  · obtain ⟨j, rfl⟩ := onto i
    exact ⟨j.castSucc, by simp [snocIndex]⟩
  · exact ⟨Fin.last s, by simp [snocIndex, Subsingleton.elim i 0]⟩

omit [Fintype Ω] in
private theorem comp_snocIndex (a : P) :
    e ∘ Sum.elim u ![a] ∘ snocIndex q = Fin.snoc (α := fun _ => Ω) (e ∘ u ∘ q) (e a) :=
  funext fun j => by cases j using Fin.lastCases <;> simp [snocIndex]

theorem on_snoc (hs : s < w) (onto : q.Surjective) {a a' : P} : X.on e (Sum.elim u ![a]) (Sum.elim v ![a']) ↔
    X.color (Fin.snoc (e ∘ u ∘ q) (e a)) = X.color (Fin.snoc (e ∘ v ∘ q) (e a')) := by
  rw [on_iff hs (snocIndex_surjective onto), comp_snocIndex, comp_snocIndex]

theorem on_append (hs : s + s ≤ w) (onto : q.Surjective) {x y : ι → P} :
    X.on e (Sum.elim x y) (Sum.elim u v) ↔ X.classOfPair (e ∘ u ∘ q) (e ∘ v ∘ q) (e ∘ x ∘ q) (e ∘ y ∘ q) := by
  have (x y : ι → P) : e ∘ Sum.elim x y ∘ Fin.append (.inl ∘ q) (.inr ∘ q) = Fin.append (e ∘ x ∘ q) (e ∘ y ∘ q) :=
    funext fun j => by
      cases j using Fin.addCases <;>
        simp only [Function.comp_apply, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
  rw [on_iff (q := Fin.append (.inl ∘ q) (.inr ∘ q)) hs, this, this, classOfPair]
  rintro (i | i) <;> obtain ⟨j, rfl⟩ := onto i
  exacts [⟨Fin.castAdd s j, Fin.append_left ..⟩, ⟨Fin.natAdd s j, Fin.append_right ..⟩]

theorem classOfPair.swap {u v x y : Fin s → Ω} (h : X.classOfPair u v x y) (hs : s + s ≤ w) :
    X.classOfPair v u y x := by
  have (x y : Fin s → Ω) : Fin.append x y ∘ Fin.append (Fin.natAdd s) (Fin.castAdd s) = Fin.append y x :=
    funext fun j => by cases j using Fin.addCases <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  rw [classOfPair, ← this, X.parts hs hs h, this]

/-- Whether an entry of a tuple is one of the listed points depends only on its class. -/
theorem IsPart.entry (part : X.IsPart e) (hs : s ≤ w) {x y : Fin s → Ω} (h : X.color x = X.color y) (j : Fin s) (a : P)
    (ha : x j = e a) : ∃ a', e a' = y j := by
  have one (x : Fin s → Ω) : x ∘ ![j] = ![x j] := funext fun i => Subsingleton.elim 0 i ▸ rfl
  have := X.parts hs (j.pos.trans_le hs) h ![j]
  rw [one, one, ha] at this
  exact part.whole this

variable [Fintype P]

/-- The extensions of two tuples of one class by a listed point can be matched class by class. -/
theorem IsPart.counts (part : X.IsPart e) [Fintype ι] (fits : Fintype.card ι < w) (r : X.on e u v) :
    ∃ σ : P ≃ P, ∀ a, X.on e (Sum.elim u ![a]) (Sum.elim v ![σ a]) := by
  have q := (Fintype.equivFin ι).symm
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_eq eq_equivalence (f := fun x => X.color (Fin.snoc (e ∘ u ∘ q) x))
    (g := fun x => X.color (Fin.snoc (e ∘ v ∘ q) x)) fun c => by
      simpa [← Set.ncard_coe_finset] using X.counts fits (r _ fits.le q) c
  have (a : P) : ∃ a', e a' = σ (e a) := by simpa using part.entry fits (hσ (e a)) (Fin.last _) a (by simp)
  choose τ hτ using this
  have injective : τ.Injective := fun a a' h => part.injective (σ.injective (by rw [← hτ, ← hτ, h]))
  exact ⟨.ofBijective τ (Finite.injective_iff_bijective.1 injective), fun a =>
    (on_snoc fits q.surjective).2 ((hσ (e a)).trans (by rw [← hτ]; rfl))⟩

theorem IsPart.matching (part : X.IsPart e) [Fintype ι] (l : ℕ) (fits : Fintype.card ι + l ≤ w) (r : X.on e u v) :
    ∃ σ : (Fin l → P) ≃ (Fin l → P), ∀ x, X.on e (Sum.elim u x) (Sum.elim v (σ x)) :=
  Likeness.matching_of_counts (fun r π s hs ρ => r s hs (π ∘ ρ)) (fun h => part.counts h) r l fits

theorem IsPart.extend (part : X.IsPart e) [Fintype ι] {l : ℕ} (fits : Fintype.card ι + l ≤ w) (r : X.on e u v)
    (x : Fin l → P) : ∃ y, X.on e (Sum.elim u x) (Sum.elim v y) :=
  let ⟨σ, hσ⟩ := part.matching l fits r
  ⟨σ x, hσ x⟩

theorem IsPart.isCoherent (part : X.IsPart e) (fits : shortLength < w) : (X.on e).IsCoherent where
  equivalence _ := ⟨fun _ _ _ _ => rfl, fun h s hs π => (h s hs π).symm, fun h k s hs π => (h s hs π).trans (k s hs π)⟩
  parts r π s hs ρ := r s hs (π ∘ ρ)
  equalities r i j h :=
    have two : 2 ≤ w := by have := shortLength_pos; omega
    part.injective ((X.equalities two (r 2 two ![i, j]) 0 1).1 (congrArg e h))
  counts h := part.counts (h.trans_lt fits)

/-! ## Fixing a tuple -/

variable [Fintype κ] (W : κ → P)

theorem IsPart.isCoherent_given (part : X.IsPart e) (fits : Fintype.card κ + shortLength < w) :
    ((X.on e).given W).IsCoherent :=
  have hR := part.isCoherent (by omega)
  { equivalence _ := ⟨fun _ => (hR.equivalence _).refl _, (hR.equivalence _).symm, (hR.equivalence _).trans⟩
    parts r π := hR.of_entries r (Sum.rec (fun i => ⟨.inl i, rfl, rfl⟩) fun i => ⟨.inr (π i), rfl, rfl⟩)
    equalities r i j := hR.equalities r (i := .inr i) (j := .inr j)
    counts h r := (part.counts (by rw [Fintype.card_sum]; omega) r).imp fun _ hσ a =>
      hR.of_entries (hσ a) (by find_entries) }

variable {η : ℝ}

/-- (No matchings) over `W`. -/
theorem IsClosed.noMatchings_given (closed : X.IsClosed η) (part : X.IsPart e)
    (fits : Fintype.card κ + shortLength < w) {a a' : P} (r : (X.on e).given W ![a'] ![a])
    (named : a' ∈ (((X.on e).given W).given ![a]).named) : a' = a := by
  have q := (Fintype.equivFin κ).symm
  have := shortLength_pos
  by_contra ne
  refine closed.noMatchings (e ∘ W ∘ q) (e a) (e a') (by omega) ((on_snoc (by omega) q.surjective).1 r)
    (part.injective.ne ne) (Set.ext fun x => ⟨fun h => ?_, fun h => by rw [Set.mem_singleton_iff.1 h]; exact rfl⟩)
  obtain ⟨c, rfl⟩ : ∃ c, e c = x := by simpa using part.entry (by omega) (Eq.symm h) (Fin.last _) a' (by simp)
  rw [(part.isCoherent (by omega)).given_given] at named
  refine congrArg e (Likeness.mem_named.1 named c ((on_snoc (by omega) (snocIndex_surjective q.surjective)).2 ?_))
  rwa [comp_snocIndex]

section
variable {l t : ℕ} (q : Fin t ≃ κ ⊕ Fin l) {E E₁ E₂ : (Fin l → P) → (Fin l → P) → Prop} {u v v₁ v₂ x y : Fin l → P}

variable (e) in
/-- `W` followed by `v`, as a tuple of the configuration. The positions are numbered by `q`. -/
def joined (v : Fin l → P) : Fin t → Ω := e ∘ Sum.elim W v ∘ q

variable (X e) in
/-- The block of `u` in its class over `W`, with `W` put before each tuple. -/
def joinedBlock (E : (Fin l → P) → (Fin l → P) → Prop) (u : Fin l → P) : Finset (Fin t → Ω) :=
  ({v | (X.on e).given W v u ∧ E u v} : Finset _).image (joined e W q)

local notation "J" => joined e W q

omit [Fintype P] [Fintype κ] in
theorem IsPart.joined_injective (part : X.IsPart e) : Function.Injective J := fun v v' h =>
  funext fun i => part.injective (by simpa [joined] using congrFun h (q.symm (.inr i)))

omit [Fintype κ] in
theorem IsPart.classOfPair_joined (part : X.IsPart e) (wide : shortLength < w) (fits : t + t ≤ w) :
    X.classOfPair (J u) (J v) (J x) (J y) ↔ (X.on e).given W (Sum.elim x y) (Sum.elim u v) :=
  have hX := part.isCoherent wide
  (on_append fits q.surjective).symm.trans
    ⟨fun r => hX.of_entries r (by clear * -; find_entries), fun r => hX.of_entries r (by clear * -; find_entries)⟩

omit [Fintype P] [Fintype κ] in
/-- A class of pairs of tuples that begin with `W` leads only to tuples that begin with `W`. -/
theorem IsPart.exists_joined (part : X.IsPart e) (fits : t + t ≤ w) {y : Fin t → Ω}
    (h : X.classOfPair (J u) (J v) (J x) y) : ∃ z, J z = y := by
  choose z hz using fun j => part.entry fits (Eq.symm h) (Fin.natAdd _ j) _ (Fin.append_right ..)
  refine ⟨fun i => z (q.symm (.inr i)), funext (q.symm.surjective.forall.2 ?_)⟩
  rintro (i | i)
  · have := X.equalities fits h (Fin.castAdd _ (q.symm (.inl i))) (Fin.natAdd _ (q.symm (.inl i)))
    simp only [Fin.append_left, Fin.append_right] at this
    exact Eq.trans (by simp [joined]) (this.2 (by simp [joined]))
  · exact Eq.trans (by simp [joined]) ((hz (q.symm (.inr i))).trans (Fin.append_right ..))

omit [Fintype κ] in
theorem IsPart.mem_joinedBlock (part : X.IsPart e) :
    J v ∈ X.joinedBlock e W q E u ↔ (X.on e).given W v u ∧ E u v := by
  simp [joinedBlock, (part.joined_injective W q).eq_iff]

/-- A class of pairs that lies in `E` does not lead out of the block of `u`, or into it. -/
theorem IsPart.stays_in_block (part : X.IsPart e) (wide : Fintype.card κ + shortLength < w) (fits : t + t ≤ w)
    (blocks : ((X.on e).given W).IsBlocks E) (inside : E u v) (r : (X.on e).given W v u) (y y' : Fin t → Ω)
    (h : X.classOfPair (J u) (J v) y y') : y ∈ X.joinedBlock e W q E u ↔ y' ∈ X.joinedBlock e W q E u := by
  have hR := part.isCoherent_given W wide
  have step {a b y y'} (inside : E a b) (r : (X.on e).given W b u) (h : X.classOfPair (J a) (J b) y y')
      (mem : y ∈ X.joinedBlock e W q E u) : y' ∈ X.joinedBlock e W q E u := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 mem
    obtain ⟨z, rfl⟩ := part.exists_joined W q fits h
    rw [part.classOfPair_joined W q (by omega) fits] at h
    exact (part.mem_joinedBlock W q).2 ⟨(hR.equivalence _).trans (hR.parts h Sum.inr) r,
      blocks.trans (mem_filter.1 hx).2.2 (blocks.invariant ((hR.equivalence _).symm h) inside)⟩
  exact ⟨step inside r h, step (blocks.symm inside) ((hR.equivalence _).refl _) (h.swap fits)⟩

/-- The class of the pair `(u, v)` generates blocks that are at least as large as the class of `v` over `u`. -/
theorem IsPart.card_le_generated (part : X.IsPart e) (wide : Fintype.card κ + shortLength < w) (fits : t + t ≤ w)
    (r : (X.on e).given W x u) :
    #{v' | ((X.on e).given W).given u v' v} ≤ #{y | EqvGen (X.classOfPair (J u) (J v)) (J x) y} := by
  have E := (part.isCoherent_given W wide).equivalence
  have length : t = Fintype.card κ + l := by simpa using Fintype.card_congr q
  obtain ⟨σ, hσ⟩ := part.matching (u := Sum.elim W u) (v := Sum.elim W x) l (by simp; omega) ((E _).symm r)
  refine card_le_card_of_injOn (J ∘ σ) (fun v' hv => ?_) ((part.joined_injective W q).comp σ.injective).injOn
  have moved : (X.on e).given W (Sum.elim u v') (Sum.elim x (σ v')) :=
    (part.isCoherent (by omega)).of_entries (hσ v') (by clear * -; find_entries)
  simpa using EqvGen.rel _ _
    ((part.classOfPair_joined W q (by omega) fits).2 ((E _).trans ((E _).symm moved) (mem_filter.1 hv).2))

/-- (Large index) over `W`. Suppose that `u` and `v₁` share a block of both `E₁` and `E₂`, and that `u` and `v₂` share
one of `E₂` only. Then that block is far larger than the class of `v₁` over `u`. -/
theorem IsClosed.index_given (closed : X.IsClosed η) (part : X.IsPart e) (wide : Fintype.card κ + shortLength < w)
    (fits : 3 * (Fintype.card κ + l) ≤ w) (blocks₁ : ((X.on e).given W).IsBlocks E₁)
    (blocks₂ : ((X.on e).given W).IsBlocks E₂) (r₁ : (X.on e).given W v₁ u) (r₂ : (X.on e).given W v₂ u) (h₁₁ : E₁ u v₁)
    (h₂₁ : E₂ u v₁) (h₂₂ : E₂ u v₂) (h₁₂ : ¬ E₁ u v₂) :
    (Fintype.card Ω : ℝ) ^ (1 - η) * #{v | ((X.on e).given W).given u v v₁} ≤ #{v | (X.on e).given W v u ∧ E₂ u v} := by
  have q : Fin (Fintype.card κ + l) ≃ κ ⊕ Fin l := Fintype.equivOfCardEq (by simp)
  let R₁ := X.classOfPair (joined e W q u) (joined e W q v₁)
  let R₂ x y := R₁ x y ∨ X.classOfPair (joined e W q u) (joined e W q v₂) x y
  -- The blocks that these classes of pairs generate lie in those of `E₁` and `E₂`.
  have stays {E v} := part.stays_in_block W q (E := E) (u := u) (v := v) wide (by omega)
  have start {E v} (blocks : ((X.on e).given W).IsBlocks E) (inside : E u v) :
      joined e W q u ∈ X.joinedBlock e W q E u :=
    (part.mem_joinedBlock W q).2 ⟨fun _ _ _ => rfl, blocks.trans inside (blocks.symm inside)⟩
  have in₁ {y} (h : EqvGen R₁ (joined e W q u) y) : y ∈ X.joinedBlock e W q E₁ u :=
    (iff_along_eqvGen (stays blocks₁ h₁₁ r₁) h).1 (start blocks₁ h₁₁)
  have in₂ {y} (h : EqvGen R₂ (joined e W q u) y) : y ∈ X.joinedBlock e W q E₂ u :=
    (iff_along_eqvGen (fun x y h => Or.elim h (stays blocks₂ h₂₁ r₁ x y) (stays blocks₂ h₂₂ r₂ x y)) h).1
      (start blocks₂ h₂₁)
  -- So the index is not one, and it is large.
  have apart : ¬ EqvGen R₁ (joined e W q u) (joined e W q v₂) := fun h => h₁₂ ((part.mem_joinedBlock W q).1 (in₁ h)).2
  have large : (Fintype.card Ω : ℝ) ^ (1 - η) < index (EqvGen R₁) (EqvGen R₂) (joined e W q u) :=
    (closed.largeIndex _ (joined e W q v₁) (joined e W q v₂) fits (r₁ _ (by omega) q) (r₂ _ (by omega) q)).resolve_left
      (index_ne_one (.refl _) (.rel _ _ (.inr rfl)) (.refl _) apart)
  have count := index_mul_le (E₂ := EqvGen R₂) (u := joined e W q u) (k := #{v | ((X.on e).given W).given u v v₁})
    (EqvGen.is_equivalence R₁) (fun _ _ h k => h.trans _ _ _ (EqvGen.mono (fun _ _ => Or.inl) _ _ k)) fun y h => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (in₂ h)
      exact part.card_le_generated W q wide (by omega) (mem_filter.1 hx).2.1
  refine (mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg _)).trans ?_
  rw [← Nat.cast_mul]
  exact Nat.cast_le.2 (count.trans ((card_le_card fun y h => in₂ (by simpa using h)).trans card_image_le))
end

/-- A closed configuration stays closed when a tuple is fixed. -/
theorem IsClosed.given (closed : X.IsClosed η) (part : X.IsPart e) (fits : 3 * (Fintype.card κ + shortLength) ≤ w) :
    ((X.on e).given W).IsClosed ((Fintype.card Ω : ℝ) ^ (1 - η)) :=
  have := shortLength_pos
  ⟨part.isCoherent_given W (by omega), closed.noMatchings_given W part (by omega),
    fun _ => closed.index_given W part (by omega) (by omega)⟩

theorem IsClosed.fixing (closed : X.IsClosed η) (part : X.IsPart e) (F : Finset P) (fits : 3 * (#F + shortLength) ≤ w) :
    ((X.on e).fixing F).IsClosed ((Fintype.card Ω : ℝ) ^ (1 - η)) :=
  closed.given _ part (by rwa [Fintype.card_coe])

/-! ## A class of two or more points -/

variable (X e) in
/-- `e` lists a class of two or more points. -/
structure IsUnsplit : Prop extends X.IsPart e where
  nontrivial : Nontrivial P
  alike : ∀ u v : Fin 1 → P, X.color (e ∘ u) = X.color (e ∘ v)

theorem exists_isUnsplit (stuck : ¬ X.SeparatesPoints) : ∃ (P : Type) (_ : Fintype P) (e : P → Ω), X.IsUnsplit e := by
  obtain ⟨a, b, alike, ne⟩ : ∃ a b, X.color ![a] = X.color ![b] ∧ a ≠ b := by simpa [SeparatesPoints] using stuck
  let P := {x // X.color ![x] = X.color ![b]}
  have color (u : Fin 1 → P) : X.color (Subtype.val ∘ u) = X.color ![b] := by
    rw [show Subtype.val ∘ u = ![(u 0).1] from funext fun i => Subsingleton.elim 0 i ▸ rfl]
    exact (u 0).2
  exact ⟨P, inferInstance, Subtype.val, ⟨Subtype.val_injective, fun {x y} h => ⟨⟨y, h.symm.trans x.2⟩, rfl⟩⟩,
    ⟨⟨a, alike⟩, ⟨b, rfl⟩, fun e => ne (congrArg Subtype.val e)⟩, fun u v => (color u).trans (color v).symm⟩

theorem IsUnsplit.named_eq_empty (unsplit : X.IsUnsplit e) (pos : 0 < w) : (X.on e).named = ∅ :=
  eq_empty_of_forall_notMem fun a named =>
    have := unsplit.nontrivial
    let ⟨b, other⟩ := exists_ne a
    other (Likeness.mem_named.1 named b ((on_iff pos Function.surjective_id).2 (unsplit.alike _ _)))

/-- Lemma 8.3 bounds the width by the size of the class. -/
theorem IsUnsplit.width_lt (unsplit : X.IsUnsplit e) (closed : X.IsClosed η) :
    w < 3 * (Fintype.card P + shortLength) := by
  by_contra! wide
  have := shortLength_pos
  obtain ⟨a, -⟩ := unsplit.nontrivial
  have named := (unsplit.isCoherent (by omega)).named_of_wide
    (fun F => closed.fixing unsplit.toIsPart F (by have := card_le_univ F; omega)) a
  simp [unsplit.named_eq_empty (by omega)] at named

end Configuration

end PolynomialFactoring
