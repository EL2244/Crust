import PolynomialFactoring.Definitions

/-!
# The definitions of Section 8 can be met, and the width matters

The orbits of a permutation group form a configuration. For the trivial group it is closed at every width. For the
symmetric group it is closed at width five, where it tells no points apart, and not at width six. A width greater than
the number of points always suffices. Each of the two conditions of Definition 8.2 is met, at any width, by a
configuration that tells no points apart.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Relation

variable {Ω : Type} [Fintype Ω] {w s : ℕ} {G : Subgroup (Equiv.Perm Ω)}

variable (G) in
/-- A number for the orbit of a tuple. -/
def orbitNumber (u : Fin s → Ω) : ℕ := Fintype.equivFin (Set (Fin s → Ω)) (MulAction.orbit G u)

theorem orbitNumber_eq_iff {u v : Fin s → Ω} : orbitNumber G u = orbitNumber G v ↔ ∃ g ∈ G, g ∘ u = v := by
  rw [orbitNumber, orbitNumber, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, eq_comm, MulAction.orbit_eq_iff]
  exact ⟨fun ⟨g, e⟩ => ⟨g, g.2, e⟩, fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩⟩

variable (G w) in
/-- The configuration whose classes are the orbits of `G`. -/
def Configuration.ofGroup : Configuration Ω w where
  color := orbitNumber G
  equalities _ h i j := by obtain ⟨g, -, rfl⟩ := orbitNumber_eq_iff.1 h; simp
  parts _ _ h π := by obtain ⟨g, hg, rfl⟩ := orbitNumber_eq_iff.1 h; exact orbitNumber_eq_iff.2 ⟨g, hg, rfl⟩
  counts {_ u _} _ h c := by
    obtain ⟨g, hg, rfl⟩ := orbitNumber_eq_iff.1 h
    rw [← Set.ncard_image_of_injective _ g.injective]
    refine congrArg _ (Set.ext (g.surjective.forall.2 fun a => ?_))
    rw [g.injective.mem_set_image, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      orbitNumber_eq_iff.2 ⟨g, hg, Fin.comp_snoc g u a⟩]

theorem index_eq_one {α : Type} {E₁ E₂ : α → α → Prop} {u : α} (h₁ : Equivalence E₁) (refl : E₂ u u)
    (le : ∀ v, E₂ u v → E₁ u v) : index E₁ E₂ u = 1 :=
  Set.ncard_eq_one.2 ⟨{x | E₁ u x}, Set.ext fun _ =>
    ⟨fun ⟨v, h, e⟩ => e.trans (Set.ext fun _ => ⟨h₁.trans (le v h), h₁.trans (h₁.symm (le v h))⟩),
      fun e => ⟨u, refl, e⟩⟩⟩

/-- The configuration that tells all tuples apart is closed. -/
theorem isClosed_discrete (η : ℝ) : (Configuration.ofGroup w (⊥ : Subgroup (Equiv.Perm Ω))).IsClosed η := by
  have equal {s} {u v : Fin s → Ω} (h : orbitNumber ⊥ u = orbitNumber ⊥ v) : u = v := by
    obtain ⟨g, hg, rfl⟩ := orbitNumber_eq_iff.1 h
    rw [Subgroup.mem_bot.1 hg]
    rfl
  refine ⟨fun W a a' _ h ne => absurd (by simpa using congrFun (equal h) (Fin.last _)) ne,
    fun u v₁ v₂ _ h₁ h₂ => .inl ?_⟩
  simp only [equal h₁, equal h₂, or_self]
  exact index_eq_one (EqvGen.is_equivalence _) (.refl _) fun _ => id

/-! ## The configuration that sees only equalities -/

variable (Ω) in
/-- The orbits of the symmetric group, at width five. -/
def Configuration.blind : Configuration Ω 5 := .ofGroup 5 ⊤

namespace Configuration

omit [Fintype Ω] in
private theorem single_eq_iff {x y : Fin 1 → Ω} : x = y ↔ x 0 = y 0 := by simp [funext_iff, Fin.forall_fin_one]

/-- The points outside a tuple form one class over it. -/
theorem blind_color_snoc {W : Fin s → Ω} {a a' : Ω} (h : ∀ i, W i ≠ a) (h' : ∀ i, W i ≠ a') :
    (blind Ω).color (Fin.snoc W a) = (blind Ω).color (Fin.snoc W a') :=
  orbitNumber_eq_iff.2 ⟨Equiv.swap a a', trivial, funext fun i => by
    cases i using Fin.lastCases <;> simp [Equiv.swap_apply_of_ne_of_ne (h _) (h' _)]⟩

/-- The pairs of distinct points form one class. -/
theorem blind_classOfPair {u v x y : Fin 1 → Ω} (h : u ≠ v) (k : x ≠ y) : (blind Ω).classOfPair u v x y := by
  obtain ⟨g, first, second⟩ := MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive Ω 2)
    (mt single_eq_iff.2 k) (mt single_eq_iff.2 h)
  exact orbitNumber_eq_iff.2 ⟨g, trivial, funext (Fin.forall_fin_two.2 ⟨first, second⟩)⟩

/-- At most `w - 1` points are fixed, so a point that is not one of them has another in its class. -/
theorem symmetric_noMatchings (many : w < Fintype.card Ω) {s} (W : Fin s → Ω) (a a' : Ω) (short : s + 2 ≤ w)
    (same : a' ∈ (ofGroup w (⊤ : Subgroup (Equiv.Perm Ω))).classOver W a) (ne : a' ≠ a) :
    (ofGroup w (⊤ : Subgroup (Equiv.Perm Ω))).classOver (Fin.snoc W a) a' ≠ {a'} := by
  intro alone
  have new (i) : Fin.snoc (α := fun _ => Ω) W a i ≠ a' := by
    cases i using Fin.lastCases with
    | last => simpa using ne.symm
    | cast i =>
      have := (ofGroup w ⊤).equalities (by omega) same i.castSucc (Fin.last s)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at this ⊢
      exact fun e => ne (e.symm.trans (this.1 e))
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, Fin.cons (α := fun _ => Ω) a' (Fin.snoc W a) i ≠ c := by
    by_contra! onto
    have := Fintype.card_le_of_surjective _ onto
    rw [Fintype.card_fin] at this
    omega
  exact hc 0 ((Set.ext_iff.1 alone c).1 (blind_color_snoc (fun i => hc i.succ) new)).symm

/-- Only classes of single points fit the width, and there every index is `1` or the number of points. -/
theorem blind_index (u v₁ v₂ : Fin s → Ω) (short : 3 * s ≤ 5) :
    let k := index (EqvGen ((blind Ω).classOfPair u v₁))
      (EqvGen fun x y => (blind Ω).classOfPair u v₁ x y ∨ (blind Ω).classOfPair u v₂ x y) u
    k = 1 ∨ k = Fintype.card Ω := by
  by_cases h : v₂ = u ∧ v₁ = u
  · simp only [h.1, h.2, or_self]
    exact .inl (index_eq_one (EqvGen.is_equivalence _) (.refl _) fun _ => id)
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · exact absurd ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ h
  have all {v} (ne : v ≠ u) (x) : EqvGen ((blind Ω).classOfPair u v) u x :=
    if e : u = x then e ▸ .refl _ else .rel _ _ (blind_classOfPair ne.symm e)
  rcases ne_or_eq v₁ u with ne | rfl
  · exact .inl (index_eq_one (EqvGen.is_equivalence _) (.refl _) fun x _ => all ne x)
  -- The first class of pairs is the diagonal, and the second joins all points.
  have single (x y) : EqvGen ((blind Ω).classOfPair v₁ v₁) x y ↔ x = y :=
    ⟨fun k => eq_equivalence.eqvGen_iff.1 (EqvGen.mono (r := (blind Ω).classOfPair v₁ v₁)
      (fun _ _ r => single_eq_iff.2 (((blind Ω).equalities (s := 2) (by omega) r 0 1).2 rfl)) _ _ k),
      fun e => e ▸ .refl _⟩
  have joined (z : Fin 1 → Ω) :
      EqvGen (fun x y => (blind Ω).classOfPair v₁ v₁ x y ∨ (blind Ω).classOfPair v₁ v₂ x y) v₁ z :=
    (all (v := v₂) (by simpa using h) z).mono fun _ _ => Or.inr
  have total : ((fun z => ({z} : Set (Fin 1 → Ω))) '' Set.univ).ncard = Fintype.card Ω := by
    rw [Set.ncard_image_of_injective _ Set.singleton_injective]
    simp [Set.ncard_univ]
  refine .inr (Eq.trans (congrArg Set.ncard (Set.ext fun _ => ?_)) total)
  simp [joined, single, eq_comm]

theorem isClosed_blind {η : ℝ} (pos : 0 < η) (six : 6 ≤ Fintype.card Ω) : (blind Ω).IsClosed η :=
  ⟨symmetric_noMatchings six, fun u v₁ v₂ short _ _ => (blind_index u v₁ v₂ short).imp_right fun all =>
    (Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.2 (by omega)) (sub_lt_self 1 pos)).trans_eq
      ((Real.rpow_one _).trans (congrArg Nat.cast all.symm))⟩

theorem blind_alike (a b : Ω) : (blind Ω).color ![a] = (blind Ω).color ![b] :=
  orbitNumber_eq_iff.2 ⟨Equiv.swap a b, trivial, single_eq_iff.2 (Equiv.swap_apply_left a b)⟩

/-- From width six on, (Large index) forbids a pair to lie in the class of its transpose. -/
theorem IsClosed.color_ne_transpose {X : Configuration Ω w} {η : ℝ} (closed : X.IsClosed η) (small : η ≤ 1 / 2)
    (six : 6 ≤ w) (four : 4 ≤ Fintype.card Ω) {a b : Ω} (ne : a ≠ b) : X.color ![a, b] ≠ X.color ![b, a] := by
  intro same
  have pair {x y : Fin 2 → Ω} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by simp [funext_iff, Fin.forall_fin_two]
  have diagonal {x y} (r : X.classOfPair ![a, b] ![a, b] x y) : x = y :=
    pair.2 ⟨(X.equalities (s := 4) (by omega) r 0 2).2 rfl, (X.equalities (s := 4) (by omega) r 1 3).2 rfl⟩
  have swapped {x y} (r : X.classOfPair ![a, b] ![b, a] x y) : x 0 = y 1 ∧ x 1 = y 0 :=
    ⟨(X.equalities (s := 4) (by omega) r 0 3).2 rfl, (X.equalities (s := 4) (by omega) r 1 2).2 rfl⟩
  have single (x y) : EqvGen (X.classOfPair ![a, b] ![a, b]) x y ↔ x = y :=
    ⟨fun k => eq_equivalence.eqvGen_iff.1 (k.mono fun _ _ => diagonal), fun e => e ▸ .refl _⟩
  have joined (x y)
      (k : EqvGen (fun x y => X.classOfPair ![a, b] ![a, b] x y ∨ X.classOfPair ![a, b] ![b, a] x y) x y) :
      x 0 = y 0 ∧ x 1 = y 1 ∨ x 0 = y 1 ∧ x 1 = y 0 := by
    induction k with
    | rel _ _ r => exact r.imp (fun r => pair.1 (diagonal r)) swapped
    | refl => exact .inl ⟨rfl, rfl⟩
    | symm _ _ _ ih => grind
    | trans _ _ _ _ _ ih ih' => grind
  have two : index (EqvGen (X.classOfPair ![a, b] ![a, b]))
      (EqvGen fun x y => X.classOfPair ![a, b] ![a, b] x y ∨ X.classOfPair ![a, b] ![b, a] x y) ![a, b] = 2 := by
    refine Set.ncard_eq_two.2 ⟨{![a, b]}, {![b, a]}, fun e => ne (congrFun (Set.singleton_injective e) 0), ?_⟩
    have block (v : Fin 2 → Ω) : {x | EqvGen (X.classOfPair ![a, b] ![a, b]) v x} = {v} :=
      Set.ext fun x => (single v x).trans eq_comm
    simp only [block]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨v, k, rfl⟩
      exact (joined _ _ k).imp (fun e => congrArg _ (pair.2 e).symm)
        fun e => congrArg _ (pair.2 ⟨e.2.symm, e.1.symm⟩)
    · rintro (rfl | rfl)
      exacts [⟨_, .refl _, rfl⟩, ⟨_, .rel _ _ (.inr rfl), rfl⟩]
  have large := closed.largeIndex ![a, b] ![a, b] ![b, a] six rfl same.symm
  simp only [two] at large
  refine (large.resolve_left (by omega)).not_ge ?_
  calc ((2 : ℕ) : ℝ) = 4 ^ (1 / 2 : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        norm_num
    _ ≤ (Fintype.card Ω : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (mod_cast four) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) (by linarith)

/-- So the orbits of the symmetric group are not closed at width six. -/
theorem not_isClosed_symmetric {η : ℝ} (small : η ≤ 1 / 2) (four : 4 ≤ Fintype.card Ω) :
    ¬ (ofGroup 6 (⊤ : Subgroup (Equiv.Perm Ω))).IsClosed η := fun closed => by
  obtain ⟨a, b, ne⟩ := (Fintype.one_lt_card_iff (α := Ω)).1 (by omega)
  exact closed.color_ne_transpose small le_rfl four ne
    (orbitNumber_eq_iff.2 ⟨Equiv.swap a b, trivial, by simp [funext_iff, Fin.forall_fin_two]⟩)

end Configuration

/-- **Lemma 8.3.** A width greater than the number of points suffices. -/
theorem widthSuffices_of_lt {η : ℝ} {n : ℕ} (wide : n < w) : WidthSuffices η w n := by
  rintro Ω _ X rfl closed
  -- If a tuple misses at most `k` points, and `k` more fit the width, then every point is definable over it.
  have alone (k : ℕ) : ∀ (s : ℕ) (W : Fin s → Ω), (Set.range W)ᶜ.ncard ≤ k → s + k < w →
      ∀ a, ∀ a' ∈ X.classOver W a, a' = a := by
    have entry {s} (W : Fin s → Ω) (fits : s < w) (i) (a') (h : a' ∈ X.classOver W (W i)) : a' = W i := by
      simpa [eq_comm] using X.equalities (by omega) h i.castSucc (Fin.last s)
    induction k with
    | zero =>
      intro s W all fits a
      obtain ⟨i, rfl⟩ : a ∈ Set.range W := by
        by_contra missed
        exact all.not_gt ((Set.ncard_pos (Set.toFinite _)).2 ⟨a, missed⟩)
      exact entry W fits i
    | succ k ih =>
      intro s W few fits a a' same
      by_cases listed : a ∈ Set.range W
      · obtain ⟨i, rfl⟩ := listed
        exact entry W (by omega) i a' same
      by_contra ne
      have fewer : (Set.range (Fin.snoc W a : Fin (s + 1) → Ω))ᶜ.ncard < (Set.range W)ᶜ.ncard := by
        rw [Fin.range_snoc]
        exact Set.ncard_lt_ncard (compl_lt_compl_iff_lt.2 (Set.ssubset_insert listed)) (Set.toFinite _)
      exact closed.noMatchings W a a' (by omega) same ne
        (Set.eq_singleton_iff_unique_mem.2 ⟨rfl, ih _ _ (by omega) (by omega) a'⟩)
  intro a b same
  have snoc (x : Ω) : (Fin.snoc ![] x : Fin 1 → Ω) = ![x] := funext (Fin.forall_fin_one.2 rfl)
  refine alone (Fintype.card Ω) 0 ![] ((Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le) (by omega) b a ?_
  simpa only [Configuration.classOver, Set.mem_ofPred_eq, snoc] using same

/-- Width five is not enough for six or more points. -/
theorem not_widthSuffices_five {η : ℝ} (pos : 0 < η) {n : ℕ} (six : 6 ≤ n) : ¬ WidthSuffices η 5 n := fun enough =>
  have separates :=
    enough (Fin n) (.blind _) (Fintype.card_fin n) (Configuration.isClosed_blind pos (by simpa using six))
  absurd (separates ⟨0, by omega⟩ ⟨1, by omega⟩ (Configuration.blind_alike _ _)) (by simp)

/-! ## Neither condition can be dropped, at any width -/

namespace Configuration

/-- For `η = 1` (Large index) asks nothing, and the orbits of the symmetric group meet (No matchings). -/
theorem isClosed_symmetric_one (many : w < Fintype.card Ω) : (ofGroup w (⊤ : Subgroup (Equiv.Perm Ω))).IsClosed 1 := by
  refine ⟨symmetric_noMatchings many, fun u v₁ v₂ _ _ _ => ?_⟩
  intro R₁ R₂ k
  have pos : 0 < k := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, u, .refl _, rfl⟩
  simp only [sub_self, Real.rpow_zero, Nat.one_lt_cast]
  omega

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The translations modulo `p`. -/
def translations : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := Set.range Equiv.addRight
  one_mem' := ⟨0, Equiv.addRight_zero⟩
  mul_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨d + c, Equiv.addRight_add d c⟩
  inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, Equiv.ext fun _ => rfl⟩

theorem translations_color {u v : Fin s → ZMod p} :
    (ofGroup w (translations p)).color u = (ofGroup w (translations p)).color v ↔ ∃ c, u + Function.const _ c = v :=
  orbitNumber_eq_iff.trans ⟨by rintro ⟨_, ⟨c, rfl⟩, e⟩; exact ⟨c, e⟩, fun ⟨c, e⟩ => ⟨_, ⟨c, rfl⟩, e⟩⟩

theorem translations_classOfPair {u x y : Fin s → ZMod p} {d : ZMod p} :
    (ofGroup w (translations p)).classOfPair u (u + Function.const _ d) x y ↔
      (∃ c, x + Function.const _ c = u) ∧ y = x + Function.const _ d := by
  simp only [classOfPair, translations_color, funext_iff, Fin.forall_fin_add, Pi.add_apply, Function.const_apply,
    Fin.append_left, Fin.append_right]
  exact ⟨fun ⟨c, l, r⟩ => ⟨⟨c, l⟩, fun i => by linear_combination r i - l i⟩,
    fun ⟨⟨c, l⟩, r⟩ => ⟨c, l, fun i => by linear_combination r i + l i⟩⟩

/-- A class of tuples is an orbit of prime size, so every index is `1` or the number of points. -/
theorem translations_index (u v₁ v₂ : Fin s → ZMod p) :
    let X := ofGroup w (translations p)
    X.color v₁ = X.color u → X.color v₂ = X.color u →
    let k := index (EqvGen (X.classOfPair u v₁)) (EqvGen fun x y => X.classOfPair u v₁ x y ∨ X.classOfPair u v₂ x y) u
    k = 1 ∨ k = p := by
  intro X h₁ h₂
  obtain ⟨d₁, rfl⟩ := translations_color.1 h₁.symm
  obtain ⟨d₂, rfl⟩ := translations_color.1 h₂.symm
  let shift (c : ZMod p) : Fin s → ZMod p := u + Function.const _ c
  have add (c d) : shift c + Function.const _ d = shift (c + d) := funext fun i => add_assoc ..
  have zero : shift 0 = u := funext fun i => add_zero _
  -- A nonzero translation generates all others.
  have joins {d} (ne : d ≠ 0) (c) : EqvGen (X.classOfPair u (shift d)) u (shift c) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, k * d = c := ⟨(c / d).val, by simp [ne]⟩
    induction k with
    | zero => simpa [zero] using EqvGen.refl u
    | succ k ih =>
      refine ih.trans _ _ _ (.rel _ _ (translations_classOfPair.2 ⟨⟨-(k * d), ?_⟩, ?_⟩))
      · rw [add, add_neg_cancel, zero]
      · rw [add, Nat.cast_succ, add_one_mul]
  have stays {x y} (h : EqvGen (fun x y => X.classOfPair u (shift d₁) x y ∨ X.classOfPair u (shift d₂) x y) x y) :
      X.color x = X.color y := by
    induction h with
    | rel _ _ r => obtain r | r := r <;> exact translations_color.2 ⟨_, (translations_classOfPair.1 r).2.symm⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  by_cases same : shift d₂ = shift d₁
  · simp only [show u + Function.const _ d₂ = shift d₁ from same]
    exact .inl (index_eq_one (EqvGen.is_equivalence _) (.refl _) fun _ h => h.mono fun _ _ => or_self_iff.1)
  rcases ne_or_eq d₁ 0 with ne | rfl
  · refine .inl (index_eq_one (EqvGen.is_equivalence _) (.refl _) fun v h => ?_)
    obtain ⟨c, rfl⟩ := translations_color.1 (stays h)
    exact joins ne c
  -- The first class of pairs is the diagonal, and the second joins the whole orbit.
  have single (x y) : EqvGen (X.classOfPair u (shift 0)) x y ↔ x = y :=
    ⟨fun k => eq_equivalence.eqvGen_iff.1 (k.mono fun _ _ r =>
      ((translations_classOfPair.1 r).2.trans (funext fun i => add_zero _)).symm), fun e => e ▸ .refl _⟩
  have injective : Function.Injective fun c => ({shift c} : Set (Fin s → ZMod p)) := fun c d e => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 same
    exact add_left_cancel (congrFun (Set.singleton_injective e) i)
  refine .inr (Eq.trans (congrArg Set.ncard (Set.ext fun _ => ?_))
    ((Set.ncard_range_of_injective injective).trans (Nat.card_zmod p)))
  have block (v) : {x | EqvGen (X.classOfPair u (shift 0)) v x} = {v} := Set.ext fun x => (single v x).trans eq_comm
  refine ⟨?_, ?_⟩
  · rintro ⟨v, h, rfl⟩
    obtain ⟨c, rfl⟩ := translations_color.1 (stays h)
    exact ⟨c, (block _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, (joins (fun e => same (e ▸ rfl)) c).mono fun _ _ => Or.inr, (block _).symm⟩

/-- The orbits of the translations meet (Large index), -/
theorem translations_largeIndex {η : ℝ} (pos : 0 < η) (u v₁ v₂ : Fin s → ZMod p) :
    let X := ofGroup w (translations p)
    X.color v₁ = X.color u → X.color v₂ = X.color u →
    let k := index (EqvGen (X.classOfPair u v₁)) (EqvGen fun x y => X.classOfPair u v₁ x y ∨ X.classOfPair u v₂ x y) u
    k = 1 ∨ (Fintype.card (ZMod p) : ℝ) ^ (1 - η) < k := fun h₁ h₂ =>
  (translations_index u v₁ v₂ h₁ h₂).imp_right fun all => by
    rw [all, ZMod.card]
    exact (Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
      (sub_lt_self 1 pos)).trans_eq (Real.rpow_one _)

/-- and tell no points apart. -/
theorem translations_alike (a b : ZMod p) :
    (ofGroup w (translations p)).color ![a] = (ofGroup w (translations p)).color ![b] :=
  translations_color.2 ⟨b - a, funext (Fin.forall_fin_one.2 (by simp))⟩

end Configuration

/-- (No matchings) alone needs a width of at least the number of points. -/
theorem not_widthSuffices_one {n : ℕ} (two : 2 ≤ n) (narrow : w < n) : ¬ WidthSuffices 1 w n := fun enough =>
  have separates :=
    enough (Fin n) (.ofGroup w ⊤) (Fintype.card_fin n) (Configuration.isClosed_symmetric_one (by simpa using narrow))
  absurd (separates ⟨0, by omega⟩ ⟨1, by omega⟩ (Configuration.blind_alike _ _)) (by simp)

end PolynomialFactoring
