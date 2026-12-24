import SixRounds.Six.Reading

/-!
# Every attempt is true of the real world

Whether or not it has found all the chains that matter, an attempt records only true values of `F`. Each of its entries is
called for by a query or by a closure rule, so it stays inside every closed set that covers the distinguisher's queries.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] [Module F2 W] {M : ℕ} {F : Point K W → W}

/-- Any two words are adjacent words of some chain. -/
theorem Side.exists_through (F : Point K W → W) (d : Bool) (k : K) (j : ℕ) (x y : W) :
    ∃ c : Side K W, c.forward = d ∧ c.key = k ∧ c.word F j = x ∧ c.word F (j + 1) = y := by
  induction j generalizing x y with
  | zero => exact ⟨⟨d, k, x, y⟩, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨c, rfl, rfl, h, rfl⟩ := ih (y + F (nthRound d (j + 1), k, x)) x
    exact ⟨c, rfl, rfl, rfl, by rw [Side.word, h, add_add_cancel_right]⟩

/-- The rule (Length), in the form in which the simulator tests it. -/
theorem Closed.length_words {S} (h : Closed F S) {d k j x y z} (hj : j < 3) (hx : (nthRound d (j + 1), k, x) ∈ S)
    (hy : (nthRound d (j + 2), k, y) ∈ S) (hz : (nthRound d (j + 3), k, z) ∈ S) (e : x + F (nthRound d (j + 2), k, y) = z) :
    (nthRound d (j + 4), k, y + F (nthRound d (j + 3), k, z)) ∈ S := by
  obtain ⟨c, rfl, rfl, rfl, rfl⟩ := Side.exists_through F d k (j + 1) x y
  subst e
  exact h.length c j hj hx hy hz

/-- The rule (Meet), likewise. -/
theorem Closed.meet_words {S} (h : Closed F S) {d k x₁ x₂ x₄ x₅} (h₁ : (nthRound d 1, k, x₁) ∈ S)
    (h₂ : (nthRound d 2, k, x₂) ∈ S) (h₄ : (nthRound d 4, k, x₄) ∈ S) (h₅ : (nthRound d 5, k, x₅) ∈ S)
    (e : x₁ + F (nthRound d 2, k, x₂) = x₅ + F (nthRound d 4, k, x₄)) : (nthRound d 3, k, x₁ + F (nthRound d 2, k, x₂)) ∈ S := by
  obtain ⟨c', hd, hk, e₃, e₄⟩ := Side.exists_through F d k 3 (x₁ + F (nthRound d 2, k, x₂)) x₄
  have e₅ : c'.word F 5 = x₅ := by rw [Side.word, e₃, e₄, hd, hk, e, add_add_cancel_right]
  obtain ⟨c, rfl, rfl, rfl, rfl⟩ := Side.exists_through F d k 1 x₁ x₂
  refine h.meet c c' (Prod.ext (hd ▸ rfl : nthRound c.forward 3 = nthRound c'.forward 3) (Prod.ext hk.symm e₃.symm)) h₁ h₂ ?_ ?_
  · rwa [Side.point, hd, hk, e₄]
  · rwa [Side.point, hd, hk, e₅]

variable [DecidableEq K] [DecidableEq W]

/-- The sides and targets of all the checks that four points of `S` can give. All the simulator's queries will be among them,
which is the reason for the bound `2 M⁴`. -/
def suspects (F : Point K W → W) (S : Finset (Point K W)) : Finset (Side K W × W) :=
  ((Finset.univ : Finset Bool) ×ˢ S ×ˢ S ×ˢ S ×ˢ S).image fun (d, p₁, p₂, p₆, p₆') =>
    (⟨d, p₁.2.1, Point.input p₆ + Point.input p₆' + Point.input p₂ + F p₁, Point.input p₁⟩, Point.input p₆)

omit [Module F2 W] in
theorem card_suspects (S : Finset (Point K W)) : (suspects F S).card ≤ 2 * S.card ^ 4 :=
  Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring))

theorem Side.LiesIn.mem_suspects {c : Side K W} {S : Finset (Point K W)} (h : c.LiesIn F S) : (c, c.word F 6) ∈ suspects F S := by
  refine Finset.mem_image.2 ⟨(c.forward, c.point F 1, c.point F 2, c.point F 6, c.point F 6), ?_, ?_⟩
  · simp only [Finset.mem_product]
    exact ⟨Finset.mem_univ _, h 1 (by omega), h 2 (by omega), h 6 (by omega), h 6 (by omega)⟩
  · refine Prod.ext (Side.ext rfl rfl ?_ rfl) rfl
    show c.word F 6 + c.word F 6 + c.word F 2 + F (c.point F 1) = c.word F 0
    xor [c.word_step F 0]

namespace Scene
variable (R : Scene K W M)

/-- The equation is that of a queried chain. -/
structure Found (e : Equation K W) : Prop where
  mem : e.1 ∈ R.C
  rev : e.2 = e.1.rev R.F
  liesIn : e.1.LiesIn R.F R.S

/-- The scene is an attempt for the query `z`, from a true table and true equations. -/
structure IsAttempt (T₀ : Table K W) (found : List (Equation K W)) (z : Point K W) : Prop where
  final_eq : R.final = attempt M T₀ found z
  table_eq : R.T = {p | Defined T₀ p}
  entries : ∀ u ∈ T₀, R.F u.1 = u.2 ∧ u.1 ∈ R.S
  nodup : (T₀.map (·.1)).Nodup
  found : ∀ e ∈ found, R.Found e
  query : z ∈ R.S
  closed : Closed R.F R.S
  small : R.S.card ≤ M

/-- `T` is a stage of the attempt, and its entries stand for values of `F` at points of `S`. -/
structure Sound (T : Table K (Formal W M)) : Prop where
  pre : T <+: R.final
  length_le : T.length ≤ M
  nodup : (T.map (·.1)).Nodup
  input : ∀ {i : ℕ} {u}, T[i]? = some u → ∀ v, u.1.input.2 v ≠ 0 → Drawn T v ∧ v.val < i
  output : ∀ {u}, u ∈ T → R.Stands T u.2 (R.F (R.site u.1)) fun δ => δ (R.site u.1)
  mem : ∀ {u}, u ∈ T → R.site u.1 ∈ R.S

variable {R} {T : Table K (Formal W M)} {T₀ : Table K W} {found : List (Equation K W)} {z : Point K W} {e : Equation K W}

theorem IsAttempt.sound_start (h : R.IsAttempt T₀ found z) (pre : mapTable .const T₀ <+: R.final) :
    R.Sound (mapTable .const T₀) where
  pre := pre
  length_le := by
    have := Finset.card_le_card (s := (T₀.map (·.1)).toFinset) (t := R.S) fun p hp => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      exact (h.entries u hu).2
    rw [List.toFinset_card_of_nodup h.nodup] at this
    simpa [mapTable] using this.trans h.small
  nodup := by
    have := h.nodup.map (f := Point.map (Formal.const (M := M))) fun p q e => by
      simpa [Point.map, Formal.const, Prod.ext_iff] using e
    simpa [mapTable, Function.comp_def] using this
  input hu v n := by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hu)
    exact (n rfl).elim
  output m := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    rw [site_const]
    exact (stands_const _).congr (h.entries u hu).1.symm fun δ hδ => (hδ.table (h.table_eq ▸ ⟨u, hu, rfl⟩)).symm
  mem m := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
    simpa using (h.entries u hu).2

namespace Sound
variable (h : R.Sound T)
include h

omit [DecidableEq K] [DecidableEq W] in
theorem drawn_input {u} (hu : u ∈ T) (v) (n : u.1.input.2 v ≠ 0) : Drawn T v :=
  let ⟨_, hi⟩ := List.getElem?_of_mem hu; (h.input hi v n).1

omit [DecidableEq K] [DecidableEq W] in
theorem stands_input {u} (hu : u ∈ T) :
    R.Stands T u.1.input (u.1.input.eval R.truth) fun δ => u.1.input.2 ⬝ᵥ R.motion δ :=
  ⟨h.drawn_input hu, rfl, fun _ _ => rfl⟩

/-- An entry may be added at any point of `S`, with a new variable or with a value that is true. -/
protected theorem put {p y} (pre : put T p y <+: R.final) (drawn : ∀ v, p.input.2 v ≠ 0 → Drawn T v) (mem : R.site p ∈ R.S)
    (adapted : ∀ a, y = some a → R.Stands T a (R.F (R.site p)) fun δ => δ (R.site p)) : R.Sound (put T p y) := by
  unfold put at pre ⊢
  split_ifs at pre ⊢ with full
  · exact h
  obtain ⟨undefined, room⟩ := not_or.1 full
  have sub := List.prefix_append T [(p, y.getD (.var T.length))]
  have lift {v} (d : Drawn T v) := d.imp fun _ => getElem?_of_prefix sub
  refine ⟨pre, by simp; omega, ?_, fun {i u} hu v n => ?_, fun {u} hu => ?_, fun {u} hu => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb e => undefined ?_⟩
    obtain rfl : b = p := by simpa using hb
    exact List.mem_map.1 (e ▸ ha)
  · by_cases lt : i < T.length
    · exact (h.input (by rwa [List.getElem?_append_left lt] at hu) v n).imp lift id
    · rw [List.getElem?_append_right (by omega)] at hu
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hu)
      exact ⟨lift (drawn v n), by have := (drawn v n).lt; omega⟩
  · rcases List.mem_append.1 hu with hu | hu
    · exact (h.output hu).mono sub
    obtain rfl := List.mem_singleton.1 hu
    cases y with
    | some a => exact (adapted a rfl).mono sub
    | none =>
      let new : Fin M := ⟨T.length, by omega⟩
      have at_new : (T ++ [(p, Formal.var T.length)])[new.val]? = some (p, .var new) := by simp [new]
      have means := meaning_eq (getElem?_of_prefix pre at_new) fun v n => (drawn v n).lt
      have coeff (v) : (Formal.var T.length : Formal W M).2 v = if v = new then 1 else 0 := by simp [Formal.var, Fin.ext_iff, new]
      refine ⟨fun v n => ?_, ?_, fun δ _ => ?_⟩
      · obtain rfl : v = new := by_contra fun ne => n ((coeff v).trans (ite_eq_right ne))
        exact ⟨p, at_new⟩
      · have : R.truth new = R.F (R.site p) := by rw [truth, means, Expr.val, Formal.val_expr]; rfl
        simpa [Formal.eval, coeff, show (Formal.var T.length : Formal W M).1 = 0 from rfl] using this
      · have : R.motion δ new = δ (R.site p) := by rw [motion, means, Expr.change, Formal.val_expr]; rfl
        simpa [dotProduct, coeff] using this
  · rcases List.mem_append.1 hu with hu | hu
    exacts [h.mem hu, List.mem_singleton.1 hu ▸ mem]

/-- Tracing a chain through the formal table gives its true words. -/
theorem stands_trace {c : Side K W} : ∀ {j a}, trace T c j = some a → R.Stands T a (c.word R.F j) fun δ => c.drift R.F δ j
  | 0, _, e | 1, _, e => Option.some.inj e ▸ stands_const _
  | j + 2, _, e => by
    simp only [trace, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, b, hb, y, hy, rfl⟩ := e
    have out := h.output (mem_of_lookup hy)
    rw [show R.site (nthRound c.forward (j + 1), c.key, b) = c.point R.F (j + 1) from
      Prod.ext rfl (Prod.ext rfl (stands_trace hb).value)] at out
    exact (stands_trace ha).add out

/-- An adapted value is the true one. -/
theorem adapted (he : R.Found e) {j a} (hj : j < 6) (ha : trace T e.1 j = some a) (y)
    (hy : (trace T e.2 (5 - j)).map (a + ·) = some y) :
    R.Stands T y (R.F (e.1.point R.F (j + 1))) fun δ => δ (e.1.point R.F (j + 1)) := by
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hy
  rw [he.rev] at ha'
  refine ((h.stands_trace ha).add (h.stands_trace ha')).congr ?_ fun δ hδ => ?_
  · rw [Side.word_rev _ _ (j := j + 2) (by omega), Side.word_step, add_add_cancel_left]
  · rw [hδ.drift_rev he.mem (j := j + 2) (by omega), Side.drift, add_add_cancel_left]

protected theorem fill (he : R.Found e) {j} (hj : j < 6) (pre : fill e T j <+: R.final) : R.Sound (fill e T j) := by
  unfold fill at pre ⊢
  rcases ha : trace T e.1 j with _ | a
  · exact h
  rcases hb : trace T e.1 (j + 1) with _ | b
  · exact h
  rw [ha, hb] at pre
  have at_point : R.site (nthRound e.1.forward (j + 1), e.1.key, b) = e.1.point R.F (j + 1) :=
    Prod.ext rfl (Prod.ext rfl (h.stands_trace hb).value)
  exact h.put pre (h.stands_trace hb).drawn (at_point ▸ he.liesIn _ (by omega)) (at_point ▸ h.adapted he hj ha)

theorem fills (he : R.Found e) : ∀ j ≤ 6, (List.range j).foldl (fill e) T <+: R.final → R.Sound ((List.range j).foldl (fill e) T)
  | 0, _ => fun _ => h
  | j + 1, hj => by
    rw [List.range_succ, List.foldl_append]
    exact fun pre => (fills he j (by omega) (prefix_fill.trans pre)).fill he hj pre

protected theorem complete (he : R.Found e) : complete e T <+: R.final → R.Sound (complete e T) := by
  rw [complete]
  exact h.fills he 6 le_rfl

/-- A closure rule calls only for points of the closed set. -/
theorem of_required (closed : Closed R.F R.S) {p} (hp : p ∈ required T) :
    (∀ v, p.input.2 v ≠ 0 → Drawn T v) ∧ R.site p ∈ R.S := by
  simp only [required, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, mem_row] at hp
  obtain ⟨⟨d, k⟩, -, ⟨j, hj, u, hu, u', hu', u'', hu'', e, rfl⟩ | ⟨u₁, h₁, u₂, h₂, u₄, h₄, u₅, h₅, e, rfl⟩⟩ := hp
  · have next := (h.stands_input hu').add (h.output hu'')
    have := closed.length_words (List.mem_range.1 hj) (h.mem hu) (h.mem hu') (h.mem hu'')
      (((h.stands_input hu).add (h.output hu')).value.symm.trans (congrArg _ e))
    exact ⟨next.drawn, (congrArg (fun x => (_, k, x) ∈ R.S) next.value).mpr this⟩
  · have next := (h.stands_input h₁).add (h.output h₂)
    have := closed.meet_words (h.mem h₁) (h.mem h₂) (h.mem h₄) (h.mem h₅)
      (next.value.symm.trans ((congrArg _ e).trans ((h.stands_input h₅).add (h.output h₄)).value))
    exact ⟨next.drawn, (congrArg (fun x => (_, k, x) ∈ R.S) next.value).mpr this⟩

/-- A check of the first kind is at a chain of `S`, and one of the second kind is one of few. -/
theorem of_check (closed : Closed R.F R.S) {t} (ht : t ∈ checks T) :
    t.2 = none ∧ t.1.LiesIn R.F R.S ∨ ∃ x, t.2 = some x ∧ (t.1, x) ∈ suspects R.F R.S := by
  simp only [checks, List.mem_flatMap, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, mem_row] at ht
  obtain ⟨⟨d, k⟩, -, u₁, h₁, u₂, h₂, ⟨u₃, h₃, ⟨e, c₀, c₁⟩, rfl⟩ | ⟨u₆, h₆, u₆', h₆', ⟨c₀, c₁, c₆⟩, rfl⟩⟩ := ht
  · refine .inl ⟨rfl, ?_⟩
    have e₃ := ((h.stands_input h₁).add (h.output h₂)).value.symm.trans (congrArg _ e)
    have m₁ := h.mem h₁; have m₂ := h.mem h₂; have m₃ := h.mem h₃
    rw [← Formal.eval_concrete R.truth c₀, ← Formal.eval_concrete R.truth c₁, Formal.eval_add, (h.output h₁).value]
    simp only [site, Point.map, Point.input] at e₃ m₁ m₂ m₃ ⊢
    refine closed.liesIn 0 m₁ ?_ ?_ <;> simpa [Side.point, Side.word, add_assoc, ZModModule.add_self, e₃]
  · refine .inr ⟨_, rfl, Finset.mem_image.2 ⟨(d, _, _, _, _), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
      ⟨h.mem h₁, Finset.mem_product.2 ⟨h.mem h₂, Finset.mem_product.2 ⟨h.mem h₆, h.mem h₆'⟩⟩⟩⟩, ?_⟩⟩
    rw [← Formal.eval_concrete R.truth c₀, ← Formal.eval_concrete R.truth c₁, ← Formal.eval_concrete R.truth c₆,
      Formal.eval_add, Formal.eval_add, Formal.eval_add, (h.output h₁).value]
    rfl

end Sound

/-- **Every attempt is sound.** This is the substance of Lemma 16.9. -/
theorem IsAttempt.sound (h : R.IsAttempt T₀ found z) : R.Sound R.final := by
  have completed (es : List (Equation K W)) (hes : ∀ e ∈ es, R.Found e) :
      es.foldr complete (mapTable .const T₀) <+: R.final → R.Sound (es.foldr complete (mapTable .const T₀)) := by
    induction es with
    | nil => exact h.sound_start
    | cons e es ih =>
      rw [List.foldr_cons]
      exact fun pre => (ih (fun e m => hes e (.tail _ m)) (prefix_complete.trans pre)).complete (hes e (.head _)) pre
  set T := put (found.foldr complete (mapTable (Formal.const (M := M)) T₀)) (Point.map .const z) none
  have grown (m) : grow^[m] T <+: R.final → R.Sound (grow^[m] T) := by
    induction m with
    | zero =>
      exact fun pre => (completed found h.found (prefix_put.trans pre)).put pre (fun _ n => (n rfl).elim)
        (by simpa using h.query) nofun
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro pre
      have ih := ih (prefix_grow.trans pre)
      rcases grow_cases (grow^[m] T) with ⟨p, hp, -, e⟩ | ⟨-, e⟩ <;> rw [e] at pre ⊢
      exacts [ih.put pre (ih.of_required h.closed hp).1 (ih.of_required h.closed hp).2 nofun, ih]
  rw [h.final_eq]
  exact grown M (h.final_eq ▸ List.prefix_refl _)

end Scene

end SixRounds.Six
