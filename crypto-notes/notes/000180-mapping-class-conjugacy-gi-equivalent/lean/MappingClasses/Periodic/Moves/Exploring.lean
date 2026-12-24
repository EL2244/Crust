import MappingClasses.Periodic.Moves.Components
import MappingClasses.Periodic.Moves.Orbifold

/-!
# The group of a dessin is an orbifold group

We put the quotient together from one polygon, by gluing one edge at a time. The new edge brings in a new polygon, or is
folded in half, or is a band that splits a boundary circle, or a band that joins two. In each case the group of the part
that has been built keeps a standard system of generators. At the end, the boundary circles run around the punctures.
-/

noncomputable section

namespace MappingClasses

open Equiv

open Moves

namespace Dessin

variable {G X ι : Type} [Group G] [MulAction G X] (D : Dessin G X) {A A' E F F' R R' : List (X × G)} {x y z : X}
  {c e g : G}

open Classical in
/-- The walk along the boundary when only the edges in `E` are glued. It crosses these, and follows the others. -/
def walk (E : List (X × G)) : Perm X :=
  D.next * Function.Involutive.toPerm (fun z => if Covers D.rev E z then D.rev z else z) fun z => by
    by_cases h : Covers D.rev E z <;> simp [h, covers_apply D.rev_smul, D.rev_rev]

variable {D}

theorem walk_of_glued (h : Covers D.rev E z) : D.walk E z = D.next (D.rev z) := congrArg D.next (ite_eq_left h)

theorem walk_of_not_glued (h : ¬ Covers D.rev E z) : D.walk E z = D.next z := congrArg D.next (ite_eq_right h)

theorem equivariant_walk : Equivariant G (D.walk E) := fun g z => by
  by_cases h : Covers D.rev E z <;> simp [walk_of_glued, walk_of_not_glued, h, D.next_smul, D.rev_smul]

theorem exchanges_walk (new : ¬ Covers D.rev E x) (e : G) :
    Exchanges G (D.walk E) (D.walk ((x, e) :: E)) x (D.rev x) where
  before := equivariant_walk
  after := equivariant_walk
  left := by simp [walk_of_glued, walk_of_not_glued, SameCycleMod.refl, covers_apply D.rev_smul, new]
  right := by
    rw [walk_of_glued ((covers_apply D.rev_smul).2 (covers_cons.2 (.inl (.refl x)))), walk_of_not_glued new, D.rev_rev]
  elsewhere z hz := by
    by_cases h : Covers D.rev E z <;> simp [walk_of_glued, walk_of_not_glued, sameCycleMod_rev_iff, h, hz]

theorem Joined.of_walk (h : (D.walk E).SameCycle x y) : D.Joined E x y := fun _ next rev =>
  Eq.to_iff <| h.apply_eq_of_invariant fun z => by
    by_cases h : Covers D.rev E z <;> simp [walk_of_glued, walk_of_not_glued, h, next, rev]

theorem isMark_rev_one (ne : ¬ ∃ g : G, D.rev x = g • x) : IsMark D.rev x (1 : G) :=
  ⟨2, two_pos, by simp [pow_two, D.rev_rev], fun j _ _ g eq => ne ⟨g, by simpa [show j = 1 by omega] using eq⟩⟩

/-- The marks of the boundary circles `R` and of the cone points `C`, with their orders. -/
def holeList (R C : List (X × G)) : List (G × ℕ) := R.map (fun p => (p.2⁻¹, 0)) ++ C.map fun p => (p.2, orderOf p.2)

variable (D) in
/-- A connected part of the quotient, which contains `x`. It is made of the polygons `F`, glued along the edges `E`, and
has the boundary circles `R`. -/
structure Stage (x : X) (F E R : List (X × G)) : Prop where
  polygons : Distinct D.next F
  edges : Distinct D.rev E
  circles : Distinct (D.walk E) R
  covers : ∀ z, Covers (D.walk E) R z ↔ Covers D.next F z
  glued : ∀ z, Covers D.rev E z → Covers D.next F z
  base : Covers D.next F x
  joined : ∀ p ∈ R, D.Joined E x p.1
  isOrbifold : IsOrbifold (D.group E x) (holeList R (F ++ E))

/-- We begin with one polygon, which is a disc with at most one cone point. -/
theorem stage_polygon (mark : IsMark D.next x c) : D.Stage x [(x, c)] [] [(x, c)] := by
  have walk : D.walk [] = D.next := Equiv.ext fun _ => walk_of_not_glued covers_nil
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa [holeList, group_nil mark] using IsOrbifold.disc.split (independent_bot mark)⟩ <;>
    simp [walk, distinct_cons, mark, SameCycleMod.refl, Joined.refl]

namespace Stage

theorem perm (h : D.Stage x F E R) (perm : R.Perm R') : D.Stage x F E R' :=
  { h with
    circles := h.circles.perm equivariant_walk perm
    covers := fun z => by simpa only [Covers, perm.mem_iff] using h.covers z
    joined := fun p mem => h.joined p (perm.mem_iff.2 mem)
    isOrbifold := h.isOrbifold.perm ((perm.map _).append_right _) }

theorem rebase (h : D.Stage x F E R) (joined : D.Joined E x y) : D.Stage y F E R :=
  { h with
    base := (joined _ (fun _ => covers_apply D.next_smul) fun z hz =>
      iff_of_true (h.glued _ ((covers_apply D.rev_smul).2 hz)) (h.glued z hz)).1 h.base
    joined := fun p mem => joined.symm.trans (h.joined p mem)
    isOrbifold := joined.group_eq ▸ h.isOrbifold }

/-- A boundary circle can be listed by any of its points in the component. -/
theorem move (h : D.Stage x F E ((y, c) :: R)) (same : SameCycleMod G (D.walk E) y z) (joined : D.Joined E x z) :
    ∃ c', D.Stage x F E ((z, c') :: R) := by
  obtain ⟨mark, new, rest⟩ := distinct_cons.1 h.circles
  obtain ⟨near, others⟩ := List.forall_mem_cons.1 h.joined
  obtain ⟨c', mark'⟩ := exists_isMark (equivariant_walk (D := D) (E := E)) D.finite z
  have back := same.symm equivariant_walk
  have ⟨k, g, eq⟩ := same
  obtain rfl : c = _ := mark.eq_conj equivariant_walk D.free mark' ⟨k, eq⟩
  exact ⟨c', { h with
    circles := distinct_cons.2 ⟨mark', mt (·.trans equivariant_walk back) new, rest⟩
    covers := fun w => by
      rw [← h.covers, covers_cons, covers_cons]
      exact or_congr_left ⟨same.trans equivariant_walk, back.trans equivariant_walk⟩
    joined := List.forall_mem_cons.2 ⟨joined, others⟩
    isOrbifold := IsOrbifold.of_conj (g := g) (by simpa [holeList, mul_assoc] using h.isOrbifold)
      ((mem_group_iff near joined).2 (.of_walk ⟨k, eq⟩)) }⟩

/-- Gluing the edge `x` replaces the circles through its two sides by new ones, `A'`, and leaves the others, `R`,
alone. -/
theorem glue (h : D.Stage x F E ((x, c) :: A ++ R)) (new : ¬ Covers D.rev E x) (edge : IsMark D.rev x e)
    (old : ∀ z, Covers (D.walk E) A z → SameCycleMod G (D.walk E) (D.rev x) z) (alone : ¬ Covers (D.walk E) R (D.rev x))
    (polygons : Distinct D.next F')
    (more : ∀ z, Covers D.next F' z ↔ SameCycleMod G (D.walk E) (D.rev x) z ∨ Covers D.next F z)
    (circles : Distinct (D.walk ((x, e) :: E)) A') (points : ∀ p ∈ A', p.1 = x ∨ p.1 = D.rev x)
    (covers : Covers (D.walk ((x, e) :: E)) A' x ∧ Covers (D.walk ((x, e) :: E)) A' (D.rev x))
    (isOrbifold : IsOrbifold (D.group ((x, e) :: E) x) (holeList (A' ++ R) (F' ++ (x, e) :: E))) :
    D.Stage x F' ((x, e) :: E) (A' ++ R) := by
  have exchanges := exchanges_walk new e
  obtain ⟨-, first, rest⟩ := distinct_cons.1 h.circles
  replace first : ¬ Covers (D.walk E) R x := fun hx => first (covers_append.2 (.inr hx))
  have agree {p} := exchanges.agree (p := p) first alone
  have same (z) : Covers (D.walk ((x, e) :: E)) R z ↔ Covers (D.walk E) R z :=
    exists_congr fun _ => and_congr_right fun mem => sameCycleMod_iff_of_agree (agree mem)
  refine ⟨polygons, distinct_cons.2 ⟨edge, new, h.edges⟩, ⟨?_, ?_⟩, fun z => ?_, fun z hz => ?_,
    (more x).2 (.inr h.base), ?_, isOrbifold⟩
  · exact List.forall_mem_append.2
      ⟨circles.isMark, fun p mem => (isMark_iff_of_agree (agree mem)).2 (rest.isMark p (by simp [mem]))⟩
  · refine List.pairwise_append.2 ⟨circles.pairwise, (List.pairwise_append.1 rest.pairwise).2.1.imp_of_mem
      fun _ mem => mt (sameCycleMod_iff_of_agree (agree mem)).1, fun p hp q hq meets => ?_⟩
    have := (same _).1 ⟨q, hq, meets⟩
    exact (points p hp).elim (fun eq => first (eq ▸ this)) fun eq => alone (eq ▸ this)
  · have touches : Covers (D.walk ((x, e) :: E)) A' z ↔ _ := .trans
      ⟨fun ⟨p, hp, meets⟩ => by obtain eq | eq := points p hp <;> rw [eq] at meets <;> simp [meets],
        Or.rec (covers.1.trans equivariant_walk) (covers.2.trans equivariant_walk)⟩ exchanges.touches_iff
    have := old z
    simp only [more, ← h.covers, covers_append, covers_cons, same, touches]
    grind only
  · rw [covers_cons, sameCycleMod_rev_iff] at hz
    obtain (⟨g, rfl⟩ | ⟨g, rfl⟩) | hz := hz
    exacts [by simp [more, h.base], by simp [more, SameCycleMod.refl], (more z).2 (.inr (h.glued z hz))]
  · refine List.forall_mem_append.2 ⟨fun p hp => ?_, fun p mem => (h.joined p (by simp [mem])).cons⟩
    obtain eq | eq := points p hp <;> rw [eq]
    exacts [.refl x, .across]

private theorem no_more (h : D.Stage x F E R) (old : Covers D.next F y) (z : X) :
    Covers D.next F z ↔ SameCycleMod G (D.walk E) y z ∨ Covers D.next F z :=
  ⟨.inr, Or.rec (fun same => (h.covers z).1 (((h.covers y).2 old).trans equivariant_walk same)) id⟩

/-! ## The four cases -/

section
variable (h : D.Stage x F E ((x, c) :: R)) (new : ¬ Covers D.rev E x)
include h new

/-- The edge brings in a new polygon. Its centre is a new hole. -/
theorem glue_polygon (beyond : ¬ Covers D.next F (D.rev x)) : ∃ e F' R', D.Stage x F' ((x, e) :: E) R' := by
  have away {z} (hz : Covers D.next F z) : ¬ SameCycleMod G D.next (D.rev x) z :=
    fun same => beyond (hz.trans D.next_smul (same.symm D.next_smul))
  have fresh : D.Fresh E x (D.rev x) := ⟨fun z hz => away (h.glued z hz), away h.base⟩
  have agree (z) : D.next.SameCycle (D.rev x) z → D.walk E z = D.next z :=
    fun ⟨k, eq⟩ => walk_of_not_glued (fresh.glued z · ⟨k, 1, by simpa⟩)
  obtain ⟨t, mark⟩ := exists_isMark D.next_smul D.finite (D.rev x)
  obtain ⟨apart, alone⟩ := not_or.1 (mt covers_cons.2 (mt (h.covers _).1 beyond))
  obtain ⟨mark', same⟩ :=
    (exchanges_walk new 1).join apart (distinct_cons.1 h.circles).1 ((isMark_iff_of_agree agree).2 mark)
  refine ⟨1, (D.rev x, t) :: F, _, glue (A := []) (A' := [(x, t * c)]) h new
    (isMark_rev_one fun ⟨g, eq⟩ => beyond (by simp [eq, h.base])) (by simp) alone
    (distinct_cons.2 ⟨mark, beyond, h.polygons⟩) (by simp [sameCycleMod_iff_of_agree agree])
    (by simpa [distinct_cons] using mark') (by simp) (by simp [same, SameCycleMod.refl]) ?_⟩
  rw [fresh.group_cons mark]
  refine (IsOrbifold.split h.isOrbifold (fresh.independent mark)).one_cons.perm ?_
  classical simp [holeList, List.perm_iff_count, List.count_cons]
  omega

/-- The edge is folded in half. Its midpoint is a new hole. -/
theorem glue_fold {t : G} (eq : D.rev x = t • x) : ∃ e F' R', D.Stage x F' ((x, e) :: E) R' := by
  obtain ⟨mark, alone, -⟩ := distinct_cons.1 h.circles
  have two : t ^ 2 = 1 :=
    D.free.eq_one_of_smul (x := x) (by rw [pow_two, mul_smul, ← eq, ← D.rev_smul, ← eq, D.rev_rev])
  refine ⟨t, F, _, glue (A := []) (A' := [(x, t * c)]) h new (isMark_iff_leads.2 (eq ▸ leads_apply)) (by simp)
    (by simpa [eq] using alone) h.polygons (h.no_more (by simp [eq, h.base]))
    (by simpa [distinct_cons] using (exchanges_walk new t).fold eq mark) (by simp) (by simp [eq, SameCycleMod.refl]) ?_⟩
  rw [group_cons_of_joined (g := t⁻¹) (by simp [eq, Joined.refl]), inv_inv]
  refine (IsOrbifold.split h.isOrbifold (independent_of_joined new (.refl x) eq (pow_orderOf_eq_one t)
    fun _ => ⟨rfl, orderOf_dvd_of_pow_eq_one two⟩)).perm ?_
  classical simp [holeList, List.perm_iff_count, List.count_cons]
  omega

/-- The edge is a band that splits a boundary circle. -/
theorem glue_split (ne : ¬ ∃ g : G, D.rev x = g • x) (same : SameCycleMod G (D.walk E) x (D.rev x)) :
    ∃ e F' R', D.Stage x F' ((x, e) :: E) R' := by
  obtain ⟨mark, alone, -⟩ := distinct_cons.1 h.circles
  obtain ⟨_, mark'⟩ := exists_isMark (equivariant_walk (D := D) (E := E)) D.finite (D.rev x)
  obtain ⟨a, b, path, product, ha, hb, apart⟩ := (exchanges_walk new 1).split ne same mark mark'
  obtain rfl : c = a * b := mark.unique D.free product
  refine ⟨1, F, _, glue (A := []) (A' := [(D.rev x, a), (x, b)]) h new (isMark_rev_one ne) (by simp)
    (mt (·.trans equivariant_walk (same.symm equivariant_walk)) alone) h.polygons
    (h.no_more ((h.covers _).1 (by simp [same]))) (by simp [distinct_cons, ha, hb, apart]) (by simp)
    (by simp [SameCycleMod.refl]) ?_⟩
  rw [group_cons_of_joined (.of_walk path)]
  refine (IsOrbifold.split h.isOrbifold (independent_of_joined (t := a⁻¹) new (.of_walk path) (by simp) (pow_zero _)
    (ne · |>.elim))).one_cons.perm ?_
  classical simp [holeList, List.perm_iff_count, List.count_cons]
  omega

/-- The edge is a band that joins two boundary circles. -/
theorem glue_join (other : Covers (D.walk E) R (D.rev x)) : ∃ e F' R', D.Stage x F' ((x, e) :: E) R' := by
  classical
  obtain ⟨mark, alone, -⟩ := distinct_cons.1 h.circles
  have apart : ¬ SameCycleMod G (D.walk E) x (D.rev x) :=
    fun same => alone (other.trans equivariant_walk (same.symm equivariant_walk))
  have ne : ¬ ∃ g : G, D.rev x = g • x := fun ⟨g, eq⟩ => apart (by simp [eq, SameCycleMod.refl])
  obtain ⟨⟨y, c'⟩, mem, same⟩ := other
  have ⟨k, g, eq⟩ := same
  have joined := (h.joined (y, c') (by simp [mem])).trans (.of_walk ⟨k, eq⟩)
  replace h := h.perm ((List.perm_cons_erase mem).cons _)
  obtain ⟨mark', alone', -⟩ := distinct_cons.1 (distinct_cons.1 h.circles).2.2
  replace mark' := (mark'.of_sameCycle equivariant_walk ⟨k, eq⟩).smul equivariant_walk g⁻¹
  rw [inv_smul_smul] at mark'
  obtain ⟨product, one⟩ := (exchanges_walk new 1).join apart mark mark'
  have back := same.symm equivariant_walk
  refine ⟨1, F, _, glue (A := [(y, c')]) (A' := [(x, g⁻¹ * c' * g * c)]) h new (isMark_rev_one ne)
    (fun z hz => back.trans equivariant_walk (by simpa using hz)) (mt (·.trans equivariant_walk back) alone') h.polygons
    (h.no_more ((h.covers _).1 ⟨_, by simp, same⟩)) (by simpa [distinct_cons] using product) (by simp)
    (by simp [one, SameCycleMod.refl]) ?_⟩
  rw [group_cons_of_joined joined]
  refine (IsOrbifold.join h.isOrbifold (independent_of_joined (t := g⁻¹) new joined (by simp) (pow_zero _)
    (ne · |>.elim))).one_cons.perm ?_
  simp [holeList, List.perm_iff_count, List.count_cons, mul_assoc]
  omega

end

/-- Any edge at the boundary can be glued. -/
theorem exists_glue (h : D.Stage x F E R) (new : ¬ Covers D.rev E x) : ∃ e F' R', D.Stage x F' ((x, e) :: E) R' := by
  classical
  obtain ⟨p, mem, same⟩ := (h.covers x).2 h.base
  obtain ⟨c, h⟩ := (h.perm (List.perm_cons_erase mem)).move same (.refl x)
  by_cases fold : ∃ t : G, D.rev x = t • x
  · exact h.glue_fold new fold.choose_spec
  by_cases old : Covers D.next F (D.rev x)
  · exact (covers_cons.1 ((h.covers _).2 old)).elim (h.glue_split new fold) (h.glue_join new)
  · exact h.glue_polygon new old

/-- There are finitely many orbits of edges, so in the end all are glued. -/
theorem exists_complete (h : D.Stage x F E R) (todo : Finset X)
    (rest : ∀ z, ¬ Covers D.rev E z → ∃ g : G, g • z ∈ todo) :
    ∃ x F E R, D.Stage x F E R ∧ ∀ z, D.Joined E x z → Covers D.rev E z := by
  classical
  induction todo using Finset.strongInductionOn generalizing x F E R with | _ todo ih
  by_cases done : ∀ z, D.Joined E x z → Covers D.rev E z
  · exact ⟨x, F, E, R, h, done⟩
  obtain ⟨y, joined, new⟩ : ∃ y, D.Joined E x y ∧ ¬ Covers D.rev E y := by simpa using done
  obtain ⟨e, F', R', h'⟩ := (h.rebase joined).exists_glue new
  obtain ⟨g, mem⟩ := rest y new
  refine ih _ (Finset.erase_ssubset mem) h' fun z hz => ?_
  rw [covers_cons, not_or] at hz
  exact (rest z hz.2).imp fun g' => Finset.mem_erase.2 ∘ .intro fun eq =>
    hz.1 (SameCycleMod.smul_iff.1 (eq ▸ SameCycleMod.smul_iff.2 (.refl y)))

end Stage

/-! ## The whole quotient -/

variable (D) in
/-- The group has a standard system with one hole for each polygon, edge and vertex of the quotient. -/
theorem exists_isOrbifold : ∃ R : Fin 3 → List (X × G), (∀ s, Distinct (D.σ s) (R s) ∧ ∀ z, Covers (D.σ s) (R s) z) ∧
    IsOrbifold ⊤ ((R 2 ++ (R 0 ++ R 1)).map fun p => (p.2, orderOf p.2)) := by
  obtain ⟨x⟩ := D.nonempty
  obtain ⟨c, mark⟩ := exists_isMark D.next_smul D.finite x
  obtain ⟨todo, meets⟩ := D.finite
  obtain ⟨x, F, E, R, h, done⟩ := (stage_polygon mark).exists_complete todo fun z _ => meets z
  have joined (z) : D.Joined E x z := by
    induction D.connected x z with
    | refl => exact .refl x
    | tail _ step ih =>
      obtain rfl | rfl := step
      exacts [(Joined.rev_iff (done _ ih)).2 ih, Joined.next_iff.2 ih]
  have glued (z) := done z (joined z)
  have walk : D.walk E = D.next * D.rev := Equiv.ext fun z => walk_of_glued (glued z)
  have turn : D.σ 2 = (D.walk E)⁻¹ := walk ▸ rfl
  refine ⟨fun | 0 => F | 1 => E | 2 => R.map fun p => (p.1, p.2⁻¹),
    fun | 0 => ⟨h.polygons, fun z => h.glued z (glued z)⟩ | 1 => ⟨h.edges, glued⟩ | 2 => ?_, ?_⟩
  · rw [turn]
    refine ⟨⟨List.forall_mem_map.2 fun p mem => (h.circles.isMark p mem).inv equivariant_walk,
      h.circles.pairwise.map _ fun _ _ => mt SameCycleMod.inv_iff.1⟩, fun z => ?_⟩
    obtain ⟨p, mem, same⟩ := (h.covers z).2 (h.glued z (glued z))
    exact ⟨_, List.mem_map_of_mem mem, SameCycleMod.inv_iff.2 same⟩
  · rw [← show D.group E x = ⊤ from eq_top_iff.2 fun g _ => joined _, List.map_append, List.map_map,
      List.map_congr_left (g := fun p => (p.2⁻¹, 0)) fun p mem => ?_]
    · exact h.isOrbifold
    · simp only [Function.comp_apply, orderOf_inv,
        (h.circles.isMark p mem).orderOf_eq_zero equivariant_walk (walk ▸ D.ideal p.1)]

/-- **The group of a dessin has a standard system.** Its holes can be any given marks of the cone points and
punctures. -/
theorem Marks.isOrbifold {m : ι → G} (h : D.Marks m) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧ IsOrbifold ⊤ (l.map fun i => (m i, orderOf (m i))) := by
  obtain ⟨s, x, marks, once⟩ := h
  -- For one kind of cycle at a time, drop the trivial marks and conjugate the others.
  have replace {t R} (distinct : Distinct (D.σ t) R) : ∃ l : List ι, l.Nodup ∧
      (∀ i, i ∈ l ↔ s i = t ∧ Covers (D.σ t) R (x i)) ∧ ∀ C, IsOrbifold ⊤ (R.map (fun p => (p.2, orderOf p.2)) ++ C) →
        IsOrbifold ⊤ (C ++ l.map fun i => (m i, orderOf (m i))) := by
    have hσ := D.equivariant_σ t
    induction R with
    | nil => exact ⟨[], by simp⟩
    | cons p R ih =>
      obtain ⟨mark, new, rest⟩ := distinct_cons.1 distinct
      obtain ⟨l, nodup, mem, ih⟩ := ih rest
      have conj (i) (kind : s i = t) : SameCycleMod G (D.σ t) p.1 (x i) → ∃ g, p.2 = g * m i * g⁻¹ :=
        fun ⟨k, g, eq⟩ => ⟨g, mark.eq_conj hσ D.free (kind ▸ (marks i).1) ⟨k, eq⟩⟩
      by_cases one : p.2 = 1
      · refine ⟨l, nodup, fun i => ?_, fun C hC => ih C (.of_one (by simpa [one] using hC))⟩
        rw [mem, covers_cons]
        refine and_congr_right fun kind => (or_iff_right fun same => ?_).symm
        obtain ⟨g, eq⟩ := conj i kind same
        exact (marks i).2 (by simpa [one] using eq.symm)
      obtain ⟨i, ⟨kind, same⟩, unique⟩ := once t _ _ mark one
      obtain ⟨g, eq⟩ := conj i kind (same.symm hσ)
      have order : orderOf (g * m i * g⁻¹) = orderOf (m i) := (MulAut.conj g).orderOf_eq _
      refine ⟨i :: l, List.nodup_cons.2 ⟨fun hi => new (((mem i).1 hi).2.trans hσ same), nodup⟩, fun j => ?_,
        fun C hC => ?_⟩
      · rw [List.mem_cons, mem, covers_cons, and_or_left]
        exact or_congr_left ⟨fun eq => eq ▸ ⟨kind, same.symm hσ⟩, fun hj => unique j ⟨hj.1, hj.2.symm hσ⟩⟩
      · rw [List.map_cons, eq, order] at hC
        exact (ih _ ((IsOrbifold.of_conj hC trivial).perm List.perm_middle.symm)).perm List.perm_middle.symm
  obtain ⟨R, all, orbifold⟩ := D.exists_isOrbifold
  choose l nodup mem step using fun t => replace (all t).1
  simp only [(all _).2, and_true] at mem
  refine ⟨l 2 ++ l 0 ++ l 1, ?_, fun i => ?_, ?_⟩
  · simp only [List.nodup_append, nodup, List.mem_append, mem]
    grind only
  · simp only [List.mem_append, mem]
    omega
  · simp only [List.map_append] at orbifold ⊢
    exact step 1 _ (List.append_assoc .. ▸ step 0 _ (List.append_assoc .. ▸ step 2 _ orbifold))

end Dessin

end MappingClasses
