import MappingClasses.Periodic.Moves.Marks

/-!
# Splitting and joining cycles

The boundary circles of a partly glued surface are the cycles of a permutation of its edges. When the edges `x` and `y`
are glued, this permutation is multiplied by a transposition. That splits one cycle or joins two, and the mark of the
long cycle is the product of the marks of the short ones. The other cycles stay as they are.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Moves

variable {G X : Type} [Group G] [MulAction G X] {σ τ : Perm X} {x y z : X} {c c' t : G} {p : X × G}
  {R R' : List (X × G)}

/-! ## Lists of cycles -/

/-- The point `z` lies over one of the listed cycles. Each is listed by a point and its mark. -/
def Covers (σ : Perm X) (R : List (X × G)) (z : X) : Prop := ∃ p ∈ R, SameCycleMod G σ p.1 z

@[simp] theorem covers_nil : ¬ Covers σ ([] : List (X × G)) z := by simp [Covers]

@[simp] theorem covers_cons : Covers σ (p :: R) z ↔ SameCycleMod G σ p.1 z ∨ Covers σ R z := by
  simp only [Covers, List.mem_cons, exists_eq_or_imp]

@[simp] theorem covers_append : Covers σ (R ++ R') z ↔ Covers σ R z ∨ Covers σ R' z := by
  simp only [Covers, List.mem_append, or_and_right, exists_or]

@[simp] theorem covers_smul : Covers σ R (t • z) ↔ Covers σ R z := by simp only [Covers, SameCycleMod.smul_iff]

theorem covers_apply (hσ : Equivariant G σ) : Covers σ R (σ z) ↔ Covers σ R z := by
  simp only [Covers, SameCycleMod.apply_iff hσ]

theorem Covers.trans (hσ : Equivariant G σ) (h : Covers σ R x) (same : SameCycleMod G σ x y) : Covers σ R y :=
  h.imp fun _ => And.imp_right (·.trans hσ same)

/-- The marks in the list are right, and no cycle is listed twice. -/
structure Distinct (σ : Perm X) (R : List (X × G)) : Prop where
  isMark : ∀ p ∈ R, IsMark σ p.1 p.2
  pairwise : R.Pairwise fun p q => ¬ SameCycleMod G σ q.1 p.1

@[simp] theorem distinct_nil : Distinct σ ([] : List (X × G)) := ⟨by simp, .nil⟩

theorem distinct_cons : Distinct σ (p :: R) ↔ IsMark σ p.1 p.2 ∧ ¬ Covers σ R p.1 ∧ Distinct σ R := by
  constructor
  · rintro ⟨marks, _ | ⟨new, rest⟩⟩
    rw [List.forall_mem_cons] at marks
    exact ⟨marks.1, fun ⟨q, mem, same⟩ => new q mem same, marks.2, rest⟩
  · exact fun ⟨mark, new, h⟩ =>
      ⟨List.forall_mem_cons.2 ⟨mark, h.isMark⟩, .cons (fun q mem same => new ⟨q, mem, same⟩) h.pairwise⟩

theorem Distinct.perm (hσ : Equivariant G σ) (h : Distinct σ R) (perm : R.Perm R') : Distinct σ R' :=
  ⟨fun p mem => h.isMark p (perm.mem_iff.2 mem), perm.pairwise h.pairwise (mt (·.symm hσ))⟩

/-! ## Cycles that do not change -/

section
variable (agree : ∀ z, σ.SameCycle x z → τ z = σ z)
include agree

theorem zpow_eq_of_agree (k : ℤ) : (τ ^ k) x = (σ ^ k) x := by
  have step (k : ℤ) : (τ ^ (1 + k)) x = (σ ^ (1 + k)) x ↔ (τ ^ k) x = (σ ^ k) x := by
    simp only [zpow_add, zpow_one, Perm.mul_apply]
    rw [← agree _ ⟨k, rfl⟩, τ.injective.eq_iff]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => simpa only [add_comm] using (step k).2 ih
  | pred k ih => exact (step _).1 (by rwa [add_sub_cancel])

theorem sameCycleMod_iff_of_agree : SameCycleMod G τ x y ↔ SameCycleMod G σ x y := by
  simp only [SameCycleMod, zpow_eq_of_agree agree]

theorem isMark_iff_of_agree : IsMark τ x c ↔ IsMark σ x c := by
  simp only [IsMark, ← zpow_natCast, zpow_eq_of_agree agree]

end

/-! ## A transposition -/

variable (G) in
/-- `z` lies in the orbit of `x` or in that of `y`. -/
def Either (x y z : X) : Prop := (∃ g : G, z = g • x) ∨ ∃ g : G, z = g • y

theorem either_smul : Either G x y (t • z) ↔ Either G x y z := by simp only [Either, exists_smul_eq_iff]

variable (G) in
/-- `τ` comes from `σ` by exchanging the successors of `x` and `y`, and those of their translates. -/
structure Exchanges (σ τ : Perm X) (x y : X) : Prop where
  before : Equivariant G σ
  after : Equivariant G τ
  left : τ x = σ y
  right : τ y = σ x
  elsewhere : ∀ z, ¬ Either G x y z → τ z = σ z

namespace Exchanges

variable (h : Exchanges G σ τ x y)
include h

theorem symm : Exchanges G τ σ x y :=
  ⟨h.after, h.before, h.right.symm, h.left.symm, fun z hz => (h.elsewhere z hz).symm⟩

private theorem touches (old : SameCycleMod G σ x z ∨ SameCycleMod G σ y z) :
    SameCycleMod G τ x z ∨ SameCycleMod G τ y z := by
  have iff {a : X} (same : SameCycleMod G σ a z) :=
    same.iff_of_invariant (p := fun z => SameCycleMod G τ x z ∨ SameCycleMod G τ y z) (by simp) fun z => by
      by_cases hz : Either G x y z
      · obtain ⟨g, rfl⟩ | ⟨g, rfl⟩ := hz <;>
          simp [h.before g, ← h.left, ← h.right, SameCycleMod.apply_iff h.after, SameCycleMod.refl]
      · simp only [← h.elsewhere z hz, SameCycleMod.apply_iff h.after]
  exact old.elim (fun same => (iff same).1 (.inl (.refl _))) fun same => (iff same).1 (.inr (.refl _))

/-- The cycles through `x` and `y` cover the same points as before. -/
theorem touches_iff : SameCycleMod G τ x z ∨ SameCycleMod G τ y z ↔ SameCycleMod G σ x z ∨ SameCycleMod G σ y z :=
  ⟨h.symm.touches, h.touches⟩

/-- The other cycles do not change. -/
theorem agree (hx : ¬ Covers σ R x) (hy : ¬ Covers σ R y) (mem : p ∈ R) (z : X) : σ.SameCycle p.1 z → τ z = σ z :=
  fun ⟨k, eq⟩ => h.elsewhere z fun either =>
    either.elim (fun ⟨g, hz⟩ => hx ⟨p, mem, k, g, hz ▸ eq⟩) fun ⟨g, hz⟩ => hy ⟨p, mem, k, g, hz ▸ eq⟩

theorem leads {a b : X} (start : τ a = σ b) : Leads σ (Either G x y) b z → Leads τ (Either G x y) a z := by
  rintro ⟨k, pos, rfl, avoids⟩
  have same (j : ℕ) (pos : 0 < j) : j ≤ k → (τ ^ j) a = (σ ^ j) b := by
    induction j, pos using Nat.le_induction with
    | base => exact fun _ => by simpa using start
    | succ j pos ih =>
      intro le
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega), h.elsewhere _ (avoids j pos le)]
  exact ⟨k, pos, same k pos le_rfl, fun j pos lt => same j pos lt.le ▸ avoids j pos lt⟩

/-- If the two points lie in one orbit, only the mark changes. -/
theorem fold (eq : y = t • x) (mark : IsMark σ x c) : IsMark τ x (t * c) := by
  subst eq
  have tour : Leads σ (Either G x (t • x)) x (c • x) :=
    (isMark_iff_leads.1 mark).mono fun _ _ either => either.elim id fun ⟨g, eq⟩ => ⟨g * t, by rw [eq, mul_smul]⟩
  rw [isMark_iff_leads, mul_smul]
  exact (h.leads h.left (tour.smul h.before (fun _ _ => either_smul.1) t)).mono fun _ _ => .inl

end Exchanges

/-- The mark of a cycle that passes from `x` to `y` and back. -/
theorem isMark_of_leads (hσ : Equivariant G σ) (ne : ¬ ∃ g : G, y = g • x) (there : Leads σ (Either G x y) x (c • y))
    (back : Leads σ (Either G x y) y (c' • x)) : IsMark σ x (c * c') := by
  rw [isMark_iff_leads, mul_smul]
  exact (there.mono fun _ _ => .inl).trans (mt exists_smul_eq_iff.1 ne)
    ((back.smul hσ (fun _ _ => either_smul.1) c).mono fun _ _ => .inl)

/-- A cycle that closes up before it meets the orbit of `y` never meets it. -/
theorem Leads.not_sameCycleMod (hσ : Equivariant G σ) (ne : ¬ ∃ g : G, y = g • x)
    (h : Leads σ (Either G x y) x (c • x)) : ¬ SameCycleMod G σ x y := fun ⟨_, g, eq⟩ =>
  let ⟨_, eq'⟩ := h.eq_zpow_smul hσ (fun _ _ => either_smul.1) (.inr ⟨g, eq⟩)
  ne (exists_smul_eq_iff.1 ⟨_, eq.symm.trans eq'⟩)

theorem exists_leads_of_sameCycleMod (hσ : Equivariant G σ) (ne : ¬ ∃ g : G, y = g • x) (mark : IsMark σ x c)
    (same : SameCycleMod G σ x y) : ∃ a : G, Leads σ (Either G x y) x (a • y) := by
  obtain ⟨_, ⟨a, rfl⟩ | ⟨a, rfl⟩, leads⟩ :=
    exists_leads (σ := σ) (x := x) (M := Either G x y) (mark.imp fun _ h => ⟨h.1, .inl ⟨c, h.2.1⟩⟩)
  exacts [(leads.not_sameCycleMod hσ ne same).elim, ⟨a, leads⟩]

/-- Two cycles are joined. -/
theorem Exchanges.join (h : Exchanges G σ τ x y) (apart : ¬ SameCycleMod G σ x y) (mark : IsMark σ x c)
    (mark' : IsMark σ y c') : IsMark τ x (c' * c) ∧ SameCycleMod G τ x y := by
  have there := h.leads h.left <| (isMark_iff_leads.1 mark').mono fun _ ⟨k, eq⟩ either =>
    either.resolve_left fun ⟨g, hz⟩ => apart (.symm h.before ⟨k, g, hz ▸ eq⟩)
  have back := h.leads h.right <| (isMark_iff_leads.1 mark).mono fun _ ⟨k, eq⟩ either =>
    either.resolve_right fun ⟨g, hz⟩ => apart ⟨k, g, hz ▸ eq⟩
  exact ⟨isMark_of_leads h.after (fun ⟨g, eq⟩ => apart (eq ▸ SameCycleMod.smul_iff.2 (.refl x))) there back,
    there.sameCycle.imp fun _ eq => ⟨c', eq⟩⟩

/-- One cycle is split. -/
theorem Exchanges.split (h : Exchanges G σ τ x y) (ne : ¬ ∃ g : G, y = g • x) (same : SameCycleMod G σ x y)
    (mark : IsMark σ x c) (mark' : IsMark σ y c') : ∃ a b : G,
      σ.SameCycle x (a • y) ∧ IsMark σ x (a * b) ∧ IsMark τ y a ∧ IsMark τ x b ∧ ¬ SameCycleMod G τ x y := by
  obtain ⟨a, there⟩ := exists_leads_of_sameCycleMod h.before ne mark same
  obtain ⟨b, back⟩ := exists_leads_of_sameCycleMod h.before (fun ⟨g, eq⟩ => ne ⟨g⁻¹, by simp [eq]⟩) mark'
    (same.symm h.before)
  replace back : Leads σ (Either G x y) y (b • x) := back.mono fun _ _ => Or.symm
  exact ⟨a, b, there.sameCycle, isMark_of_leads h.before ne there back,
    isMark_iff_leads.2 ((h.leads h.right there).mono fun _ _ => .inr),
    isMark_iff_leads.2 ((h.leads h.left back).mono fun _ _ => .inl), (h.leads h.left back).not_sameCycleMod h.after ne⟩

end Moves

end MappingClasses
