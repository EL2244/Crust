import BraidConjugacy.Rotation.DisjointOrbit
import BraidConjugacy.Rotation.Planar
import BraidConjugacy.Rotation.Ring
import BraidConjugacy.Leaf.Disc

/-!
# Every rotation has a petal on a short list

A loop that misses its images bounds a petal, by the Jordan curve theorem. So a petal is found among the closest returns
of any one loop to its images.
-/

noncomputable section

namespace BraidConjugacy.Rotation

open FreeGroup

variable {lo n q : ℕ} {δ : Braid} {a x : F}

theorem smul_around_lt_inv (β : Braid) {k : ℕ} (h : lo < k) : β • around lo k < (β • around lo k)⁻¹ := by
  have mem : (of lo : F) ∈ Fr lo k := of_mem_Fr le_rfl h
  rw [← smul_inv', Braid.smul_lt_smul]
  exact (around_le mem (of_ne_one lo)).trans_lt
    ((lt_of_dir_lt (x := of lo) (y := (of lo)⁻¹) (Nat.lt_succ_self (2 * lo + 1))).trans_le
      (le_around_inv (inv_mem mem)))

/-- Disjoint simple loops that leave the base point one after the other lie side by side. -/
theorem within_of_apart (k : ℕ) : ∀ (lo : ℕ) (y : ℕ → F), (∀ i < k, y i ∈ Fr lo n ∧ Simple (y i) ∧ y i < (y i)⁻¹) →
    (∀ i < k, ∀ j < i, Apart (y i) (y j) ∧ (y i)⁻¹ < y j) →
    Within ((List.range k).map y).reverse.prod (around lo n) := by
  induction k with
  | zero => exact fun lo _ _ _ => by simpa [Within] using around_mem_positive lo n
  | succ k ih =>
    intro lo y each pairs
    obtain ⟨mem, simple, pos⟩ := each k k.lt_succ_self
    obtain ⟨β, hβ, c, lt, le, e⟩ := simple.exists_braid mem fun e => by simp [e] at pos
    replace e := e.resolve_right fun e => lt_asymm (smul_around_lt_inv β lt) (by rwa [e, inv_inv] at pos)
    obtain ⟨y, rfl⟩ : ∃ z : ℕ → F, y = fun i => β • z i := ⟨fun i => β⁻¹ • y i, by simp⟩
    simp only [← smul_inv', Braid.smul_lt_smul, Braid.apart_smul, Braid.simple_smul,
      smul_left_cancel_iff] at each pairs e
    have rest := ih c y (fun i hi => by
      obtain ⟨mem, simple, pos⟩ := each i (by omega)
      obtain ⟨apart, after⟩ := e ▸ pairs k k.lt_succ_self i hi
      exact ⟨mem_outside_of_apart lt (by simpa using smul_mem_Fr (inv_mem hβ) mem) apart after (after.trans pos),
        simple, pos⟩)
      fun i hi => pairs i (by omega)
    have := ((Within.refl (around lo c)).mul rest).smul β
    rw [around_mul_around lt.le le, smul_around hβ le_rfl le_rfl, smul_mul', ← e, List.smul_prod'] at this
    simpa [List.range_succ, Function.comp_def] using this

instance : CircularGroup (Fr 0 n) where
  one_le x := one_le_loop x.1
  cyc_mul g {a b c} h := CircularGroup.cyc_mul (a := a.1) (b := b.1) (c := c.1) g.1 h

instance : Group.FG (Fr 0 n) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, rfl, (Set.finite_Ico 0 n).image of⟩)

instance : MulDistribMulAction (Br 0 n) (Fr 0 n) where
  smul β x := ⟨β.1 • x.1, smul_mem_Fr β.2 x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul β x y := Subtype.ext (smul_mul' β.1 x.1 y.1)
  smul_one β := Subtype.ext (smul_one β.1)

/-- A root of the full twist, as it acts on the loops in the disc. -/
def IsRoot.turn (h : IsRoot n q δ) (pos : 0 < n) : Turn (Br 0 n) (Fr 0 n) where
  δ := ⟨δ, h.mem⟩
  q := q
  b := ⟨around 0 n, around_mem_Fr le_rfl le_rfl⟩
  q_pos := h.pos
  mono x y k := δ.strictMono (show x.1 < y.1 from k)
  one_lt := one_lt_of_ne (G := F) (around_ne_one pos)
  least x k := around_le x.2 (show (1 : F) < x.1 from k).ne'
  smul_b := Subtype.ext (smul_around h.mem le_rfl le_rfl)
  pow_smul x := Subtype.ext (show δ ^ q • x.1 = _ from h.pow ▸ fullTwist_smul x.2)

/-- The loops that are tried as petals. -/
def IsCandidate (q : ℕ) (δ : Braid) (a u : F) : Prop := ∃ k < q, u = δ ^ k • a ∨ u ∈ returns a (δ ^ k • a)

theorem IsRoot.inner_turn (h : IsRoot n q δ) (pos : 0 < n) (ha : Essential n a) : (h.turn pos).Inner ⟨a, ha.mem⟩ :=
  ⟨fun e => ha.ne_one (congrArg Subtype.val e), fun e => ha.ne_boundary (congrArg Subtype.val e),
    fun e => ha.ne_boundary_inv (congrArg Subtype.val e)⟩

theorem apart_val {r s : Fr 0 n} : Apart r s ↔ Apart r.1 s.1 :=
  ⟨fun h u c => h ⟨u, mem_Fr_of_mem_crossings r.2 s.2 c⟩ c, fun h u c => h u.1 c⟩

theorem IsRoot.strictAnti (h : IsRoot n q δ) (ha : Essential n a) : StrictAnti fun k : ℕ => δ ^ k • a :=
  fun _ _ lt => (h.inner_turn ha.interior.pos ha).strictAnti (apart_val.2 ha.simple) lt

theorem IsRoot.exists_disjointOrbit (h : IsRoot n q δ) (ha : Essential n a) :
    ∃ u, IsCandidate q δ a u ∧ Essential n u ∧ ∀ j < q, Apart u (δ ^ j • u) := by
  have length : IsLength fun x : Fr 0 n => x.1.norm :=
    ⟨fun _ => norm_inv_eq,
      fun B => ((finite_norm_le n B).preimage Subtype.val_injective.injOn).subset fun x h => ⟨x.2, h⟩,
      fun {a b c d} k => Cross.norm_add_le (a := a.1) (b := b.1) (c := c.1) (d := d.1) k⟩
  obtain ⟨u, k, hk, listed, inner, disjoint⟩ :=
    Turn.exists_disjointOrbit length rfl (fun _ _ => FreeGroup.norm_mul_le _ _)
    (fun x z simple apart c => not_cross_ends (x := x.1)
      ⟨x.2, fun e => by obtain rfl : x = 1 := Subtype.ext e; rw [inv_one] at c; by_picture [c],
        apart_val.1 simple⟩ z.2 (apart_val.1 apart) c)
    (h.inner_turn ha.interior.pos ha) (apart_val.2 ha.simple)
  have disjoint (j : ℕ) (hj : j < q) : Apart u.1 (δ ^ j • u.1) := apart_val.1 (disjoint j hj)
  have essential : Essential n u.1 :=
    ⟨⟨u.2, fun e => inner.1 (Subtype.ext e), by simpa [Simple] using disjoint 0 h.pos⟩,
    fun e => inner.2.1 (Subtype.ext e), fun e => inner.2.2 (Subtype.ext e)⟩
  obtain e | e | e := listed
  · exact ⟨u, ⟨0, h.pos, .inl (by simp [e])⟩, essential, disjoint⟩
  · exact ⟨u.1⁻¹, ⟨k, hk, .inl (inv_eq_iff_eq_inv.2 (congrArg Subtype.val e))⟩, essential.inv,
      fun j hj => by simpa only [smul_inv'] using (disjoint j hj).inv_left.inv_right⟩
  · exact ⟨u, ⟨k, hk, .inr ⟨e.1, essential.simple⟩⟩, essential, disjoint⟩

theorem IsRoot.isPetal_of_apart (h : IsRoot n q δ) (hx : Essential n x) (pos : x < x⁻¹)
    (disjoint : ∀ j < q, Apart x (δ ^ j • x)) : IsPetal n q δ x := by
  have prod (k : ℕ) : ((List.range k).map (δ ^ · • x)).reverse.prod = images δ x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [images, List.range_succ, ih]
  have each (i : ℕ) := hx.smul (pow_mem h.mem i)
  have pos (i : ℕ) : δ ^ i • x < (δ ^ i • x)⁻¹ := by rwa [← smul_inv', Braid.smul_lt_smul]
  rw [IsPetal, ← prod]
  refine within_of_apart q 0 _ (fun i _ => ⟨(each i).mem, (each i).simple, pos i⟩) fun i hi j hj => ?_
  have apart : Apart (δ ^ i • x) (δ ^ j • x) := by
    simpa only [smul_smul, ← pow_add, Nat.add_sub_cancel' hj.le] using
      (δ ^ j).apart_smul.2 (disjoint (i - j) (by omega)).symm
  have h₁ : δ ^ i • x < δ ^ j • x := h.strictAnti hx hj
  have h₂ : (δ ^ i • x)⁻¹ < (δ ^ j • x)⁻¹ := by simpa only [smul_inv'] using h.strictAnti hx.inv hj
  refine ⟨apart, lt_of_le_of_ne (le_of_not_gt fun k => ?_) fun e => lt_asymm (pos i) (by simpa [← e] using pos j)⟩
  exact not_cross_ends (each i).toIsLoop (each j).mem apart (.inl ⟨.inl ⟨h₁, k⟩, .inl ⟨pos i, h₂⟩⟩)

/-- **Some candidate bounds a petal**, and so does the loop around any one peg inside it. -/
theorem IsRoot.exists_petal (h : IsRoot n q δ) (ha : Essential n a) : ∃ u, IsCandidate q δ a u ∧ IsLoop n u ∧
    ∀ (β : Braid) (k : ℕ), 0 < k → u = β • around 0 k ∨ u = (β • around 0 k)⁻¹ → IsPetal n q δ (β • of 0) := by
  obtain ⟨u, listed, hu, disjoint⟩ := h.exists_disjointOrbit ha
  refine ⟨u, listed, hu.toIsLoop, fun β k pos e => ?_⟩
  have first : Within (of 0) (around 0 k) := by
    simpa [around_eq_of_mul pos] using
      (Within.refl (of 0)).mul (x' := 1) (by simpa [Within] using around_mem_positive 1 k)
  have lt := smul_around_lt_inv β pos
  refine IsPetal.mono ?_ (first.smul β)
  obtain rfl | rfl := e
  · exact h.isPetal_of_apart hu lt disjoint
  · exact h.isPetal_of_apart (by simpa using hu.inv) lt fun j hj => by
      simpa only [smul_inv', inv_inv] using (disjoint j hj).inv_left.inv_right

end BraidConjugacy.Rotation
