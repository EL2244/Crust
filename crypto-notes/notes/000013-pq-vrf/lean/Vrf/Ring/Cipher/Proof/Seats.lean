import Vrf.Vole.Proof.Quantum.CipherGap
/-! # Seats for hidden blocks in a cipher

As Vole/Proof/Quantum/CipherSlots.lean and CipherClash.lean, for any list of hidden blocks, whose counters a plan may rename. -/
noncomputable section
namespace Vrf.Ring
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Vole.Plant Fintype Late Qrom
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
/-- A plan lists arcs: the place of a key, a counter, and the place of the output. -/
structure Grid where
  (M B C Pl Hid Shw : Type) [finM : Fintype M] [neM : Nonempty M] [finB : Fintype B] [neB : Nonempty B]
  [finP : Fintype Pl] [neP : Nonempty Pl] [finH : Fintype Hid] [finS : Fintype Shw]
  (blk : B × C ↪ M) (h : ℕ) (arcs : Pl → List (Hid × C × (Hid ⊕ Shw)))
  pair : ∀ P, (arcs P).Pairwise fun x y => y.2.2 ≠ x.2.2 ∧ y.2.2 ≠ .inl x.1 ∧ x.2.1 ≠ y.2.1
  own : ∀ P, ∀ x ∈ arcs P, x.2.2 ≠ .inl x.1
  few : ∀ P, (arcs P).length ≤ h
attribute [instance] Grid.finM Grid.neM Grid.finB Grid.neB Grid.finP Grid.neP Grid.finH Grid.finS
namespace Grid
section Hits
variable {I M : Type} [Fintype I] [Fintype M] [Nonempty M] (f : I → Option M)
def atop' (ω : I → M) : I → M := fun i => (f i).getD (ω i)
theorem hit_one {i} (h : f i = none) (g : (I → M) → M) (hg : ∀ ω y, g (update ω i y) = g ω) :
    mean (unif (I → M)) (fun ω => ind (atop' f ω i = g (atop' f ω))) ≤ (card M : ℝ≥0∞)⁻¹ := by
  rw [mean_unif_update i]
  refine mean_le _ fun ω _ => ?_
  have this (y) : atop' f (update ω i y) = update (atop' f ω) i y := funext fun j => by
    by_cases e : j = i
    · subst e; simp [atop', h]
    · simp [atop', update_of_ne e]
  simp only [this, hg, update_self, mean_ind_eq, unif_apply, le_refl]
theorem hit_two {i j} (hi : f i = none) (hj : f j = none) (n : i ≠ j) (g g' : (I → M) → M) (hg : ∀ ω y, g (update ω i y) = g ω)
    (hg' : ∀ ω y, g' (update ω i y) = g' ω) (hg'' : ∀ ω y, g' (update ω j y) = g' ω) :
    mean (unif (I → M)) (fun ω => ind (atop' f ω i = g (atop' f ω) ∧ atop' f ω j = g' (atop' f ω))) ≤ (card M : ℝ≥0∞)⁻¹ * (card M : ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ (mul_le_mul_left (hit_one f hj g' hg'') _)
  rw [mean_unif_update i, ← mean_mul_const]
  refine mean_mono _ fun ω _ => ?_
  have this (y) : atop' f (update ω i y) = update (atop' f ω) i y := funext fun j => by
    by_cases e : j = i
    · subst e; simp [atop', hi]
    · simp [atop', update_of_ne e]
  simp only [this, hg, hg', update_self, update_of_ne n.symm, ind_and, mean_mul_const, mean_ind_eq, unif_apply, mul_comm, le_refl]
end Hits
variable (F : Grid) (μ : ℕ)
abbrev Cip := Fam F.M Unit
abbrev Coord := F.Hid ⊕ F.Shw
abbrev Seat := F.B × Fin μ
abbrev Place := F.Seat μ × F.Coord
def load : ℝ := (2 * μ + F.h * μ * card F.B / card F.M) / card F.M
def near : ℝ := F.h * (μ + F.h + F.h * μ * card F.B / card F.M) / card F.M
variable {μ}
def tri (k : F.Seat μ) (x : F.Hid × F.C × F.Coord) : Tri (F.Place μ) F.M Unit := ⟨(k, .inl x.1), (), F.blk (k.1, x.2.1), (k, x.2.2)⟩
def tris (pl : F.Seat μ → F.Pl) : List (Tri (F.Place μ) F.M Unit) :=
  Finset.univ.toList.flatMap fun k => (F.arcs (pl k)).map (F.tri k)
variable {F}
theorem mem_tris {pl : F.Seat μ → F.Pl} {t} : t ∈ F.tris pl ↔ ∃ k, ∃ x ∈ F.arcs (pl k), F.tri k x = t := by simp [tris]
theorem tris_ord (pl : F.Seat μ → F.Pl) : (F.tris pl).Pairwise (fun s t => t.oi ≠ s.oi ∧ t.oi ≠ s.ki) ∧ ∀ t ∈ F.tris pl, t.oi ≠ t.ki := by
  refine ⟨List.pairwise_flatMap.2 ⟨fun k _ => List.pairwise_map.2 ((F.pair _).imp fun h =>
    ⟨fun e => h.1 (Prod.mk.inj e).2, fun e => h.2.1 (Prod.mk.inj e).2⟩), (Finset.nodup_toList _).imp fun h s hs t ht => ?_⟩, fun t h => ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs; obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
    exact ⟨fun e => h (Prod.mk.inj e).1.symm, fun e => h (Prod.mk.inj e).1.symm⟩
  · obtain ⟨k, x, hx, rfl⟩ := mem_tris.1 h
    exact fun e => F.own _ x hx (Prod.mk.inj e).2
theorem count_tris (pl : F.Seat μ → F.Pl) (p : Tri (F.Place μ) F.M Unit → Bool) :
    (F.tris pl).countP p = ∑ k, (F.arcs (pl k)).countP fun x => p (F.tri k x) := by
  simp only [tris, List.countP_flatMap, List.countP_map, comp_def, Finset.sum_map_toList]
theorem count_block (pl : F.Seat μ → F.Pl) (z) : (F.tris pl).countP (fun t => t.z = z) ≤ μ := by
  rw [count_tris]
  by_cases e : ∃ b y, F.blk (b, y) = z
  · obtain ⟨b, y, rfl⟩ := e
    refine (Finset.sum_le_sum (g := fun k => if k.1 = b then 1 else 0) fun k _ => ?_).trans
      (by rw [sum_prod_type, Finset.sum_eq_single b (fun _ _ n => by simp [n]) (by simp)]; simp)
    split
    · refine le_trans (List.countP_mono_left (q := fun x => x.2.1 = y) fun x _ h => ?_) ?_
      · exact decide_eq_true (Prod.mk.inj (F.blk.injective (of_decide_eq_true h))).2
      · exact Vrf.Vole.CipherTree.count_one (·.2.1) ((F.pair _).imp fun h => h.2.2) y
    · next n => exact (List.countP_eq_zero.2 fun x _ h => n (Prod.mk.inj (F.blk.injective (of_decide_eq_true h))).1).le
  · exact (Finset.sum_eq_zero fun k _ => List.countP_eq_zero.2 fun x _ h => e ⟨_, _, of_decide_eq_true h⟩).trans_le zero_le
theorem count_all (pl : F.Seat μ → F.Pl) : (F.tris pl).countP (fun _ => decide True) ≤ F.h * μ * card F.B := by
  rw [count_tris]
  refine (Finset.sum_le_sum (g := fun _ => F.h) fun k _ => List.countP_le_length.trans (F.few _)).trans_eq (by simp; ring)
/-- Some triple has this key, and this block or this output. -/
def Touched (pl : F.Seat μ → F.Pl) (ω : F.Place μ → F.M) (k : F.M × Unit) (z y : F.M) : Prop :=
  ∃ t ∈ F.tris pl, k = (t.at ω).1 ∧ (z = t.z ∨ y = ω t.oi)
theorem load_eq : ENNReal.ofReal (F.load μ) = μ * (card F.M : ℝ≥0∞)⁻¹ + μ * (card F.M : ℝ≥0∞)⁻¹ +
    (F.h * μ * card F.B : ℕ) * ((card F.M : ℝ≥0∞)⁻¹ * (card F.M : ℝ≥0∞)⁻¹) := by
  have : (0 : ℝ) < card F.M := by exact_mod_cast card_pos
  rw [← ENNReal.ofReal_natCast (card F.M), ← ENNReal.ofReal_inv_of_pos this, ← ENNReal.ofReal_natCast μ, ← ENNReal.ofReal_natCast (_ * _ * _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; rw [load]; push_cast; field_simp; ring
theorem touched_le (f : F.Place μ → Option F.M) (hf : ∀ k a, f (k, .inl a) = none) (pl : F.Seat μ → F.Pl) (k z y)
    (few : (F.tris pl).countP (fun t => f t.oi = some y) ≤ μ) :
    mean (unif _) (fun ω => ind (Touched pl (atop' f ω) k z y)) ≤ .ofReal (F.load μ) := by
  set N := (card F.M : ℝ≥0∞)⁻¹
  refine (Vrf.Vole.CipherTree.mean_list_le _ _ _ (fun t => ind (t.z = z) * N + ind (f t.oi = some y) * N + ind True * (N * N))
    fun t ht => ?_).trans ?_
  · have ki : f t.ki = none := by obtain ⟨_, _, -, rfl⟩ := mem_tris.1 ht; exact hf ..
    have one := hit_one f ki (fun _ => k.1) fun _ _ => rfl
    by_cases b : t.z = z
    · refine le_add_right (le_add_right ?_)
      rw [ind_pos b, one_mul]
      exact (mean_ind_mono _ fun ω _ h => (congrArg Prod.fst h.1).symm).trans one
    rcases e : f t.oi with _ | v
    · refine le_add_left ?_
      rw [ind_pos trivial, one_mul]
      have two := hit_two f ki e ((tris_ord pl).2 t ht).symm (fun _ => k.1) (fun _ => y) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) two
      exact ⟨(congrArg Prod.fst h.1).symm, (h.2.resolve_left (Ne.symm b)).symm⟩
    · by_cases c : v = y
      · refine le_add_right (le_add_left ?_)
        rw [ind_pos (congrArg some c), one_mul]
        exact (mean_ind_mono _ fun ω _ h => (congrArg Prod.fst h.1).symm).trans one
      · exact mean_le _ fun ω _ => (ind_neg fun h => c (by simpa [atop', e, Ne.symm b, eq_comm] using h.2)).trans_le zero_le
  · simp only [List.sum_map_add, Vrf.Vole.CipherTree.sum_ind_le, load_eq]
    gcongr
    exacts [count_block pl _, count_all pl]
def Clashes (pl : F.Seat μ → F.Pl) (ω : F.Place μ → F.M) (k : F.Seat μ) : Prop :=
  ∃ x ∈ F.arcs (pl k), ∃ t ∈ F.tris pl, t ≠ F.tri k x ∧ Clash [t.at ω] ((F.tri k x).at ω)
theorem holds {pl : F.Seat μ → F.Pl} {ω k} (h : ¬ Clashes pl ω k) (E : F.Cip) {x} (hx : x ∈ F.arcs (pl k)) :
    run ω (F.tris pl) [] E (ω (k, .inl x.1), ()) (F.blk (k.1, x.2.1)) = ω (k, x.2.2) :=
  run_holds ω _ (R := []) nofun (mem_tris.2 ⟨k, x, hx, rfl⟩) nofun fun t m n c => h ⟨x, hx, t, m, n, c⟩
theorem near_eq : ENNReal.ofReal (F.near μ) = F.h * (μ * (card F.M : ℝ≥0∞)⁻¹ + F.h * (card F.M : ℝ≥0∞)⁻¹ +
    (F.h * μ * card F.B : ℕ) * ((card F.M : ℝ≥0∞)⁻¹ * (card F.M : ℝ≥0∞)⁻¹)) := by
  have : (0 : ℝ) < card F.M := by exact_mod_cast card_pos
  rw [near, ← ENNReal.ofReal_natCast (card F.M), ← ENNReal.ofReal_inv_of_pos this, ← ENNReal.ofReal_natCast μ, ← ENNReal.ofReal_natCast (_ * _ * _),
    ← ENNReal.ofReal_natCast F.h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; field_simp
theorem clashes_le (f : F.Place μ → Option F.M) (pl : F.Seat μ → F.Pl) (k) (hf : ∀ y, f (k, y) = none) :
    mean (unif _) (fun ω => ind (Clashes pl (atop' f ω) k)) ≤ .ofReal (F.near μ) := by
  rw [near_eq]
  set N := (card F.M : ℝ≥0∞)⁻¹
  refine (Vrf.Vole.CipherTree.mean_list_le _ _ _ (fun _ => μ * N + F.h * N + (F.h * μ * card F.B : ℕ) * (N * N)) fun x hx => ?_).trans ?_
  swap
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    gcongr; exact F.few _
  refine (Vrf.Vole.CipherTree.mean_list_le _ _ _ (fun t => ind (t.z = (F.tri k x).z) * N + ind (t.ki.1 = k) * N + ind True * (N * N))
    fun t ht => ?_).trans ?_
  · obtain ⟨k', x', hx', rfl⟩ := mem_tris.1 ht
    by_cases ne : F.tri k' x' = F.tri k x
    · exact mean_le _ fun ω _ => (ind_neg fun h => h.1 ne).trans_le zero_le
    by_cases e : k' = k
    · subst e
      have nx : x' ≠ x := fun e => ne (e ▸ rfl)
      have : Std.Symm fun x y : F.Hid × F.C × F.Coord => x.2.2 ≠ y.2.2 ∧ x.2.1 ≠ y.2.1 := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      have pw := ((F.pair (pl k')).imp (S := fun x y => x.2.2 ≠ y.2.2 ∧ x.2.1 ≠ y.2.1) fun h => ⟨h.1.symm, h.2.2⟩).forall hx' hx nx
      refine le_add_right (le_add_left ?_)
      rw [ind_pos (p := (F.tri k' x').ki.1 = k') rfl, one_mul]
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (hit_one f (hf x.2.2) (fun ω => ω (k', x'.2.2))
        fun ω y => update_of_ne (fun e => pw.1 (Prod.mk.inj e).2) ..)
      obtain ⟨_, m, -, c⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact (c.resolve_left fun c => pw.2 (Prod.mk.inj (F.blk.injective c)).2).symm
    have far (y y') : ((k', y') : F.Place μ) ≠ (k, y) := fun c => e (Prod.mk.inj c).1
    by_cases b : (F.tri k' x').z = (F.tri k x).z
    · refine le_add_right (le_add_right ?_)
      rw [ind_pos b, one_mul]
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (hit_one f (hf (.inl x.1)) (fun ω => ω (k', .inl x'.1))
        fun ω y => update_of_ne (far _ _) ..)
      obtain ⟨_, m, c, -⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact (congrArg Prod.fst c).symm
    · refine le_add_left ?_
      rw [ind_pos trivial, one_mul]
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) (hit_two f (hf (.inl x.1)) (hf x.2.2)
        (fun c => F.own _ x hx (Prod.mk.inj c).2.symm) (fun ω => ω (k', .inl x'.1)) (fun ω => ω (k', x'.2.2))
        (fun ω y => update_of_ne (far _ _) ..) (fun ω y => update_of_ne (far _ _) ..) fun ω y => update_of_ne (far _ _) ..)
      obtain ⟨_, m, c, c'⟩ := h.2
      obtain rfl := List.mem_singleton.1 m
      exact ⟨(congrArg Prod.fst c).symm, (c'.resolve_left b).symm⟩
  · simp only [List.sum_map_add, Vrf.Vole.CipherTree.sum_ind_le]
    gcongr
    · exact count_block pl _
    · rw [count_tris]
      exact (Finset.sum_eq_single k (fun k' _ n => List.countP_eq_zero.2 fun _ _ h => n (of_decide_eq_true h)) (by simp)).trans_le
        (List.countP_le_length.trans (F.few _))
    · exact count_all pl

/-! ## Cells -/
variable (F μ)
/-- What a seat shows: the plan and the shown places. -/
abbrev Show := F.Pl × (F.Shw → F.M)
abbrev Cells : F.Seat μ ⊕ F.Seat μ → Type := Two (fun _ => F.Show) fun _ => F.Hid → F.M
instance (k) : Fintype (F.Cells μ k) := by cases k <;> infer_instance
instance (k) : Nonempty (F.Cells μ k) := by cases k <;> infer_instance
def cells (k : F.Seat μ ⊕ F.Seat μ) : PMF (F.Cells μ k) := unif _
variable {F μ}
def plans (c : Table (F.Cells μ)) (k : F.Seat μ) : F.Pl := (c (.inl k)).1
def seeds (c : Table (F.Cells μ)) : F.Place μ → F.M | (k, .inl a) => c (.inr k) a | (k, .inr y) => (c (.inl k)).2 y
def cellEquiv : (F.Seat μ → F.Pl) × (F.Place μ → F.M) ≃ Table (F.Cells μ) :=
  ⟨fun y => fun | .inl k => (y.1 k, fun a => y.2 (k, .inr a)) | .inr k => fun a => y.2 (k, .inl a), fun c => (plans c, seeds c),
    fun y => Prod.ext rfl (funext fun | (_, .inl _) | (_, .inr _) => rfl), fun c => funext fun | .inl _ | .inr _ => rfl⟩
def fixedAt (T : Over (F.Cells μ)) : F.Place μ → Option F.M | (_, .inl _) => none | (k, .inr y) => (T (.inl k)).map (·.2 y)
def plansAt (T : Over (F.Cells μ)) (pl : F.Seat μ → F.Pl) (k : F.Seat μ) : F.Pl := (T (.inl k)).elim (pl k) (·.1)
theorem mean_cells {T : Over (F.Cells μ)} (hT : ∀ k, T (.inr k) = none) (φ : (F.Seat μ → F.Pl) → (F.Place μ → F.M) → ℝ≥0∞) :
    mean (pi (F.cells μ)) (fun c => φ (plans (Late.fill T c)) (seeds (Late.fill T c))) =
      mean (unif _) fun pl => mean (unif _) fun ω => φ (plansAt T pl) (atop' (fixedAt T) ω) := by
  letI : Fintype (F.Seat μ → F.Pl) := inferInstance
  letI : Fintype (F.Place μ → F.M) := inferInstance
  rw [show pi (F.cells μ) = unif _ from pi_unifs, ← mean_unif_congr cellEquiv, mean_unif_prod]
  refine congrArg _ (funext fun pl => congrArg _ (funext fun ω => congrArg₂ φ (funext fun k => ?_) (funext fun y => ?_)))
  · simp only [plans, plansAt, Late.fill]; cases T (.inl k) <;> rfl
  · rcases y with ⟨k, a | y⟩
    · simp only [seeds, Late.fill, hT]; rfl
    · simp only [seeds, Late.fill, atop', fixedAt]; cases T (.inl k) <;> rfl
/-- The planted cipher. -/
def planted (c : Table (F.Cells μ)) (E : F.Cip) : F.Cip := run (seeds c) (F.tris (plans c)) [] E
theorem touched_fwd {c : Table (F.Cells μ)} {E : F.Cip} {k z} (h : planted c E k z ≠ E k z) : Touched (plans c) (seeds c) k z (E k z) := by
  by_contra n
  exact h (run_keep _ _ _ _ _ _ fun t m e => ⟨fun a => n ⟨t, m, e, .inl a⟩, fun a => n ⟨t, m, e, .inr a⟩⟩)
theorem touched_both {c : Table (F.Cells μ)} {E : F.Cip} {k x} (h : Core.both (planted c E k) x ≠ Core.both (E k) x) :
    ∃ z, z = (if x.1 then x.2 else (E k).symm x.2) ∧ Touched (plans c) (seeds c) k z (E k z) := by
  refine ⟨_, rfl, touched_fwd fun e => h ?_⟩
  obtain ⟨_ | _, y⟩ := x
  · exact (Equiv.symm_apply_eq _).2 (e.trans (Equiv.apply_symm_apply _ y)).symm
  · exact e
end Grid
end Vrf.Ring
