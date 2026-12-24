import ThresholdCircuits.Tower.Translations

/-!
# The vertices of the tower

A vertex is the beginning of a sequence, together with a label. The label is a unitriangular map on the first `2h`
coordinates, and the generators act on it by composition. Its only purpose is to make the action free when a colour is
removed.
-/

noncomputable section

namespace ThresholdCircuits.Tower

variable {F : Type} [Field F] {h N : ℕ}

/-- The first `N` coordinates of a sequence. -/
def trunc (N : ℕ) (v : ℕ → F) (m : Fin N) : F := v m

/-- A vector, followed by zeros. -/
def pad (x : Fin N → F) (m : ℕ) : F := if hm : m < N then x ⟨m, hm⟩ else 0

@[simp] theorem pad_val (x : Fin N → F) (m : Fin N) : pad x m = x m := dite_eq_left m.2

@[simp] theorem trunc_pad (x : Fin N → F) : trunc N (pad x) = x := funext (pad_val x)

/-- The action of a generator on the first `N` coordinates. -/
def shearFin (g : Option (ZMod h) × F) (x : Fin N → F) : Fin N → F := trunc N (shear g (pad x))

theorem trunc_shear (g : Option (ZMod h) × F) (v : ℕ → F) : trunc N (shear g v) = shearFin g (trunc N v) := by
  funext m
  have : prev (pad (trunc N v)) m = prev v m := prev_congr fun j hj => dite_eq_left (hj.trans m.2)
  simp only [shearFin, trunc, shear, pad_val, this]

theorem walk_shearFin (f : Option (ZMod h) × F → Option (ZMod h) × F) (w : List _) (x : Fin N → F) :
    walk (shearFin ∘ f) w x = trunc N (walk (shear ∘ f) w (pad x)) := by
  rw [map_walk (act := shear ∘ f) (act' := shearFin ∘ f) (trunc N) (fun g => trunc_shear (f g)), trunc_pad]

variable (F) in
/-- The maps `t` for which `t x m` depends only on the coordinates of `x` before `m`. The label `t` stands for
`x ↦ x + t x`. -/
def labels (N : ℕ) : Submodule F ((Fin N → F) → Fin N → F) where
  carrier := {t | ∀ m, DependsOn (t · m) (Set.Iio m)}
  zero_mem' _ _ _ _ := rfl
  add_mem' ha hb m _ _ e := congrArg₂ (· + ·) (ha m e) (hb m e)
  smul_mem' c _ ha m _ _ e := congrArg (c * ·) (ha m e)

/-- The map for which a label stands. -/
def labelMap (t : labels F N) (x : Fin N → F) : Fin N → F := x + t.1 x

theorem labelMap_injective {t t' : labels F N} (e : ∀ x, labelMap t x = labelMap t' x) : t = t' :=
  Subtype.ext (funext fun x => add_left_cancel (e x))

theorem labelMap_surjective [Finite F] (t : labels F N) : Function.Surjective (labelMap t) := by
  refine Finite.injective_iff_surjective.1 fun x y e => funext fun ⟨m, hm⟩ => ?_
  induction m using Nat.strong_induction_on with | _ m ih
  have same : t.1 x ⟨m, hm⟩ = t.1 y ⟨m, hm⟩ := t.2 _ fun j hj => ih j hj j.2
  simpa [labelMap, same] using congrFun e ⟨m, hm⟩

/-- The action of a generator on the labels. -/
def shearLabel (g : Option (ZMod h) × F) (t : labels F N) : labels F N :=
  ⟨fun x => shearFin g (labelMap t x) - x, fun m x y e => by
    have same {j} (hj : j ≤ m) : t.1 x j = t.1 y j := (t.2 j).mono (Set.Iio_subset_Iio hj) e
    have : prev (pad (labelMap t x)) m = prev (pad (labelMap t y)) m := prev_congr fun j hj => by
      have hj' : (⟨j, hj.trans m.2⟩ : Fin N) < m := hj
      simp only [pad, dite_eq_left (hj.trans m.2), labelMap, Pi.add_apply, e _ hj', same hj'.le]
    simp only [Pi.sub_apply, shearFin, trunc, shear, pad_val, this]
    simp only [labelMap, Pi.add_apply, same le_rfl]
    ring⟩

theorem labelMap_shearLabel (g : Option (ZMod h) × F) (t : labels F N) (x : Fin N → F) :
    labelMap (shearLabel g t) x = shearFin g (labelMap t x) := add_sub_cancel _ _

variable (F h N) in
/-- The vertices with `N` coordinates. -/
abbrev Vertex : Type := (Fin N → F) × labels F (2 * h)

/-- The action of a generator on the vertices. -/
def shearVertex (g : Option (ZMod h) × F) (v : Vertex F h N) : Vertex F h N := (shearFin g v.1, shearLabel g v.2)

section
variable (f : Option (ZMod h) × F → Option (ZMod h) × F) (w : List (Option (ZMod h) × F)) (v : Vertex F h N)

theorem walk_fst : (walk (shearVertex ∘ f) w v).1 = trunc N (walk (shear ∘ f) w (pad v.1)) :=
  (map_walk (act := shearVertex ∘ f) (act' := shearFin ∘ f) Prod.fst (fun _ _ => rfl) w v).trans (walk_shearFin f w _)

theorem walk_snd (x : Fin (2 * h) → F) :
    labelMap (walk (shearVertex ∘ f) w v).2 x = trunc _ (walk (shear ∘ f) w (pad (labelMap v.2 x))) :=
  (map_walk (act := shearVertex ∘ f) (act' := shearFin ∘ f) (fun v : Vertex F h N => labelMap v.2 x)
    (fun _ _ => labelMap_shearLabel _ _ _) w v).trans (walk_shearFin f w _)

end

theorem shearVertex_shearVertex [CharP F 2] (two : (2 : ZMod h) ≠ 0) (g : Option (ZMod h) × F) (v : Vertex F h N) :
    shearVertex g (shearVertex g v) = v :=
  Prod.ext (by simpa [shear_shear two] using walk_fst id [g, g] v)
    (labelMap_injective fun x => by simpa [shear_shear two] using walk_snd id [g, g] v x)

/-- Without the colour `i`, the action is free. -/
theorem walk_eq_iff [Finite F] [NeZero h] (i : ZMod h) (w w' : List (Option (ZMod h) × F)) (v : Vertex F h N) :
    walk (shearVertex ∘ without i) w v = walk (shearVertex ∘ without i) w' v ↔
      ∀ u, walk (shear ∘ without i) w u = walk (shear ∘ without i) w' u := by
  refine ⟨fun e => walk_eq_of_prefix i fun u m hm => ?_,
    fun e => Prod.ext (by rw [walk_fst, walk_fst, e]) (labelMap_injective fun x => by rw [walk_snd, walk_snd, e])⟩
  obtain ⟨x, hx⟩ := labelMap_surjective v.2 (trunc _ u)
  have (w : List _) : labelMap (walk (shearVertex ∘ without i) w v).2 x = trunc _ (walk (shear ∘ without i) w u) := by
    rw [walk_snd, hx, ← walk_shearFin]
    exact (map_walk (act := shear ∘ without i) (act' := shearFin ∘ without i) (trunc _)
      (fun g => trunc_shear _) w u).symm
  exact congrFun ((this w).symm.trans (e ▸ this w')) ⟨m, hm⟩

/-- The vertex to which the translation by `t` takes the origin. -/
def translate (t : ℕ → F) : Vertex F h N := (trunc N t, ⟨fun _ => trunc _ t, fun _ _ _ _ => rfl⟩)

/-- Every translation is a walk of length `O(N)`. -/
theorem exists_walk_translate [CharP F 2] [NeZero h] (two : (2 : ZMod h) ≠ 0) (N : ℕ) (t : ℕ → F) :
    ∃ w : List (Option (ZMod h) × F), w.length ≤ (2 * h + 1) * (N + 2 * h) ∧
      ∀ u, walk shearVertex w (translate u : Vertex F h N) = translate (u + t) := by
  obtain ⟨w, short, hw⟩ := exists_translation two (N + 2 * h) t
  refine ⟨w, short, fun u => Prod.ext ((walk_fst id w _).trans (funext fun m => ?_))
    (labelMap_injective fun x => (walk_snd id w _ x).trans (funext fun m => ?_))⟩
  · exact (hw _ m (by omega)).trans (by rw [pad_val]; rfl)
  · exact (hw _ m (by omega)).trans (by rw [pad_val]; exact add_assoc _ _ _)

end ThresholdCircuits.Tower
