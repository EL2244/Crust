import RelationGap.Background.Cells.Recognition

/-!
# Building CW complexes

We attach (n+1)-cells to a finite n-complex, and check that the result is a CW complex. Later files use only the structure
`Adjunction` at the end, which records what the new complex looks like.
-/

noncomputable section

open Set Filter Topology

namespace RelationGap

variable {Y : CWSpace} {n : ℕ} {J : Type}

/-- A family of maps from the n-sphere to Y. Their values inside the disc play no part. -/
structure AttachingMaps (Y : CWSpace) (n : ℕ) (J : Type) where
  toFun : J → Disc (n + 1) → Y
  continuousOn (j : J) : ContinuousOn (toFun j) (Disc.sphere (n + 1))

namespace AttachingMaps

/-! ## The space -/

/-- The points of Y, and the interior points of the new cells. -/
inductive Space (φ : AttachingMaps Y n J) : Type
  | old (y : Y)
  | new (j : J) (x : Disc (n + 1)) (hx : ‖x.1‖ < 1)

variable (φ : AttachingMaps Y n J)

/-- The characteristic map of a new cell. -/
def cell (j : J) (x : Disc (n + 1)) : φ.Space := if hx : ‖x.1‖ < 1 then .new j x hx else .old (φ.toFun j x)

/-- The quotient topology. -/
instance : TopologicalSpace φ.Space := .coinduced Space.old inferInstance ⊔ ⨆ j, .coinduced (φ.cell j) inferInstance

theorem isOpen_iff {O : Set φ.Space} : IsOpen O ↔ IsOpen (Space.old ⁻¹' O) ∧ ∀ j, IsOpen (φ.cell j ⁻¹' O) :=
  and_congr_right' isOpen_iSup_iff

/-- The function that is `f` on Y and `g j` on the cell `j`. -/
def glue {T : Type} (f : Y → T) (g : J → Disc (n + 1) → T) : φ.Space → T
  | .old y => f y
  | .new j x _ => g j x

theorem isOpen_glue_preimage {T : Type} {f : Y → T} {g : J → Disc (n + 1) → T} (V : Set T)
    (hfg : ∀ j, ∀ x ∈ Disc.sphere (n + 1), g j x = f (φ.toFun j x)) (hf : IsOpen (f ⁻¹' V))
    (hg : ∀ j, IsOpen (g j ⁻¹' V)) : IsOpen (φ.glue f g ⁻¹' V) := by
  have (j : J) (x) : φ.glue f g (φ.cell j x) = g j x := by
    unfold cell
    split_ifs with hx
    · rfl
    · exact (hfg j x ((Disc.norm_le x).antisymm (not_lt.1 hx))).symm
  exact φ.isOpen_iff.2 ⟨hf, fun j => by simpa only [preimage_preimage, this] using hg j⟩

/-- A point inside a new cell is separated from any other point by a bump function. -/
theorem separate_new (j : J) (x : Disc (n + 1)) (hx : ‖x.1‖ < 1) {z : φ.Space} (hz : .new j x hx ≠ z) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ .new j x hx ∈ U ∧ z ∈ V ∧ Disjoint U V := by
  classical
  let bump (i : J) (y : Disc (n + 1)) : ℝ := if i = j then max 0 (1 - ‖x.1‖ - ‖y.1 - x.1‖) else 0
  have hc : Continuous (φ.glue (fun _ => 0) bump) := by
    refine ⟨fun V hV => φ.isOpen_glue_preimage V (fun i y (hy : ‖y.1‖ = 1) => ?_) (hV.preimage continuous_const)
      fun i => hV.preimage ?_⟩
    · exact ite_eq_right_iff.2 fun _ => max_eq_left (by linarith [norm_sub_norm_le y.1 x.1])
    · by_cases h : i = j <;> simp only [bump, h, ite_true, ite_false] <;> fun_prop
  have peak : φ.glue (fun _ => 0) bump (.new j x hx) = 1 - ‖x.1‖ := by simp [glue, bump, hx.le]
  refine separated_by_continuous hc (peak ▸ ne_of_gt ?_)
  obtain y | ⟨i, y, hy⟩ := z
  · exact sub_pos.2 hx
  show ite _ _ _ < _
  split_ifs with h
  · refine max_lt (sub_pos.2 hx) (sub_lt_self _ (norm_pos_iff.2 (sub_ne_zero.2 fun e => hz ?_)))
    simp [h, Subtype.ext e]
  · exact sub_pos.2 hx

/-- A subset of Y, extended radially into the outer halves of the new cells. -/
def thicken (U : Set Y) : Set φ.Space :=
  φ.glue (· ∈ U) (fun j x => 1 / 2 < ‖x.1‖ ∧ φ.toFun j (Disc.expand (1, x)) ∈ U) ⁻¹' {p | p}

theorem isOpen_thicken {U : Set Y} (hU : IsOpen U) : IsOpen (φ.thicken U) := by
  refine φ.isOpen_glue_preimage _ (fun j x hx => ?_) hU fun j => isOpen_iff_mem_nhds.2 fun x hx => ?_
  · norm_num [Disc.expand_of_mem_sphere 1 hx, show ‖x.1‖ = 1 from hx]
  have outer : {y : Disc (n + 1) | 1 / 2 < ‖y.1‖} ∈ 𝓝 x := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx.1
  have : ContinuousOn (fun y => φ.toFun j (Disc.expand (1, y))) {y | 1 / 2 < ‖y.1‖} :=
    (φ.continuousOn j).comp (Continuous.continuousOn (by fun_prop)) fun y hy => Disc.expand_one_mem_sphere (le_of_lt hy)
  exact inter_mem outer (this.continuousAt outer (hU.mem_nhds hx.2))

instance : T2Space φ.Space where
  t2
  | .new j x hx, _, h => φ.separate_new j x hx h
  | .old _, .new j x hx, h =>
    have ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := φ.separate_new j x hx h.symm
    ⟨V, U, hV, hU, hyV, hxU, hUV.symm⟩
  | .old y, .old y', h => by
    obtain ⟨U, V, hU, hV, hy, hy', hUV⟩ := t2_separation (mt (congrArg Space.old) h)
    refine ⟨_, _, φ.isOpen_thicken hU, φ.isOpen_thicken hV, hy, hy', disjoint_left.2 ?_⟩
    rintro (_ | _) h₁ h₂
    · exact disjoint_left.1 hUV h₁ h₂
    · exact disjoint_left.1 hUV h₁.2 h₂.2

def incl : C(Y, φ.Space) := ⟨.old, ⟨fun _ h => (φ.isOpen_iff.1 h).1⟩⟩

/-! ## Its cells -/

inductive Cell (φ : AttachingMaps Y n J) : ℕ → Type
  | old {k : ℕ} (e : Y.Cell k) : φ.Cell k
  | new (j : J) : φ.Cell (n + 1)

def map : {k : ℕ} → φ.Cell k → C(Disc k, φ.Space)
  | _, .old e => φ.incl.comp (Y.map e)
  | _, .new j => ⟨φ.cell j, ⟨fun _ h => (φ.isOpen_iff.1 h).2 j⟩⟩

theorem map_old {k : ℕ} (e : Y.Cell k) (x : Disc k) : φ.map (.old e) x = .old (Y.map e x) := rfl

theorem map_new (j : J) {x : Disc (n + 1)} (hx : x ∉ Disc.sphere (n + 1)) :
    φ.map (.new j) x = .new j x (Disc.notMem_sphere.1 hx) := dite_eq_left _

theorem map_new_of_mem (j : J) {x : Disc (n + 1)} (hx : x ∈ Disc.sphere (n + 1)) :
    φ.map (.new j) x = φ.incl (φ.toFun j x) := dite_eq_right (Eq.not_lt hx)

theorem partition : Function.Bijective fun p : Σ k, φ.Cell k × {x // x ∉ Disc.sphere k} => φ.map p.2.1 p.2.2 := by
  constructor
  · rintro ⟨k, e | i, x, hx⟩ ⟨l, f | j, y, hy⟩ h <;> dsimp only at h
    · cases @Y.partition.1 ⟨k, e, x, hx⟩ ⟨l, f, y, hy⟩ (Space.old.inj h); rfl
    · rw [map_old, φ.map_new j hy] at h; cases h
    · rw [map_old, φ.map_new i hx] at h; cases h
    · rw [φ.map_new i hx, φ.map_new j hy] at h; cases h; rfl
  · rintro (y | ⟨j, x, hx⟩)
    · obtain ⟨⟨k, e, x⟩, rfl⟩ := Y.partition.2 y
      exact ⟨⟨k, .old e, x⟩, rfl⟩
    · exact ⟨⟨_, .new j, x, hx.ne⟩, φ.map_new j hx.ne⟩

theorem boundary (hY : Y.DimLE n) {k : ℕ} (e : φ.Cell k) (x : Disc k) (hx : x ∈ Disc.sphere k) :
    ∃ m < k, ∃ f : φ.Cell m, ∃ y ∉ Disc.sphere m, φ.map f y = φ.map e x := by
  obtain ⟨_, hy, h⟩ : ∃ y ∈ Y.below k, φ.map e x = .old y := by
    obtain e | j := e
    · exact ⟨_, (Y.map_mem_below_iff e x).2 hx, rfl⟩
    · exact ⟨φ.toFun j x, hY.below_eq_univ ▸ mem_univ _, φ.map_new_of_mem j hx⟩
  obtain ⟨m, hm, f, y, inside, rfl⟩ := Y.mem_below.1 hy
  exact ⟨m, hm, .old f, y, inside, h.symm⟩

end AttachingMaps

/-! ## The result -/

/-- X is Y with an (n+1)-cell attached along each `f j`. Here `f j` is an n-sphere, given as a cube whose boundary is at the
point `y`. It is the lid of the new cell, whose other faces stay at `y`. -/
structure Adjunction (y : Y) (f : J → C(Disc n, Y)) where
  X : CWSpace
  isFinite : X.IsFinite
  dimLE : X.DimLE (n + 1)
  incl : C(Y, X)
  incl_mem : ∀ k, ∀ z ∈ Y.below k, incl z ∈ X.below k
  old (k : ℕ) (h : k ≤ n := by decide) : Y.Cell k ≃ X.Cell k
  new : J ≃ X.Cell (n + 1)
  map_old (k : ℕ) (h : k ≤ n) (e : Y.Cell k) : X.map (old k h e) = incl.comp (Y.map e)
  map_lid (j : J) (x : Disc n) : X.map (new j) (Disc.lid x) = incl (f j x)
  map_box (j : J) : ∀ x ∈ Disc.box n, X.map (new j) x = incl y

theorem nonempty_adjunction [Finite J] (hfin : Y.IsFinite) (hY : Y.DimLE n) (y : Y) (f : J → C(Disc n, Y))
    (hf : ∀ j, ∀ x ∈ Disc.sphere n, f j x = y) : Nonempty (Adjunction y f) := by
  have lid := Disc.attachment_lid n
  choose g hbox hlid using fun j => lid.exists_glue (fun _ => y) (fun _ => f j) fun _ => hf j
  let φ : AttachingMaps Y n J := ⟨g, fun j =>
    lid.continuousOn (continuousOn_const.congr (hbox j)) fun u => by simpa only [hlid j u] using (f j).continuous⟩
  have : Finite (Σ k, Y.Cell k) := RelCWComplex.finite_cells_of_finite
  have : Finite (Σ k, φ.Cell k) :=
    .of_surjective (Sum.elim (fun e : Σ k, Y.Cell k => ⟨e.1, .old e.2⟩) fun j : J => ⟨_, .new j⟩) <| by
      rintro ⟨k, e | j⟩
      exacts [⟨.inl ⟨k, e⟩, rfl⟩, ⟨.inr j, rfl⟩]
  let old (k) (hk : k ≤ n) : Y.Cell k ≃ φ.Cell k := .ofBijective .old
    ⟨by rintro _ _ ⟨⟩; rfl, by rintro (e | j); exacts [⟨e, rfl⟩, by omega]⟩
  let new : J ≃ φ.Cell (n + 1) := .ofBijective .new
    ⟨by rintro _ _ ⟨⟩; rfl, by rintro (e | j); exacts [(hY _ n.lt_succ_self).elim e, ⟨j, rfl⟩]⟩
  obtain ⟨X, h, cell, finite, hmap⟩ := exists_cwSpace φ.map φ.partition (φ.boundary hY)
  let incl : C(Y, X) := .comp h φ.incl
  have boundary (j) {x} (hx : x ∈ Disc.sphere (n + 1)) : X.map (cell _ (.new j)) x = incl (g j x) :=
    (hmap ..).trans (congrArg h (φ.map_new_of_mem j hx))
  exact ⟨{
    X, incl
    isFinite := finite
    dimLE k hk := (cell k).isEmpty_congr.1 ⟨by rintro (e | j); exacts [(hY k (by omega)).false e, lt_irrefl _ hk]⟩
    incl_mem _ _ hz :=
      have ⟨_, hm, e, x, _, hx⟩ := Y.mem_below.1 hz
      mem_of_eq_of_mem ((congrArg incl hx).symm.trans (hmap _ (.old e) x).symm) (X.map_mem_below hm _ x)
    old k hk := (old k hk).trans (cell k)
    new := new.trans (cell _)
    map_old _ _ e := ContinuousMap.ext (hmap _ (.old e))
    map_lid j x := (boundary j (lid.cell_mem () x)).trans (congrArg incl (hlid j () x))
    map_box j x hx := (boundary j (lid.subset hx)).trans (congrArg incl (hbox j x hx)) }⟩

instance {y : Y} {f : J → C(Disc n, Y)} (A : Adjunction y f) [Unique (Y.Cell 0)] : Unique (A.X.Cell 0) :=
  (A.old 0 n.zero_le).symm.unique

end RelationGap
