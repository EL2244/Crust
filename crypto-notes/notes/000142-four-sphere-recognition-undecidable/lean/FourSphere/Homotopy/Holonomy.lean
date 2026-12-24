import FourSphere.Homotopy.Paths

/-!
# Holonomies

A holonomy can be pulled back along a continuous map, pushed forward along a homomorphism, and *gauged*, that is,
conjugated by an element that depends on the point. Homotopic maps give pullbacks that differ by a gauge.
-/
noncomputable section

namespace FourSphere

open Set

variable {E F D G H K : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D] [Group G] [Group H] [Group K]
  {X A : Set E} {Y : Set F} {Z : Set D} {x y z : X} {φ φ' : E → F} {ψ : F → D} {γ : ℝ → E} {g g' : G}

namespace Holonomy

variable (m : Holonomy X G)

@[ext] theorem ext {m m' : Holonomy X G} (h : ∀ (x y : X) (p : Path x y), m.hol p = m'.hol p) : m = m' := by
  cases m; cases m'; congr; funext x y p; exact h x y p

theorem hol_congr {x' y' : X} {p : Path x y} {q : Path x' y'} (h : ∀ t, (p t : E) = q t) : m.hol p = m.hol q := by
  obtain rfl : x = x' := Subtype.ext (by simpa using h 0)
  obtain rfl : y = y' := Subtype.ext (by simpa using h 1)
  rw [show p = q by ext t; exact h t]

@[simp] theorem hol_refl (x : X) : m.hol (.refl x) = 1 := by simpa using m.hol_trans (.refl x) (.refl x)

@[simp] theorem hol_symm (p : Path x y) : m.hol p.symm = (m.hol p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← m.hol_trans, m.hol_homotopic (.symm_trans p), hol_refl]

/-- Reading a path by reading its image. -/
def comap (m : Holonomy Y G) (h : IsMap φ X Y) : Holonomy X G where
  hol p := m.hol (p.image h)
  hol_trans p q := by rw [Path.image_trans, m.hol_trans]
  hol_homotopic k := m.hol_homotopic (k.image h)

/-- The restriction to a subspace. -/
def restrict (sub : A ⊆ X) : Holonomy A G where
  hol p := m.hol (p.mono sub)
  hol_trans p q := by rw [Path.mono_trans, m.hol_trans]
  hol_homotopic k := m.hol_homotopic (k.mono sub)

/-- A holonomy followed by a homomorphism. -/
def map (f : G →* H) : Holonomy X H where
  hol p := f (m.hol p)
  hol_trans p q := by rw [m.hol_trans, map_mul]
  hol_homotopic k := congrArg f (m.hol_homotopic k)

/-- A holonomy conjugated by the element `a x` at each point `x`. -/
def gauge (a : E → G) : Holonomy X G where
  hol {x y} p := (a x)⁻¹ * m.hol p * a y
  hol_trans p q := by rw [m.hol_trans]; group
  hol_homotopic k := by rw [m.hol_homotopic k]

/-- The holonomy that depends only on the ends of a path, through the potential `a`. -/
def ofPotential (X : Set E) (a : E → G) : Holonomy X G where
  hol {x y} _ := (a x)⁻¹ * a y
  hol_trans _ _ := by group
  hol_homotopic _ := rfl

@[simp] theorem comap_hol (m : Holonomy Y G) (h : IsMap φ X Y) (p : Path x y) :
    (m.comap h).hol p = m.hol (p.image h) := rfl

@[simp] theorem restrict_hol (sub : A ⊆ X) {x y : A} (p : Path x y) : (m.restrict sub).hol p = m.hol (p.mono sub) := rfl

@[simp] theorem map_hol (f : G →* H) (p : Path x y) : (m.map f).hol p = f (m.hol p) := rfl

@[simp] theorem gauge_hol (a : E → G) (p : Path x y) : (m.gauge a).hol p = (a x)⁻¹ * m.hol p * a y := rfl

/-- A homotopy sweeps a path across a square, and the two ways round the square read the same. -/
theorem hol_square (m : Holonomy Y G) {h : IsMap φ X Y} {h' : IsMap φ' X Y}
    (K : h.toContinuousMap.Homotopy h'.toContinuousMap) (p : Path x y) :
    m.hol (K.evalAt x) * m.hol (p.image h') = m.hol (p.image h) * m.hol (K.evalAt y) :=
  (m.hol_trans _ _).symm.trans <| (m.hol_homotopic (.map_trans_evalAt K p)).symm.trans (m.hol_trans _ _)

/-- Two holonomies on a path connected space that agree on the loops at one point differ by a gauge. -/
theorem exists_gauge_of_loops (k : Holonomy X G) (hX : IsPathConnected X) (x : X) (h : ∀ p : Path x x, k.hol p = m.hol p) :
    ∃ a : E → G, a x = 1 ∧ ∀ (y z : X) (p : Path y z), k.hol p = (a y)⁻¹ * m.hol p * a z := by
  refine ⟨Function.extend Subtype.val (fun y : X => (m.hol (hX.path x y))⁻¹ * k.hol (hX.path x y)) 1, ?_⟩
  simp only [Subtype.val_injective.extend_apply, h, inv_mul_cancel, true_and]
  intro y z p
  have loop := h ((hX.path x y).trans (p.trans (hX.path x z).symm))
  simp only [hol_trans, hol_symm] at loop
  rw [eq_mul_of_mul_inv_eq (eq_inv_mul_of_mul_eq loop)]
  group

/-! ## Reading free loops -/

theorem reads_hol (p : Path x x) : m.Reads p.curve (m.hol p) := ⟨x, p, rfl, .refl _⟩

theorem reads_const {c : E} (hc : c ∈ X) : m.Reads (fun _ => c) 1 := ⟨⟨c, hc⟩, .refl _, rfl, by rw [hol_refl]⟩

variable {m}

theorem Reads.mem (h : m.Reads γ g) (t : ℝ) : γ t ∈ X := by obtain ⟨x, p, rfl, -⟩ := h; exact p.curve_mem t

theorem Reads.conj (h : m.Reads γ g) (c : IsConj g g') : m.Reads γ g' := let ⟨x, p, e, h⟩ := h; ⟨x, p, e, h.trans c⟩

theorem Reads.congr {γ' : ℝ → E} (h : m.Reads γ g) (eq : ∀ t, γ t = γ' t) : m.Reads γ' g := funext eq ▸ h

theorem Reads.isConj (h : m.Reads γ g) (h' : m.Reads γ g') : IsConj g g' := by
  obtain ⟨x, p, rfl, h⟩ := h
  obtain ⟨y, q, e, h'⟩ := h'
  have same : m.hol q = m.hol p := m.hol_congr fun t => by simpa using congrFun e t
  exact h.symm.trans (same ▸ h')

theorem Reads.map (h : m.Reads γ g) (f : G →* H) : (m.map f).Reads γ (f g) :=
  let ⟨x, p, e, h⟩ := h
  ⟨x, p, e, f.map_isConj h⟩

theorem reads_restrict (sub : A ⊆ X) : (m.restrict sub).Reads γ g ↔ m.Reads γ g ∧ ∀ t, γ t ∈ A := by
  refine ⟨fun h => ⟨?_, h.mem⟩, ?_⟩
  · obtain ⟨x, p, e, h⟩ := h
    exact ⟨_, p.mono sub, e, h⟩
  · rintro ⟨⟨x, p, rfl, h⟩, mem⟩
    exact ⟨_, p.restrict fun t => p.curve_coe t ▸ mem t, rfl, h⟩

/-! ## The homomorphism that a map induces -/

/-- Up to a gauge, `m'` reads the image of a path under `φ` as the image of its reading under `f`. -/
structure Induces (m : Holonomy X G) (m' : Holonomy Y H) (φ : E → F) (f : G →* H) : Prop where
  isMap : IsMap φ X Y
  exists_gauge : ∃ a : E → H, ∀ (x y : X) (p : Path x y), m'.hol (p.image isMap) = (a x)⁻¹ * f (m.hol p) * a y

variable {m' : Holonomy Y H} {m'' : Holonomy Z K} {f : G →* H} {f' : H →* K}

theorem induces_comap (m : Holonomy Y G) (h : IsMap φ X Y) : (m.comap h).Induces m φ (.id G) := ⟨h, 1, by simp⟩

namespace Induces

theorem comp (k : m'.Induces m'' ψ f') (h : m.Induces m' φ f) : m.Induces m'' (ψ ∘ φ) (f'.comp f) := by
  obtain ⟨hφ, a, ha⟩ := h
  obtain ⟨hψ, b, hb⟩ := k
  refine ⟨hψ.comp hφ, fun x => f' (a x) * b (φ x), fun x y p => (hb _ _ (p.image hφ)).trans ?_⟩
  simp [ha, mul_assoc]

theorem reads (h : m.Induces m' φ f) (r : m.Reads γ g) : m'.Reads (φ ∘ γ) (f g) := by
  obtain ⟨hφ, a, ha⟩ := h
  obtain ⟨x, p, rfl, c⟩ := r.map f
  exact ⟨_, p.image hφ, rfl, (isConj_iff.2 ⟨a x, by rw [ha, map_hol]; group⟩).trans c⟩

/-- Homotopic maps induce the same homomorphism. -/
theorem homotopic (h : m.Induces m' φ f) (k : MapsHomotopic φ φ' X Y) : m.Induces m' φ' f := by
  obtain ⟨hφ, a, ha⟩ := h
  obtain ⟨_, hφ', ⟨K⟩⟩ := k
  refine ⟨hφ', Function.extend Subtype.val (fun x : X => a x * m'.hol (K.evalAt x)) 1, fun x y p => ?_⟩
  rw [eq_inv_mul_of_mul_eq (m'.hol_square K p), ha, Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
  group

/-- In a path connected space, it is enough to look at the loops at one point. -/
theorem of_loops (hX : IsPathConnected X) (x : X) (hφ : IsMap φ X Y)
    (h : ∀ p : Path x x, m'.hol (p.image hφ) = f (m.hol p)) : m.Induces m' φ f :=
  ⟨hφ, ((m.map f).exists_gauge_of_loops (m'.comap hφ) hX x h).imp fun _ => And.right⟩

end Induces

end Holonomy

theorem _root_.IsSimplyConnected.hol_eq_one (h : IsSimplyConnected X) (m : Holonomy X G) (p : Path x x) : m.hol p = 1 :=
  (m.hol_homotopic (h.homotopic p (.refl x))).trans (m.hol_refl x)

/-- In a simply connected space, every holonomy comes from a potential. -/
theorem _root_.IsSimplyConnected.exists_potential (h : IsSimplyConnected X) (m : Holonomy X G) :
    ∃ a : E → G, ∀ (x y : X) (p : Path x y), m.hol p = (a x)⁻¹ * a y := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨a, -, ha⟩ := (m.map 1).exists_gauge_of_loops m h.isPathConnected ⟨x, hx⟩ (h.hol_eq_one m)
  exact ⟨a, fun x y p => (ha x y p).trans (by simp)⟩

end FourSphere
