import FourSphere.Homotopy.Holonomy

/-!
# Markings and the fundamental group

A space has a marking by `G` exactly when it is path connected and its fundamental group is isomorphic to `G`. A marking
is a universal holonomy: every other one is, up to a gauge, its image under a homomorphism.
-/
noncomputable section

namespace FourSphere

open Set Function

variable {E F G H : Type} [TopologicalSpace E] [TopologicalSpace F] [Group G] [Group H] {X A : Set E} {Y : Set F}
  {φ : E → F}

/-- The homomorphism on the fundamental group that a holonomy gives. It takes inverses because Mathlib multiplies loops
from right to left. -/
def Holonomy.toHom (m : Holonomy X G) (x : X) : FundamentalGroup X x →* G :=
  .mk' (Quotient.lift (fun p : Path x x => (m.hol p)⁻¹) fun _ _ h => congrArg _ (m.hol_homotopic h)) <| by
    rintro ⟨p⟩ ⟨q⟩
    exact (congrArg Inv.inv (m.hol_trans q p)).trans (mul_inv_rev _ _)

open CategoryTheory in
/-- A path connected space is marked by its fundamental group. -/
theorem _root_.IsPathConnected.nonempty_marking (h : IsPathConnected X) (x : X) :
    Nonempty (Marking X (FundamentalGroup X x)) := by
  let c (y : X) : FundamentalGroupoid.mk y ≅ .mk x := (Groupoid.isoEquivHom ..).symm ⟦h.path y x⟧
  let e (y z : X) : Path.Homotopic.Quotient y z ≃ FundamentalGroup X x := (c y).homCongr (c z)
  have mul {y z w : X} (p : Path y z) (q : Path z w) : e y w (.mk (p.trans q)) = e z w (.mk q) * e y z (.mk p) :=
    Iso.homCongr_comp (c y) (c z) (c w) ⟦p⟧ ⟦q⟧
  refine ⟨⟨fun {y z} p => (e y z (.mk p))⁻¹, fun p q => by rw [mul, mul_inv_rev],
    fun k => by rw [Path.Homotopic.Quotient.eq.2 k]⟩, h.nonempty,
    fun eq => Path.Homotopic.Quotient.eq.1 ((e _ _).injective (inv_injective eq)), fun y z => ?_⟩
  exact inv_surjective.comp ((e y z).surjective.comp Path.Homotopic.Quotient.mk_surjective)

namespace Holonomy

/-- The holonomy is a marking. -/
structure IsMarking (m : Holonomy X G) : Prop where
  nonempty : X.Nonempty
  injective : ∀ {x y : X} {p q : Path x y}, m.hol p = m.hol q → p.Homotopic q
  surjective : ∀ (x y : X) (g : G), ∃ p : Path x y, m.hol p = g

variable {m : Holonomy X G} {m' : Holonomy Y H} {f : G →* H}

namespace IsMarking

/-- The marking that it is. -/
def toMarking (h : m.IsMarking) : Marking X G := ⟨m, h.nonempty, h.injective, h.surjective⟩

theorem isPathConnected (h : m.IsMarking) : IsPathConnected X :=
  let ⟨x, hx⟩ := h.nonempty
  .of_base ⟨x, hx⟩ fun y => ⟨(h.surjective _ y 1).choose⟩

/-- It is enough to look at the loops at one point. -/
theorem of_loops (hX : IsPathConnected X) (x : X) (inj : ∀ p : Path x x, m.hol p = 1 → p.Homotopic (.refl x))
    (surj : ∀ g, ∃ p : Path x x, m.hol p = g) : m.IsMarking := by
  refine ⟨hX.nonempty, fun {y z p q} eq => ?_, fun y z g => ?_⟩
  · obtain ⟨u⟩ := hX.nonempty_marking x
    have loop := u.hol_homotopic <| inj (((hX.path x y).trans p).trans ((hX.path x y).trans q).symm) <| by
      simp only [hol_trans, hol_symm, eq, mul_inv_cancel]
    simp only [hol_trans, hol_symm, hol_refl, mul_inv_eq_one] at loop
    exact u.injective (mul_left_cancel loop)
  · obtain ⟨p, hp⟩ := surj (m.hol (hX.path x y) * g * (m.hol (hX.path x z))⁻¹)
    exact ⟨(hX.path x y).symm.trans (p.trans (hX.path x z)), by simp [hol_trans, hp]⟩

theorem gauge (h : m.IsMarking) (a : E → G) : (m.gauge a).IsMarking :=
  ⟨h.nonempty, fun eq => h.injective (by simpa using eq), fun x y g =>
    (h.surjective x y (a x * g * (a y)⁻¹)).imp fun p hp => by simp [hp, mul_assoc]⟩

theorem map (h : m.IsMarking) (hf : Bijective f) : (m.map f).IsMarking :=
  ⟨h.nonempty, fun eq => h.injective (hf.1 eq), fun x y =>
    hf.2.forall.2 fun g => (h.surjective x y g).imp fun _ => congrArg f⟩

theorem bijective_toHom (h : m.IsMarking) (x : X) : Bijective (m.toHom x) :=
  ⟨by rintro ⟨p⟩ ⟨q⟩ eq; exact Quot.sound (h.injective (inv_injective eq)),
    fun g => let ⟨p, hp⟩ := h.surjective x x g⁻¹; ⟨.fromPath (.mk p), inv_eq_iff_eq_inv.2 hp⟩⟩

/-- On the loops at one point, every holonomy factors through a marking. -/
theorem exists_hom (h : m.IsMarking) (k : Holonomy X H) (x : X) : ∃ f : G →* H, ∀ p : Path x x, k.hol p = f (m.hol p) := by
  let e := MulEquiv.ofBijective _ (h.bijective_toHom x)
  refine ⟨(k.toHom x).comp e.symm.toMonoidHom, fun p => inv_injective ?_⟩
  rw [← map_inv]
  exact (congrArg (k.toHom x) (e.symm_apply_apply (.fromPath (.mk p)))).symm

/-- Every continuous map out of a marked space induces a homomorphism. -/
theorem exists_induces (h : m.IsMarking) (m' : Holonomy Y H) (hφ : IsMap φ X Y) : ∃ f, m.Induces m' φ f :=
  let ⟨x, hx⟩ := h.nonempty
  (h.exists_hom (m'.comap hφ) ⟨x, hx⟩).imp fun _ => .of_loops h.isPathConnected _ hφ

/-- A marked space is simply connected exactly when its group is trivial. -/
theorem isSimplyConnected_iff (h : m.IsMarking) : IsSimplyConnected X ↔ Subsingleton G := by
  refine ⟨fun simple => ?_, fun _ => .of_homotopic h.isPathConnected fun _ _ => h.injective (Subsingleton.elim _ _)⟩
  obtain ⟨x, hx⟩ := h.nonempty
  have := simple.simplyConnectedSpace
  exact (h.bijective_toHom ⟨x, hx⟩).2.subsingleton

end IsMarking

/-- The induced homomorphism is bijective exactly when the pullback is a marking too. -/
theorem Induces.isMarking_iff (h : m.Induces m' φ f) (hm : m.IsMarking) : (m'.comap h.isMap).IsMarking ↔ Bijective f := by
  obtain ⟨hφ, a, ha⟩ := h
  refine ⟨fun hm' => ?_, fun hf => ?_⟩
  · obtain ⟨x⟩ := hm.nonempty.to_subtype
    refine ⟨fun g g' eq => ?_, fun k => ?_⟩
    · obtain ⟨p, rfl⟩ := hm.surjective x x g
      obtain ⟨q, rfl⟩ := hm.surjective x x g'
      exact m.hol_homotopic (hm'.injective (by simp [ha, eq]))
    · obtain ⟨p, hp⟩ := hm'.surjective x x ((a x)⁻¹ * k * a x)
      exact ⟨m.hol p, by simpa [ha] using hp⟩
  · rw [show m'.comap hφ = (m.map f).gauge a from ext ha]
    exact (hm.map hf).gauge a

end Holonomy

namespace Marking

variable (m : Marking X G)

theorem isMarking : m.IsMarking := ⟨m.nonempty, m.injective, m.surjective⟩

include m in
theorem isPathConnected : IsPathConnected X := m.isMarking.isPathConnected

/-- The group of a marking is the fundamental group. -/
def equiv (x : X) : FundamentalGroup X x ≃* G := .ofBijective _ (m.isMarking.bijective_toHom x)

/-- Replacing the group by an isomorphic one. -/
def ofEquiv (e : G ≃* H) : Marking X H := (m.isMarking.map (f := e.toMonoidHom) e.bijective).toMarking

/-- An element dies in a marked space if its loops read 1 there. -/
theorem diesIn (m₀ : Holonomy A H) (sub : A ⊆ X) {c : H} (h : ∀ γ, m₀.Reads γ c → m.Reads γ 1) : m₀.DiesIn sub c :=
  fun x p conj => m.injective <| by
    rw [m.hol_refl]
    exact isConj_one_left.1 ((m.reads_hol (p.mono sub)).isConj (h p.curve ⟨x, p, rfl, conj⟩))

theorem diesIn_one {Z : Set E} (sub : X ⊆ Z) : m.DiesIn sub 1 :=
  fun x _ conj => (m.injective ((isConj_one_left.1 conj).trans (m.hol_refl x).symm)).mono sub

end Marking

theorem _root_.IsPathConnected.exists_isMarking (h : IsPathConnected X) :
    ∃ (G : Type) (_ : Group G) (m : Holonomy X G), m.IsMarking :=
  let ⟨x, hx⟩ := h.nonempty
  let ⟨m⟩ := h.nonempty_marking ⟨x, hx⟩
  ⟨_, _, _, m.isMarking⟩

/-! ## Simply connected spaces -/

/-- A path connected space in which every holonomy comes from a potential is simply connected. -/
theorem _root_.IsPathConnected.isSimplyConnected (hX : IsPathConnected X)
    (h : ∀ (G : Type) [Group G] (m : Holonomy X G), ∃ a : E → G, ∀ (x y : X) (p : Path x y), m.hol p = (a x)⁻¹ * a y) :
    IsSimplyConnected X := by
  obtain ⟨G, _, m, hm⟩ := hX.exists_isMarking
  obtain ⟨a, ha⟩ := h G m
  exact .of_homotopic hX fun p q => hm.injective (by rw [ha, ha])

theorem _root_.IsSimplyConnected.nonempty_marking (h : IsSimplyConnected X) [Subsingleton G] : Nonempty (Marking X G) :=
  ⟨.ofPotential X 1, h.nonempty, fun _ => h.homotopic _ _, fun x y _ => ⟨h.isPathConnected.path x y, Subsingleton.elim _ _⟩⟩

/-! ## Products -/

theorem _root_.Path.homotopic_of_fst_snd {a b : ↥(X ×ˢ Y)} {p q : Path a b} (h : (p.image .fst).Homotopic (q.image .fst))
    (k : (p.image .snd).Homotopic (q.image .snd)) : p.Homotopic q := h.pair k

/-- A path in a product is read in both factors. -/
def Holonomy.prod (m : Holonomy X G) (m' : Holonomy Y H) : Holonomy (X ×ˢ Y) (G × H) where
  hol p := ((m.comap .fst).hol p, (m'.comap .snd).hol p)
  hol_trans p q := by simp only [Holonomy.hol_trans]; rfl
  hol_homotopic k := by rw [Holonomy.hol_homotopic _ k, Holonomy.hol_homotopic _ k]

theorem Holonomy.IsMarking.prod {m : Holonomy X G} {m' : Holonomy Y H} (h : m.IsMarking) (h' : m'.IsMarking) :
    (m.prod m').IsMarking where
  nonempty := h.nonempty.prod h'.nonempty
  injective eq := Path.homotopic_of_fst_snd (h.injective (congrArg Prod.fst eq)) (h'.injective (congrArg Prod.snd eq))
  surjective a b g :=
    let ⟨p, hp⟩ := h.surjective ⟨_, a.2.1⟩ ⟨_, b.2.1⟩ g.1
    let ⟨q, hq⟩ := h'.surjective ⟨_, a.2.2⟩ ⟨_, b.2.2⟩ g.2
    ⟨p.pair q, Prod.ext hp hq⟩

theorem Holonomy.Reads.prod {m : Holonomy X G} {m' : Holonomy Y H} {γ : ℝ → E} {δ : ℝ → F} {g : G} {k : H} :
    m.Reads γ g → m'.Reads δ k → (m.prod m').Reads (fun t => (γ t, δ t)) (g, k) := by
  rintro ⟨x, p, rfl, hp⟩ ⟨y, q, rfl, hq⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 hp
  obtain ⟨d, hd⟩ := isConj_iff.1 hq
  exact ⟨_, p.pair q, rfl, isConj_iff.2 ⟨(c, d), Prod.ext hc hd⟩⟩

end FourSphere
