import MappingClasses.Gluing.Charts
import MappingClasses.Gluing.Seams
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Gluing classes of pieces

Homomorphisms on the groups of the pieces that agree along the curves extend to the deck group. This is van Kampen's
theorem, and we prove it by walking outward through the tree of regions. Applied to classes between the pieces of two
surfaces, it gives a homomorphism that takes peripheral loops to peripheral loops. By the theorem of Dehn, Nielsen and
Baer, this comes from a class.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {R R' : Set (Perm Cusp)} {I I' E E' : Type}
  {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E} {c : I → Cusp → Cusp}
  {piece' : I' → Triangulation} {pieceOf' : E' → I'} {cusp' : E' → Cusp} {opp' : E' → E'} {c' : I' → Cusp → Cusp}

/-- A homomorphism on the group of a piece extends to a map on the whole group that is equivariant for multiplication on
the right. -/
theorem Atlas.exists_equivariant {π G : Type} [Group π] [Group G] (A : Atlas piece pieceOf cusp opp π) (i : I)
    (ι : (piece i).deck →* G) : ∃ F : π → G, ∀ a (g : (piece i).deck), F (a * A.chart i g) = F a * ι g := by
  obtain ⟨S, transversal, -⟩ := (A.chartHom i).range.exists_isComplement_left 1
  let e := MonoidHom.ofInjective (A.chartHom_injective i)
  refine ⟨fun a => ι (e.symm (transversal.equiv a).2), fun a g => ?_⟩
  dsimp only
  rw [show A.chart i g = e g from rfl, transversal.equiv_mul_right, map_mul e.symm, map_mul, e.symm_apply_apply]

/-- Instructions for gluing can be reversed. -/
theorem Atlas.IsGluing.exists_symm {π π' : Type} [Group π] [Group π'] {A : Atlas piece pieceOf cusp opp π}
    {A' : Atlas piece' pieceOf' cusp' opp' π'} {σ : I → I'} {ψ : I → Perm Cusp} {η : E ≃ E'} {G : E → Perm Cusp}
    (h : A.IsGluing A' σ ψ η G) : ∃ σ' ψ' G', A'.IsGluing A σ' ψ' η.symm G' := by
  have onto (j : I') : ∃ i, σ i = j := by
    obtain ⟨x, rfl, -⟩ := A'.exists_end j ⊤
    exact ⟨pieceOf (η.symm x), by simp [← h.map_piece]⟩
  choose σ' back using onto
  have pieces (x : E) (i : I) (same : pieceOf' (η x) = σ i) : pieceOf x = i := by
    obtain ⟨y, rfl, δ, hδ, near⟩ := A.exists_end i ((ψ i)⁻¹ (cusp' (η x)))
    refine congrArg pieceOf (η.injective (A'.eq_of_isConj
      ((Atlas.Restricts.id A' _).isConj_side (same.trans (h.map_piece y).symm) ?_)))
    rw [h.map_piece, eq_comm]
    exact Triangulation.puncture_eq_iff.2
      ⟨_, mul_mem (h.mem y) ((h.isLift _).conj_mem hδ), by simp [← h.map_cusp y, ← near]⟩
  have piece (x : E') : pieceOf (η.symm x) = σ' (pieceOf' x) := pieces _ _ (by simp [back])
  refine ⟨σ', fun j => (ψ (σ' j))⁻¹, fun x => (G (η.symm x))⁻¹,
    fun j => by simpa only [back] using (h.isLift (σ' j)).inv,
    fun x => η.injective (by simp [h.map_opp]), piece, fun x => (G (η.symm x)).injective (by simp [h.map_cusp]),
    fun x => ?_⟩
  simpa [← piece, mul_assoc] using (h.isLift _).inv_conj_mem (inv_mem (h.mem (η.symm x)))

namespace Triangulation.CutsInto

variable (h : T.CutsInto R piece pieceOf cusp opp c)

/-- **Van Kampen's theorem** for the pieces of a curve system. Let `ι i` be homomorphisms on the groups of the pieces
that agree along each curve after conjugation by `e x`. Then they are, up to conjugation, the restrictions of one
homomorphism `Φ`, which takes the path across the curve at `x` to `e x` up to the same changes of base point. -/
theorem exists_hom {G : Type} [Group G] (ι : ∀ i, (piece i).deck →* G) (e : E → G) (inv : ∀ x, e (opp x) = (e x)⁻¹)
    (conj : ∀ x, opp x ≠ x → e x * ι (pieceOf (opp x)) ⟨_, loop_mem _ (cusp (opp x))⟩ * (e x)⁻¹ =
      (ι (pieceOf x) ⟨_, loop_mem _ (cusp x)⟩)⁻¹) :
    ∃ (Φ : T.deck →* G) (b : I → G), (∀ i (g : (piece i).deck), Φ (h.chart i g) = b i * ι i g * (b i)⁻¹) ∧
      ∀ x, opp x ≠ x → Φ (h.atlas.door x) * b (pieceOf (opp x)) = b (pieceOf x) * e x := by
  -- First define the map on each region separately.
  choose F hF using fun i => h.atlas.exists_equivariant i (ι i)
  have turn (x : E) (a : T.deck) (k : ℤ) :
      F (pieceOf x) (a * h.atlas.side x ^ k) = F (pieceOf x) a * ι (pieceOf x) ⟨_, loop_mem _ (cusp x)⟩ ^ k := by
    rw [← map_zpow, ← hF, ← h.atlas.chart_loop_zpow]
    rfl
  -- The mismatch across a lift of a curve depends only on that lift.
  let gap (x : E) (a : T.deck) : G := F (pieceOf x) a * e x * (F (pieceOf (opp x)) (a * h.atlas.door x))⁻¹
  have gap_eq {x y : E} {a b : T.deck} (ne : opp x ≠ x) (eq : b * h.side y * b⁻¹ = a * h.side x * a⁻¹) :
      gap y b = gap x a := by
    replace eq : a⁻¹ * b * h.side y * (a⁻¹ * b)⁻¹ = h.side x := by simpa [mul_assoc] using congrArg (a⁻¹ * · * a) eq
    obtain rfl := h.eq_of_isConj (isConj_iff.2 ⟨_, eq⟩)
    obtain ⟨k, hk⟩ := h.atlas.eq_zpow (eq_mul_of_mul_inv_eq eq)
    have slide := h.atlas.door_mul_zpow ne (-k)
    rw [neg_neg] at slide
    simp only [gap]
    rw [eq_mul_of_inv_mul_eq hk, turn, mul_assoc a, ← slide, ← mul_assoc a, turn, ← inv_inv (ι (pieceOf y) _),
      ← conj y ne, inv_zpow, conj_zpow]
    group
  -- Correct the map region by region.
  obtain ⟨P, -, -, across⟩ := h.system.region_recursion (fun _ (_ : G) => True)
    (fun γ p q => ∀ x a, (a * h.side x * a⁻¹).1 = γ → q = p * gap x a) (fun γ hγ p _ => by
      obtain ⟨x, a, ne, rfl⟩ := h.exists_side hγ
      refine ⟨p * gap x a, trivial, fun y b eq => by rw [gap_eq ne (Subtype.ext eq)], fun y b eq => ?_⟩
      rw [gap_eq (x := opp x) (y := y) (a := a * h.atlas.door x) (b := b) (by rwa [h.opp_opp, ne_comm])]
      · simp [gap, h.opp_opp, inv, h.atlas.door_opp, mul_assoc]
      · rw [show b * h.side y * b⁻¹ = (a * h.side x * a⁻¹)⁻¹ from Subtype.ext eq, conj_inv]
        exact (congrArg (a * · * a⁻¹) (h.atlas.door_conj ne).symm).trans (by simp [atlas, mul_assoc]))
    (h.system.isRegion_regionAt ⊤) (a := 1) trivial
  let K (i : I) (a : T.deck) : G := P (h.region i a) * F i a
  have inside (i a) (g : (piece i).deck) : K i (a * h.atlas.chart i g) = K i a * ι i g := by
    simp only [K, hF, mul_assoc]
    rw [(h.region_eq_region_iff (a := a)).2 ⟨rfl, g, g.2, rfl⟩]
    rfl
  have door (x a) (ne : opp x ≠ x) : K (pieceOf (opp x)) (a * h.atlas.door x) = K (pieceOf x) a * e x := by
    obtain ⟨mem, here⟩ := h.region_eq_regionRight ne a
    simp only [K]
    rw [h.region_across (h.atlas.door_conj ne), across _ mem x a rfl, here]
    simp [gap, mul_assoc]
  -- The result is unique up to a factor on the left, and that factor is the homomorphism.
  obtain ⟨i₀⟩ := h.nonempty
  have left (γ : T.deck) (i a) : K i (γ * a) = K i₀ γ * (K i₀ 1)⁻¹ * K i a := by
    refine h.atlas.connected (fun i a => K i (γ * a) = K i₀ γ * (K i₀ 1)⁻¹ * K i a) (fun i a g hg eq => ?_)
      (fun x a d hd eq => ?_) i₀ 1 i a (by simp)
    · rw [← mul_assoc, inside i _ ⟨g, hg⟩, inside i _ ⟨g, hg⟩, eq, mul_assoc]
    · obtain ⟨ne, k, rfl⟩ := h.atlas.eq_zpow_mul_door hd
      have mem := zpow_mem ((piece (pieceOf x)).loop_mem (cusp x)) k
      simp only [← mul_assoc, door x _ ne, ← h.atlas.chart_loop_zpow, inside _ _ ⟨_, mem⟩, eq]
  refine ⟨.mk' (fun γ => K i₀ γ * (K i₀ 1)⁻¹) fun γ δ => by simp only [left γ i₀ δ, mul_assoc], fun i => K i 1,
    fun i g => ?_, fun x ne => ?_⟩
  · rw [← inside, one_mul, ← mul_one (h.atlas.chart i g), left _ i 1, mul_inv_cancel_right]
    rfl
  · rw [← door x 1 ne, one_mul]
    exact (left _ _ 1).symm.trans (by rw [mul_one])

/-- Classes of the pieces that fit together give a homomorphism with the prescribed seams. -/
theorem exists_hom_hasSeams {π' : Type} [Group π'] {A' : Atlas piece' pieceOf' cusp' opp' π'} {σ : I → I'}
    {ψ : I → Perm Cusp} {η : E → E'} {G : E → Perm Cusp} (glue : h.atlas.IsGluing A' σ ψ η G)
    (inj : Function.Injective η) : ∃ Φ : T.deck →* π', h.atlas.HasSeams A' Φ η G := by
  let ι (i : I) : (piece i).deck →* π' := .mk' (fun g => A'.chart (σ i) (ψ i * g * (ψ i)⁻¹)) fun g g' => by
    rw [← A'.chart_mul ((glue.isLift i).conj_mem g.2) ((glue.isLift i).conj_mem g'.2)]
    simp [mul_assoc]
  let k (x : E) : π' := A'.chart (σ (pieceOf x)) (G x * (ψ (pieceOf x))⁻¹)
  have ι_eq (x : E) (g : (piece (pieceOf x)).deck) :
      ι _ g = (k x)⁻¹ * A'.chart (pieceOf' (η x)) (G x * g * (G x)⁻¹) * k x := by
    have mem := (glue.isLift _).conj_mem g.2
    rw [glue.map_piece, show G x * g * (G x)⁻¹ = G x * (ψ (pieceOf x))⁻¹ * (ψ (pieceOf x) * g * (ψ (pieceOf x))⁻¹) *
      (G x * (ψ (pieceOf x))⁻¹)⁻¹ by group, A'.chart_conj (glue.mem x) mem]
    simp [ι, k, mul_assoc]
  have ne' {x : E} (ne : opp x ≠ x) : opp' (η x) ≠ η x := glue.map_opp x ▸ inj.ne ne
  obtain ⟨Φ, b, inside, door⟩ := h.exists_hom ι (fun x => (k x)⁻¹ * A'.door (η x) * k (opp x))
    (fun x => by simp [h.opp_opp, glue.map_opp, A'.door_opp, mul_assoc]) fun x ne => by
      simp only [ι_eq, ← (glue.isLift_end _).loop_apply, glue.map_cusp, A'.chart_loop]
      rw [← inv_inv (A'.side (η x)), ← A'.door_conj (ne' ne), glue.map_opp]
      group
  refine ⟨Φ, glue.map_opp, glue.map_cusp, fun x => b (pieceOf x) * (k x)⁻¹,
    fun x => ⟨glue.isLift_end x, fun g hg => (inside _ ⟨g, hg⟩).trans ?_⟩, fun x ne => ⟨ne' ne, ?_⟩⟩
  · simp [ι_eq, mul_assoc]
  · rw [← mul_assoc, door x ne]
    simp [mul_assoc]

/-- A homomorphism with seams takes peripheral loops to peripheral loops. -/
theorem exists_isPeripheralHom (h' : T'.CutsInto R' piece' pieceOf' cusp' opp' c') {Φ : T.deck →* T'.deck}
    {η : E → E'} {G : E → Perm Cusp} (seams : h.atlas.HasSeams h'.atlas Φ η G) :
    ∃ f, IsPeripheralHom T T' f ∧ ∀ γ : T.deck, f γ = Φ γ := by
  classical
  let f (γ : Perm Cusp) : Perm Cusp := if mem : γ ∈ T.deck then Φ ⟨γ, mem⟩ else 1
  have eq (γ : T.deck) : f γ = Φ γ := dite_eq_left γ.2
  refine ⟨f, ⟨fun γ hγ => eq ⟨γ, hγ⟩ ▸ (Φ _).2, fun γ hγ δ hδ => ?_, fun p => ?_⟩, eq⟩
  · rw [eq ⟨γ, hγ⟩, eq ⟨δ, hδ⟩, ← Subgroup.coe_mul, ← map_mul]
    exact eq (⟨γ, hγ⟩ * ⟨δ, hδ⟩)
  obtain ⟨x, a, fixed, loop⟩ := h.exists_side_eq_loop p
  obtain ⟨-, q, loop'⟩ := (h'.side_cases (η x)).resolve_right fun ⟨ne, _⟩ => ne (by rw [← seams.map_opp, fixed])
  obtain ⟨b, r, -⟩ := seams.restricts
  refine ⟨(Φ a * b x).1 q, ?_⟩
  rw [loop_deck_apply (Φ a * b x).2, ← loop, ← loop', eq, map_mul, map_mul,
    show Φ (h.side x) = b x * h'.side (η x) * (b x)⁻¹ from (r x).map_side (seams.map_cusp x)]
  simp [mul_assoc]

/-- **Gluing.** Classes between the pieces of two surfaces that fit together are the restrictions of a class, whose
seams can be prescribed. -/
theorem exists_isLift_hasSeams (h' : T'.CutsInto R' piece' pieceOf' cusp' opp' c') {σ : I → I'} {ψ : I → Perm Cusp}
    {η : E ≃ E'} {G : E → Perm Cusp} (glue : h.atlas.IsGluing h'.atlas σ ψ η G) :
    ∃ (φ : Perm Cusp) (hφ : IsLift T T' φ), h.atlas.HasSeams h'.atlas hφ.deckEquiv η G := by
  -- We also glue in the other direction, only to compare the Euler characteristics.
  obtain ⟨_, _, _, back⟩ := glue.exists_symm
  obtain ⟨Φ, seams⟩ := h.exists_hom_hasSeams glue η.injective
  obtain ⟨Φ', seams'⟩ := h'.exists_hom_hasSeams back η.symm.injective
  obtain ⟨f, peripheral, eq⟩ := h.exists_isPeripheralHom h' seams
  obtain ⟨φ, hφ, conj⟩ := peripheral.exists_isLift (h'.exists_isPeripheralHom h seams').choose_spec.1.size_le
  exact ⟨φ, hφ, by rwa [show ⇑hφ.deckEquiv = Φ from funext fun γ => Subtype.ext ((conj γ γ.2).trans (eq γ))]⟩

end Triangulation.CutsInto

end MappingClasses
