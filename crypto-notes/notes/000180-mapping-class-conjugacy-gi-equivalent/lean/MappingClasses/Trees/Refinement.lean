import MappingClasses.Trees.Core

/-!
# Refining a colouring of the ends (Step 1 of Proposition 7.8)

Two ends have the same colour for as long as we see no reason why a matching could not take one to the other. They keep
it if their opposite ends have the same colour, and if some member of `Iso(Y, Z)` takes one to the other and keeps all
colours. As in the paper, the test is a count on a periodic piece, and a system of congruences on a pseudo-Anosov piece.

This takes the place of the paper's relation `∼`. That is defined from the leaves of the trees inward, whereas we refine
everywhere at once until nothing changes, and so deal with the paths of the core as well.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Finset

namespace Diagram

variable (Δ : Diagram)

/-- The two ends have the same labels: the type, the period of the piece, the screw number, whether the end is a
puncture, and whether an endless walk begins there. -/
def Alike (x y : Fin Δ.size) : Prop :=
  Δ.type y = Δ.type x ∧ Δ.period y = Δ.period x ∧ Δ.screw y = Δ.screw x ∧ (Δ.opp y = y ↔ Δ.opp x = x) ∧
    (y ∈ Δ.endless ↔ x ∈ Δ.endless)

section
variable {Δ} {x y : Fin Δ.size}

theorem Alike.type (h : Δ.Alike x y) : Δ.type y = Δ.type x := h.1
theorem Alike.period (h : Δ.Alike x y) : Δ.period y = Δ.period x := h.2.1
theorem Alike.screw (h : Δ.Alike x y) : Δ.screw y = Δ.screw x := h.2.2.1
theorem Alike.puncture (h : Δ.Alike x y) : Δ.opp y = y ↔ Δ.opp x = x := h.2.2.2.1
theorem Alike.endless (h : Δ.Alike x y) : y ∈ Δ.endless ↔ x ∈ Δ.endless := h.2.2.2.2

end

/-- A colouring of the ends, given by the set `E` of the pairs that have the same colour. The two mapping classes
permute the colours, and a colour determines the labels and the period of an end. -/
structure IsPartition (E : Finset (Fin Δ.size × Fin Δ.size)) : Prop where
  blocks : Blocks Δ.act fun x y => (x, y) ∈ E
  alike : ∀ {x y}, (x, y) ∈ E → Δ.Alike x y
  periods : ∀ {x y} (n : ℕ), (x, y) ∈ E → (Δ.act ^ n) x = x → (Δ.act ^ n) y = y

/-- Some member of `Iso(Y, Z)` takes `x` to `y` and keeps the colours. -/
def Extends (E : Finset (Fin Δ.size × Fin Δ.size)) (x y : Fin Δ.size) : Prop :=
  ∃ ω, Δ.Iso x ω ∧ ω x = y ∧ ∀ z ∈ Δ.ends x, (z, ω z) ∈ E

/-- Refining the colouring would not change it. -/
structure IsStable (E : Finset (Fin Δ.size × Fin Δ.size)) : Prop extends Δ.IsPartition E where
  opp : ∀ {x y}, (x, y) ∈ E → (Δ.opp x, Δ.opp y) ∈ E
  extend : ∀ {x y}, (x, y) ∈ E → Δ.Extends E x y

/-- A map that takes `x` to `y` and keeps the colours may take `z` to `u`. -/
def MayTake (E : Finset (Fin Δ.size × Fin Δ.size)) (x y z u : Fin Δ.size) : Prop := (z, u) ∈ E ∧ (z = x → y = u)

/-- The test for `Extends`. Each colour occurs equally often on the two pieces. If they are pseudo-Anosov, then in one
of the listed cosets every two ends can be taken where they may go. -/
def PassesTest (E : Finset (Fin Δ.size × Fin Δ.size)) (x y : Fin Δ.size) : Prop :=
  (∀ z, #((univ.filter fun u => Δ.piece u = Δ.piece x).filter fun u => (z, u) ∈ E) =
    #((univ.filter fun u => Δ.piece u = Δ.piece y).filter fun u => (z, u) ∈ E)) ∧
  (Δ.type x = none → ∃ σ ∈ Δ.cosets x, ∀ z w, Δ.piece z = Δ.piece x → Δ.piece w = Δ.piece x →
    ∃ q, Δ.SameOrbit (σ z, σ w) q ∧ Δ.MayTake E x y z q.1 ∧ Δ.MayTake E x y w q.2)

open Classical in
/-- One round of refinement. -/
def refineOnce (E : Finset (Fin Δ.size × Fin Δ.size)) : Finset (Fin Δ.size × Fin Δ.size) :=
  E.filter fun p => (Δ.opp p.1, Δ.opp p.2) ∈ E ∧ Δ.PassesTest E p.1 p.2

/-- The colouring, refined until nothing changes. -/
def refined (E : Finset (Fin Δ.size × Fin Δ.size)) : Finset (Fin Δ.size × Fin Δ.size) := Δ.refineOnce^[#E] E

section Time

variable {A : Type} {e : A → Tree} {Δ : A → Diagram} {E : ∀ a, Finset (Fin (Δ a).size × Fin (Δ a).size)}

@[ptime] theorem pdec_passesTest {x y : ∀ a, Fin (Δ a).size} (hΔ : PTime e Δ) (hE : PTime e E) (hx : PTime e x)
    (hy : PTime e y) : PDec e fun a => (Δ a).PassesTest (E a) (x a) (y a) := by
  unfold PassesTest MayTake
  polytime

@[ptime] theorem ptime_refined (hΔ : PTime e Δ) (hE : PTime e E) : PTime e fun a => (Δ a).refined (E a) := by
  unfold refined refineOnce
  polytime

end Time

variable {Δ} {E : Finset (Fin Δ.size × Fin Δ.size)} {x y : Fin Δ.size} {ω θ : Fin Δ.size → Fin Δ.size}

namespace Valid

variable (h : Δ.Valid)
include h

/-- A member of `Iso(Y, Z)` can be carried along by the two classes. -/
theorem iso_carried (iso : Δ.Iso x ω) (n : ℕ) (eq : ∀ z ∈ Δ.ends x, θ ((Δ.act ^ n) z) = (Δ.act ^ n) (ω z)) :
    Δ.Iso ((Δ.act ^ n) x) θ := by
  obtain ⟨back, iso', inverse⟩ := h.iso_inv (h.iso_pow x n)
  refine h.iso_congr (h.iso_comp (h.iso_comp (ω' := ω) iso' (by rwa [inverse x rfl])) (h.iso_pow _ n)) fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := (h.iso_pow x n).bijOn.surjOn hw
  simp only [Function.comp_apply, inverse z hz, eq z hz]

/-- The test is necessary. -/
theorem passesTest (hE : Δ.IsPartition E) : Δ.Extends E x y → Δ.PassesTest E x y := by
  rintro ⟨ω, iso, rfl, keeps⟩
  refine ⟨fun z => card_nbij ω (fun u hu => ?_) (iso.bijOn.injOn.mono fun u hu => by simp_all) fun v hv => ?_,
    fun rigid => ?_⟩
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨iso.bijOn.mapsTo hu.1, hE.blocks.trans hu.2 (keeps u hu.1)⟩
  · simp only [Set.mem_image, mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := iso.bijOn.surjOn hv.1
    exact ⟨u, ⟨hu, hE.blocks.trans hv.2 (hE.blocks.symm (keeps u hu))⟩, rfl⟩
  · obtain ⟨σ, mem, t, eq⟩ := iso.coset rigid
    have power {z} (hz : z ∈ Δ.ends x) : Δ.ret^[t] (σ z) = ω z := by
      rw [eq z hz, h.map_iterate_ret (h.iso_of_mem rigid mem) hz]
    exact ⟨σ, mem, fun z w hz hw =>
      ⟨(ω z, ω w), ⟨t, power hz, power hw⟩, ⟨keeps z hz, fun eq => by rw [eq]⟩, keeps w hw, fun eq => by rw [eq]⟩⟩

/-- The test suffices on a pseudo-Anosov piece. Each end asks for a residue class of exponents, and every two of these
meet, so the Chinese remainder theorem applies. -/
theorem extends_of_pseudoAnosov (hE : Δ.IsPartition E) (mem : (x, y) ∈ E) (test : Δ.PassesTest E x y)
    (rigid : Δ.type x = none) : Δ.Extends E x y := by
  obtain ⟨σ, listed, pairs⟩ := test.2 rigid
  have dial (z) (hz : Δ.piece z = Δ.piece x) : ∃ t₀ n, ∀ t, Δ.MayTake E x y z (Δ.ret^[t] (σ z)) ↔ t ≡ t₀ [MOD n] := by
    obtain ⟨⟨_, _⟩, ⟨t₀, rfl, -⟩, may, -⟩ := pairs z z hz hz
    simp only [MayTake, h.iterate_ret rfl, pow_mul] at may ⊢
    obtain rfl | ne := eq_or_ne z x
    · exact ⟨t₀, ((Blocks.eq _).exists_modulus (may.2 rfl)).imp fun n k t =>
        .trans ⟨fun k => k.2 rfl, fun eq => ⟨eq ▸ mem, fun _ => eq⟩⟩ (k t)⟩
    · exact ⟨t₀, by simpa only [ne, false_imp_iff, and_true] using (hE.blocks.pow _).exists_modulus may.1⟩
  choose! t₀ n dial using dial
  obtain ⟨t, all⟩ := exists_modEq_of_pairwise (univ.filter fun z => Δ.piece z = Δ.piece x) n t₀ fun z hz w hw => by
    obtain ⟨⟨_, _⟩, ⟨t, rfl, rfl⟩, mayz, mayw⟩ := pairs z w (mem_filter.1 hz).2 (mem_filter.1 hw).2
    exact ⟨t, (dial z (mem_filter.1 hz).2 t).1 mayz, (dial w (mem_filter.1 hw).2 t).1 mayw⟩
  have may (z) (hz : z ∈ Δ.ends x) := (dial z hz t).2 (all z (mem_filter.2 ⟨mem_univ z, hz⟩))
  exact ⟨_, h.iso_comp (h.iso_of_mem rigid listed) (h.iso_iterate_ret _ t), ((may x rfl).2 rfl).symm,
    fun z hz => (may z hz).1⟩

/-- The test suffices on a periodic piece, where the orbits of ends can be matched one at a time. -/
theorem extends_of_periodic (hE : Δ.IsPartition E) (mem : (x, y) ∈ E) (test : Δ.PassesTest E x y)
    (periodic : Δ.type x ≠ none) : Δ.Extends E x y := by
  have ret {u z} (hz : Δ.piece z = Δ.piece u) (period : Δ.period u = Δ.period x) :
      (Δ.act ^ Δ.period x) z = Δ.ret z := by
    rw [ret, h.period_eq hz, period]
  have closed {u} (period : Δ.period u = Δ.period x) (z) (hz : z ∈ univ.filter fun z => Δ.piece z = Δ.piece u) :
      (Δ.act ^ Δ.period x) z ∈ univ.filter fun z => Δ.piece z = Δ.piece u := by
    simpa [ret (mem_filter.1 hz).2 period, h.piece_ret] using hz
  have period := (hE.alike mem).period
  obtain ⟨ω, bij, good, rfl⟩ := (hE.blocks.pow (Δ.period x)).exists_bijOn (fun n => pow_mul Δ.act .. ▸ hE.periods _)
    (closed rfl) (closed period) test.1 (by simp) (by simp) mem
  simp only [coe_filter, mem_filter, mem_univ, true_and] at bij good
  refine ⟨ω, ⟨bij, fun z hz => (hE.alike (good z hz).2).type, fun z hz => ?_, (absurd · periodic)⟩, rfl,
    fun z hz => (good z hz).2⟩
  rw [← ret hz rfl, (good z hz).1, ret (bij.mapsTo hz) period]

theorem mem_refineOnce (hE : Δ.IsPartition E) :
    (x, y) ∈ Δ.refineOnce E ↔ (x, y) ∈ E ∧ (Δ.opp x, Δ.opp y) ∈ E ∧ Δ.Extends E x y := by
  simp only [refineOnce, mem_filter]
  refine and_congr_right fun mem => and_congr_right' ⟨fun test => ?_, h.passesTest hE⟩
  exact (em _).elim (h.extends_of_pseudoAnosov hE mem test) (h.extends_of_periodic hE mem test)

/-- The sets `Iso(Y, Z)` form a groupoid, so `Extends` is an equivalence relation. -/
theorem blocks_extends (hE : Δ.IsPartition E) : Blocks Δ.act (Δ.Extends E) where
  refl x := ⟨id, h.iso_id x, rfl, fun z _ => hE.blocks.refl z⟩
  symm := by
    rintro x _ ⟨ω, iso, rfl, keeps⟩
    obtain ⟨ω', iso', inverse⟩ := h.iso_inv iso
    refine ⟨ω', iso', inverse x rfl, fun w hw => ?_⟩
    obtain ⟨z, hz, rfl⟩ := iso.bijOn.surjOn hw
    exact (inverse z hz).symm ▸ hE.blocks.symm (keeps z hz)
  trans := by
    rintro x _ _ ⟨ω, iso, rfl, keeps⟩ ⟨ω', iso', rfl, keeps'⟩
    exact ⟨_, h.iso_comp iso iso', rfl, fun z hz => hE.blocks.trans (keeps z hz) (keeps' _ (iso.bijOn.mapsTo hz))⟩
  apply := by
    rintro x _ ⟨ω, iso, rfl, keeps⟩
    refine ⟨fun z => Δ.act (ω (Δ.act.symm z)), h.iso_carried iso 1 (by simp), by simp, fun w hw => ?_⟩
    obtain ⟨z, rfl⟩ := Δ.act.surjective w
    simpa using hE.blocks.apply (keeps z ((h.piece_act ..).1 hw))

theorem isPartition_iterate (hE : Δ.IsPartition E) (k : ℕ) : Δ.IsPartition (Δ.refineOnce^[k] E) := by
  induction k generalizing E with
  | zero => exact hE
  | succ k ih =>
    refine ih ⟨?_, fun mem => hE.alike ((h.mem_refineOnce hE).1 mem).1,
      fun n mem => hE.periods n ((h.mem_refineOnce hE).1 mem).1⟩
    have old := hE.blocks
    have new := h.blocks_extends hE
    simp only [h.mem_refineOnce hE]
    exact ⟨⟨fun _ => ⟨old.refl _, old.refl _, new.refl _⟩, .imp old.symm (.imp old.symm new.symm),
      fun ⟨a, b, c⟩ => .imp (old.trans a) (.imp (old.trans b) (new.trans c))⟩,
      .imp old.apply (.imp (by simpa only [h.opp_act] using old.apply) new.apply)⟩

/-- The refined colouring is stable, since every round that changes it removes a pair. -/
theorem isStable_refined (hE : Δ.IsPartition E) : Δ.IsStable (Δ.refined E) := by
  classical
  have partition : Δ.IsPartition (Δ.refined E) := h.isPartition_iterate hE _
  have stops : Δ.refineOnce (Δ.refined E) = Δ.refined E := iterate_stops _ le_rfl fun _ => filter_subset ..
  have stays {x y} (mem : (x, y) ∈ Δ.refined E) := ((h.mem_refineOnce partition).1 (stops.symm ▸ mem)).2
  exact ⟨partition, fun mem => (stays mem).1, fun mem => (stays mem).2⟩

/-- A matching that keeps the colours also keeps the refined colours. -/
theorem mem_refined (hE : Δ.IsPartition E) {η : Fin Δ.size → Fin Δ.size} (fits : ∀ x, Δ.Fits η x)
    (keeps : ∀ x, Δ.first x → (x, η x) ∈ E) : ∀ x, Δ.first x → (x, η x) ∈ Δ.refined E := by
  unfold refined
  induction #E with
  | zero => exact keeps
  | succ k ih =>
    intro x first
    rw [Function.iterate_succ_apply', h.mem_refineOnce (h.isPartition_iterate hE k), ← (fits x).opp]
    exact ⟨ih x first, ih _ ((h.first_opp x).trans first), η, (fits x).iso, rfl,
      fun z hz => ih z ((h.first_eq hz).trans first)⟩

end Valid

theorem refined_subset : Δ.refined E ⊆ E := by
  classical
  exact Function.iterate_le_id_of_le_id (f := Δ.refineOnce) (fun _ => filter_subset ..) _ E

end Diagram

end MappingClasses
