import MappingClasses.Periodic.Centres
import MappingClasses.Periodic.Punctures
import MappingClasses.Periodic.Rank
import MappingClasses.Periodic.Moves.Main

/-!
# Nielsen's classification, with a prescribed action on the punctures (Lemma 7.3)

Two periodic classes with the same invariants have quotients whose cone points (`Centres`) and punctures (`Punctures`)
correspond, with equal monodromies. So there is an isomorphism between the fundamental groups of the quotients that
respects the monodromies and takes each peripheral loop to the prescribed one (`Moves/Main`). By the theorem of Dehn,
Nielsen and Baer it is conjugation by a lift, and this lift is the conjugator.

The paper starts from Nielsen's theorem for closed surfaces (Fact 7.2), and then corrects the action on the punctures.
We prove the lemma directly, and `Closed/Periodic/Classification` deduces Fact 7.2 from it.
-/

noncomputable section

namespace MappingClasses

open Equiv

open Triangulation

variable {T T' : Triangulation} {g g' : Perm Cusp} {q : ℕ} {ω : ℕ → ℕ} {x x' : Cusp}
  {ρ : T.overgroup g →* Multiplicative (ZMod q)} {ρ' : T'.overgroup g' →* Multiplicative (ZMod q)}

theorem Dessin.Marks.reindex {G X ι κ : Type} [Group G] [MulAction G X] {D : Dessin G X} {m : ι → G} (h : D.Marks m)
    (e : κ ≃ ι) : D.Marks (m ∘ e) :=
  let ⟨s, x, marks, once⟩ := h
  ⟨s ∘ e, x ∘ e, fun k => marks (e k), fun t y c isMark ne => e.existsUnique_congr_right.2 (once t y c isMark ne)⟩

theorem Triangulation.IsMonodromy.card_hom_ker (hρ : IsMonodromy ρ) :
    Nat.card (ρ.ker →* Multiplicative (ZMod 2)) = 2 ^ (T.size / 6 + 1) :=
  let down : ρ.ker →* T.deck := .mk' (fun γ => ⟨γ.1.1, (hρ.eq_one_iff _).1 γ.2⟩) fun _ _ => rfl
  let up : T.deck →* ρ.ker := .mk' (fun γ => ⟨⟨γ.1, deck_le_overgroup γ.2⟩, (hρ.eq_one_iff _).2 γ.2⟩) fun _ _ => rfl
  (Nat.card_congr ⟨(·.comp up), (·.comp down), fun _ => rfl, fun _ => rfl⟩).trans T.card_hom_deck

/-- `ω` is a bijection between the punctures, and `ω g = g' ω`. -/
structure MatchesPunctures (T T' : Triangulation) (g g' : Perm Cusp) (ω : ℕ → ℕ) : Prop where
  bijOn : Set.BijOn ω (Set.range T.puncture) (Set.range T'.puncture)
  comm : ∀ {x x'}, T'.puncture x' = ω (T.puncture x) → T'.puncture (g' x') = ω (T.puncture (g x))

namespace MatchesPunctures

variable [NeZero q] (hω : MatchesPunctures T T' g g' ω) (hρ : IsMonodromy ρ) (hρ' : IsMonodromy ρ')
include hω hρ hρ'

/-- `ω` commutes with lifts that have the same monodromy. -/
theorem puncture_apply {γ : T.overgroup g} {γ' : T'.overgroup g'} (same : ρ' γ' = ρ γ)
    (h : T'.puncture x' = ω (T.puncture x)) : T'.puncture (γ'.1 x') = ω (T.puncture (γ.1 x)) := by
  obtain ⟨j, value⟩ : ∃ j : ℕ, ρ γ = .ofAdd (j : ZMod q) := ⟨(ρ γ).toAdd.val, by simp⟩
  have powers (n : ℕ) : T'.puncture ((g' ^ n) x') = ω (T.puncture ((g ^ n) x)) := by
    induction n with
    | zero => exact h
    | succ n ih => simpa only [pow_succ', Perm.mul_apply] using hω.comm ih
  have eq := powers j
  rw [← puncture_deck_apply ((hρ.eq_natCast_iff γ j).1 value),
    ← puncture_deck_apply ((hρ'.eq_natCast_iff γ' j).1 (same.trans value))] at eq
  simpa using eq

/-- If the `p k` lie over the punctures of one quotient, one over each, then their partners do the same for the
other. -/
theorem existsUnique_orbit {κ : Type} {p p' : κ → Cusp} (partner : ∀ k, T'.puncture (p' k) = ω (T.puncture (p k)))
    (orbits : ∀ x, ∃! k, ∃ γ : T.overgroup g, γ.1 x = p k) (x' : Cusp) :
    ∃! k, ∃ γ' : T'.overgroup g', γ'.1 x' = p' k := by
  obtain ⟨_, ⟨x, rfl⟩, eq⟩ := hω.bijOn.2.2 ⟨x', rfl⟩
  refine (existsUnique_congr fun k => ⟨fun ⟨γ, image⟩ => ?_, fun ⟨γ', image⟩ => ?_⟩).1 (orbits x)
  · obtain ⟨γ', same⟩ := hρ'.surjective (ρ γ)
    have eq := hω.puncture_apply hρ hρ' same eq.symm
    rw [image, ← partner] at eq
    obtain ⟨δ, deck, eq⟩ := puncture_eq_iff.1 eq
    exact ⟨⟨δ * γ', mul_mem (deck_le_overgroup deck) γ'.2⟩, eq⟩
  · obtain ⟨γ, same⟩ := hρ.surjective (ρ' γ')
    have eq := hω.puncture_apply hρ hρ' same.symm eq.symm
    rw [image, partner] at eq
    obtain ⟨δ, deck, eq⟩ := puncture_eq_iff.1 (hω.bijOn.2.1 ⟨_, rfl⟩ ⟨_, rfl⟩ eq.symm)
    exact ⟨⟨δ * γ, mul_mem (deck_le_overgroup deck) γ.2⟩, eq⟩

/-- There is a homomorphism between the fundamental groups of the two quotients that respects the monodromies, and takes
the loop around each puncture to a loop around its partner under `ω`. -/
theorem exists_hom (hg : IsLift T T g) (hg' : IsLift T' T' g') (C : Cellulation T (T.overgroup g))
    (C' : Cellulation T' (T'.overgroup g')) (size : T.size = T'.size)
    (centres : ∀ j < q, T.centres g j = T'.centres g' j)
    (types : ∀ x x', T'.puncture x' = ω (T.puncture x) → T'.rotationType g' x' = T.rotationType g x) :
    ∃ θ : T.overgroup g →* T'.overgroup g', (∀ γ, ρ' (θ γ) = ρ γ) ∧
      ∀ x, ∃ x', T'.puncture x' = ω (T.puncture x) ∧
        (θ ⟨T.loop x, deck_le_overgroup (T.loop_mem x)⟩).1 = T'.loop x' := by
  -- Choose a dart at each puncture of the first quotient, and a partner for it.
  obtain ⟨κ, d, orbits⟩ := C.exists_darts_over_punctures
  obtain ⟨d', partner⟩ : ∃ d' : κ → C'.Dart, ∀ k, T'.puncture (d' k).tail = ω (T.puncture (d k).tail) := by
    choose p' eq using fun k => hω.bijOn.1 ⟨(d k).tail, rfl⟩
    choose d' tail' using C'.exists_tail_eq
    exact ⟨fun k => d' (p' k), fun k => by rw [tail', eq]⟩
  have root (k) := C.isRootOfLoop_mark (d k)
  have root' (k) := C'.isRootOfLoop_mark (d' k)
  -- Match the cone points, and compare the two groups.
  obtain ⟨e, cones⟩ := C.isConeSystem.exists_equiv hρ C'.isConeSystem hρ' hg hg' centres
  obtain ⟨θ, monodromy, marks⟩ := Dessin.exists_mulEquiv (C.marks d orbits)
    ((C'.marks d' (hω.existsUnique_orbit hρ hρ' partner orbits)).reindex (e.sumCongr (.refl _)))
    hρ.surjective hρ'.surjective
    (Sum.rec cones fun k => (root k).monodromy_eq hρ (root' k) hρ' hg hg' (types _ _ (partner k)))
    (Sum.rec (fun i => (hρ'.orderOf_eq (e i).isOfFinOrder).symm.trans (cones i ▸ hρ.orderOf_eq i.isOfFinOrder))
      fun k => (root' k).orderOf_eq.trans (root k).orderOf_eq.symm)
    hρ.card_hom_ker (size ▸ hρ'.card_hom_ker)
  -- Every peripheral loop is conjugate to a power of a mark.
  refine ⟨θ, monodromy, fun x => ?_⟩
  obtain ⟨k, ⟨γ, image⟩, -⟩ := orbits x
  obtain rfl : x = (γ⁻¹).1 (d k).tail := by simp [← image]
  obtain ⟨δ, deck, (conj : θ (C.mark 2 (d k)) = δ * C'.mark 2 (d' k) * δ⁻¹)⟩ := marks (.inr k)
  refine ⟨(θ γ⁻¹ * δ).1 (d' k).tail,
    hω.puncture_apply hρ hρ' (by rw [map_mul, monodromy, deck, mul_one]) (partner k), ?_⟩
  have loop : (⟨_, deck_le_overgroup (T.loop_mem ((γ⁻¹).1 (d k).tail))⟩ : T.overgroup g) =
      γ⁻¹ * C.mark 2 (d k) ^ orderOf (ρ (C.mark 2 (d k))) * γ⁻¹⁻¹ :=
    Subtype.ext (((isLift_of_mem_overgroup hg γ⁻¹.2).loop_apply _).trans (by rw [← (root k).pow_orderOf hρ]; rfl))
  rw [loop, (isLift_of_mem_overgroup hg' (θ γ⁻¹ * δ).2).loop_apply, ← (root' k).pow_orderOf hρ',
    (root k).monodromy_eq hρ (root' k) hρ' hg hg' (types _ _ (partner k))]
  simp only [MonoidHom.coe_coe, map_mul, map_pow, conj, conj_pow]
  simp [mul_assoc]

end MatchesPunctures

/-- A homomorphism that respects the monodromies and the peripheral loops comes from a conjugator. -/
theorem exists_conjugates_of_hom (hg : IsLift T T g) (hρ : IsMonodromy ρ) (hρ' : IsMonodromy ρ')
    (size : T.size = T'.size) {θ : T.overgroup g →* T'.overgroup g'} (monodromy : ∀ γ, ρ' (θ γ) = ρ γ)
    {f : Cusp → Cusp} (loops : ∀ x, (θ ⟨T.loop x, deck_le_overgroup (T.loop_mem x)⟩).1 = T'.loop (f x)) :
    ∃ ψ, Conjugates T T' ψ g g' ∧ ∀ x, ψ x = f x := by
  obtain ⟨h, eq⟩ : ∃ h : Perm Cusp → Perm Cusp, ∀ {γ} (deck : γ ∈ T.deck), h γ = (θ ⟨γ, deck_le_overgroup deck⟩).1 := by
    classical
    exact ⟨fun γ => if deck : γ ∈ T.deck then (θ ⟨γ, deck_le_overgroup deck⟩).1 else 1, fun deck => dite_eq_left deck⟩
  have peripheral : IsPeripheralHom T T' h :=
    { mem := fun γ deck => by rwa [eq deck, ← hρ'.eq_one_iff, monodromy, hρ.eq_one_iff]
      mul := fun γ hγ δ hδ => by rw [eq hγ, eq hδ, eq (mul_mem hγ hδ), ← Subgroup.coe_mul, ← map_mul]; rfl
      loop := fun x => ⟨f x, (eq (T.loop_mem x)).trans (loops x)⟩ }
  obtain ⟨ψ, isLift, conj⟩ := peripheral.exists_isLift size.le
  refine ⟨ψ, ⟨isLift, ?_⟩, fun x => T'.loop_injective ?_⟩
  · let a : T.overgroup g := ⟨g, self_mem_overgroup⟩
    have comm : ψ * g = (θ a).1 * ψ := T.eq_of_conj_eq fun γ deck =>
      calc ψ * g * γ * (ψ * g)⁻¹ = ψ * (g * γ * g⁻¹) * ψ⁻¹ := by simp [mul_assoc]
        _ = (θ (a * ⟨γ, deck_le_overgroup deck⟩ * a⁻¹)).1 := (conj _ (hg.conj_mem deck)).trans (eq (hg.conj_mem deck))
        _ = (θ a).1 * (ψ * γ * ψ⁻¹) * (θ a).1⁻¹ := by rw [conj γ deck, eq deck, map_mul, map_mul, map_inv]; rfl
        _ = (θ a).1 * ψ * γ * ((θ a).1 * ψ)⁻¹ := by simp [mul_assoc]
    simpa [comm] using (hρ' (θ a) 1).1 ((monodromy a).trans ((hρ a 1).2 (by simp [a])))
  · rw [isLift.loop_apply, conj _ (T.loop_mem x), eq (T.loop_mem x), loops]

/-- **Lemma 7.3 and its converse.** A bijection `ω` between the punctures of two periodic classes is induced by a
conjugator if and only if the classes have the same invariants, and `ω` commutes with them and preserves rotation
types. -/
theorem exists_conjugates_iff_of_isPeriodic {T T' : Triangulation} {g g' : Perm Cusp} (hg : IsLift T T g)
    (hg' : IsLift T' T' g') (periodic : T.IsPeriodic g) (periodic' : T'.IsPeriodic g') {ω : ℕ → ℕ}
    (hω : Set.BijOn ω (Set.range T.puncture) (Set.range T'.puncture)) :
    (∃ ψ, Conjugates T T' ψ g g' ∧ ∀ x, T'.puncture (ψ x) = ω (T.puncture x)) ↔
      T.invariants g = T'.invariants g' ∧ ∀ x x', T'.puncture x' = ω (T.puncture x) →
        T'.puncture (g' x') = ω (T.puncture (g x)) ∧ T'.rotationType g' x' = T.rotationType g x := by
  constructor
  · rintro ⟨ψ, h, induces⟩
    refine ⟨(h.invariants_eq hg).symm, fun x x' eq => ?_⟩
    rw [← induces] at eq ⊢
    obtain ⟨δ, deck, rfl⟩ := puncture_eq_iff.1 eq.symm
    exact ⟨by rwa [h.puncture_apply, hg'.puncture_eq_iff], (h.deck_mul hg deck).rotationType_eq hg x⟩
  · rintro ⟨invariants, respects⟩
    obtain ⟨size, centres⟩ := Prod.mk.inj invariants
    have order : T'.order g' = T.order g := by simpa using congrArg List.length centres.symm
    have : NeZero (T.order g) := ⟨periodic.order_pos.ne'⟩
    obtain ⟨ρ, hρ⟩ := exists_isMonodromy hg rfl
    obtain ⟨ρ', hρ'⟩ := exists_isMonodromy hg' order
    obtain ⟨C⟩ := periodic.nonempty_cellulation hg
    obtain ⟨C'⟩ := periodic'.nonempty_cellulation hg'
    obtain ⟨θ, monodromy, loops⟩ :=
      MatchesPunctures.exists_hom ⟨hω, fun eq => (respects _ _ eq).1⟩ hρ hρ' hg hg' C C' size
        (by simpa [order] using centres) fun _ _ eq => (respects _ _ eq).2
    choose f partner loops using loops
    obtain ⟨ψ, h, eq⟩ := exists_conjugates_of_hom hg hρ hρ' size monodromy loops
    exact ⟨ψ, h, fun x => eq x ▸ partner x⟩

end MappingClasses
