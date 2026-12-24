import MappingClasses.Closed.Words.Product
import MappingClasses.Closed.Words.Stock
import MappingClasses.Words.Recursion

/-!
# Normal forms of compressed paths

We find the normal form of a walk by recursion on its straight-line program, with one call of `joinPaths` for each
product and each starting edge. The danger is that the descriptions grow by a constant factor at every step. But the
normal form of a product consists of a bounded number of parts of the two factors and of runs along walls, so all the
normal forms together cost only polynomially much.
-/

noncomputable section

namespace MappingClasses

open Complexity Compressed Equiv Stock

namespace Triangulation

attribute [local irreducible] walkTo joinPaths

variable (T : Triangulation) (ℓ : Chord)

/-- The end of the normal form of a walk. -/
def normalWalk (X : Chord) (u : List Bool) : Chord := T.straighten ℓ X (walkTo X u)

/-- The stock holds the two moves and their inverses, and a short word for one step in each direction along each
wall. -/
structure HasBasics (B : ℕ) (S : Set (List Bool)) : Prop where
  reverse : [true] ∈ S
  turn : [false, false] ∈ S
  along : ∀ D ∈ T.arcs {ℓ}, ∀ γ ∈ [T.along D, (T.along D)⁻¹], ∃ v ∈ S, v.length < 2 ^ B ∧ walkTo D v = γ • D

section
variable {T ℓ} [T.IsClosed] {A C D K M X Z : Chord} {Y E : Stop} {γ : Perm Cusp} {B j : ℕ} {k : ℤ} {S : Set (List Bool)}

/-- A walk to a stop passes as many strips as the door is away from its foot. -/
theorem natAbs_foot_le (hD : Farey D.1 D.2) {u : List Bool} (eq : walkTo D u = E.1) :
    (T.foot D E).natAbs ≤ u.length + 1 := by
  have rung := T.edgeAcross_along hD
  have slow (u : List Bool) : ∀ X : Chord, Farey X.1 X.2 →
      (strip (T.along D) (D.1, apex D.1 D.2) (walkTo X u).1 -
        strip (T.along D) (D.1, apex D.1 D.2) X.1).natAbs ≤ u.length := by
    induction u with
    | nil => exact fun X hX => by simp [walkTo_nil hX]
    | cons g u ih =>
      intro X hX
      have rest := ih _ (farey_walkTo X [g])
      have forth := rung.strip_le X.1 X.2
      have back := rung.strip_le X.2 X.1
      rw [← walkTo_append, show (walkTo X [g]).1 = X.2 by cases g <;> simp [walkTo_true hX, walkTo_false hX]] at rest
      rw [weight_eq_zero_iff.2 (.inr hX)] at forth
      rw [weight_eq_zero_iff.2 (.inr hX.symm)] at back
      simp only [List.singleton_append, List.length_cons] at rest ⊢
      omega
  have := slow u D hD
  rw [eq, rung.strip_start] at this
  dsimp only [foot, countBehind]
  split <;> omega

omit [T.IsClosed] in
theorem natAbs_shift_le : (T.shift ℓ Y E).natAbs ≤ (T.foot Y.1 E).natAbs := by
  unfold shift
  split <;> omega

variable (hℓ : Farey ℓ.1 ℓ.2)
include hℓ

theorem normal_of_sameRegion (hX : Farey X.1 X.2) (hZ : Farey Z.1 Z.2) (same : SameRegion (T.arcs {ℓ}) X Z) :
    T.Normal ℓ (X, false) Z :=
  .stop ⟨⟨⟨hX, nofun⟩, ⟨hZ, nofun⟩, same, nofun⟩, by simp [shift], by simp [shift]⟩

theorem normal_walkTo (hX : Farey X.1 X.2) {u : List Bool} (short : u.length < 2) :
    T.Normal ℓ (X, false) (walkTo X u) := by
  have own {D : Chord} (hD : D ∈ T.arcs {ℓ}) : T.Settled ℓ (D, true) (D, false) :=
    have edge := farey_of_mem_doors hℓ hD
    ⟨⟨⟨edge, fun _ => hD⟩, ⟨edge, nofun⟩, .refl D, fun h => nomatch h.2.1⟩,
      by simp [shift, T.foot_of_eq edge (E := D) (k := 0) (by simp)], by simp [shift]⟩
  match u, short with
  | [], _ => exact (walkTo_nil hX).symm ▸ normal_of_sameRegion hℓ hX hX (.refl X)
  | [false], _ => exact normal_of_sameRegion hℓ hX (farey_walkTo ..) (walkTo_false hX ▸ sameRegion_next hℓ hX.triangle)
  | [true], _ =>
    rw [walkTo_true hX]
    by_cases door : X ∈ T.arcs {ℓ}
    · exact .cross (own door).symm (.stop (own (swap_mem_arcs door)))
    · exact normal_of_sameRegion hℓ hX hX.symm (sameRegion_of_notMem hℓ hX door)

private theorem normal_append {u v : List Bool}
    (hu : T.Normal ℓ (X, false) M ∧ ∃ ν ∈ T.contractible, ν • walkTo X u = M)
    (hv : T.Normal ℓ (M, false) Z ∧ ∃ ν ∈ T.contractible, ν • walkTo M v = Z) :
    T.Normal ℓ (X, false) (T.joinPaths ℓ M X Z) ∧
      ∃ ν ∈ T.contractible, ν • walkTo X (u ++ v) = T.joinPaths ℓ M X Z := by
  obtain ⟨first, α, hα, rfl⟩ := hu
  obtain ⟨second, β, hβ, rfl⟩ := hv
  obtain ⟨normal, ν, hν, eq⟩ := joinPaths_spec hℓ first.symm second
  refine ⟨normal, _, mul_mem hν (mul_mem hβ hα), ?_⟩
  rw [← eq, walkTo_smul (farey_walkTo ..) (deck_le_modular (contractible_le_deck hα)), walkTo_append,
    mul_smul, mul_smul]

/-- **Every path has a normal form.** -/
theorem normalWalk_spec (hX : Farey X.1 X.2) (u : List Bool) :
    T.Normal ℓ (X, false) (T.normalWalk ℓ X u) ∧ ∃ ν ∈ T.contractible, ν • walkTo X u = T.normalWalk ℓ X u := by
  refine Classical.epsilon_spec (p := fun Z => T.Normal ℓ (X, false) Z ∧ ∃ ν ∈ T.contractible, ν • walkTo X u = Z) ?_
  induction u generalizing X with
  | nil => exact ⟨_, normal_walkTo hℓ hX (u := []) (by simp), 1, one_mem _, one_smul ..⟩
  | cons g u ih =>
    obtain ⟨Z, rest⟩ := ih (farey_walkTo X [g])
    exact ⟨_, normal_append hℓ ⟨normal_walkTo hℓ hX (u := [g]) (by simp), 1, one_mem _, one_smul ..⟩ rest⟩

theorem normalWalk_short (hX : Farey X.1 X.2) {u : List Bool} (short : u.length < 2) :
    T.normalWalk ℓ X u = walkTo X u :=
  (normal_walkTo hℓ hX short).straighten_eq hℓ (one_mem _) (one_smul ..)

theorem normalWalk_append (hX : Farey X.1 X.2) (u v : List Bool) :
    T.normalWalk ℓ X (u ++ v) = T.joinPaths ℓ (T.normalWalk ℓ X u) X (T.normalWalk ℓ (T.normalWalk ℓ X u) v) :=
  have first := T.normalWalk_spec hℓ hX u
  have ⟨normal, _, hν, eq⟩ := normal_append hℓ first (normalWalk_spec hℓ first.1.farey v)
  normal.straighten_eq hℓ hν eq

theorem normalWalk_smul (hX : Farey X.1 X.2) (hγ : γ ∈ T.deck) (u : List Bool) :
    T.normalWalk ℓ (γ • X) u = γ • T.normalWalk ℓ X u := by
  obtain ⟨normal, ν, hν, eq⟩ := T.normalWalk_spec hℓ hX u
  refine (normal.move hγ).straighten_eq hℓ ((IsLift.of_mem hγ).conj_mem_contractible hν) ?_
  rw [← eq, walkTo_smul hX (deck_le_modular hγ), mul_smul, inv_smul_smul, mul_smul]

/-! ## The cost of a product -/

variable (basics : T.HasBasics ℓ B S)
include basics

/-- A run along a wall takes one operation, if a known walk is at least as long. -/
private theorem near_along (h : Near B S j D E.1) (le : k.natAbs ≤ (T.foot D E).natAbs) (hC : C ∈ T.arcs {ℓ}) :
    Near B S (j + 1) C (T.along C ^ k • C) := by
  have edge := farey_of_mem_doors hℓ hC
  have mem := (T.edgeAcross_along edge).isHyperbolic.mem_modular
  have builds {k : ℤ} (le : k.natAbs ≤ (T.foot D E).natAbs) : Builds B S (j + 1) C (T.along C ^ k • C) := by
    obtain ⟨γ, listed, hγ, eq⟩ : ∃ γ ∈ [T.along C, (T.along C)⁻¹], γ ∈ modular ∧ T.along C ^ k = γ ^ k.natAbs := by
      obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [⟨_, by simp, mem, by simp⟩, ⟨_, by simp, inv_mem mem, by simp⟩]
    obtain ⟨v, hv, short, walk⟩ := basics.along C hC γ listed
    exact eq ▸ h.forth.pow (fun _ walk => le.trans (natAbs_foot_le h.left walk)) edge hγ hv short walk
  refine ⟨edge, edge.map (zpow_mem mem k), builds le, (builds (k := -k) (by omega)).imp le_rfl fun _ spans => ?_⟩
  simpa only [zpow_neg, smul_inv_smul] using spans.smul edge (zpow_mem mem k)

/-- So sliding a door takes a bounded number. -/
private theorem near_detour (stop : T.IsStop ℓ Y) (le : k.natAbs ≤ (T.foot Y.1 E).natAbs) (hY : Near B S j M Y.1)
    (hE : Near B S j M E.1) (hZ : Near B S j M Z) : Near B S (7 * j + 10) M (T.detour Y k • Z) := by
  obtain ⟨D, _ | _⟩ := Y
  · rw [detour_end, one_smul]
    exact hZ.mono
  have near := near_along hℓ basics (hY.symm.trans hE) le (stop.door rfl)
  have far := near_along hℓ basics (hY.symm.trans hE) le (swap_mem_arcs (stop.door rfl))
  have door : Near B S 0 D D.swap := .swap basics.reverse stop.farey
  have rest := (door.symm.trans (hY.symm.trans hZ)).smul (deck_le_modular (stop.isArc.swap.along_zpow_mem k))
  rw [detour_door stop.isArc, mul_smul]
  exact (hY.trans
    (near.trans ((door.trans (far.trans rest)).smul (deck_le_modular (stop.isArc.along_zpow_mem k))))).mono

omit [T.IsClosed] basics in
private theorem near_exit (hK : Near B S j M K) (hZ : Near B S j M Z) : Near B S (3 * j + 2) M (T.exit ℓ K Z).1 := by
  obtain ⟨stop, room, eq | ⟨door, right⟩⟩ := exit_spec (T := T) hℓ hK.right hZ.right
  · exact eq ▸ hZ.mono
  · exact (hK.trans ((hK.symm.trans hZ).between stop.farey ((room _ (stop.door door)).2 (onLeft_self _)) right)).mono

/-- The normal form of a product is built from those of the factors in a bounded number of operations. -/
theorem near_joinPaths (hA : Near B S 0 M A) (hZ : Near B S 0 M Z) : Near B S 2000 A (T.joinPaths ℓ M A Z) := by
  have hK : Near B S 1 M (medianTriangle M A Z) := by
    unfold medianTriangle
    split
    next h =>
      obtain ⟨edge, left, right, -, -⟩ := h.isLostAt hA.left hA.right hZ.right.ne
      exact (hA.between edge left right).trans (.swap basics.reverse edge)
    next => exact hA.trans hA.symm
  obtain ⟨hK, hZ⟩ : Near B S 45 M (T.parting ℓ M A Z).1 ∧ Near B S 45 M (T.parting ℓ M A Z).2 := by
    have hX := near_exit (T := T) hℓ hK hA.mono
    dsimp only [parting]
    split
    · exact ⟨(hX.trans (.swap basics.reverse hX.right)).mono, near_detour (E := (_, false)) hℓ basics
        (exit_spec hℓ hK.right hZ.right).1 le_rfl (near_exit hℓ hK hZ.mono) hX hZ.mono⟩
    · exact ⟨hK.mono, hZ.mono⟩
  simp only [joinPaths]
  generalize T.parting ℓ M A Z = P at hK hZ
  have hX := near_exit (T := T) hℓ hK hA.mono
  have hY := near_exit (T := T) hℓ hK hZ
  have stop := (exit_spec (T := T) hℓ hK.right hA.right).1
  have := ((near_detour hℓ basics stop (natAbs_shift_le (ℓ := ℓ)) hX hY hA.mono).symm.trans
    (near_detour hℓ basics (exit_spec hℓ hK.right hZ.right).1 (natAbs_shift_le (ℓ := ℓ)) hY hX hZ.mono)).smul
    (inv_mem (deck_le_modular (contractible_le_deck (stop.detour_mem (T.shift ℓ (T.exit ℓ P.1 A) (T.exit ℓ P.1 P.2))))))
  rw [inv_smul_smul] at this
  exact this.mono

end

variable {T ℓ}

theorem farey_edge_of_lt {i : ℕ} (lt : i < T.size) : Farey (T.edge i).1 (T.edge i).2 := (T.over_edge ⟨i, lt⟩).farey

variable (T) in
/-- Every Farey edge is a translate of one of the standard lifts of the edges of `T`. -/
theorem carry_edge_spec {X : Chord} (hX : Farey X.1 X.2) :
    carry (T.edge (T.under X.1 X.2)) X ∈ T.deck ∧
    carry (T.edge (T.under X.1 X.2)) X • T.edge (T.under X.1 X.2) = X := by
  obtain ⟨γ, hγ, h₁, h₂⟩ := (T.over_edge _).exists_deck (T.over_under hX)
  rw [carry_eq (deck_le_modular hγ) (T.over_edge _).farey.ne h₁ h₂]
  exact ⟨hγ, Prod.ext h₁ h₂⟩

private theorem HasBasics.mono {B : ℕ} {S S' : Set (List Bool)} (h : T.HasBasics ℓ B S) (sub : S ⊆ S') :
    T.HasBasics ℓ B S' :=
  ⟨sub h.reverse, sub h.turn, fun D hD γ hγ => (h.along D hD γ hγ).imp fun _ => .imp_left (sub ·)⟩

/-- The stock holds each single move, and the way back. -/
private theorem HasBasics.near_walkTo {B j : ℕ} {S : Set (List Bool)} {X : Chord} {u : List Bool}
    (h : T.HasBasics ℓ B S) (edge : Farey X.1 X.2) (short : u.length < 2) : Near B S j X (walkTo X u) := by
  obtain ⟨w, hw, part, v, part', eq⟩ : ∃ w ∈ S, u <:+: w ∧ ∃ v, v <:+: w ∧ spell (u ++ v) = spell [] :=
    match u, short with
    | [], _ => ⟨_, h.turn, List.nil_infix, [], List.nil_infix, rfl⟩
    | [true], _ => ⟨_, h.reverse, List.infix_rfl, _, List.infix_rfl, by simp [spell_cons, generator, S_mul_S]⟩
    | [false], _ =>
      ⟨_, h.turn, ⟨[], [false], rfl⟩, _, List.infix_rfl, by simp [spell_cons, generator, ← mul_assoc, N_mul_N_mul_N]⟩
  exact .of_spans edge (farey_walkTo ..) ⟨w, hw, _, part, rfl⟩
    ⟨w, hw, v, part', by rw [← walkTo_append, walkTo, eq, ← walkTo, walkTo_nil edge]⟩

/-- The normal forms of a compressed walk are cheap. We add those of its parts, from all edges, in the order of their
lengths. -/
theorem exists_cheap_normalWalk [T.IsClosed] (hℓ : Farey ℓ.1 ℓ.2) {B : ℕ} {S₀ : Set (List Bool)}
    (basics : T.HasBasics ℓ B S₀) (stock : Stock B 0 S₀) (x : Word Bool) (i : Fin T.size) :
    ∃ v, walkTo (T.edge i) v = T.normalWalk ℓ (T.edge i) x.toList ∧
      Cheap (B * (4000 * (x.parts.length * T.size) + 1) * (4000 * (x.parts.length * T.size) + 1)) {v} := by
  have all (s : Finset (Word Bool × Fin T.size)) :
      (∀ p ∈ s, p.1 ∈ x.parts ∧ ∀ y ∈ x.parts, y.length < p.1.length → ∀ i, (y, i) ∈ s) →
      ∃ S, Stock B (4000 * s.card) S ∧ S₀ ⊆ S ∧ ∀ p ∈ s, Spans S (T.edge p.2) (T.normalWalk ℓ (T.edge p.2) p.1.toList) ∧
        Spans S (T.normalWalk ℓ (T.edge p.2) p.1.toList) (T.edge p.2) := by
    refine Finset.induction_on_max_value (·.1.length) s (fun _ => ⟨S₀, stock, .rfl, by simp⟩) ?_
    -- A longest part is a single move, or the product of two parts whose normal forms are in stock.
    rintro ⟨y, i⟩ s new longest ih closed
    have mem := s.mem_insert_self (y, i)
    obtain ⟨S, stock, sub, spans⟩ := ih fun p hp => (closed p (Finset.mem_insert_of_mem hp)).imp_right
      fun h z hz lt j => Finset.mem_of_mem_insert_of_ne (h z hz lt j) (by rintro ⟨⟩; exact lt.not_ge (longest p hp))
    have edge := farey_edge_of_lt i.2
    have known {z : Word Bool} (hz : z ∈ x.parts) (lt : z.length < y.length) {X : Chord} (hX : Farey X.1 X.2) :
        Near B S 0 X (T.normalWalk ℓ X z.toList) := by
      obtain ⟨hγ, eq⟩ := T.carry_edge_spec hX
      have edge := farey_edge_of_lt (T.under X.1 X.2).2
      obtain ⟨forth, back⟩ :=
        spans (z, T.under X.1 X.2) (Finset.mem_of_mem_insert_of_ne ((closed _ mem).2 z hz lt _) (by rintro ⟨⟩; omega))
      have := (Near.of_spans (B := B) (j := 0) edge (normalWalk_spec hℓ edge _).1.farey forth back).smul
        (deck_le_modular hγ)
      rwa [← normalWalk_smul hℓ edge hγ, eq] at this
    have near : Near B S 2000 (T.edge i) (T.normalWalk ℓ (T.edge i) y.toList) := by
      by_cases short : y.toList.length < 2
      · rw [normalWalk_short hℓ edge short]
        exact (basics.mono sub).near_walkTo edge short
      obtain ⟨u, hu, v, hv, neu, nev, rfl⟩ := Word.exists_append_of_mem_parts (x := y) (closed _ mem).1 (by omega)
      have first := known hu (by simpa [Word.length] using List.length_pos_iff.2 nev) edge
      rw [Word.toList_append, normalWalk_append hℓ edge]
      exact near_joinPaths hℓ (basics.mono sub) first.symm
        (known hv (by simpa [Word.length] using List.length_pos_iff.2 neu) first.right)
    obtain ⟨S₁, stock, sub₁, forth⟩ := near.forth _ S stock .rfl
    obtain ⟨S₂, stock, sub₂, back⟩ := near.back _ S₁ stock sub₁
    simp only [Finset.card_insert_of_notMem new, Finset.forall_mem_insert]
    exact ⟨S₂, stock.mono (by omega), sub.trans (sub₁.trans sub₂), ⟨forth.mono sub₂, back⟩,
      fun p hp => (spans p hp).imp (·.mono (sub₁.trans sub₂)) (·.mono (sub₁.trans sub₂))⟩
  obtain ⟨S, stock, -, spans⟩ := all (x.parts.toFinset ×ˢ Finset.univ) (by simp +contextual)
  obtain ⟨w, hw, v, part, eq⟩ := (spans (x, i) (by simp [Word.mem_parts_self])).1
  refine ⟨v, eq, (stock.mono ?_).cheap.factors le_rfl fun _ h => ⟨w, hw, h ▸ part⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ x.parts.toFinset_card_le)

/-! ## The algorithm -/

variable (T ℓ) in
/-- The words with which the stock begins. -/
def basicWords : List (Word Bool) :=
  ⟨[true]⟩ :: ⟨[false, false]⟩ ::
    [ℓ, ℓ.swap].flatMap fun D => [canFind_walkTo.run (D, T.along D • D), canFind_walkTo.run (D, (T.along D)⁻¹ • D)]

theorem stock_basicWords : Stock (((T.basicWords ℓ).map Word.cost).sum + 1) 0 {u | ⟨u⟩ ∈ T.basicWords ℓ} :=
  have cheap := Word.cheap_list (T.basicWords ℓ)
  ⟨by omega, cheap.mono (by simp) .rfl,
    fun _ h => (cheap.length_le h).trans_lt (Nat.pow_lt_pow_right (by omega) (by simp))⟩

theorem hasBasics_basicWords [T.IsClosed] (hℓ : Farey ℓ.1 ℓ.2) :
    T.HasBasics ℓ (((T.basicWords ℓ).map Word.cost).sum + 1) {u | ⟨u⟩ ∈ T.basicWords ℓ} := by
  refine ⟨by simp [basicWords], by simp [basicWords], fun C hC γ listed => ?_⟩
  obtain ⟨D, mem, edge, δ, hδ, rfl⟩ : ∃ D ∈ [ℓ, ℓ.swap], Farey D.1 D.2 ∧ ∃ δ ∈ T.deck, δ • D = C := by
    obtain ⟨_, rfl, h | h⟩ := hC
    exacts [⟨_, by simp, hℓ, sameArc_iff.1 h⟩, ⟨Prod.swap _, by simp, hℓ.symm, sameArc_iff.1 h⟩]
  have along := (T.edgeAcross_along edge).isHyperbolic.mem_modular
  obtain ⟨β, hβ, rfl, word⟩ : ∃ β ∈ modular, γ = δ * β * δ⁻¹ ∧ canFind_walkTo.run (D, β • D) ∈ T.basicWords ℓ := by
    simp only [(isArc_of_farey edge).along_smul hδ, List.mem_cons, List.not_mem_nil, or_false] at listed
    obtain rfl | rfl := listed
    · exact ⟨_, along, rfl, .tail _ (.tail _ (List.mem_flatMap.2 ⟨D, mem, .head _⟩))⟩
    · exact ⟨_, inv_mem along, by simp [mul_assoc], .tail _ (.tail _ (List.mem_flatMap.2 ⟨D, mem, .tail _ (.head _)⟩))⟩
  refine ⟨_, word, by simpa using stock_basicWords.short _ word, ?_⟩
  rw [walkTo_smul edge (deck_le_modular hδ), mul_smul, inv_smul_smul, mul_smul]
  exact congrArg _ (canFind_walkTo.spec (D, β • D) ⟨edge, edge.map hβ⟩)

/-- The normal forms of a compressed walk, from all edges of `T` at once, can be computed in polynomial time. -/
theorem ptime_normalWalk {α : Type} {e : α → Tree} {T : α → Triangulation} {ℓ : α → Chord} {w : α → Word Bool}
    [∀ a, (T a).IsClosed] (edge : ∀ a, Farey (ℓ a).1 (ℓ a).2) (hT : PTime e T) (hℓ : PTime e ℓ) (hw : PTime e w) :
    PTime e fun a => (List.range (T a).size).map fun i => (T a).normalWalk (ℓ a) ((T a).edge i) (w a).toList := by
  obtain ⟨n, hn, few⟩ := StraightLine.smallIf_image (Word.smallIf_isInfix hw) (fun _ u => u.parts) (by polytime)
  have hB : PBound e fun a => (((T a).basicWords (ℓ a)).map Word.cost).sum + 1 := PTime.pbound (by polytime)
  have size : PBound e fun a => (T a).size := PTime.pbound (by polytime)
  have ht := ((PBound.const 4000).mul (hn.mul size)).add (.const 1)
  -- The ends of cheap walks have short codes, and all values in the recursion will be among them.
  have small := StraightLine.smallIf_image ((SmallIf.le size).prod (Word.smallIf_cheap ((hB.mul ht).mul ht)))
    (fun a (p : ℕ × Word Bool) => walkTo ((T a).edge p.1) p.2.toList) (by polytime)
  have short {u : Word Bool} (lt : u.toList.length < 2) (a : α) :
      ((List.range (T a).size).map fun i => (T a).normalWalk (ℓ a) ((T a).edge i) u.toList) =
        (List.range (T a).size).map fun i => walkTo ((T a).edge i) u.toList :=
    List.map_congr_left fun i hi => normalWalk_short (edge a) (farey_edge_of_lt (List.mem_range.1 hi)) lt
  have table : PolyTime fun p : Triangulation × Word Bool => (List.range p.1.size).map fun i =>
      walkTo (p.1.edge i) p.2.toList := by
    polytime
  refine Word.ptime_recursion (fun a u => (List.range (T a).size).map fun i => (T a).normalWalk (ℓ a) ((T a).edge i) u)
    (fun a u v => (List.range (T a).size).map fun i =>
      let M := u.2.getD i (⊤, 0)
      let j := ((T a).under M.1 M.2).val
      (T a).joinPaths (ℓ a) M ((T a).edge i) (carry ((T a).edge j) M • v.2.getD j (⊤, 0)))
    (fun a u v _ _ _ => List.map_congr_left fun i hi => ?_) (small.list size)
    (fun a u factor => ⟨by simp, fun Z hZ => ?_⟩) hw
    ((table.call (hT.pair (.const ⟨[]⟩))).congr (short (u := ⟨[]⟩) (by simp)))
    ((table.call (x := fun p => (T p.1, ⟨[p.2]⟩)) (by polytime)).congr fun p =>
      short (u := ⟨[p.2]⟩) (by simp) p.1) (by polytime)
  · have lt := List.mem_range.1 hi
    have hM := ((T a).normalWalk_spec (edge a) (farey_edge_of_lt lt) u).1.farey
    obtain ⟨hγ, eq⟩ := (T a).carry_edge_spec hM
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, List.getElem?_range (Fin.is_lt _),
      Option.map_some, Option.getD_some]
    rw [← normalWalk_smul (edge a) (farey_edge_of_lt (Fin.is_lt _)) hγ, eq,
      normalWalk_append (edge a) (farey_edge_of_lt lt)]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hZ
    have lt := List.mem_range.1 hi
    obtain ⟨v, eq, cheap⟩ :=
      exists_cheap_normalWalk (edge a) (hasBasics_basicWords (edge a)) stock_basicWords ⟨u⟩ ⟨i, lt⟩
    have : (Word.mk u).parts.length ≤ n a := (length_lt_size_enc _).le.trans (few a _ ⟨⟨u⟩, factor, rfl⟩)
    exact ⟨(i, ⟨v⟩), ⟨lt.le, cheap.mono (by gcongr) .rfl⟩, eq⟩

end Triangulation

/-- One can find the normal form of the path between two triangles. -/
theorem canFind_straighten : CanFind
    (fun ((T, ℓ, X, Z) : Triangulation × Chord × Chord × Chord) =>
      T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧ Farey X.1 X.2 ∧ Farey Z.1 Z.2)
    fun (T, ℓ, X, Z) (Z' : Chord) => T.Normal ℓ (X, false) Z' ∧ ∃ ν ∈ T.contractible, ν • Z = Z' := by
  have table : CanFind (fun p : Triangulation × Chord × Word Bool => p.1.IsClosed ∧ Farey p.2.1.1 p.2.1.2)
      fun p L => L = (List.range p.1.size).map fun i => p.1.normalWalk p.2.1 (p.1.edge i) p.2.2.toList :=
    .of_ptime
      (@Triangulation.ptime_normalWalk _ _ (·.1.1) (·.1.2.1) (·.1.2.2) (·.2.1) (·.2.2) (by polytime) (by polytime)
      (by polytime)) fun _ => rfl
  refine ⟨fun (T, ℓ, X, Z) =>
    let j := (T.under X.1 X.2).val
    carry (T.edge j) X • (table.run (T, ℓ, canFind_walkTo.run (X, Z))).getD j (⊤, 0), by polytime, ?_⟩
  rintro ⟨T, ℓ, X, Z⟩ ⟨closed, hℓ, hX, hZ⟩
  obtain ⟨hγ, eq⟩ := T.carry_edge_spec hX
  have := T.normalWalk_spec hℓ hX (canFind_walkTo.run (X, Z)).toList
  rw [show walkTo X _ = Z from canFind_walkTo.spec (X, Z) ⟨hX, hZ⟩] at this
  simp only [table.spec (T, ℓ, _) ⟨closed, hℓ⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Fin.is_lt _), Option.map_some, Option.getD_some]
  rwa [← T.normalWalk_smul hℓ (T.farey_edge_of_lt (Fin.is_lt _)) hγ, eq]

end MappingClasses
