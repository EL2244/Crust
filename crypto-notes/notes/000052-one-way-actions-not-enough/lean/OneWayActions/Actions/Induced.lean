import Shared.Probability.Basic

/-!
# From a subgroup to the whole group

Let a subgroup `M` of `G` act on positions. In the *induced* action of `G`, a point is a position together with a coset of
`M` (Sections 2.5 and 6.2). The coset will be public. A group element moves the coset, and what is left of it is a member of
`M`, which moves the position. For `Sₙ` the coset is the list of pairs of letters, and the member of `M` turns some arrows
round.

The paper lets `M` act through a homomorphism `ψ`. In all its cases `ψ` is injective, so we leave it out.
-/

noncomputable section
namespace OneWayActions

/-- All that is needed to build an action of `G`: the group `M` as a subgroup of `G`, and an invariant distribution of
positions on which `M` acts freely. -/
structure Blueprint (M G Ω : Type) [Group M] [Group G] [MulAction M Ω] where
  embed : M →* G
  injective : Function.Injective embed
  start : Law Ω
  invariant : ∀ m : M, start.map (m • ·) = start
  free : ∀ z ∈ start.support, ∀ m : M, m • z = z → m = 1

namespace Blueprint
variable {M G Ω : Type} [Group M] [Group G] [MulAction M Ω] (B : Blueprint M G Ω)

/-- The cosets of `M`. -/
abbrev Coset : Type := G ⧸ B.embed.range

/-- A point of the induced action. -/
abbrev Point : Type := Ω × B.Coset

/-- Each coset `b` has a chosen member `b.out`, and `g` takes it to that of `g • b` up to a member of `M`. -/
theorem exists_rest (g : G) (b : B.Coset) : ∃ m, B.embed m = (g • b).out⁻¹ * (g * b.out) :=
  (QuotientGroup.eq (s := B.embed.range)).1 ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out _ g b).symm)

/-- What is left of `g` once it has moved the coset `b`. -/
def rest (g : G) (b : B.Coset) : M := (B.exists_rest g b).choose

theorem embed_rest (g : G) (b : B.Coset) : B.embed (B.rest g b) = (g • b).out⁻¹ * (g * b.out) :=
  (B.exists_rest g b).choose_spec

/-- **The induced action.** -/
def act (g : G) (x : B.Point) : B.Point := (B.rest g x.2 • x.1, g • x.2)

theorem rest_mul (g h : G) (b : B.Coset) : B.rest (g * h) b = B.rest g (h • b) * B.rest h b :=
  B.injective (by simp [embed_rest, mul_smul, mul_assoc])

theorem act_mul (g h : G) (x : B.Point) : B.act (g * h) x = B.act g (B.act h x) := by simp [act, rest_mul, mul_smul]

theorem act_one (x : B.Point) : B.act 1 x = x := by
  simp [act, show B.rest 1 x.2 = 1 from B.injective (by simp [embed_rest])]

/-- The element that takes the coset `b` to `b'` and moves the position by `m`. -/
def lift (m : M) (b b' : B.Coset) : G := b'.out * B.embed m * b.out⁻¹

theorem lift_rest (g : G) (b : B.Coset) : B.lift (B.rest g b) b (g • b) = g := by simp [lift, embed_rest, mul_assoc]

theorem act_lift (m : M) (x : B.Point) (b' : B.Coset) : B.act (B.lift m x.2 b') x = (m • x.1, b') := by
  have coset : B.lift m x.2 b' • x.2 = b' := by
    rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, lift, inv_mul_cancel_right,
      QuotientGroup.mk_mul_of_mem _ (B.embed.mem_range.2 ⟨m, rfl⟩), QuotientGroup.out_eq']
  have rest : B.rest (B.lift m x.2 b') x.2 = m := B.injective (by rw [embed_rest, coset]; simp [lift, mul_assoc])
  rw [act, coset, rest]

/-- Two points are in one orbit if their positions are. -/
theorem exists_act_eq {x y : B.Point} : (∃ g, B.act g x = y) ↔ ∃ m : M, m • x.1 = y.1 :=
  ⟨fun ⟨_, eq⟩ => ⟨_, congrArg Prod.fst eq⟩, fun ⟨m, eq⟩ => ⟨B.lift m x.2 y.2, by rw [act_lift, eq]⟩⟩

variable [Finite G]

/-- A random point has a position from `start` and a uniform coset. -/
def points : Law B.Point := B.start.prod (unif B.Coset)

theorem points_map_act (g : G) : B.points.map (B.act g) = B.points := by
  refine Law.ext' fun φ => ?_
  rw [points, Law.ex_map, Law.ex_prod', Law.ex_prod']
  exact (Law.ex_congr _ fun b => congrArg (Law.ex · fun z => φ (z, g • b)) (B.invariant (B.rest g b))).trans
    (ex_unif_equiv (MulAction.toPerm g) fun b => B.start.ex fun z => φ (z, b))

/-- The induced action is free too. -/
theorem eq_one_of_act_eq {x : B.Point} (mem : x ∈ B.points.support) {g : G} (fixed : B.act g x = x) : g = 1 := by
  have position : B.rest g x.2 = 1 := B.free x.1 (Law.mem_support_prod.1 mem).1 _ (congrArg Prod.fst fixed)
  have coset : g • x.2 = x.2 := congrArg Prod.snd fixed
  rw [← B.lift_rest g x.2, position, coset]
  simp [lift]

theorem act_injective {x : B.Point} (mem : x ∈ B.points.support) : Function.Injective fun g => B.act g x := by
  intro g h (eq : B.act g x = B.act h x)
  have fixed : B.act (h⁻¹ * g) x = x := by rw [act_mul, eq, ← act_mul, inv_mul_cancel, act_one]
  exact (inv_mul_eq_one.1 (B.eq_one_of_act_eq mem fixed)).symm

end Blueprint
end OneWayActions
