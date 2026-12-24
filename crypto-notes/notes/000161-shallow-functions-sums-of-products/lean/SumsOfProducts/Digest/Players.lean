import SumsOfProducts.Circuits

/-!
# Systems of players (Section 8)

Each player sees nearly all the variables. A player misses a monomial if it has a variable that the player does not see.
The progress of the argument is measured by how many members of a team miss any one monomial of a list, and a list that
nobody on the team misses is finished.

The paper treats the variables as indeterminates and substitutes functions for them later. Here they are functions from
the start, so a polynomial may have several expansions, and "each monomial" refers to one of them.
-/

noncomputable section

namespace SumsOfProducts

open Submodule

/-- A `Δ`-bounded system of players. -/
structure PlayerSystem (Ω P : Type) (Δ : ℕ) where
  /-- The variables. -/
  vars : Set (Ω → 𝔽₂)
  /-- What a player sees. -/
  sees : P → Set (Ω → 𝔽₂)
  /-- Each variable is missed by at most `Δ` players. -/
  bounded : ∀ z ∈ vars, {v | z ∉ sees v}.ncard ≤ Δ

/-- Nobody is on two of the teams. -/
abbrev DisjointTeams {I P : Type} (team : I → Set P) : Prop := Pairwise fun a a' => Disjoint (team a) (team a')

/-- A large enough set of players can be divided into teams of `n`. -/
theorem exists_disjointTeams (I : Type) [Fintype I] {P : Type} [Finite P] {E : Set P} {n : ℕ}
    (enough : Fintype.card I * n ≤ E.ncard) :
    ∃ team : I → Set P, DisjointTeams team ∧ (∀ a, team a ⊆ E) ∧ ∀ a, n ≤ (team a).ncard := by
  have := Fintype.ofFinite E
  obtain ⟨seat⟩ : Nonempty (I × Fin n ↪ E) := Function.Embedding.nonempty_of_card_le <| by
    rwa [Fintype.card_prod, Fintype.card_fin, Set.fintypeCard_eq_ncard]
  have distinct {x y} (h : (seat x).1 = (seat y).1) : x = y := seat.injective (Subtype.ext h)
  refine ⟨fun a => Set.range fun i => (seat (a, i)).1, fun a a' ne => ?_,
    fun a => Set.range_subset_iff.2 fun i => (seat _).2, fun a => ?_⟩
  · exact Set.disjoint_range_iff.2 fun i i' same => ne (congrArg Prod.fst (distinct same))
  · rw [Set.ncard_range_of_injective fun i i' same => congrArg Prod.snd (distinct same)]
    simp

namespace PlayerSystem

variable {Ω P I : Type} {Δ : ℕ} (S : PlayerSystem Ω P Δ)

/-- The players who miss the monomial with the variables `T`. -/
def missing (T : Finset S.vars) : Set P := ⋃ z ∈ T, {v | z.1 ∉ S.sees v}

/-- The polynomials of degree at most `d` that are `(E, r)`-seen: each monomial is missed by at most `r` members of
`E`. -/
def seen (E : Set P) (r d : ℕ) : Space Ω :=
  span 𝔽₂ {f | ∃ T : Finset S.vars, T.card ≤ d ∧ (E ∩ S.missing T).ncard ≤ r ∧ ∏ z ∈ T, z.1 = f}

variable {S} {E E' : Set P} {r r' d d' : ℕ} {T : Finset S.vars} {V : Space Ω}

theorem monomial_mem_seen (degree : T.card ≤ d) (missed : (E ∩ S.missing T).ncard ≤ r) : ∏ z ∈ T, z.1 ∈ S.seen E r d :=
  subset_span ⟨T, degree, missed, rfl⟩

theorem seen_le (h : ∀ T : Finset S.vars, T.card ≤ d → (E ∩ S.missing T).ncard ≤ r → ∏ z ∈ T, z.1 ∈ V) :
    S.seen E r d ≤ V :=
  span_le.2 fun _ ⟨T, degree, missed, e⟩ => e ▸ h T degree missed

theorem polys_vars_le (h : ∀ T : Finset S.vars, T.card ≤ d → ∏ z ∈ T, z.1 ∈ V) : polys d S.vars ≤ V :=
  (polys_mono le_rfl Subtype.range_coe.ge).trans (polys_range_le h)

theorem seen_le_polys : S.seen E r d ≤ polys d S.vars :=
  seen_le fun _ degree _ => prod_mem_polys degree fun z _ => subset_affine z.2

theorem ncard_missing_le (degree : T.card ≤ d) : (S.missing T).ncard ≤ d * Δ :=
  (ncard_biUnion_le fun z _ => S.bounded z.1 z.2).trans (Nat.mul_le_mul_right Δ degree)

variable [Finite P]

/-- At the start, a monomial is missed by at most `d Δ` members of any team. -/
theorem polys_le_seen : polys d S.vars ≤ S.seen E (d * Δ) d :=
  polys_vars_le fun _ degree =>
    monomial_mem_seen degree ((ncard_missing_le degree).trans' (Set.ncard_le_ncard Set.inter_subset_right))

/-- At the end, every member sees the whole polynomial. -/
theorem seen_zero_le {v : P} (member : v ∈ E) : S.seen E 0 d ≤ polys d (S.vars ∩ S.sees v) := by
  refine seen_le fun T degree missed => prod_mem_polys degree fun z hz => subset_affine ⟨z.2, ?_⟩
  by_contra blind
  have : v ∈ E ∩ S.missing T := ⟨member, Set.mem_iUnion₂.2 ⟨z, hz, blind⟩⟩
  exact Set.ncard_ne_zero_of_mem this (Set.toFinite _) (Nat.le_zero.1 missed)

theorem seen_mono (hE : E' ⊆ E) (hr : r ≤ r') (hd : d ≤ d') : S.seen E r d ≤ S.seen E' r' d' :=
  seen_le fun _ degree missed => monomial_mem_seen (degree.trans hd) <|
    (missed.trans hr).trans' (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hE))

/-- Divide a team into subteams. Either each subteam has fewer members who miss a given monomial, or all who miss it are
in one subteam. -/
theorem seen_succ_le {sub : I → Set P} (subset : ∀ i, sub i ⊆ E) :
    S.seen E (r + 1) d ≤ (polys d S.vars ⊓ ⨅ i, S.seen (sub i) r d) ⊔ ⨆ i, S.seen (E \ sub i) 0 d := by
  refine seen_le fun T degree missed => ?_
  by_cases fewer : ∀ i, (sub i ∩ S.missing T).ncard ≤ r
  · exact mem_sup_left ⟨seen_le_polys (monomial_mem_seen degree missed),
      (mem_iInf _).2 fun i => monomial_mem_seen degree (fewer i)⟩
  obtain ⟨i, many⟩ := not_forall.1 fewer
  have all : sub i ∩ S.missing T = E ∩ S.missing T :=
    Set.eq_of_subset_of_ncard_le (Set.inter_subset_inter_left _ (subset i)) (by omega)
  have nobody : (E \ sub i) ∩ S.missing T = ∅ :=
    Set.eq_empty_of_forall_notMem fun v ⟨⟨member, out⟩, misses⟩ => out (all.ge ⟨member, misses⟩).1
  exact mem_sup_right (mem_iSup_of_mem i (monomial_mem_seen degree (by rw [nobody, Set.ncard_empty])))

end PlayerSystem

end SumsOfProducts
