import GraphIsomorphism.Halving.Budget
import GraphIsomorphism.Halving.Large
import GraphIsomorphism.Luks.Matrices
import GraphIsomorphism.Strings.Intersection

/-!
# Removing the large alternating groups first (Proposition 12.3)

Deductions are made about all the alternating groups of degree above `t ≈ m ^ (3 / 4)` together, before the recursion
branches. No large group is left in the instances that a deduction solves, so only its matching makes big queries. The
deductions follow one another, so their prices add, and there are at most `log m!` of them.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Pointwise Nat

/-- `m` is large, and `t` is at least `m ^ (3 / 4)`. -/
structure Sizes (m t : ℕ) : Prop where
  threshold : Threshold m t
  cube : m ^ 3 ≤ t ^ 4
  large : (1440 * lg m) ^ 32 ≤ m

namespace Sizes

variable {m t : ℕ} (h : Sizes m t)

include h

theorem le : 1440 ≤ m := (Nat.le_mul_of_pos_right _ (lg_pos m)).trans ((Nat.le_self_pow (by omega) _).trans h.large)

theorem pos : 0 < m := Nat.zero_lt_of_lt h.le

theorem polylog_le : (1440 * lg m) ^ 8 ≤ t := (Nat.pow_le_pow_iff_left (n := 4) (by omega)).1 <|
  (pow_mul ..).ge.trans (h.large.trans ((Nat.le_self_pow (by omega) m).trans h.cube))

/-- There is room for only a few parts of `t` points. -/
theorem few_parts {s : ℕ} (le : t * s ≤ m) : 4 * s ≤ t := by
  have square : 4 * m ≤ t * t := (Nat.pow_le_pow_iff_left (n := 2) (by omega)).1 <| calc
    _ = 16 * m ^ 2 := by ring
    _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ (by have := h.le; omega)
    _ ≤ _ := by convert h.cube using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm]; omega) (Nat.zero_lt_of_lt h.threshold.eight_le)

end Sizes

section
variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} {G : Subgroup (Perm V)} {D : Finset V}
  {parts : Finset (Finset (Finset V))}

omit [DecidableEq V] in
/-- A permutation group can be halved only polynomially many times. -/
theorem log_card_lt (two : 2 ≤ Fintype.card V) (G : Subgroup (Perm V)) :
    Nat.log 2 (Nat.card G) < Fintype.card V ^ 3 := by
  have le := (card_le_factorial G).trans ((factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  rw [← pow_mul, ← pow_two, Nat.card_eq_fintype_card (α := V)] at le
  exact ((Nat.log_mono_right le).trans_eq (Nat.log_pow Nat.one_lt_two _)).trans_lt (Nat.pow_lt_pow_right two (by omega))

/-- Two cosets of at most `k!` elements hold no alternating group of degree above `2 k`. -/
theorem thickness_product_le {C C' : Set (Perm V)} {k : ℕ} (four : 4 ≤ t) (le : k + k ≤ t) (hC : IsCoset C)
    (hC' : IsCoset C') (small : C.ncard ≤ k !) (small' : C'.ncard ≤ k !) :
    thickness (Intersection.product (groupOf C) (groupOf C')) ≤ t := by
  have order {C : Set (Perm V)} (hC : IsCoset C) (small : C.ncard ≤ k !) : Nat.card (groupOf C) ≤ k ! := by
    obtain rfl | ⟨g, hg⟩ := C.eq_empty_or_nonempty
    · rw [le_bot_iff.1 (groupOf_le (S := ∅) nofun), Subgroup.card_bot]
      exact factorial_pos _
    · exact hC.ncard_eq hg ▸ small
  refine thickness_le_of_card_le four <| calc
    _ ≤ k ! * k ! := Intersection.card_product.trans_le (Nat.mul_le_mul (order hC small) (order hC' small'))
    _ ≤ (k + k)! := Nat.le_of_dvd (factorial_pos _) (factorial_mul_factorial_dvd_factorial_add ..)
    _ ≤ t ! := factorial_le le

theorem LargeGroups.mul_card_le (h : LargeGroups t G D parts) : t * parts.card ≤ Fintype.card V := by
  refine le_trans ?_ h.card_le
  rw [ground, Finset.card_biUnion fun Δ hΔ Δ' hΔ' ne =>
    Finset.disjoint_left.2 fun z hz hz' => ne (h.giant.disjoint Δ hΔ Δ' hΔ' z hz hz')]
  simpa [Nat.mul_comm] using Finset.sum_le_sum fun Δ hΔ => (h.large Δ hΔ).le

theorem LargeGroups.fixing_le (h : LargeGroups t G D parts) : fixing G D ≤ fixing G (ground parts) := fun _ hg =>
  mem_fixing.2 ⟨hg.1, fun X hX =>
    MulAction.mem_stabilizer_finset'.2 fun v hv => by rwa [(mem_fixing.1 hg).2 v (h.subset X hX hv)]⟩

/-- No large group is left in a reduced instance. -/
theorem LargeGroups.thickness_reduced {Ω L : Type} [MulAction (Perm V) Ω] {I J : Instance V Ω L}
    (h : LargeGroups t I.group D parts) (inv : Invariant I.group D) (sizes : Sizes (Fintype.card V) t)
    (red : Reduced I parts J) : thickness (induced J.group D) ≤ t :=
  (madeOf_induced (inv.mono red.cut.le) ((invariant_ground h.giant.invariant).mono red.cut.le)).thickness_le
    ((isSection_induced_of_subset (fixing_mono red.cut.le le_rfl) (inv.mono PermGroups.fixing_le)
      le_rfl).thickness_le.trans h.thin)
    (thickness_le_of_card_le (le_trans (by omega) sizes.threshold.eight_le)
      (red.order.trans (factorial_le (by have := sizes.few_parts h.mul_card_le; omega))))

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V U L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  {c : ℕ} {t big small : α → ℕ}

/-- The setting of Theorem 12.1, with `m = |V|`. There is time `m ^ O(log m)`. Queries on up to half the points have the
price `big`, and those on up to `t` points have the price `small`. -/
structure Halving (O : α → Oracle) (e : α → Tree) (V : α → Type) [∀ a, Coded (V a)] [∀ a, Fintype (V a)] (c : ℕ)
    (t big small : α → ℕ) : Prop where
  schreier : Schreier
  tame : ∀ n, 2 ≤ n → ∀ (G : Type) [Group G], Tame c n n G
  points : Listed e V
  ptime : PTime e t
  sizes : ∀ a, Sizes (Fintype.card (V a)) (t a)
  time : PBound e fun a => Fintype.card (V a) ^ lg (Fintype.card (V a))
  bigQueries : Answers O e (fun a => (Fintype.card (V a) + 1) / 2) big
  smallQueries : Answers O e t small
  price : PBound e small

namespace Halving

variable (S : Halving O e V c t big small)

include S

theorem pull {α' : Type} {e' : α' → Tree} (ψ : α' → α) (hψ : PTree e' fun a => e (ψ a)) :
    Halving (fun a => O (ψ a)) e' (fun a => V (ψ a)) c (fun a => t (ψ a)) (fun a => big (ψ a)) fun a => small (ψ a) :=
  ⟨S.schreier, S.tame, S.points.pull ψ hψ, S.ptime.pull ψ hψ, fun _ => S.sizes _, S.time.pull ψ hψ,
    S.bigQueries.pull ψ hψ, S.smallQueries.pull ψ hψ, S.price.pull ψ hψ⟩

theorem given {β : α → Type} [∀ a, Coded (β a)] (P : ∀ a, β a → Prop) :
    Halving (fun p : With P => O p.1.1) (sub (ext e β) fun p => P p.1 p.2) (fun p => V p.1.1) c (fun p => t p.1.1)
      (fun p => big p.1.1) fun p => small p.1.1 :=
  S.pull _ PTree.self.fst

theorem restrict (P : α → Prop) :
    Halving (fun p : {a // P a} => O p.1) (sub e P) (fun p => V p.1) c (fun p => t p.1) (fun p => big p.1)
      fun p => small p.1 :=
  S.pull _ ptree_sub

/-- Luks's recursion can be run on `m ^ 8` points, as long as its queries are small. -/
theorem resources : Luks.Resources O e (fun a => Fintype.card (V a) ^ 8) (fun a => Fintype.card (V a) ^ 8) t small :=
  ⟨(PTime.fintypeCard S.points).powConst 8,
    fun a => le_trans (by have := (S.sizes a).le; omega) (Nat.le_self_pow (by omega) _),
    (S.time.pow 64).of_le fun a => by simpa using pow_pow_lg_le (S.sizes a).pos 1, S.smallQueries, S.price⟩

/-- The exponent in the price of an instance without large groups. -/
abbrev exponent (c : ℕ) : ℕ := 64 * (12 * (c + 8) * 3)

theorem factor_le (a : α) : (small a + 1) * Luks.factor c (Fintype.card (V a) ^ 8) (Fintype.card (V a) ^ 8) ^ 3 ≤
    (Fintype.card (V a) ^ lg (Fintype.card (V a))) ^ exponent c * (small a + 1) := by
  rw [Nat.mul_comm, Luks.factor, ← pow_mul, ← pow_mul']
  exact Nat.mul_le_mul_right _ (pow_pow_lg_le (S.sizes a).pos _)

/-- Two cosets without large groups are intersected by Luks's recursion. -/
theorem intersection {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)] [∀ a, DecidableEq (Γ a)]
    {C D : ∀ a, Set (Perm (Γ a))} (hC : PTime e C) (hD : PTime e D) (cosets : ∀ a, IsCoset (C a) ∧ IsCoset (D a))
    (size : ∀ a, Fintype.card (Γ a) ≤ Fintype.card (V a))
    (thin : ∀ a, thickness (Intersection.product (groupOf (C a)) (groupOf (D a))) ≤ t a) :
    Computes O e (fun a => (Fintype.card (V a) ^ lg (Fintype.card (V a))) ^ exponent c * (small a + 1))
      fun a => C a ∩ D a := by
  have hΓ := hC.points
  have points (a) : Fintype.card ((Γ a ⊕ Γ a) × (Γ a ⊕ Γ a)) ≤ Fintype.card (V a) ^ 8 := by
    have le : Fintype.card (Γ a ⊕ Γ a) ≤ Fintype.card (V a) ^ 2 := by
      rw [Fintype.card_sum, ← two_mul, pow_two]
      exact Nat.mul_le_mul (le_trans (by omega) (S.sizes a).le) (size a)
    exact (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul le le).trans
      ((pow_add ..).ge.trans (Nat.pow_le_pow_right (S.sizes a).pos (by omega))))
  have solved := Luks.strings (c := c) S.schreier S.resources (by polytime) (.prod .self .self)
    (Intersection.ptime_problem hC hD) points (fun _ => invariant_univ) (fun _ => S.tame _ (S.resources.two _) _) thin
  exact Intersection.computes hC hD cosets <| solved.mono fun a =>
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)).trans (S.factor_le a)

/-- The coset intersection in `S₂ ≀ S_s` needs only small queries. -/
theorem intersects {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)] [∀ a, DecidableEq (Γ a)] {s : α → ℕ}
    (hΓ : Listed e Γ) (size : ∀ a, Fintype.card (Γ a) ≤ Fintype.card (V a)) (few : ∀ a, 4 * s a ≤ t a) :
    Intersects O e Γ (fun a => (2 * s a)!)
      fun a => (Fintype.card (V a) ^ lg (Fintype.card (V a))) ^ exponent c * (small a + 1) := by
  let Input := With fun a (C : Set (Perm (Γ a)) × Set (Perm (Γ a))) =>
    IsCoset C.1 ∧ IsCoset C.2 ∧ C.1.ncard ≤ (2 * s a)! ∧ C.2.ncard ≤ (2 * s a)!
  exact intersection (S.pull (fun p : Input => p.1.1) PTree.self.fst) (by polytime) (by polytime)
    (fun p => ⟨p.2.1, p.2.2.1⟩) (fun _ => size _) fun ⟨⟨a, _⟩, hC, hD, leC, leD⟩ =>
    thickness_product_le (t := t a) (k := 2 * s a) (le_trans (by omega) (S.sizes a).threshold.eight_le)
      (by have := few a; omega) hC hD leC leD

variable [∀ a, DecidableEq (V a)] [∀ a, Coded (U a)] [∀ a, Fintype (U a)] [∀ a, DecidableEq (U a)]
  [∀ a, MulAction (Perm (V a)) (U a)] [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (U a × V a) (L a)}
  {D : ∀ a, Finset (V a)} (hU : Listed e U) (act : PAct e V U) (hI : PTime e I) (hD : PTime e D)
  (size : ∀ a, Fintype.card (U a × V a) ≤ Fintype.card (V a) ^ 8)
  (young : ∀ a, YoungType (I a).group (I a).window (D a))

include hU act hI hD size young

/-- Without large groups, Luks's recursion makes only small queries. -/
theorem without_large (thin : ∀ a, thickness (induced (I a).group (D a)) ≤ t a) :
    Computes O e (fun a => (Fintype.card (V a) ^ lg (Fintype.card (V a))) ^ exponent c * (small a + 1))
      fun a => (I a).solution :=
  (Luks.matrices S.schreier S.resources S.points hU act hI hD (fun a => ⟨size a, Nat.le_self_pow (by omega) _⟩) young
    (fun a => S.tame _ (S.resources.two a) _) thin).mono S.factor_le

omit hI in
/-- So the reduced instances of a deduction about all the large groups make only small queries. -/
theorem solves_reduced {parts : ∀ a, Finset (Finset (Finset (V a)))}
    (large : ∀ a, LargeGroups (t a) (I a).group (D a) (parts a)) :
    Solves O e (fun a => Reduced (I a) (parts a)) fun a J =>
      (Fintype.card (V a) ^ lg (Fintype.card (V a))) ^ exponent c * (small a + 1) *
        weight (Fintype.card (V a) ^ 8) J.group J.window := by
  refine Computes.branch (fun p => p.1.2.window = ∅) (by polytime) ?_ ?_
  · exact PTime.computes <| ptime_solution_of_fixed (by polytime) fun p _ _ _ mem =>
      absurd (p.2.le mem) (Finset.notMem_empty _)
  let Input := {p : With fun a => Reduced (I a) (parts a) // ¬p.1.2.window = ∅}
  have youngType (p : Input) : YoungType p.1.1.2.group p.1.1.2.window (D p.1.1.1) :=
    (young _).mono (p.1.2.cut.mono le_rfl fun _ hg h => ((large _).fixing_le ⟨hg, h⟩).2) p.1.2.subset p.1.2.invariant
  refine Computes.mono (without_large (S.pull (fun p : Input => p.1.1.1) PTree.self.fst) (by polytime) (by polytime)
    (by polytime) (by polytime) (fun _ => size _) youngType
    fun p => (large _).thickness_reduced (young _).invariant (S.sizes _) p.1.2) fun p => ?_
  exact Nat.le_mul_of_pos_right _ (Luks.weight_pos (Nat.pow_pos (S.sizes _).pos) (Finset.nonempty_iff_ne_empty.2 p.2))

/-- One deduction about all the large groups. Only its matching makes big queries. -/
theorem deduce {parts : ∀ a, Finset (Finset (Finset (V a)))} (letters : Bounded e L) (hparts : PTime e parts)
    (large : ∀ a, LargeGroups (t a) (I a).group (D a) (parts a)) (some : ∀ a, (parts a).Nonempty)
    (half : ∀ a, thickness (induced (I a).group (D a)) ≤ (Fintype.card (V a) + 1) / 2) :
    Finds O e (fun a => allowance (exponent c + 233) 3 (Fintype.card (V a)) (big a) (small a)) fun a =>
      Sum.elim (fun C : Set (Perm (V a)) => C = (I a).solution)
        fun C : Perm (V a) × Subgroup (Perm (V a)) => Narrows (I a) (ground (parts a)) C.1 C.2 := by
  have hV := S.points
  have digits (a) : lg (Fintype.card (U a × V a)) ≤ 8 * lg (Fintype.card (V a)) := lg_le_of_le_pow (by omega) (size a)
  have count (a) : t a * (parts a).card ≤ Fintype.card (V a) := (large a).mul_card_le
  have setting : GiantCase O e I parts (fun a => Fintype.card (V a) ^ 8)
      fun a => (Fintype.card (V a) ^ lg (Fintype.card (V a))) ^ exponent c * (small a + 1) :=
    { effective := ⟨hV, hU.prod hV, act.prod .self, letters⟩
      action := PAct.self.finset
      ptime_instance := hI
      ptime_parts := hparts
      time := (S.time.pow 8).of_le fun a => by
        rw [← pow_mul']
        exact (Nat.pow_le_pow_left (large a).card_le _).trans (Nat.pow_le_pow_right (S.sizes a).pos (digits a))
      invariant := fun a => (young a).window
      giant := fun a => (large a).giant
      nonempty := some
      base := fun a => Nat.pow_le_pow_left (large a).card_le 8
      solves := S.solves_reduced hU act hD size young large }
  have time := S.time.of_le fun a => (Nat.pow_le_pow_left (large a).card_le _).trans
    (Nat.pow_le_pow_right (S.sizes a).pos (lg_mono (large a).card_le))
  -- A part has at most half of the points, since its alternating group is a section of the group.
  have fits (a) (Δ) (hΔ : Δ ∈ parts a) : Δ.card ≤ (Fintype.card (V a) + 1) / 2 :=
    ((large a).giant.card_le_thickness hΔ (young a).invariant fun _ hg z hz =>
      (mem_fixing.1 ((large a).fixing_le hg)).2 z (subset_ground hΔ hz)).trans (half a)
  have meet := S.intersects (Γ := fun a => {z // z ∈ ground (parts a)}) (.coeFinset (by polytime))
    (fun a => (Fintype.card_coe _).trans_le (large a).card_le) fun a => (S.sizes a).few_parts (count a)
  -- The parts are large enough for Theorem 10.2.
  have many (a) : (180 * lg (Fintype.card (U a × V a))) ^ 8 ≤ (ground (parts a)).card := by
    obtain ⟨Δ, hΔ⟩ := some a
    exact (Nat.pow_le_pow_left (by have := digits a; omega) 8).trans ((S.sizes a).polylog_le.trans
      (((large a).large Δ hΔ).le.trans (Finset.card_le_card (subset_ground hΔ))))
  have wide (a) (Δ) (hΔ : Δ ∈ parts a) : (ground (parts a)).card ^ 3 ≤ Δ.card ^ 4 :=
    (Nat.pow_le_pow_left (large a).card_le 3).trans
      ((S.sizes a).cube.trans (Nat.pow_le_pow_left ((large a).large Δ hΔ).le 4))
  refine (deduction S.schreier setting time S.bigQueries fits meet fun a => .inr ⟨many a, wide a⟩).mono fun a => ?_
  exact deduction_le_allowance (le_trans (by omega) (S.sizes a).le)
    (weight_le S.schreier (Nat.pow_pos (S.sizes a).pos) (size a))
    ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (S.sizes a).threshold.eight_le)).trans (count a))

/-- Either no large group is left and the instance is solved, or the search is narrowed to one coset. -/
theorem one_round (letters : Bounded e L)
    (half : ∀ a, thickness (induced (I a).group (D a)) ≤ (Fintype.card (V a) + 1) / 2) :
    Finds O e (fun a => allowance (exponent c + 233) 3 (Fintype.card (V a)) (big a) (small a)) fun a =>
      Sum.elim (fun C : Set (Perm (V a)) => C = (I a).solution)
        fun C : Perm (V a) × Subgroup (Perm (V a)) => Narrows (I a) (D a) C.1 C.2 := by
  obtain ⟨parts, hparts, large⟩ := exists_largeGroups (e := e) (G := fun a => (I a).group) (by polytime) hD S.ptime
    (fun a => (young a).invariant) fun a => (S.sizes a).threshold
  refine .branch (fun a => (parts a).Nonempty) (by polytime) ?_ ?_
  · refine ((S.restrict fun a => (parts a).Nonempty).deduce (hU.pull _ ptree_sub) (act.pull _ ptree_sub)
      hI.restrict hD.restrict (fun p => size p.1) (fun p => young p.1) (letters.pull _ ptree_sub) hparts.restrict
      (fun p => large p.1) (fun p => p.2) fun p => half p.1).imp ?_
    rintro p (C | C) h
    exacts [h, ⟨h.mem, h.lt, (large _).fixing_le.trans h.kernel_le, h.contains⟩]
  refine ⟨fun p => .inl (I p.1).solution, (((S.restrict fun a => ¬(parts a).Nonempty).without_large
    (hU.pull _ ptree_sub) (act.pull _ ptree_sub) hI.restrict hD.restrict (fun p => size p.1) (fun p => young p.1)
    fun p => ?_).map (g := fun p C => (.inl C : _ ⊕ Perm (V p.1) × Subgroup (Perm (V p.1)))) (by polytime)).mono
    fun p => ?_, fun _ => rfl⟩
  · refine le_trans (isSection_induced_of_subset (fun g hg => mem_fixing.2 ⟨hg, fun z hz => ?_⟩)
      ((young _).invariant.mono fixing_le) le_rfl).thickness_le (large p.1).thin
    exact absurd ((mem_ground.1 hz).imp fun _ h => h.1) p.2
  · exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (Nat.pow_pos (S.sizes _).pos) (Nat.le_add_right ..)))

/-- **Proposition 12.3.** An instance of at most half the thickness needs only polynomially many big queries: every
round at least halves the group, and the prices of the rounds add. -/
theorem large_first (half : ∀ a, thickness (induced (I a).group (D a)) ≤ (Fintype.card (V a) + 1) / 2) :
    Computes O e (fun a => allowance (exponent c + 236) 6 (Fintype.card (V a)) (big a) (small a))
      fun a => (I a).solution := by
  have hV := S.points
  have eff : Effective e V (fun a => U a × V a) fun a => Finset (U a × V a) :=
    ⟨hV, hU.prod hV, act.prod .self, .finset (hU.prod hV)⟩
  let Inv (a) (s : Perm (V a) × Instance (V a) (U a × V a) (Finset (U a × V a))) :=
    YoungType s.2.group s.2.window (D a) ∧ s.2.group ≤ (I a).group ∧ (I a).solution = s.1 • s.2.solution
  have rounds (a) : Nat.log 2 (Nat.card (I a).group) < Fintype.card (V a) ^ 3 :=
    log_card_lt (le_trans (by omega) (S.sizes a).le) _
  refine (Finds.computes (P := fun a C => C = (I a).solution) (Finds.repeat
    (c := fun a => allowance (exponent c + 233) 3 (Fintype.card (V a)) (big a) (small a))
    Inv (fun _ s => Nat.log 2 (Nat.card s.2.group)) (fun a => (1, (I a).rename))
    ((Bounded.permutations hV).prod eff.bounded).subtype (by polytime)
    (fun a => ⟨young a, le_rfl, (Luks.solution_rename _).trans (one_smul ..).symm⟩)
    (((PTime.fintypeCard hV).pbound.pow 3).of_le fun a => (rounds a).le) ?_) fun _ _ h => h).mono
    fun a => mul_allowance_le 3 (rounds a)
  have step := (S.given Inv).one_round (I := fun p => p.1.2.2) (D := fun p => D p.1.1) (by polytime) (by polytime)
    (by polytime) (by polytime) (fun _ => size _) (fun p => p.2.1) (by polytime) fun p =>
      (isSection_induced_of_subset p.2.2.1 (young _).invariant le_rfl).thickness_le.trans (half _)
  refine step.map (g := fun p r => r.elim (fun C => Sum.inr (p.1.2.1 • C))
    fun C => Sum.inl (p.1.2.1 * C.1, Instance.mk C.2 p.1.2.2.window p.1.2.2.x fun q => p.1.2.2.y (C.1 • q)))
    (by polytime) ?_
  rintro ⟨⟨a, g, J⟩, young, le, eq⟩ (C | ⟨g', H⟩) h
  · exact (congrArg _ h).trans eq.symm
  refine ⟨⟨young.mono (.of_le h.lt.le fun _ hg still => h.kernel_le ⟨hg, still⟩) le_rfl (young.window.mono h.lt.le),
    h.lt.le.trans le, eq.trans ((congrArg _ h.solution_eq).trans (mul_smul ..).symm)⟩, ?_⟩
  exact (Nat.log_mul_base Nat.one_lt_two Nat.card_pos.ne').ge.trans
    (Nat.log_mono_right ((Nat.mul_comm ..).trans_le (Subgroup.two_mul_card_le_of_lt h.lt)))

end Halving

end GraphIsomorphism
