import GraphIsomorphism.Deduction.Main
import GraphIsomorphism.Groups.Height
import GraphIsomorphism.Groups.Thickness
import GraphIsomorphism.Luks.Choice
import GraphIsomorphism.Strings.Division
import Shared.Complexity.PolyTime.Calculus.MoreLists

/-!
# One node of Luks's recursion

Suppose that every node can be solved at its price. Then every node can be solved for less (`Running.node`), and this is
the whole count of Sections 11.3 and 13. There are two cases.

* A branching makes `d ^ (c j)` calls, and lowers the scale of each by `j`. The rate falls by more than the number of
  calls (`Running.branching`).
* At a giant, one deduction is made. It costs less than one unit of the rate, and the one coset that it leaves has a
  rate that is lower by one unit (`Running.at_giant`).
-/

noncomputable section

namespace GraphIsomorphism.Luks

open Complexity Equiv PermGroups Pointwise

/-- The price of a node. The base `D` of the weights is `d ^ (c + 8)`, and a query costs less than `unit`. -/
def price {V Ω L : Type} [MulAction (Perm V) Ω] [Fintype Ω] [DecidableEq Ω] (c d unit : ℕ) (I : Instance V Ω L)
    (chain : List (Labels Ω)) : ℕ :=
  unit * rate d (d ^ (c + 8)) I.group I.window chain * weight (d ^ (c + 8)) I.group I.window

theorem weight_pos {A Ω : Type} [Group A] [MulAction A Ω] [Fintype Ω] {D : ℕ} {G : Subgroup A} {W : Finset Ω}
    (pos : 0 < D) (ne : W.Nonempty) : 0 < weight D G W := Finset.sum_pos (fun _ _ => Nat.pow_pos pos) ne

/-- A node costs more than a query. -/
theorem lt_price {V Ω L : Type} [MulAction (Perm V) Ω] [Fintype Ω] [DecidableEq Ω] {c d q : ℕ} {I : Instance V Ω L}
    {chain : List (Labels Ω)} (pos : 0 < d) (ne : I.window.Nonempty) : q < price c d (q + 1) I chain :=
  (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.pow_pos pos)))).trans
    (Nat.le_mul_of_pos_right _ (weight_pos (Nat.pow_pos pos) ne))

/-- The rate of the nodes that lie inside one of the coarsest blocks of a node. -/
abbrev kernelRate {Ω : Type} [DecidableEq Ω] (c d : ℕ) (W : Finset Ω) (chain : List (Labels Ω)) : ℕ :=
  d ^ 3 * (d ^ (c + 8)) ^ (scale W chain - 6)

/-- At a node of excess `x`, scale `s + 6` and weight `w`, the price covers the reduced instances, one query, and the
coset that remains. -/
theorem deduction_affordable {b D s x q w : ℕ} (base : 2 * b ≤ D) (pos : 0 < b) (hw : 0 < w) :
    D ^ 4 * (2 * ((q + 1) * (b * D ^ s)) * w) + q + (q + 1) * (x * D ^ (s + 6)) * w <
      (q + 1) * ((x + 1) * D ^ (s + 6)) * w := by
  have two : 2 ≤ D := by omega
  have one : q + 1 ≤ (q + 1) * (D ^ (s + 4) * w) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by omega)) hw)
  have le := Nat.mul_le_mul_right ((q + 1) * (D ^ (s + 4) * w)) (show 2 * b + 2 ≤ D * D by nlinarith)
  simp only [pow_add] at one le ⊢
  generalize D ^ s = E at one le ⊢
  grind

/-- After a deduction, only one coset remains to be searched. -/
theorem _root_.GraphIsomorphism.Narrows.solution_eq {V Ω X L : Type} [MulAction (Perm V) Ω] [MulAction (Perm V) X]
    {I : Instance V Ω L} {Γ : Finset X} {g : Perm V} {H : Subgroup (Perm V)} (h : Narrows I Γ g H) :
    I.solution = g • Instance.solution ⟨H, I.window, I.x, fun p => I.y (g • p)⟩ := by
  refine Eq.trans (b := isos (g • (H : Set (Perm V))) I.window I.x I.y) ?_ isos_smul
  exact Set.ext fun σ => ⟨fun hσ => ⟨mem_smul_iff.2 (h.contains σ hσ), hσ.2⟩,
    fun hσ => ⟨by simpa using I.group.mul_mem h.mem (h.lt.le (mem_smul_iff.1 hσ.1)), hσ.2⟩⟩

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)]

/-- The state of affairs during a run. There is time `d ^ O(log n)`, queries on up to `t` points can be answered, and
nodes can be solved at their prices. -/
structure Running (O : α → Oracle) (e : α → Tree) (L : α → Type) [∀ a, Coded (L a)] (R : ∀ a, Run (Perm (V a)) (Ω a))
    (c : ℕ) (d t query : α → ℕ) : Prop where
  effective : Effective e V Ω L
  two : ∀ a, 2 ≤ d a
  time : PBound e fun a => d a ^ lg (Fintype.card (Ω a))
  oracle : Answers O e t query
  nodes : Computes (fun p => O p.1.1) (sub (ext e fun a => Instance (V a) (Ω a) (L a) × List (Labels (Ω a)))
      fun p => IsNode (R p.1) p.2.1.group p.2.1.window p.2.2)
    (fun p => price c (d p.1.1) (query p.1.1 + 1) p.1.2.1 p.1.2.2) fun p => p.1.2.1.solution

namespace Running

variable {R : ∀ a, Run (Perm (V a)) (Ω a)} {c : ℕ} {d t query : α → ℕ} (run : Running O e L R c d t query)
  {I : ∀ a, Instance (V a) (Ω a) (L a)} {H : ∀ a, Subgroup (Perm (V a))} {chain chain' : ∀ a, List (Labels (Ω a))}
  {u : α → ℕ}

include run

theorem pull {α' : Type} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Running (fun a => O (φ a)) e' (fun a => L (φ a)) (fun a => R (φ a)) c (fun a => d (φ a)) (fun a => t (φ a))
      fun a => query (φ a) :=
  ⟨run.effective.pull φ hφ, fun _ => run.two _, run.time.pull φ hφ, run.oracle.pull φ hφ,
    run.nodes.pull (fun p : With fun a (s : Instance (V (φ a)) (Ω (φ a)) (L (φ a)) × List (Labels (Ω (φ a)))) =>
      IsNode (R (φ a)) s.1.group s.1.window s.2 => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
      ((hφ.pull _ PTree.self.fst).node PTree.self.snd)⟩

theorem pos (a : α) (k : ℕ) : 0 < d a ^ k := Nat.pow_pos (Nat.zero_lt_of_lt (run.two a))

/-- An instance is divided into nodes by the chain rule. -/
theorem orbits (hI : PTime e I) (hchain : PTime e chain) (ok : ∀ a, Admitted (R a) (I a).group (I a).window (chain a))
    (cheap : ∀ a, RateAtMost (d a) (d a ^ (c + 8)) (u a) (I a).group (I a).window (chain a)) :
    Computes O e (fun a => (query a + 1) * u a * weight (d a ^ (c + 8)) (I a).group (I a).window)
      fun a => (I a).solution := by
  simp only [weight, Finset.mul_sum]
  refine chain_rule run.effective hI (fun a => (ok a).invariant) ?_
  refine (run.nodes.pull (fun p : With fun a (J : Instance (V a) (Ω a) (L a)) =>
    CutByString (I a).window ⊤ (I a).group J.group ∧ ∃ p ∈ (I a).window, J.window = orb J.group p =>
      ⟨⟨p.1.1, p.1.2, trim p.1.2.window (chain p.1.1)⟩, ?_⟩) (by input)).mono fun ⟨⟨a, J⟩, cut, p, hp, eq⟩ => ?_
  · obtain ⟨cut, q, hq, eq⟩ := p.2
    exact (ok p.1.1).isNode_of_orbit cut hq eq
  · have le := cheap a J.group cut.le p hp
    rw [← show J.window = orb J.group p from eq] at le
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) (weight_mono (run.pos ..) cut.le le_rfl)).trans
      (Finset.mul_sum ..).le

/-- The instance with a subgroup `H` in place of its group, and any second string. -/
theorem subgroup (hI : PTime e I) (hH : PTime e H) (hchain : PTime e chain) (le : ∀ a, H a ≤ (I a).group)
    (ok : ∀ a, Admitted (R a) (H a) (I a).window (chain a))
    (cheap : ∀ a, RateAtMost (d a) (d a ^ (c + 8)) (u a) (H a) (I a).window (chain a)) :
    Computes (fun p => O p.1) (ext e fun a => Ω a → L a)
      (fun p => (query p.1 + 1) * u p.1 * weight (d p.1 ^ (c + 8)) (I p.1).group (I p.1).window)
      fun p => Instance.solution ⟨H p.1, (I p.1).window, (I p.1).x, p.2⟩ :=
  ((run.pull _ (ptree_ext (ι := fun a => Ω a → L a))).orbits (I := fun p => ⟨H p.1, (I p.1).window, (I p.1).x, p.2⟩)
    (by polytime) hchain.weaken (fun p => ok p.1) fun p => cheap p.1).mono fun p =>
      Nat.mul_le_mul_left _ (weight_mono (run.pos ..) (le p.1) le_rfl)

/-- A branching keeps to the budget. -/
theorem branching (hI : PTime e I) (hH : PTime e H) (hchain : PTime e chain')
    (node : ∀ a, IsNode (R a) (I a).group (I a).window (chain a))
    (step : ∀ a, Branching (R a) c (d a) (I a).group (I a).window (chain a) (H a) (chain' a)) :
    Computes O e (fun a => price c (d a) (query a + 1) (I a) (chain a) - 1) fun a => (I a).solution := by
  choose j one index drop using fun a => (step a).progress
  have le (a) : j a ≤ scale (I a).window (chain a) :=
    (node a).nonempty.elim fun p hp => Nat.le_of_add_left_le (drop a p hp)
  have time : PBound e fun a => d a ^ (c * j a) := ((run.time.pow 7).pow c).of_le fun a => by
    rw [← pow_mul' _ 7, ← pow_mul']
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (run.two a)) (Nat.mul_le_mul_left c ((le a).trans (node a).scale_le))
  -- One call for each coset of `H`, at a scale that is lower by `j`.
  refine (descent (c := fun a => (query a + 1) * (d a ^ 3 * (d a ^ (c + 8)) ^ (scale (I a).window (chain a) - j a)) *
      weight (d a ^ (c + 8)) (I a).group (I a).window)
    run.effective hI hH (fun a => (node a).invariant) (fun a => (step a).le) time index
    (run.subgroup hI hH hchain (fun a => (step a).le) (fun a => (step a).admitted) fun a =>
      rateAtMost_of_scale (run.two a) (run.pos ..) fun p hp => Nat.le_sub_of_add_le (drop a p hp))).mono fun a => ?_
  -- They are affordable because `d ^ (c j) · d ^ 3 < d ^ ((c + 8) j)`.
  obtain ⟨s, eq⟩ := Nat.exists_eq_add_of_le (le a)
  rw [price, rate, eq, Nat.add_sub_cancel_left, ← Nat.mul_assoc, Nat.mul_left_comm (d a ^ _)]
  refine Nat.le_sub_one_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left ?_ (Nat.succ_pos _))
    (weight_pos (run.pos ..) (node a).nonempty))
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_lt_pow_right (run.two a) (by have := one a; rw [Nat.mul_add, Nat.add_mul c 8 (j a)]; omega)

variable {f : ∀ a, Labels (Ω a)} {X : α → Type} [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, MulAction (Perm (V a)) (X a)] {parts : ∀ a, Finset (Finset (X a))}

omit [∀ a, Coded (X a)] in
/-- A reduced instance is solved by descent to the kernel, which has index at most two and halves the orbits. -/
theorem reduced {J : ∀ a, Instance (V a) (Ω a) (L a)} (hJ : PTime e J) (hchain : PTime e fun a => f a :: chain a)
    (hK : PTime e fun a => fixing (J a).group (ground (parts a)))
    (node : ∀ a, IsNode (R a) (I a).group (I a).window (f a :: chain a))
    (giant : ∀ a, OneGiant (d a) (I a).group (blocks (I a).window (f a)) (parts a))
    (red : ∀ a, Reduced (I a) (parts a) (J a)) :
    Computes O e (fun a => 2 * ((query a + 1) * kernelRate c (d a) (I a).window (f a :: chain a)) *
      weight (d a ^ (c + 8)) (J a).group (J a).window) fun a => (J a).solution := by
  have still (a) {g} (hg : g ∈ (I a).group) (h : g ∈ (R a).still) : g ∈ fixing (I a).group (ground (parts a)) :=
    (giant a).kernel ▸ (node a).still_mem_kernel hg h
  simp only [Nat.mul_assoc 2]
  refine descent run.effective hJ hK (fun a => (red a).invariant) (fun _ => fixing_le) (.const 2) (fun a => ?_)
    (run.subgroup (u := fun a => kernelRate c (d a) (I a).window (f a :: chain a)) hJ hK hchain
      (fun _ => fixing_le) (fun a => ?_) fun a => rateAtMost_of_scale (run.two a) (run.pos ..) fun p hp => ?_)
  · rw [((invariant_ground (giant a).giant.invariant).mono (red a).cut.le).relIndex_fixing]
    exact (red a).order.trans_eq (by rw [(giant a).one]; rfl)
  · refine (node a).mono (((red a).cut.mono le_rfl fun g hg h => (still a hg h).2).trans
      (.of_le fixing_le fun g hg h => ⟨hg, (still a ((red a).cut.le hg) h).2⟩)) (red a).subset
      ((red a).invariant.mono fixing_le)
  · have := (node a).scale_kernel ((fixing_mono (red a).cut.le le_rfl).trans (giant a).kernel.le) ((red a).subset hp)
    have := Nat.log_pos one_lt_two ((node a).proper _ _ rfl)
    omega

section
variable (hI : PTime e I) (hchain : PTime e fun a => f a :: chain a)
  (node : ∀ a, IsNode (R a) (I a).group (I a).window (f a :: chain a))
  (giant : ∀ a, OneGiant (d a) (I a).group (blocks (I a).window (f a)) (parts a))

include hI hchain node giant

/-- So a giant is in the setting of Section 7. -/
theorem giantCase (act : PAct e V X) (hparts : PTime e parts) :
    GiantCase O e I parts (fun a => d a ^ (c + 8)) fun a =>
      2 * ((query a + 1) * kernelRate c (d a) (I a).window (f a :: chain a)) where
  effective := run.effective
  action := act
  ptime_instance := hI
  ptime_parts := hparts
  time := run.time.of_le fun a => Nat.pow_le_pow_left (giant a).card_le _
  invariant a := (node a).invariant
  giant a := (giant a).giant
  nonempty a := ⟨_, (giant a).ground_mem⟩
  base a := (Nat.pow_le_pow_left (giant a).card_le 8).trans
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (run.two a)) (Nat.le_add_left ..))
  solves := by
    have ⟨hV, hΩ, _, _⟩ := run.effective
    have run' := run.pull (e' := sub (ext e fun a => Instance (V a) (Ω a) (L a))
      fun p => Reduced (I p.1) (parts p.1) p.2) (fun p => p.1.1) PTree.self.fst
    exact run'.reduced (J := fun p => p.1.2) (by polytime) (hchain.pull _ PTree.self.fst)
      (.fixing_of_invariant (by polytime) (by polytime) (by polytime)
        fun p => (invariant_ground (giant _).giant.invariant).mono p.2.cut.le)
      (fun p => node p.1.1) (fun p => giant p.1.1) fun p => p.2

/-- Theorem 10.2 with one part. The coset intersection takes place in `S₂`, and is trivial. -/
theorem deduce (schreier : Schreier) (act : PAct e V X) (hparts : PTime e parts)
    (thin : ∀ a, thickness (induced (I a).group (blocks (I a).window (f a))) ≤ t a) :
    Finds O e (fun a => (d a ^ (c + 8)) ^ 4 * (2 * ((query a + 1) * kernelRate c (d a) (I a).window (f a :: chain a)) *
        weight (d a ^ (c + 8)) (I a).group (I a).window) + query a)
      fun a => Sum.elim (fun C : Set (Perm (V a)) => C = (I a).solution)
        fun C : Perm (V a) × Subgroup (Perm (V a)) => Narrows (I a) (ground (parts a)) C.1 C.2 := by
  have setting := run.giantCase hI hchain node giant act hparts
  have time : PBound e fun a => (ground (parts a)).card ^ lg (ground (parts a)).card :=
    setting.time.of_le fun a => Nat.pow_le_pow_right (Nat.zero_lt_of_lt (giant a).eight_le)
      (lg_mono (((giant a).card_le_card (node a).invariant_blocks).trans card_blocks_le))
  have trivial : Intersects O e (fun a => {z // z ∈ ground (parts a)}) (fun a => (2 * (parts a).card).factorial)
      fun _ => 0 :=
    PTime.computes (.inter_of_ncard (by polytime) (by polytime) (fun p => p.2.1)
      ((PBound.const 2).of_le fun p => p.2.2.2.1.trans_eq (by dsimp only; rw [(giant _).one]; rfl)))
  exact (deduction schreier setting time run.oracle
    (fun a Δ hΔ => ((giant a).card_le_thickness (node a).invariant_blocks hΔ).trans (thin a)) trivial
    fun a => .inl (giant a).one).mono fun a => by simp [(giant a).one]

omit [∀ a, Coded (X a)] in
/-- The coset that a deduction leaves is searched at a rate that is lower by one unit. -/
theorem narrowed {g : ∀ a, Perm (V a)} (hg : PTime e g) (hH : PTime e H)
    (narrows : ∀ a, Narrows (I a) (ground (parts a)) (g a) (H a)) :
    Computes O e (fun a => (query a + 1) * (excess (d a) (I a).group (I a).window (f a :: chain a) *
        (d a ^ (c + 8)) ^ scale (I a).window (f a :: chain a)) * weight (d a ^ (c + 8)) (I a).group (I a).window)
      fun a => (I a).solution := by
  have ⟨hV, hΩ, _, _⟩ := run.effective
  have le (a) := (narrows a).lt.le
  have kernel (a) : fixing (I a).group (blocks (I a).window (f a)) ≤ H a := (giant a).kernel ▸ (narrows a).kernel_le
  have rest := run.subgroup hI hH hchain le (fun a => (node a).of_kernel_le (kernel a) (le a))
    fun a => (node a).rateAtMost_of_lt (run.two a) (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (run.two a)) (by omega))
      (giant a).order_le (kernel a) (narrows a).lt
  exact ((rest.pull (fun a => ⟨a, fun q => (I a).y (g a • q)⟩) (PTime.ptree_ext (by polytime))).map
    (g := fun a C => g a • C) (by polytime)).congr fun a => (narrows a).solution_eq

/-- **Step 5 of Algorithm 11.6.** The price of a node pays for one deduction and for the coset that it leaves. -/
theorem at_giant (schreier : Schreier) (act : PAct e V X) (hparts : PTime e parts)
    (thin : ∀ a, thickness (induced (I a).group (blocks (I a).window (f a))) ≤ t a) :
    Computes O e (fun a => price c (d a) (query a + 1) (I a) (f a :: chain a) - 1) fun a => (I a).solution := by
  have run' := run.pull (e' := sub (ext e fun a => Perm (V a) × Subgroup (Perm (V a)))
    fun p => Narrows (I p.1) (ground (parts p.1)) p.2.1 p.2.2) (fun p => p.1.1) PTree.self.fst
  have rest := run'.narrowed (I := fun p => I p.1.1) (hI.pull _ PTree.self.fst) (hchain.pull _ PTree.self.fst)
    (fun p => node p.1.1) (fun p => giant p.1.1) (g := fun p => p.1.2.1) (H := fun p => p.1.2.2) (by polytime)
    (by polytime) fun p => p.2
  refine ((run.deduce hI hchain node giant schreier act hparts thin).either
    (c' := fun a => (query a + 1) * (excess (d a) (I a).group (I a).window (f a :: chain a) *
      (d a ^ (c + 8)) ^ scale (I a).window (f a :: chain a)) * weight (d a ^ (c + 8)) (I a).group (I a).window)
    (Computes.congr (f := fun p => p.1.2) (PTime.computes (by polytime)) fun p => p.2.symm) rest).mono fun a => ?_
  obtain ⟨s, eq⟩ := Nat.exists_eq_add_of_le' (node a).six_le_scale
  rw [price, rate, kernelRate, eq, Nat.add_sub_cancel]
  refine Nat.le_sub_one_of_lt (deduction_affordable ?_ (run.pos a 3) (weight_pos (run.pos ..) (node a).nonempty))
  exact (Nat.mul_le_mul_right _ (run.two a)).trans ((pow_succ' ..).ge.trans
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (run.two a)) (by omega)))

end

/-- **A node with two or more blocks can be solved for less than its price.** -/
theorem node (schreier : Schreier) (hd : PTime e d) (hI : PTime e I) (hchain : PTime e chain)
    (node : ∀ a, IsNode (R a) (I a).group (I a).window (chain a)) (ne : ∀ a, chain a ≠ [])
    (top : ∀ a f rest, Admitted (R a) (I a).group (I a).window (f :: rest) →
      Tame c (d a) (Fintype.card (Ω a)) (induced (I a).group (blocks (I a).window f)) ∧
        thickness (induced (I a).group (blocks (I a).window f)) ≤ t a) :
    Computes O e (fun a => price c (d a) (query a + 1) (I a) (chain a) - 1) fun a => (I a).solution := by
  have ⟨_, hΩ, act, _⟩ := run.effective
  choose f rest eq using fun a => List.exists_cons_of_ne_nil (ne a)
  obtain rfl := funext eq
  have step := nextStep (O := O) (G := fun a => (I a).group) (W := fun a => (I a).window) (f := f) (chain := rest)
    hΩ act (by polytime) (by polytime) (PTree.fst hchain) (PTree.snd hchain) hd node
    (fun a => (top a _ _ (node a).toAdmitted).1) run.two run.time
  refine (step.either (c' := fun a => price c (d a) (query a + 1) (I a) (f a :: rest a) - 1) ?_ ?_).mono
    fun _ => (Nat.zero_add _).le
  · let Branched := With fun a (s : Subgroup (Perm (V a)) × List (Labels (Ω a))) =>
      Branching (R a) c (d a) (I a).group (I a).window (f a :: rest a) s.1 s.2
    exact branching (run.pull (fun p : Branched => p.1.1) PTree.self.fst) (H := fun p => p.1.2.1)
      (chain' := fun p => p.1.2.2) (by polytime) (by polytime) (by polytime) (fun p => node p.1.1) fun p => p.2
  · let AtGiant := With fun a (parts : Finset (Finset (Finset (Finset (Ω a))))) =>
      OneGiant (d a) (I a).group (blocks (I a).window (f a)) parts
    exact at_giant (run.pull (fun p : AtGiant => p.1.1) PTree.self.fst) (parts := fun p => p.1.2) (by polytime)
      (by polytime) (fun p => node p.1.1) (fun p => p.2) schreier (by polytime) (by polytime)
      fun p => (top _ _ _ (node _).toAdmitted).2

end Running

end GraphIsomorphism.Luks
