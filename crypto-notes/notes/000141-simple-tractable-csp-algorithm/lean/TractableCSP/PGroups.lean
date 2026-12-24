import TractableCSP.Algebras
import TractableCSP.Tables
import TractableCSP.PGroups.Degree

/-!
# Subgroup constraints in p-groups (Section 9)

Each variable ranges over a p-group of order at most 2^d, and each constraint is a subgroup. We are given a table modulo p
whose rows need not be solutions, but whose mistakes cancel. We repair the rows in rounds. A round moves them into a smaller
subgroup and does not change the counts on small sets of variables. After dr rounds, every row is a solution.
-/

noncomputable section
namespace TractableCSP.PGroups
open Finset Classical

variable {V : Type} {P : V → Type} [∀ v, Group (P v)] {d r p j k : ℕ}

/-- Finitely many constraints, each a subgroup that depends only on a scope of at most r variables. -/
structure SubgroupConstraints (r : ℕ) (P : V → Type) [∀ v, Group (P v)] where
  Con : Type
  [finite : Finite Con]
  scope : Con → Finset V
  rel : Con → Subgroup (∀ v, P v)
  scope_le : ∀ c, #(scope c) ≤ r
  depends : ∀ c {x y}, Agree (scope c) x y → x ∈ rel c → y ∈ rel c

attribute [instance] SubgroupConstraints.finite

/-- On all sets of at most k variables, the table is supported on partial solutions. -/
def SubgroupConstraints.CancelIn (I : SubgroupConstraints r P) (ν : Table p P) (k : ℕ) : Prop :=
  ∀ c U, I.scope c ⊆ U → #U ≤ k → ν.Supported U (I.rel c)

/-- The projection G|_C of a subgroup of the product. -/
def projection (G : Subgroup (∀ v, P v)) (C : Finset V) : Subgroup (∀ v : C, P v) :=
  G.map (.pi fun v : C => Pi.evalMonoidHom P v)

/-! ## Making a row satisfy linear equations -/

section
variable {G C : Type} [Group G] {K : Subgroup G} {χ : G → ZMod p}

theorem IsCharacter.one (character : IsCharacter K χ) : χ 1 = 0 := by
  simpa using character 1 K.one_mem 1 K.one_mem

theorem IsCharacter.prod (character : IsCharacter K χ) {l : List G} (mem : ∀ g ∈ l, g ∈ K) : χ l.prod = (l.map χ).sum := by
  induction l with
  | nil => exact character.one
  | cons g l ih =>
    rw [List.forall_mem_cons] at mem
    rw [List.prod_cons, character g mem.1 _ (list_prod_mem mem.2), ih mem.2, List.map_cons, List.sum_cons]

theorem IsCharacter.pow (character : IsCharacter K χ) {g : G} (mem : g ∈ K) (n : ℕ) : χ (g ^ n) = n * χ g := by
  simpa using character.prod (l := List.replicate n g) fun _ h => List.eq_of_mem_replicate h ▸ mem

/-- Multiplies g by the corrections c₁(g) c₂(g) ⋯ cₙ(g). -/
def repair (correction : C → G → G) (l : List C) (g : G) : G := (l.map (correction · g)).prod * g

/-- Any finitely many characters can be made to vanish by corrections that each depend on the value of only one of them. -/
theorem exists_repair [Fact p.Prime] [Finite C] {χ : C → G → ZMod p} (character : ∀ c, IsCharacter K (χ c)) :
    ∃ (h : C → G) (l : List C), ∀ g ∈ K,
      let g' := repair (fun c g => h c ^ (χ c g).val) l g
      g' ∈ K ∧ ∀ c, χ c g' = 0 := by
  have := Fintype.ofFinite C
  -- The vectors of values of the characters form a subspace W. Choose a linear projection π onto it.
  let W : Submodule (ZMod p) (C → ZMod p) :=
    { carrier := {x | ∃ g ∈ K, ∀ c, χ c g = x c}
      zero_mem' := ⟨1, K.one_mem, fun c => (character c).one⟩
      add_mem' := fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ =>
        ⟨g * g', K.mul_mem hg hg', fun c => by simp [character c g hg g' hg', h, h']⟩
      smul_mem' := fun a _ ⟨g, hg, h⟩ => ⟨g ^ a.val, K.pow_mem hg _, fun c => by simp [(character c).pow hg, h]⟩ }
  obtain ⟨π, projects⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  -- The element h c undoes the projection of the unit vector at c.
  choose h mem values using fun c => (-π fun c' => if c = c' then 1 else 0).2
  refine ⟨h, univ.toList, fun g hg => ?_⟩
  have factors : ∀ x ∈ (univ : Finset C).toList.map fun c => h c ^ (χ c g).val, x ∈ K :=
    List.forall_mem_map.2 fun c _ => K.pow_mem (mem c) _
  refine ⟨K.mul_mem (list_prod_mem factors) hg, fun c => ?_⟩
  have fixed : (π (χ · g)).1 c = χ c g := congrArg (·.1 c) (LinearMap.congr_fun projects ⟨(χ · g), g, hg, fun _ => rfl⟩)
  rw [repair, character c _ (list_prod_mem factors) g hg, (character c).prod factors, ← fixed, π.pi_apply_eq_sum_univ]
  simp [(character c).pow (mem _), values]

end

/-! ## A repair keeps the counts -/

variable [Finite V] [∀ v, Finite (P v)] {I : SubgroupConstraints r P} {ν : Table p P}

omit [Finite V] in
/-- **Lemma 9.2,** in dual form: the indicator of a tuple on T has degree at most (2^d - 1)|T|. -/
theorem degree_indicator [Fact p.Prime] (pGroup : ∀ v, IsPGroup p (P v)) (small : ∀ v, Nat.card (P v) ≤ 2 ^ d)
    (T : Finset V) (y : ∀ v, P v) :
    (fun g => if Agree T g y then 1 else 0) ∈ degreeLT p (∀ v, P v) ((2 ^ d - 1) * #T + 1) := by
  have factor (v : V) : (fun g => if g v = y v then 1 else 0) ∈ degreeLT p (∀ v, P v) (2 ^ d - 1 + 1) :=
    degreeLT_mono ((small v).trans (by omega))
      (comp_mem (mem_degreeLT_card (pGroup v) fun a => if a = y v then 1 else 0) (Pi.evalMonoidHom P v))
  convert prod_mem_degreeLT factor T using 1
  ext g
  rw [Finset.prod_apply, prod_boole]
  exact if_congr Iff.rfl rfl rfl

/-- **The expansion (9.1).** Suppose that each correction depends only on the variables of one constraint, and is trivial
where that constraint holds. Then repairing the rows does not change the sum of a function F of low degree, however many
corrections there are. The weight records the corrections that have already been expanded. -/
theorem sum_repair (cancel : I.CancelIn ν k) {correction : I.Con → (∀ v, P v) → ∀ v, P v}
    (depends : ∀ c, DependsOn (correction c) (I.scope c))
    (trivial : ∀ c, ∀ x ∈ I.rel c, correction c x = 1) (l : List I.Con) {s : ℕ} {U : Finset V} (size : #U + r * s ≤ k + r)
    {F : (∀ v, P v) → ZMod p} (degree : F ∈ degreeLT p _ s) (local_F : DependsOn F U)
    (weight : (∀ v, P v) → ZMod p) (local_weight : DependsOn weight U) :
    ∑ i, weight (ν.row i) * F (repair correction l (ν.row i)) = ∑ i, weight (ν.row i) * F (ν.row i) := by
  have := Fintype.ofFinite (∀ v, P v)
  induction l generalizing s U F weight with
  | nil => simp [repair]
  | cons c l ih =>
    obtain _ | s := s
    · simp [mem_degreeLT_zero.1 degree]
    -- On the rows whose first correction is h, that correction contributes the derivative of F in the direction h.
    let weight' (h g : ∀ v, P v) := if correction c g = h then weight g else 0
    have expand (g : ∀ v, P v) : weight g * F (repair correction (c :: l) g) =
        weight g * F (repair correction l g) + ∑ h, weight' h g * diff h F (repair correction l g) := by
      simp [weight', repair, mul_assoc, ← mul_add]
    -- The derivative has a lower degree, which pays for looking at the variables of one more constraint.
    have size' : #(U ∪ I.scope c) + r * s ≤ k + r := by
      have := card_union_le U (I.scope c)
      have := I.scope_le c
      rw [mul_add_one] at size
      omega
    have vanishes (h : ∀ v, P v) : ∑ i, weight' h (ν.row i) * diff h F (repair correction l (ν.row i)) = 0 := by
      obtain _ | s := s
      · simp only [mem_degreeLT_zero.1 (mem_degreeLT_succ.1 degree h), Pi.zero_apply, mul_zero, sum_const_zero]
      have local_diff : DependsOn (diff h F) ↑(U ∪ I.scope c) := fun x y agree => by
        have agree : Agree U x y := .mono agree subset_union_left
        rw [diff_apply, diff_apply, local_F agree, @local_F (h * x) (h * y) fun v hv => congrArg (h v * ·) (agree v hv)]
      have local_weight' : DependsOn (weight' h) ↑(U ∪ I.scope c) := fun x y (agree : Agree (U ∪ I.scope c) x y) => by
        simp only [weight', local_weight (agree.mono subset_union_left), depends c (agree.mono subset_union_right)]
      rw [ih size' (mem_degreeLT_succ.1 degree h) local_diff _ local_weight']
      -- What is left vanishes unless that constraint shows a mistake.
      rw [mul_add_one] at size'
      refine (cancel c (U ∪ I.scope c) subset_union_right (by omega)).sum_eq_zero (fun g => weight' h g * diff h F g)
        (fun x y agree => by simp only [local_diff agree, local_weight' agree]) fun g holds => ?_
      by_cases one : 1 = h
      · simp [← one]
      · simp [weight', trivial c g holds, one]
    simp only [expand]
    rw [sum_add_distrib, sum_comm, sum_eq_zero fun h _ => vanishes h, add_zero, ih size degree local_F _ local_weight]

/-! ## The rounds -/

variable [Fact p.Prime] (pGroup : ∀ v, IsPGroup p (P v)) (small : ∀ v, Nat.card (P v) ≤ 2 ^ d) (arity : 2 ≤ r)
include pGroup

theorem isPGroup_pi : IsPGroup p (∀ v, P v) := by
  have := Fintype.ofFinite V
  choose n order using fun v => IsPGroup.iff_card.1 (pGroup v)
  exact IsPGroup.of_card (n := ∑ v, n v) (by simp only [Nat.card_pi, order, prod_pow_eq_pow_sum])

include small arity

/-- **Lemma 9.3,** one round of repairs. The rows move from G into a subgroup whose projection onto every constraint that
can still fail is smaller, and the counts on j variables do not change. -/
theorem descend {G : Subgroup (∀ v, P v)} (rows : ∀ i, ν.row i ∈ G) (cancel : I.CancelIn ν (j * (2 ^ d * r))) :
    ∃ G' ≤ G, ∃ ν' : Table p P, (∀ i, ν'.row i ∈ G') ∧
      (∀ c, ¬ G ≤ I.rel c → projection G' (I.scope c) ≠ projection G (I.scope c)) ∧
      ∀ T y, #T ≤ j → ν'.count T y = ν.count T y := by
  -- Select a linear equation χ c = 0 that follows from each constraint, and make every row satisfy them all.
  choose χ character cosets nonzero using fun c => exists_character (isPGroup_pi pGroup) G (I.rel c)
  have depends (c) : DependsOn (χ c) (I.scope c) := fun x y agree => by
    simpa using cosets c y (y⁻¹ * x) (I.depends c (fun v hv => by simp [agree v hv]) (one_mem _))
  obtain ⟨h, l, repaired⟩ := exists_repair character
  let G' : Subgroup (∀ v, P v) :=
    { carrier := {g | g ∈ G ∧ ∀ c, χ c g = 0}
      one_mem' := ⟨G.one_mem, fun c => (character c).one⟩
      mul_mem' := fun hx hy => ⟨G.mul_mem hx.1 hy.1, fun c => by rw [character c _ hx.1 _ hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun hx => ⟨G.inv_mem hx.1, fun c => by
        simpa [(character c).one, hx.2 c] using (character c _ (G.inv_mem hx.1) _ hx.1).symm⟩ }
  refine ⟨G', fun _ mem => mem.1, ν.map (repair (fun c g => h c ^ (χ c g).val) l), fun i => repaired _ (rows i), ?_, ?_⟩
  · intro c fails same
    obtain ⟨g, hg, violates⟩ := nonzero c fails
    obtain ⟨g', hg', agree⟩ := same.ge ⟨g, hg, rfl⟩
    exact violates ((depends c (y := g') fun v hv => (congrFun agree ⟨v, hv⟩).symm).trans (hg'.2 c))
  · intro T y size
    have level : #T + r * ((2 ^ d - 1) * #T + 1) ≤ j * (2 ^ d * r) + r := calc
      _ ≤ j * r + r * ((2 ^ d - 1) * j + 1) := by
        gcongr
        exact size.trans (Nat.le_mul_of_pos_right j (by omega))
      _ = j * ((2 ^ d - 1 + 1) * r) + r := by ring
      _ = _ := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    have := sum_repair cancel (correction := fun c g => h c ^ (χ c g).val) (fun c x y agree => by simp [depends c agree])
      (fun c x holds => by simp [show χ c x = 0 by simpa [(character c).one] using cosets c 1 x holds]) l level
      (degree_indicator pGroup small T y) (fun _ _ agree => if_congr (Agree.congr_left agree) rfl rfl) (fun _ => 1)
      fun _ _ _ => rfl
    simp only [one_mul] at this
    exact this

/-- If the projection of G onto every constraint that can still fail has at most 2^n elements, then n rounds suffice. -/
theorem descend_repeatedly (n : ℕ) {G : Subgroup (∀ v, P v)} (rows : ∀ i, ν.row i ∈ G)
    (order : ∀ c, ¬ G ≤ I.rel c → Nat.card (projection G (I.scope c)) ≤ 2 ^ n)
    (cancel : I.CancelIn ν (r * (2 ^ d * r) ^ n)) {T : Finset V} (size : #T ≤ r) :
    ν.Supported T {g | ∀ c, g ∈ I.rel c} := by
  induction n generalizing G ν with
  | zero =>
    -- Every row is a solution.
    have solves (c : I.Con) : G ≤ I.rel c := by
      by_contra fails
      have single := Finite.card_le_one_iff_subsingleton.1 (order c fails)
      exact fails fun g hg => I.depends c (fun v hv =>
        congrArg (·.1 ⟨v, hv⟩) (single.elim 1 ⟨_, g, hg, rfl⟩)) (one_mem _)
    intro y nonzero
    obtain ⟨i, -, counted⟩ := exists_ne_zero_of_sum_ne_zero nonzero
    exact ⟨ν.row i, fun c => solves c (rows i), by simpa using counted⟩
  | succ n ih =>
    have positive : 0 < 2 ^ d * r := Nat.mul_pos (Nat.two_pow_pos d) (by omega)
    have large : r ≤ r * (2 ^ d * r) ^ n := Nat.le_mul_of_pos_right r (pow_pos positive n)
    rw [pow_succ, ← mul_assoc] at cancel
    obtain ⟨G', sub, ν', rows', smaller, same⟩ := descend pGroup small arity rows cancel
    -- A proper subgroup has at most half of the elements.
    have order' (c : I.Con) (fails : ¬ G' ≤ I.rel c) : Nat.card (projection G' (I.scope c)) ≤ 2 ^ n := by
      have fails : ¬ G ≤ I.rel c := mt sub.trans fails
      have sub : projection G' (I.scope c) ≤ projection G (I.scope c) := Subgroup.map_mono sub
      have lt := not_le.1 (mt (Subgroup.eq_of_le_of_card_ge sub) (smaller c fails))
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub (Subgroup.card_dvd_of_le sub) dvd_rfl)
      have := order c fails
      omega
    have cancel' : I.CancelIn ν' (r * (2 ^ d * r) ^ n) := fun c U scope size y nonzero =>
      cancel c U scope (size.trans (Nat.le_mul_of_pos_right _ positive)) y (same U y size ▸ nonzero)
    exact fun y nonzero => ih rows' order' cancel' y (same T y (size.trans large) ▸ nonzero)

/-- **Proposition 9.1.** If the mistakes of a table cancel at the level K, then every tuple on at most r variables that has
a nonzero count extends to a solution. -/
theorem extends_to_solution (cancel : I.CancelIn ν (groupLevel d r)) {T : Finset V} (size : #T ≤ r) {y : ∀ v, P v}
    (nonzero : ν.count T y ≠ 0) : ∃ g, (∀ c, g ∈ I.rel c) ∧ Agree T g y := by
  refine descend_repeatedly pGroup small arity (d * r) (G := ⊤) (fun _ => Subgroup.mem_top _) (fun c _ => ?_) cancel size
    y nonzero
  calc _ ≤ Nat.card (∀ v : I.scope c, P v) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ ≤ ∏ _v : I.scope c, 2 ^ d := Nat.card_pi.trans_le (prod_le_prod fun v _ => small v)
    _ = (2 ^ d) ^ #(I.scope c) := by simp
    _ ≤ 2 ^ (d * r) := pow_mul 2 d r ▸ Nat.pow_le_pow_right (Nat.two_pow_pos d) (I.scope_le c)

end TractableCSP.PGroups
