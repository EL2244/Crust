import TractableCSP.Main
import TractableCSP.LichterPago.Tseitin
import TractableCSP.RankLogic.PolynomialTime

/-!
# The definitions on familiar problems

Both sides of the dichotomy are inhabited: 2-SAT and linear equations modulo 2 are tractable, and one-in-three SAT is not.
The algorithm can err if the level or the primes are too small, or if the language is not tractable.
The file ends with the other usual form of these problems, as the search for a homomorphism between finite structures.
-/

namespace TractableCSP
open Finset Complexity

/-- For constraints on three bits, the bound on the level is about 13 million. -/
theorem levelBound_bits : levelBound 2 3 = 13152256 := by norm_num [levelBound]

/-- The clauses x ∨ y, x ∨ ¬y and ¬x ∨ ¬y. -/
@[reducible] def twoSAT : ConstraintLanguage Bool :=
  ⟨3, fun _ => 2, fun i => {t | t 0 = decide (i < 2) ∨ t 1 = decide (i < 1)}⟩

/-- The majority is a Taylor polymorphism of 2-SAT. -/
theorem twoSAT_tractable : Tractable twoSAT :=
  ⟨3, fun x => if x 0 = x 1 then x 0 else x 2, by unfold IsPolymorphism; decide +kernel, by unfold IsTaylor; decide⟩

/-- The equations x + y + z = 0 and x + y + z = 1 modulo 2. -/
@[reducible] def linearEquations : ConstraintLanguage (ZMod 2) := ⟨2, fun _ => 3, fun i => {t | t 0 + t 1 + t 2 = i.1}⟩

/-- They have the Taylor polymorphism x - y + z. -/
theorem linearEquations_tractable : Tractable linearEquations := by
  refine ⟨3, fun x => x 0 - x 1 + x 2, fun i t solves => ?_, by unfold IsTaylor; decide⟩
  simp only [Set.mem_ofPred_eq] at solves ⊢
  linear_combination solves 0 - solves 1 + solves 2

/-- Exactly one of three bits is true. -/
@[reducible] def oneInThree : ConstraintLanguage Bool :=
  ⟨1, fun _ => 3, fun _ => {t | (t 0).toNat + (t 1).toNat + (t 2).toNat = 1}⟩

/-- One-in-three SAT is not tractable, because each of its polymorphisms is a projection. -/
theorem oneInThree_not_tractable : ¬ Tractable oneInThree := by
  rintro ⟨ℓ, f, polymorphism, -, identities⟩
  -- Whenever the positions are split into three sets, exactly one of the sets wins.
  let wins (S : Finset (Fin ℓ)) := (f fun j => j ∈ S).toNat
  have split (S T) (disjoint : ∀ j ∈ S, j ∉ T) : wins S + wins T + wins (S ∪ T)ᶜ = 1 :=
    polymorphism 0 (fun j => ![j ∈ S, j ∈ T, j ∈ (S ∪ T)ᶜ]) fun j => by
      by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp_all
  have nobody : wins ∅ = 0 := by have := split ∅ ∅ (by simp); omega
  have complement (S) : wins S + wins Sᶜ = 1 := by simpa [nobody] using split S ∅
  have additive (S) : wins S = ∑ j ∈ S, wins {j} := by
    induction S using Finset.induction_on with
    | empty => exact nobody
    | insert j S new ih =>
      have := split {j} S (by simpa using new)
      have := complement ({j} ∪ S)
      rw [sum_insert new, insert_eq]
      omega
  -- So one position i wins alone, and the identity for i fails.
  obtain ⟨i, -, alone⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := fun j => wins {j}) <| by
    have := complement ∅
    rw [compl_empty, additive univ] at this
    omega
  have decides (S) (mem : i ∈ S) : wins S ≠ 0 := fun zero => alone (sum_eq_zero_iff.1 (additive S ▸ zero) i mem)
  obtain ⟨left, right, hl, hr, identity⟩ := identities i
  have same : wins {j | left j} = wins {j | right j} := by simpa [wins] using congrArg Bool.toNat (identity true false)
  have := decides {j | left j} (by simpa using hl)
  have := decides ({j | right j} : Finset (Fin ℓ))ᶜ (by simpa using hr)
  have := complement {j | right j}
  omega

theorem twoSAT_in_P : language (CSP twoSAT) ∈ P := (dichotomy Bool twoSAT).1 twoSAT_tractable

theorem oneInThree_np_complete : CompleteFor NP (CSP oneInThree) := (dichotomy Bool oneInThree).2 oneInThree_not_tractable

/-- Some lower bound on the level is necessary: at level 1 the algorithm accepts all four clauses on two variables. -/
theorem level_one_fails : ∃ I : Instance twoSAT (Fin 2), Accepts 1 2 I ∧ ¬ HasSolution I := by
  let I : Instance twoSAT (Fin 2) := [⟨0, ![0, 1]⟩, ⟨1, ![0, 1]⟩, ⟨1, ![1, 0]⟩, ⟨2, ![0, 1]⟩]
  have blind : partialSolutions 1 I = partialSolutions 1 ([] : Instance twoSAT (Fin 2)) := by
    have wide : ∀ c ∈ I, ∀ v, ∃ j, c.2 j = v := by simp only [I, List.forall_mem_cons]; simp +decide
    refine Set.ext fun y => and_congr_right fun size => iff_of_true (fun c mem t values => ?_) (by simp)
    have both : vars y = univ := eq_univ_of_forall fun v => by obtain ⟨j, rfl⟩ := wide c mem v; simp [values j]
    simp [both] at size
  refine ⟨I, ?_, fun ⟨s, solves⟩ => by cases h₀ : s 0 <;> cases h₁ : s 1 <;> simp [I, h₀, h₁] at solves⟩
  rw [Accepts, blind]
  exact HasSolution.accepts ⟨fun _ => true, by simp⟩ 1 2

/-! ## The hypotheses of Theorem 1.2 are needed -/

section
open LichterPago

/-- All the linear equations modulo p in three unknowns. -/
@[reducible] noncomputable def allEquations (p : ℕ) [NeZero p] : ConstraintLanguage (ZMod p) :=
  ⟨Fintype.card (Equation p), fun _ => 3, fun i => {x | Holds ((Fintype.equivFin _).symm i) x}⟩

theorem allEquations_tractable (p : ℕ) [NeZero p] : Tractable (allEquations p) := by
  refine ⟨3, fun x => x 0 - x 1 + x 2, fun i t solves => ?_, by decide, fun i => ?_⟩
  · simp only [Holds, Set.mem_ofPred_eq, Fin.sum_univ_three] at solves ⊢
    linear_combination solves 0 - solves 1 + solves 2
  · fin_cases i
    · exact ⟨![true, true, false], ![false, true, true], rfl, rfl, by simp⟩
    · exact ⟨![false, true, true], fun _ => false, rfl, rfl, by simp⟩
    · exact ⟨![false, true, true], ![true, true, false], rfl, rfl, by simp⟩

/-- **The primes must reach the size of the domain.** With the primes below p, the algorithm accepts an unsolvable system
modulo p at every level. -/
theorem smaller_primes_fail {p d : ℕ} [Fact p.Prime] (below : d < p) (k : ℕ) :
    ∃ (n : ℕ) (I : Instance (allEquations p) (Fin n)), Accepts k d I ∧ ¬ HasSolution I := by
  obtain ⟨n, X, unsolvable, L, denominator, numerator, solves⟩ := exists_deceptive_system p (2 * k)
  let I : Instance (allEquations p) (Fin n) := X.map fun e => ⟨Fintype.equivFin _ e.1, e.2⟩
  have holds (s : Fin n → ZMod p) (U : Finset (Fin n)) :
      (∀ c ∈ I, (∀ j, c.2 j ∈ U) → (fun j => s (c.2 j)) ∈ (allEquations p).rel c.1) ↔
        ∀ e ∈ X, (∀ j, e.2 j ∈ U) → Holds e.1 fun j => s (e.2 j) := by
    simp only [I, List.forall_mem_map, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  refine ⟨n, I, accepts_iff_exists_family.2 ⟨{y ∈ L.support | #(vars y) ≤ k}, fun y mem => ⟨mem.2, ?_⟩, ?_, ?_⟩,
    fun ⟨s, solution⟩ => unsolvable ⟨s, fun e mem => (holds s univ).1 (fun c hc _ => solution c hc) e mem (by simp)⟩⟩
  · exact (L.support_subset (I := I) (fun U size i => (holds _ U).2 (solves U size i)) mem.1).2
  · have : Nonempty L.Row := Fintype.card_pos_iff.1 (Nat.pos_of_dvd_of_pos denominator (pow_pos (Fact.out : p.Prime).pos n))
    exact ⟨fun _ => none, ⟨by simp [vars], Classical.arbitrary _, by simp [Contains]⟩, by simp [vars]⟩
  · intro z ⟨mem, size⟩ q prime small
    have : NeZero q := ⟨prime.ne_zero⟩
    refine L.extendable_of_isUnit size (isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (numerator z mem)) ?_)
    simpa using ((ZMod.isUnit_iff_coprime p q).2 ((Nat.coprime_primes Fact.out prime).2 (by omega))).pow n

/-- Two bits stand for a value modulo 3. -/
def ofBits (b : Fin 2 → Bool) : ZMod 3 := if b 0 then 1 else if b 1 then 2 else 0

theorem exists_bits : ∀ a, ∃ b, ofBits b = a := by decide

/-- The equations modulo 3, as relations on six bits. -/
@[reducible] noncomputable def equationsOnBits : ConstraintLanguage Bool :=
  ⟨(allEquations 3).size, fun _ => 3 * 2,
    fun i => {t | (fun j : Fin 3 => ofBits fun b => t (finProdFinEquiv (j, b))) ∈ (allEquations 3).rel i}⟩

/-- **The Taylor polymorphism is needed.** On this language over two values, the algorithm errs at every level. -/
theorem taylor_is_needed (k : ℕ) :
    ∃ (n : ℕ) (I : Instance equationsOnBits (Fin n × Fin 2)), Accepts k 2 I ∧ ¬ HasSolution I := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨n, I, accepts, unsolvable⟩ := smaller_primes_fail (p := 3) (d := 2) (by decide) k
  obtain ⟨Z, stable, solves⟩ := accepts.exists_stable le_rfl
  choose bits read using exists_bits
  refine ⟨n, I.map fun c => ⟨c.1, fun j : Fin (3 * 2) => (c.2 (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2)⟩,
    (Stable.image le_rfl (fun _ : Unit => stable) Prod.fst fun u x => bits (x ()) u.2).accepts ?_,
    fun ⟨s, solution⟩ => unsolvable ⟨fun v => ofBits fun b => s (v, b), fun c mem => ?_⟩⟩
  · rintro T _ ⟨z, mem, rfl⟩
    refine List.forall_mem_map.2 fun c hc inside => ?_
    have := solves _ _ (mem ()) c hc fun j => by simpa using .inl (by simpa using inside (finProdFinEquiv (j, 0)))
    refine (congrArg (· ∈ (allEquations 3).rel c.1) (funext fun j => (read _).symm.trans (congrArg ofBits ?_))).mp this
    exact funext fun b => congrArg (fun x : Fin 3 × Fin 2 => bits (z () (c.2 x.1)) x.2) (Equiv.symm_apply_apply _ (j, b)).symm
  · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using solution _ (List.mem_map_of_mem mem)

theorem equationsOnBits_not_tractable : ¬ Tractable equationsOnBits := fun tractable =>
  let ⟨k, correct⟩ := main_theorem 2 6 le_rfl (by decide)
  let ⟨_, I, accepts, unsolvable⟩ := taylor_is_needed k
  unsolvable ((correct k le_rfl Bool _ ⟨by simp, fun _ => le_rfl, tractable⟩ _ I).1 accepts)

/-! ## A prime sees its own powers -/

open PGroups Multiplicative in
/-- **Section 2.4.** At some level, and with no deletions, the equations modulo p refute every unsolvable system modulo a
power of p. An extra variable that is fixed to 1 turns the equations into subgroup constraints. -/
theorem prime_solves_its_powers (p m : ℕ) [Fact p.Prime] : ∃ k, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (I : Instance (allEquations (p ^ m)) V), Extendable (ZMod p) k (partialSolutions k I) (fun _ => none) → HasSolution I := by
  classical
  refine ⟨groupLevel (p ^ m) 4, fun V _ _ I extendable => ?_⟩
  obtain ⟨n, row, total, cancel⟩ := (extendable_iff_table (by simp [vars])).1 extendable
  let ν : Table p fun _ : V => ZMod (p ^ m) := ⟨Fin n, row, by simpa using total⟩
  let extend (s : V → ZMod (p ^ m)) (v : Option V) := ofAdd (v.elim 1 s)
  let equation (c : Constraint (allEquations (p ^ m)) V) : Equation (p ^ m) := (Fintype.equivFin _).symm c.1
  let J : SubgroupConstraints 4 fun _ : Option V => Multiplicative (ZMod (p ^ m)) :=
    { Con := {c // c ∈ I}
      scope c := insert none (univ.image fun j : Fin 3 => some (c.1.2 j))
      rel c :=
        { carrier := {g | ∑ j : Fin 3, (equation c.1).1 j * (g (some (c.1.2 j))).toAdd = (equation c.1).2 * (g none).toAdd}
          one_mem' := by simp
          mul_mem' := fun hx hy => by simp_all [mul_add, sum_add_distrib]
          inv_mem' := fun hx => by simp_all }
      scope_le c := (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
      depends c x y agree := by
        have (j : Fin 3) := agree (some (c.1.2 j)) (by simp)
        simp [this, agree none (by simp)] }
  have cancels : J.CancelIn (ν.map extend) (groupLevel (p ^ m) 4) := fun c U scope size => by
    have supported : ν.Supported U.eraseNone {s | (fun j => s (c.1.2 j)) ∈ (allEquations (p ^ m)).rel c.1.1} := by
      refine fun s nonzero => ⟨s, by_contra fun violates => nonzero ?_, .rfl⟩
      refine Eq.trans (sum_congr rfl fun i _ => if_congr contains_tupleOn.symm rfl rfl) (cancel (tupleOn U.eraseNone s)
        (by simpa using (card_eraseNone_le U).trans size) (.inl fun mem => violates (mem.2 c.1 c.2 _ fun j => ite_eq_left ?_)))
      exact mem_eraseNone.2 (scope (by simp [J]))
    refine (supported.map fun x y agree v hv => ?_).mono (Set.image_subset_iff.2 fun s holds => ?_)
    · cases v with
      | none => rfl
      | some v => exact congrArg ofAdd (agree v (mem_eraseNone.2 hv))
    · exact holds.trans (mul_one _).symm
  obtain ⟨g, solves, fixed⟩ := extends_to_solution (fun _ => .of_card (n := m) (by simp))
    (fun _ => by simpa using Nat.lt_two_pow_self.le) (by decide) cancels (T := {none}) (y := fun _ => ofAdd 1) (by simp)
    (((sum_congr rfl fun _ _ => ite_eq_left (by simp [Table.map, Agree, extend])).trans
      (by simpa using (ν.map extend).total)).trans_ne one_ne_zero)
  exact ⟨fun v => (g (some v)).toAdd, fun c mem => (solves ⟨c, mem⟩).trans (by simp [fixed none (by simp), equation])⟩

end

/-! ## Theorem 5.2 has instances -/

section
variable {ℓ d r : ℕ} {V : Type} {A : V → Type}

/-- A table with one row. -/
def Table.single (p : ℕ) (s : ∀ v, A v) : Table p A := ⟨Unit, fun _ => s, by simp⟩

/-- The converse of Theorem 5.2: a solution is a stable family at every level. -/
theorem Multisorted.Solvable.exists_stableFor [∀ v, Alg ℓ (A v)] {I : Multisorted r A} (solvable : I.Solvable)
    (two_le : 2 ≤ d) (k : ℕ) : ∃ Z, StableFor d k I Z := by
  obtain ⟨s, solves⟩ := solvable
  have supported (p U) : (Table.single p s).Supported U {s} := fun y nonzero =>
    ⟨s, rfl, by_contra fun other => nonzero (by simp [Table.count, Table.single, other])⟩
  exact ⟨fun _ => {s}, ⟨two_le, ⟨s, rfl⟩, fun _ => subset_rfl,
    fun T z same p _ _ => ⟨.single p s, same ▸ supported p T, fun U _ => supported p U⟩⟩, fun c _ same => same ▸ solves c⟩

/-- Two values with the majority. -/
@[reducible] def majorityAlgebra : Alg 3 Bool := ⟨fun x => if x 0 = x 1 then x 0 else x 2, by simp⟩

attribute [local instance] majorityAlgebra

/-- Neighbors on a cycle of n + 1 variables have different values. -/
def cycle (n : ℕ) : Multisorted 2 fun _ : Fin (n + 1) => Bool where
  Con := Fin (n + 1)
  scope c := {c, c + 1}
  rel c := {x | x c ≠ x (c + 1)}
  scope_le _ := card_le_two
  depends c x y agree := by simp [agree c (by simp), agree (c + 1) (by simp)]
  closed c x differ := by
    have checked : ∀ a b : Fin 3 → Bool, (∀ i, a i ≠ b i) → w a ≠ w b := by decide
    exact checked (fun i => x i c) (fun i => x i (c + 1)) differ

/-- A cycle of length 4 has a stable family at the level of Theorem 5.2, and a triangle has none. -/
theorem cycle_stable : TaylorAlg Bool ∧ (∃ Z, StableFor 2 (levelFor 3 2 2) (cycle 3) Z) ∧
    ¬ ∃ Z, StableFor 2 (levelFor 3 2 2) (cycle 2) Z := by
  have taylor : TaylorAlg Bool := by unfold TaylorAlg IsTaylor; decide
  have even : ∃ x : Fin 4 → Bool, ∀ c, x c ≠ x (c + 1) := by decide
  have odd : ¬ ∃ x : Fin 3 → Bool, ∀ c, x c ≠ x (c + 1) := by decide
  exact ⟨taylor, Multisorted.Solvable.exists_stableFor (I := cycle 3) even le_rfl _,
    fun ⟨_, family⟩ => odd (multisorted_theorem (I := cycle 2) le_rfl (fun _ => taylor) (by simp) family)⟩

end

/-! ## Solutions are homomorphisms -/

variable {D V : Type} {Γ : ConstraintLanguage D}

/-- The domain with the relations of the language, as a first-order structure. -/
abbrev ConstraintLanguage.template (Γ : ConstraintLanguage D) : Γ.vocabulary.Structure D where
  RelMap | .mk i, t => t ∈ Γ.rel i

/-- An instance has a solution if and only if its structure has a homomorphism to that of the language. -/
theorem hasSolution_iff_hom (I : Instance Γ V) :
    HasSolution I ↔ Nonempty (@FirstOrder.Language.Hom _ V D (structureOf I) Γ.template) :=
  let _ := structureOf I
  let _ := Γ.template
  ⟨fun ⟨s, solves⟩ => ⟨s, nofun, fun | .mk i, x => solves ⟨i, x⟩⟩, fun ⟨s⟩ => ⟨s, fun c => s.map_rel (.mk c.1) c.2⟩⟩

/-- Every finite structure is that of an instance. So Corollary 11.2 speaks of all finite structures. -/
theorem structureOf_surjective [Finite V] : Function.Surjective (structureOf : Instance Γ V → _) := by
  classical
  intro M
  have := Fintype.ofFinite V
  refine ⟨Finset.toList {c | M.RelMap (.mk c.1) c.2}, ?_⟩
  ext _ ⟨i⟩
  exact mem_toList.trans (mem_filter_univ _)

/-- **The logic defines nothing outside P.** -/
theorem Formula.polyDecidable (φ : Formula Γ.vocabulary Empty) :
    PolyDecidable {I : Input Γ | φ.Holds (structureOf I.2) Empty.elim} := by
  refine PDec.polyDecidable (φ.pdec (n := Sigma.fst) (by polytime) ?_ nofun)
  rintro _ ⟨i⟩
  show PDec _ fun x : Σ I : Input Γ, Fin (Γ.arity i) → Fin I.1 => (⟨i, x.2⟩ : Constraint Γ _) ∈ x.1.2
  polytime

end TractableCSP
