import WorstCaseEquivalence.Background.Actions
import WorstCaseEquivalence.Background.PolyTime
import Shared.Complexity.Machines.Time
import Shared.Complexity.PermGroups.Rules
import Shared.LinearAlgebra.Growth

/-!
# Matching two features with Babai's algorithm

A feature is a string on `n²` positions, so Babai's algorithm decides whether a group maps one feature to another. The set of all
elements that do so is then found by asking again with some coordinates marked. Here and later, `sending 𝒞 x y` is the set of the
`g ∈ 𝒞` with `g • x = y`. This is the only place where Babai's theorem is used.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv PermGroups Pointwise

section Strings
variable {n : ℕ}

/-- The action of a permutation on pairs of coordinates. -/
def onPairs : Perm (Fin n) →* Perm (Fin (n * n)) :=
  finProdFinEquiv.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ (Fin n × Fin n))

theorem onPairs_apply (g : Perm (Fin n)) (i j : Fin n) : onPairs g (finProdFinEquiv (i, j)) = finProdFinEquiv (g i, g j) := by
  simp [onPairs, -finProdFinEquiv_symm_apply]

/-- The entry of a feature at the position with the number `p`. -/
def Feature.letter (x : Feature n) (p : Fin (n * n)) : Tree := x.entry (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- `y` as a string over a small alphabet: a letter is replaced by the first position at which `x` has it. -/
def Feature.spell (x y : Feature n) (p : Fin (n * n)) : Fin (n * n) :=
  ((allOf (Fin (n * n))).find? fun p' => x.letter p' = y.letter p).getD p

theorem Feature.spell_eq_iff {x y : Feature n} {p p' : Fin (n * n)} (occurs : ∃ r, x.letter r = y.letter p) :
    x.spell y p = x.spell x p' ↔ y.letter p = x.letter p' := by
  have found {t : Tree} (h : ∃ r, x.letter r = t) : ∃ r, (allOf _).find? (x.letter · = t) = some r ∧ x.letter r = t := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (xs := allOf _) (p := (x.letter · = t)).2 (by simpa using h))
    exact ⟨r, hr, by simpa using List.find?_some hr⟩
  obtain ⟨r, hr, eq⟩ := found occurs
  obtain ⟨r', hr', eq'⟩ := found ⟨p', rfl⟩
  rw [spell, spell, hr, hr', Option.getD_some, Option.getD_some]
  exact ⟨fun h => by rw [← eq, h, eq'], fun h => Option.some.inj (by rw [← hr, h, hr'])⟩

/-- The instance of string isomorphism that asks for the elements of `G` that map `x` to `y`. -/
def asStrings (G : Subgroup (Perm (Fin n))) (x y : Feature n) : TwoStrings :=
  ⟨n * n, (sorted (generators (G : Set (Perm (Fin n))))).map fun g => onPairs g, fun p => x.spell x p, fun p => x.spell y p⟩

theorem isomorphic_asStrings (G : Subgroup (Perm (Fin n))) {x y : Feature n} (occurs : ∀ p, ∃ r, x.letter r = y.letter p) :
    (asStrings G x y).Isomorphic ↔ ∃ g ∈ G, g • x = y := by
  have group : Subgroup.closure {s | s ∈ (sorted (generators (G : Set (Perm (Fin n))))).map fun g => onPairs g} =
      G.map onPairs := by
    conv_rhs => rw [← G.closure_eq, ← closure_generators, MonoidHom.map_closure]
    congr 1
    ext s
    simp
  have strings (g : Perm (Fin n)) : (∀ p, x.spell y (onPairs g p) = x.spell x p) ↔ g • x = y := by
    rw [Feature.smul_eq_iff, finProdFinEquiv.surjective.forall, Prod.forall]
    simp only [Feature.spell_eq_iff (occurs _), onPairs_apply, Feature.letter, symm_apply_apply]
  show (∃ π ∈ Subgroup.closure (G := Perm (Fin (n * n))) _, ∀ p, x.spell y (π p) = x.spell x p) ↔ _
  erw [group]
  simp only [Subgroup.mem_map, exists_exists_and_eq_and, strings]

theorem Feature.occurs_of_smul_eq {g : Perm (Fin n)} {x y : Feature n} (eq : g • x = y) (p : Fin (n * n)) :
    ∃ r, x.letter r = y.letter p := by
  refine ⟨finProdFinEquiv (g⁻¹ (finProdFinEquiv.symm p).1, g⁻¹ (finProdFinEquiv.symm p).2), ?_⟩
  simp only [← eq, Feature.letter, symm_apply_apply]
  rfl

/-- Each pair `p ∈ S` leaves a mark of its own on the coordinate `side p`. -/
def Feature.marked (x : Feature n) (S : Finset (Fin n × Fin n)) (side : Fin n × Fin n → Fin n) : Feature n :=
  .of fun i j => (x.entry i j, S.filter fun p => side p = i)

theorem Feature.smul_marked_iff {g : Perm (Fin n)} {x y : Feature n} {S : Finset (Fin n × Fin n)} :
    g • x.marked S (·.1) = y.marked S (·.2) ↔ g • x = y ∧ ∀ p ∈ S, g p.1 = p.2 := by
  rw [marked, marked, smul_of_eq_iff, smul_eq_iff]
  refine ⟨fun h => ⟨fun i j => congrArg Prod.fst (h i j), fun p hp => ?_⟩,
    fun h i j => Prod.ext (h.1 i j) (Finset.filter_congr fun p hp => by rw [← h.2 p hp, g.injective.eq_iff])⟩
  exact (Finset.mem_filter.1 ((Prod.mk.inj (h p.1 p.1)).2.ge (Finset.mem_filter.2 ⟨hp, rfl⟩))).2.symm

end Strings

variable {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem ptime_featureEntry {x : ∀ a, Feature (n a)} (hx : PTime e x) : PTime e fun a => (x a).entry := hx

@[ptime] theorem ptime_smul_feature {g : ∀ a, Perm (Fin (n a))} {x : ∀ a, Feature (n a)} (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => g a • x a :=
  have points := hg.equivCoe.listed
  .congr (f := fun a => Feature.mk fun i j => (x a).entry ((g a)⁻¹ i) ((g a)⁻¹ j)) (by polytime) fun _ => rfl

theorem ptime_onPairs {g : ∀ a, Perm (Fin (n a))} (hn : PTime e n) (hg : PTime e g) : PTime e fun a => onPairs (g a) :=
  .equiv <| .congr (f := fun a p => finProdFinEquiv (g a (finProdFinEquiv.symm p).1, g a (finProdFinEquiv.symm p).2))
    (by polytime) fun _ => rfl

@[ptime] theorem ptime_featureOf {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, Fin (n a) → Fin (n a) → β a} (hf : PTime e f) :
    PTime e fun a => Feature.of (f a) :=
  PTime.lam (f := fun a i j => enc (f a i j)) hf.listed (.lam (hf.listed.pull _ ptree_ext) hf.unlam.unlam)

/-- A set with at most one permutation is read off value by value. -/
private theorem ptime_of_subsingleton {𝒞 : ∀ a, Set (Perm (Fin (n a)))} (hn : PTime e n) (single : ∀ a, (𝒞 a).Subsingleton)
    (nonempty : PDec e fun a => (𝒞 a).Nonempty)
    (value : PDec (ext e fun a => Fin (n a) × Fin (n a)) fun p => ∃ g ∈ 𝒞 p.1, g p.2.1 = p.2.2) : PTime e 𝒞 := by
  refine nonempty.branch ?_ (PTime.congr (.emptyCoset (.fin hn.restrict)) fun a => Set.not_nonempty_iff_eq_empty.1 a.2)
  choose g mem using fun a : {a // (𝒞 a).Nonempty} => a.2
  have eq (a : {a // (𝒞 a).Nonempty}) := (single a).eq_singleton_of_mem (mem a)
  refine PTime.congr (.singletonCoset (.equiv (.lam (.fin hn.restrict) ?_))) eq
  exact .of_unique (p := fun (x : Σ a : {a // (𝒞 a).Nonempty}, Fin (n a)) j => ∃ g ∈ 𝒞 x.1.1, g x.2 = j) (by ptime)
    value⟪fun x => ⟨x.1.1.1, x.1.2, x.2⟩⟫ fun x j => by simp [eq, eq_comm]

/-- **From decision to search.** A coset can be computed if one can decide whether it has an element with prescribed values. Its
canonical generators are found by granting wishes of the form "`i` is sent to `j`", one after the other, as long as that is
possible. -/
theorem ptime_coset_of_pdec {𝒞 : ∀ a, Set (Perm (Fin (n a)))} (hn : PTime e n) (coset : ∀ a, IsCoset (𝒞 a))
    (test : PDec (ext e fun a => Finset (Fin (n a) × Fin (n a))) fun S => ∃ g ∈ 𝒞 S.1, ∀ p ∈ S.2, g p.1 = p.2) : PTime e 𝒞 := by
  classical
  let granted a (l : List (Fin (n a) × Fin (n a))) : Finset (Fin (n a) × Fin (n a)) :=
    l.foldl (fun S p => if ∃ g ∈ 𝒞 a, ∀ r ∈ insert p S, g r.1 = r.2 then insert p S else S) ∅
  have left a l : l.foldl grant (𝒞 a) = {g | g ∈ 𝒞 a ∧ ∀ p ∈ granted a l, g p.1 = p.2} := by
    induction l using List.reverseRecOn with
    | nil => simp [granted]
    | append_singleton l p ih =>
      have one : sending {g | g ∈ 𝒞 a ∧ ∀ r ∈ granted a l, g r.1 = r.2} p.1 p.2 =
          {g | g ∈ 𝒞 a ∧ ∀ r ∈ insert p (granted a l), g r.1 = r.2} := Set.ext fun g =>
        ⟨fun h => ⟨h.1.1, Finset.forall_mem_insert .. |>.2 ⟨h.2, h.1.2⟩⟩,
          fun h => ⟨⟨h.1, fun r hr => h.2 r (Finset.mem_insert_of_mem hr)⟩, h.2 p (Finset.mem_insert_self ..)⟩⟩
      rw [show granted a (l ++ [p]) = _ from List.foldl_append, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, grant, one]
      by_cases possible : ∃ g ∈ 𝒞 a, ∀ r ∈ insert p (granted a l), g r.1 = r.2
      · rw [ite_eq_left possible, ite_eq_left (by exact possible)]
      · rw [ite_eq_right possible, ite_eq_right (by exact possible)]
  have hgranted : PTime (ext e fun a => List (Fin (n a) × Fin (n a))) fun l => granted l.1 l.2 :=
    PTime.foldl (by ptime) PTime.var (by ptime) <|
      .ite test⟪fun x => ⟨x.1.1.1, insert x.2 x.1.2⟩⟫ (by ptime) (by ptime)
  clear_value granted
  have last : PTime (sub (ext e fun a => List (Fin (n a) × Fin (n a))) fun l => ∀ p, p ∈ l.2)
      fun l => l.1.2.foldl grant (𝒞 l.1.1) := by
    refine ptime_of_subsingleton (by ptime) (fun l => foldl_grant_subsingleton l.2) ?_ ?_
    · simp only [left]
      exact test⟪fun l => ⟨l.1.1, granted l.1.1 l.1.2⟩⟫
    · refine PDec.congr test⟪fun x => ⟨x.1.1.1, insert x.2 (granted x.1.1.1 x.1.1.2)⟩⟫ fun x => exists_congr fun g => ?_
      rw [left, Finset.forall_mem_insert]
      exact and_assoc.trans (and_congr_right' and_comm)
  let lists a : Finset (List (Fin (n a) × Fin (n a))) := insert (allOf (Fin (n a) × Fin (n a)))
    ((Finset.range ((allOf (Fin (n a) × Fin (n a))).length + 1) ×ˢ Finset.univ).image fun x => wishes x.1 x.2)
  have complete a : ∀ l ∈ lists a, ∀ p, p ∈ l := by
    simp only [lists, Finset.forall_mem_insert, Finset.forall_mem_image, wishes, List.mem_append, List.mem_cons, mem_allOf, or_true,
      implies_true, and_self]
  refine (PTime.hullUnion (s := lists) (F := fun a l => l.foldl grant (𝒞 a)) (.fin hn) (by polytime)
    (last.pull (fun l : {l : Σ a, List (Fin (n a) × Fin (n a)) // l.2 ∈ lists l.1} => ⟨l.1, complete _ _ l.2⟩) .self)).congr
    fun a => ?_
  refine ((hull_generators _).trans (coset a).hull_eq).symm.trans (congrArg hull (Set.ext fun g => ?_))
  simp only [Finset.mem_coe, (coset a).mem_generators, Set.mem_ofPred_eq, lists, Finset.exists_mem_insert, Finset.exists_mem_image]
  simp [Nat.lt_succ_iff]

/-- The code `e` is long enough that two features can be matched within a group in time polynomial in it. -/
def PIsomorphisms (e : α → Tree) (n : α → ℕ) : Prop :=
  PTime (ext e fun a => Subgroup (Perm (Fin (n a))) × Feature (n a) × Feature (n a)) fun p =>
    sending (p.2.1 : Set (Perm (Fin (n p.1)))) p.2.2.1 p.2.2.2

theorem PIsomorphisms.pull {α' : Type} {e' : α' → Tree} (h : PIsomorphisms e n) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PIsomorphisms e' fun a => n (φ a) :=
  PTime.pull h (fun p : Σ a, Subgroup (Perm (Fin (n (φ a)))) × Feature (n (φ a)) × Feature (n (φ a)) => ⟨φ p.1, p.2⟩)
    (hφ.ext_map fun a => Subgroup (Perm (Fin (n a))) × Feature (n a) × Feature (n a))

/-- Matching within a coset is matching within its group. -/
theorem PIsomorphisms.sending {𝒞 : ∀ a, Set (Perm (Fin (n a)))} {x y : ∀ a, Feature (n a)} (h : PIsomorphisms e n)
    (coset : ∀ a, IsCoset (𝒞 a)) (h𝒞 : PTime e 𝒞) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => sending (𝒞 a) (x a) (y a) := by
  classical
  have moved := ptime_smul_feature h𝒞.pick.permInv hy
  have inGroup := PTime.pull h (fun a => ⟨a, groupOf (𝒞 a), x a, (pick (𝒞 a))⁻¹ • y a⟩) (h𝒞.groupOf.pair (hx.pair moved)).ptree_ext
  refine (PTime.ite (.cosetNonempty h𝒞) (h𝒞.pick.smulCoset inGroup) (.emptyCoset h𝒞.points)).congr fun a => ?_
  split_ifs with nonempty
  · ext g
    rw [mem_smul_iff, mem_sending, mem_sending, (coset a).mem_iff (pick_mem nonempty), mul_smul, smul_left_cancel_iff]
    rfl
  · exact Set.eq_empty_iff_forall_notMem.2 fun g hg => nonempty ⟨g, hg.1⟩

/-- A quasi-polynomial in `n²` is a quasi-polynomial in `n`. -/
private theorem exists_exponent {T : ℕ → ℕ} (h : Shared.QuasiPolyBounded T) :
    ∃ c, 0 < c ∧ ∀ n, T (n * n) ≤ 2 ^ Nat.log 2 n ^ c * 2 ^ c := by
  obtain ⟨c, le⟩ : Shared.QuasiPolyBounded fun n => T (n * n) := by
    obtain ⟨c, le⟩ := h
    exact Shared.QuasiPolyBounded.mono (g := fun n => 2 ^ (Nat.log 2 (n * n) ^ c + c)) (by fun_prop) fun n => le _
  refine ⟨c + 1, c.succ_pos, fun n => (le n).trans ?_⟩
  rw [← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  rcases (Nat.log 2 n).eq_zero_or_pos with h | h
  · have := Nat.pow_le_pow_left (h.trans_le zero_le_one) c
    rw [one_pow] at this
    omega
  · have := Nat.pow_le_pow_right h (Nat.le_add_right c 1)
    omega

/-- **Features are matched in quasi-polynomial time.** -/
theorem Babai.matches_features (babai : Babai) : ∃ c, 0 < c ∧
    ∀ {α : Type} {e : α → Tree} {n : α → ℕ}, PTime e n → (PBound e fun a => 2 ^ Nat.log 2 (n a) ^ c) → PIsomorphisms e n := by
  obtain ⟨T, quasi, time⟩ := babai
  obtain ⟨c, pos, le⟩ := exists_exponent quasi
  have decides {α : Type} {e : α → Tree} {n : α → ℕ} (G : ∀ a, Subgroup (Perm (Fin (n a)))) (x y : ∀ a, Feature (n a))
      (hn : PTime e n) (bound : PBound e fun a => 2 ^ Nat.log 2 (n a) ^ c) (hG : PTime e G) (hx : PTime e x) (hy : PTime e y) :
      PDec e fun a => ∃ g ∈ G a, g • x a = y a := by
    have question : PTime e fun a => asStrings (G a) (x a) (y a) := by polytime [ptime_onPairs]
    have answer : PDec e fun a => (asStrings (G a) (x a) (y a)).Isomorphic :=
      time.ptime question ((bound.mul (.const (2 ^ c))).of_le fun a => le (n a))
    refine (PDec.and (p := fun a => ∀ p, ∃ r, (x a).letter r = (y a).letter p) (by polytime) answer).congr fun a => ?_
    refine ⟨fun h => ?_, fun h => (isomorphic_asStrings _ h.1).1 h.2⟩
    have occurs := Feature.occurs_of_smul_eq h.choose_spec.2
    exact ⟨occurs, (isomorphic_asStrings _ occurs).2 h⟩
  refine ⟨c, pos, fun hn bound => ptime_coset_of_pdec hn.weaken (fun _ => (isCoset_coe _).sending _ _) ?_⟩
  simp only [mem_sending, and_assoc, ← Feature.smul_marked_iff]
  exact decides _ _ _ hn.weaken.weaken ((bound.pull _ ptree_ext).pull _ ptree_ext) (by ptime)
    (by unfold Feature.marked; ptime) (by unfold Feature.marked; ptime)

end WorstCaseEquivalence
