import WorstCaseEquivalence.Background.Subspaces
import WorstCaseEquivalence.Solver.Isomorphisms

/-!
# Matching two subspaces of small dimension (Section 9.2)

Fix an information set of the first subspace, and guess where it goes. Each guess gives two features, the generator matrices in
systematic form, and Babai's algorithm matches them.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Finset PermGroups

/-! ## Information sets -/

section InformationSet
variable {F ι : Type} [Field F] [Fintype ι] [Coded ι] (D : Submodule F (ι → F))

open Classical in
/-- The pivots of the reduced echelon form. -/
def informationSet : Finset ι := {i | generatorMatrix D i i = 1}

private theorem mem_informationSet {i : ι} : i ∈ informationSet D ↔ letI := codeOrder ι; IsPivot D i := by
  letI := codeOrder ι
  simp only [informationSet, mem_filter, mem_univ, true_and]
  unfold generatorMatrix
  exact ⟨fun h => by_contra fun no => one_ne_zero (h.symm.trans (congrFun (echelon_of_not_isPivot D no) i)),
    fun h => (echelon_pivot D i h).trans (ite_eq_left rfl)⟩

theorem eq_of_eq_on_informationSet {x y : ι → F} (hx : x ∈ D) (hy : y ∈ D) (h : ∀ i ∈ informationSet D, x i = y i) : x = y :=
  letI := codeOrder ι
  eq_of_eq_on_pivots D hx hy fun i hi => h i ((mem_informationSet D).2 hi)

theorem exists_eq_on_informationSet (t : ι → F) : ∃ x ∈ D, ∀ i ∈ informationSet D, x i = t i :=
  letI := codeOrder ι
  (exists_eq_on_pivots D t).imp fun _ h => ⟨h.1, fun i hi => h.2 i ((mem_informationSet D).1 hi)⟩

theorem card_informationSet_le : #(informationSet D) ≤ Module.finrank F D := by
  classical
  have onto : D.map (LinearMap.funLeft F F ((↑) : informationSet D → ι)) = ⊤ := eq_top_iff.2 fun t _ => by
    obtain ⟨x, hx, eq⟩ := exists_eq_on_informationSet D fun i => if h : i ∈ informationSet D then t ⟨i, h⟩ else 0
    exact ⟨x, hx, funext fun i => (eq i i.2).trans (dite_eq_left i.2)⟩
  have := Submodule.finrank_map_le (LinearMap.funLeft F F ((↑) : informationSet D → ι)) D
  rw [onto] at this
  simpa using this

end InformationSet

/-! ## The systematic form is a feature -/

section Systematic
variable {F : Type} [Field F] [Coded F] {n : ℕ} {D D' : LinearCode F (Fin n)} {g : Perm (Fin n)}

/-- The pairs `(x i, x j)`, for the words `x` of `D` that vanish on `I` except at `i`. If `I` is an information set that
contains `i`, this is the line whose slope is the entry `(i, j)` of the paper's matrix `M(D, I)`. -/
def systematicEntry (D : LinearCode F (Fin n)) (I : Finset (Fin n)) (i j : Fin n) : Submodule F (Fin 2 → F) :=
  (D ⊓ (⊥ : Submodule F _).comap (LinearMap.funLeft F F ((↑) : I.erase i → Fin n))).map (LinearMap.funLeft F F ![i, j])

omit [Coded F] in
theorem mem_systematicEntry {I : Finset (Fin n)} {i j : Fin n} {v : Fin 2 → F} :
    v ∈ systematicEntry D I i j ↔ ∃ x ∈ D, (∀ l ∈ I, l ≠ i → x l = 0) ∧ x i = v 0 ∧ x j = v 1 := by
  refine ⟨?_, fun ⟨x, hx, zero, hi, hj⟩ => ⟨x, ⟨hx, funext fun l => zero l (mem_erase.1 l.2).2 (mem_erase.1 l.2).1⟩, ?_⟩⟩
  · rintro ⟨x, ⟨hx, zero⟩, rfl⟩
    exact ⟨x, hx, fun l hl ne => congrFun zero ⟨l, mem_erase.2 ⟨ne, hl⟩⟩, rfl, rfl⟩
  · exact funext (Fin.forall_fin_two.2 ⟨hi, hj⟩)

/-- The generator matrix `M(D, I)` of `D` in systematic form. -/
def systematic (D : LinearCode F (Fin n)) (I : Finset (Fin n)) : Feature n := .of (systematicEntry D I)

theorem smul_systematic (I : Finset (Fin n)) : g • systematic D I = systematic (g • D) (I.image g) := by
  refine Feature.smul_of_eq_iff.2 fun i j => Submodule.ext fun v => ?_
  simp only [mem_systematicEntry, forall_mem_image, mem_smul_code, ne_eq, g.injective.eq_iff]
  exact ⟨fun ⟨x, h⟩ => ⟨x ∘ g, h⟩, fun ⟨x, h⟩ => ⟨x ∘ g.symm, by simpa [Function.comp_def] using h⟩⟩

/-- The systematic form at an information set determines the code. -/
theorem smul_le_of_systematic {I' : Finset (Fin n)} (h : g • systematic D (informationSet D) = systematic D' I') : g • D ≤ D' := by
  have same := Feature.smul_of_eq_iff.1 h
  choose row mem unit using fun i => exists_eq_on_informationSet D (Pi.single i 1)
  have row_mem (i) (hi : i ∈ informationSet D) : row i ∘ g.symm ∈ D' := by
    have zero : ∀ l ∈ informationSet D, l ≠ i → row i l = 0 := fun l hl ne => by simp [unit i l hl, ne]
    obtain ⟨x, hx, x_zero, one, -⟩ :=
      mem_systematicEntry.1 ((same i i).ge (mem_systematicEntry (v := fun _ => row i i).2 ⟨row i, mem i, zero, rfl, rfl⟩))
    suffices ∀ j, row i j = x (g j) by simpa [Function.comp_def, this] using hx
    intro j
    obtain ⟨y, hy, y_zero, hyi, hyj⟩ :=
      mem_systematicEntry.1 ((same i j).le (mem_systematicEntry (v := ![x (g i), x (g j)]).2 ⟨x, hx, x_zero, rfl, rfl⟩))
    refine (congrFun (eq_of_eq_on_informationSet D (mem i) hy fun l hl => ?_) j).trans hyj
    by_cases eq : l = i
    · exact eq ▸ (hyi.trans one).symm
    · rw [zero l hl eq, y_zero l hl eq]
  intro x hx
  have expand : x ∘ g = ∑ i ∈ informationSet D, x (g i) • row i :=
    eq_of_eq_on_informationSet D hx (D.sum_mem fun i _ => D.smul_mem _ (mem i)) fun l hl => by
      simp [unit _ l hl, Pi.single_apply, hl]
  have : x = ∑ i ∈ informationSet D, x (g i) • (row i ∘ g.symm) := funext fun j => by simpa using congrFun expand (g.symm j)
  rw [this]
  exact D'.sum_mem fun i hi => D'.smul_mem _ (row_mem i hi)

omit [Coded F] in
theorem dim_smul_code (g : Perm (Fin n)) (D : LinearCode F (Fin n)) : LinearCode.dim (g • D) = D.dim :=
  ((LinearEquiv.funCongrLeft F F g).ofSubmodule' D).finrank_eq

/-! ## The search -/

/-- A set of candidates: the empty set, or a coset of a group of permutations. -/
abbrev Coset (n : ℕ) : Type := {𝒞 : Set (Perm (Fin n)) // IsCoset 𝒞}

/-- The input of the search: the candidates, and two subspaces. -/
abbrev SearchTask (F : Type) [Field F] (n : ℕ) : Type := Coset n × LinearCode F (Fin n) × LinearCode F (Fin n)

/-- Adds to `found` the candidates that match the subspaces and send the information set to `I'`. -/
def tryGuess (task : SearchTask F n) (found : Coset n) (I' : Finset (Fin n)) : Coset n :=
  ⟨hull (found.1 ∪ sending task.1.1 (systematic task.2.1 (informationSet task.2.1)) (systematic task.2.2 I')), isCoset_hull⟩

/-- The sets of at most `κ` coordinates. -/
def guesses (n κ : ℕ) : Finset (Finset (Fin n)) := {I | #I ≤ κ}

theorem card_guesses (n κ : ℕ) : #(guesses n κ) = ∑ i ∈ range (κ + 1), n.choose i := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (κ + 1)) fun I hI => by simpa [guesses, Nat.lt_succ_iff] using hI]
  refine sum_congr rfl fun i hi => Eq.trans (congrArg card ?_) ((card_powersetCard i (univ : Finset (Fin n))).trans (by simp))
  ext I
  simp only [guesses, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, mem_range] at hi ⊢
  omega

def search (κ : ℕ) (task : SearchTask F n) : Coset n := (sorted (guesses n κ)).foldl (tryGuess task) ⟨∅, isCoset_empty⟩

/-- **The search finds all candidates that map `D` to `D'`.** -/
theorem search_eq {κ : ℕ} {𝒞 : Coset n} (small : D.dim ≤ κ) (equivalent : g • D = D') :
    (search κ (𝒞, D, D')).1 = sending 𝒞.1 D D' := by
  have subset_iff {R : Set (Perm (Fin n))} (hR : IsCoset R) (l : List (Finset (Fin n))) (found : Coset n) :
      (l.foldl (tryGuess (𝒞, D, D')) found).1 ⊆ R ↔
        found.1 ⊆ R ∧ ∀ I' ∈ l, sending 𝒞.1 (systematic D (informationSet D)) (systematic D' I') ⊆ R := by
    induction l generalizing found with
    | nil => simp
    | cons I' l ih =>
      rw [List.foldl_cons, ih, List.forall_mem_cons, ← and_assoc, ← Set.union_subset_iff]
      exact and_congr_left' ⟨subset_hull.trans, hR.hull_subset⟩
  refine Set.Subset.antisymm ((subset_iff (𝒞.2.sending D D') _ _).2 ⟨Set.empty_subset _, fun I' _ h ⟨mem, eq⟩ => ⟨mem, ?_⟩⟩) ?_
  · exact Submodule.eq_of_le_of_finrank_eq (smul_le_of_systematic eq)
      ((dim_smul_code h D).trans (equivalent ▸ dim_smul_code g D).symm)
  · rintro h ⟨mem, eq⟩
    refine ((subset_iff (search κ (𝒞, D, D')).2 _ _).1 subset_rfl).2 ((informationSet D).image h) ?_ ⟨mem, eq ▸ smul_systematic _⟩
    simpa [guesses] using card_image_le.trans ((card_informationSet_le D).trans small)

end Systematic

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)]

theorem ptime_systematic {D : ∀ a, LinearCode (F a) (Fin (n a))} {I : ∀ a, Finset (Fin (n a))} (hF : PField e F) (hn : PTime e n)
    (hD : PTime e D) (hI : PTime e I) : PTime e fun a => systematic (D a) (I a) := by
  have entry : PTime (ext (ext e fun a => Fin (n a)) fun p => Fin (n p.1)) fun p => systematicEntry (D p.1.1) (I p.1.1) p.1.2 p.2 :=
    ptime_map (by polytime) (by polytime) (.congr (f := fun p l => p.2 (![p.1.1.2, p.1.2] l)) (by polytime) fun _ => rfl) <|
      ptime_inf (by polytime) (by polytime) <|
        ptime_comap (by polytime) (by polytime) (.congr (f := fun p l => p.2 l.1) (by polytime) fun _ => rfl) (by polytime)
  exact ptime_featureOf (.lam (.fin hn) (.lam (.fin hn.weaken) entry))

/-- One guess costs one matching of features, and polynomial time. -/
theorem ptime_tryGuess {task : ∀ a, SearchTask (F a) (n a)} {found : ∀ a, Coset (n a)} {I : ∀ a, Finset (Fin (n a))}
    (iso : PIsomorphisms e n) (hF : PField e F) (hn : PTime e n) (htask : PTime e task) (hfound : PTime e found) (hI : PTime e I) :
    PTime e fun a => tryGuess (task a) (found a) (I a) := by
  have matrix := ptime_generatorMatrix htask.snd.fst
  have new := iso.sending (fun a => (task a).1.2) (by polytime)
    (ptime_systematic (I := fun a => informationSet (task a).2.1) hF hn htask.snd.fst (by polytime))
    (ptime_systematic hF hn htask.snd.snd hI)
  refine .subtypeMk <| (PTime.hullFinset (.fin hn) (hfound.subtypeVal.generators.union new.generators)).congr fun a => ?_
  rw [coe_union]
  exact hull_eq_hull
    (Set.union_subset (subset_hull_generators.trans (hull_mono Set.subset_union_left))
      (subset_hull_generators.trans (hull_mono Set.subset_union_right)))
    fun g hg => subset_hull (hg.imp mem_of_mem_generators mem_of_mem_generators)

end WorstCaseEquivalence
