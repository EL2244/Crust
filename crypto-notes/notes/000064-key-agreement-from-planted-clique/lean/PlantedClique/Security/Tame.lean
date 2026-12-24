import PlantedClique.Security.Readouts

/-!
# Tame laws

A random vector is *tame* if a reduction can produce it as a short readout of hidden sets, whatever these sets are. The
reduction need not succeed often: we only want rare events to stay rare, so it may lose a polynomial factor in every
probability.

This takes the place of Definition 11.1, which describes the sums of components that the paper's reduction produces. We
give rules instead. Constants are tame, and tameness passes to linear images, to sums and tensor products of independent
vectors, to mixtures, and to any law that is at most polynomially larger.
-/

noncomputable section

namespace PlantedClique.Params

open Finset Function Matrix

variable {I I' J U Ω : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype U] {j j' : ℕ} {Λ Λ' : ℝ}

/-- There is a random function `g` that, with overwhelming probability, is a readout of `j` hidden sets with norm `Λ`.
Whatever the sets `S` are, `μ` is at most `n ^ j` times the law of `g S`. The number `j` will be a constant, and its
size will not matter. -/
def Tame (L : Params) (j : ℕ) (Λ : ℝ) (μ : Law (I → ℝ)) : Prop :=
  ∃ G : Law (L.HiddenSets → I → ℝ), (G.pr fun g => ¬ L.Readout j Λ g) ≤ j * L.tiny ∧
    ∀ S, Below ((L.n : ℝ) ^ j) 0 μ (G.map (· S))

namespace Tame

variable {L : Params} {μ κ : Law (I → ℝ)} {μ' : Law (I' → ℝ)}

/-! ## One vector -/

/-- A law that is at most polynomially larger is tame too. Polylogarithmic factors in the norm are free. -/
theorem of_below (h : L.Tame j Λ μ) (j' : ℕ) (below : Below ((L.n : ℝ) ^ j') 0 κ μ) (le : Λ ≤ Λ' * L.ν ^ j') :
    L.Tame (j + j') Λ' κ := by
  obtain ⟨G, mostly, above⟩ := h
  refine ⟨G, ((G.pr_mono fun _ => mt (·.spare j' le)).trans mostly).trans (by gcongr; omega), fun S => ?_⟩
  simpa [pow_add, mul_comm] using below.trans (above S) (by positivity)

theorem congr (h : L.Tame j Λ μ) (same : κ = μ) : L.Tame j Λ κ := same ▸ h

theorem mono (h : L.Tame j Λ μ) (more : j ≤ j') (le : Λ ≤ Λ') : L.Tame j' Λ' μ :=
  let ⟨G, mostly, above⟩ := h
  ⟨G, ((G.pr_mono fun _ => mt (·.mono more le)).trans mostly).trans (by gcongr),
    fun S => (above S).mono (pow_le_pow_right₀ L.one_le_n more) le_rfl⟩

/-- A law that the reduction produces exactly. -/
theorem of_readouts (G : Law (L.HiddenSets → I → ℝ)) (mostly : (G.pr fun g => ¬ L.Readout j Λ g) ≤ j * L.tiny)
    (produces : ∀ S, G.map (· S) = μ) : L.Tame j Λ μ :=
  ⟨G, mostly, fun S => produces S ▸ (Below.refl _).mono (one_le_pow₀ L.one_le_n) le_rfl⟩

/-- A constant is tame, and its norm is its length. -/
theorem pure (c : I → ℝ) : L.Tame 0 (l2Norm c) (.pure c) := by
  classical
  exact of_readouts (.pure fun _ => c) (by simp [Law.pr_pure, Readout.const]) fun _ => rfl

/-- What can be done to readouts can be done to tame laws. -/
private theorem map (h : L.Tame j Λ μ) (op : (I → ℝ) → J → ℝ)
    (keeps : ∀ g, L.Readout j Λ g → L.Readout j Λ' fun S => op (g S)) : L.Tame j Λ' (μ.map op) :=
  let ⟨G, mostly, above⟩ := h
  ⟨G.map fun g S => op (g S), (G.pr_mono fun g => mt (keeps g)).trans mostly, fun S => (above S).map op⟩

/-- Applying a known matrix. -/
theorem mulVec (h : L.Tame j Λ μ) {A : Matrix J I ℝ} {a : ℝ} (hA : A.opNorm ≤ a) : L.Tame j (a * Λ) (μ.map (A *ᵥ ·)) :=
  h.map _ fun _ readout => readout.mulVec hA

/-- Multiplying each entry by a known number. -/
theorem scale (h : L.Tame j Λ μ) {w : I → ℝ} {a : ℝ} (nonneg : 0 ≤ a) (hw : ∀ i, |w i| ≤ a) :
    L.Tame j (a * Λ) (μ.map fun x i => w i * x i) := by
  classical
  simpa only [funext (mulVec_diagonal w _)] using h.mulVec (opNorm_diagonal_le (d := w) nonneg hw)

/-- Keeping only some of the entries. -/
theorem select (h : L.Tame j Λ μ) {pick : J → I} (distinct : Injective pick) :
    L.Tame j Λ (μ.map fun x i => x (pick i)) :=
  h.map _ fun _ readout => readout.select distinct

/-! ## Two independent vectors -/

/-- What can be done to two readouts, of which the second skips the first `skip` hidden sets, can be done to two
independent tame vectors. -/
private theorem map₂ (h : L.Tame j Λ μ) (h' : L.Tame j' Λ' μ') (op : (I → ℝ) → (I' → ℝ) → J → ℝ) (skip : ℕ) {Λ'' : ℝ}
    (keeps : ∀ g g', L.Readout j Λ g → L.Readout j' Λ' g' →
      L.Readout (j + j') Λ'' fun S => op (g S) (g' fun l => S (skip + l))) :
    L.Tame (j + j') Λ'' (μ.bind fun x => μ'.map (op x)) := by
  obtain ⟨G, mostly, above⟩ := h
  obtain ⟨G', mostly', above'⟩ := h'
  refine ⟨(G.prod G').map fun g S => op (g.1 S) (g.2 fun l => S (skip + l)), ?_, fun S => ?_⟩
  · -- The result is a readout unless one of the two parts is not.
    rw [← G.prod_map_fst G', Law.pr_map] at mostly
    rw [← G.prod_map_snd G', Law.pr_map] at mostly'
    rw [Law.pr_map, Nat.cast_add, add_mul]
    exact le_trans (Law.pr_le_add _ fun g => by have := keeps g.1 g.2; tauto) (add_le_add mostly mostly')
  · -- The two losses multiply.
    exact (((above S).bind_left _).trans (.bind _ fun x _ => (above' fun l => S (skip + l)).map (op x))
      (by positivity)).mono (pow_add _ _ _).ge (by simp)

/-- The sum of two independent vectors. -/
theorem add (h : L.Tame j Λ μ) (h' : L.Tame j' Λ' κ) : L.Tame (j + j') (Λ + Λ') (μ.bind fun x => κ.map (x + ·)) :=
  h.map₂ h' (· + ·) 0 fun _ _ first second => by
    simpa only [zero_add] using (first.mono (j.le_add_right j') le_rfl).add (second.mono (j'.le_add_left j) le_rfl)

/-- The tensor product of two independent vectors. -/
theorem outer (h : L.Tame j Λ μ) (h' : L.Tame j' Λ' μ') : L.Tame (j + j') (Λ * Λ') (μ.bind fun x => μ'.map (outer x)) :=
  h.map₂ h' _ j fun _ _ => .outer

/-! ## Mixtures and guesses -/

/-- A reduction can toss coins of its own. -/
theorem mix (π : Law Ω) {μ : Ω → Law (I → ℝ)} (h : ∀ ω, L.Tame j Λ (μ ω)) : L.Tame j Λ (π.bind μ) := by
  choose G mostly above using h
  exact ⟨π.bind G, π.ex_le_const mostly, fun S => .bind π fun ω _ => above ω S⟩

/-- A reduction can guess anything that has only polynomially many values, here `case ω`. -/
theorem guess {R : Type} (π : Law Ω) (case : Ω → R) {cases : Finset R} (few : #cases ≤ L.n ^ j')
    (mem : ∀ ω, case ω ∈ cases) {μ : R → Ω → Law (I → ℝ)} (nonneg : 0 ≤ Λ) (h : ∀ r, L.Tame j Λ (π.bind (μ r))) :
    L.Tame (j + j') Λ (π.bind fun ω => μ (case ω) ω) := by
  have nonempty : cases.Nonempty := π.nonempty.elim fun ω => ⟨_, mem ω⟩
  -- A uniform guess is right with probability 1 / #cases.
  have right : Below #cases 0 (π.bind fun ω => μ (case ω) ω) ((unifOn cases nonempty).bind fun r => π.bind (μ r)) := by
    intro F low _
    simp only [Law.ex_bind, ex_unifOn, ← Law.ex_sum]
    rw [mul_div_cancel₀ _ (by positivity), add_zero]
    exact π.ex_mono fun ω => single_le_sum (fun r _ => (μ r ω).ex_nonneg F low) (mem ω)
  exact (mix (unifOn cases nonempty) h).of_below j' (right.mono (by exact_mod_cast few) le_rfl)
    (le_mul_of_one_le_right nonneg (one_le_pow₀ L.one_le_ν))

/-! ## Many independent vectors -/

/-- A constant entry 1 can be appended. -/
theorem append_one (h : L.Tame j 1 μ) : L.Tame (j + 1) 1 (μ.map fun x (i : Option I) => i.elim 1 x) := by
  classical
  have embed : ((1 : Matrix (Option I) (Option I) ℝ).submatrix id some).opNorm ≤ 1 :=
    (opNorm_submatrix_le _ injective_id (Option.some_injective I)).trans opNorm_one_le
  -- The result is the sum of (x, 0) and the constant (0, 1), and a factor 2 in the norm is free.
  have sum : L.Tame _ _ (μ.map fun x (i : Option I) => i.elim 1 x) :=
    ((h.mulVec embed).add (pure (Pi.single none 1))).congr <|
      μ.map_congr fun x => funext fun i => by cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  exact sum.of_below 1 ((Below.refl _).mono (one_le_pow₀ L.one_le_n) le_rfl) (by simp; linarith [L.ν_large])

/-- A choice of at most one entry from each of the vectors in `T`, and of none from the others. -/
private abbrev Monomial (I : Type) (T : Finset U) : Type := {i : U → Option I // ∀ u ∉ T, i u = none}

/-- Independent tame vectors have a tame family of products, where each product takes at most one entry from each. -/
theorem monomials [DecidableEq U] {μ : U → Law (I → ℝ)} (h : ∀ u, L.Tame j 1 (μ u)) {pick : J → U → Option I}
    (distinct : Injective pick) :
    L.Tame (Fintype.card U * (j + 1)) 1 ((Law.pi μ).map fun x k => ∏ u, (pick k u).elim 1 (x u)) := by
  classical
  -- We show it for the family of all such products of the vectors in `T`, and let `T` grow.
  suffices within : ∀ T : Finset U,
      L.Tame (#T * (j + 1)) 1 ((Law.pi μ).map fun x (i : Monomial I T) => ∏ u ∈ T, (i.1 u).elim 1 (x u)) from
    (within univ).select (pick := fun k => ⟨pick k, by simp⟩) fun _ _ same => distinct (congrArg Subtype.val same)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have unique (i i' : Monomial I (∅ : Finset U)) : i = i' :=
      Subtype.ext (funext fun u => (i.2 u (notMem_empty u)).trans (i'.2 u (notMem_empty u)).symm)
    simpa [l2Norm_const] using
      (pure (L := L) fun _ : Unit => 1).select (pick := fun _ => ()) fun i i' _ => unique i i'
  | insert u T new ih =>
    -- A new product is an old one times 1 or an entry of the new vector, so it is an entry of a tensor product.
    let split (i : Monomial I (insert u T)) : Monomial I T × Option I :=
      (⟨update i.1 u none, fun w _ => by have := i.2 w; grind [update_apply]⟩, i.1 u)
    have product := (ih.outer (h u).append_one).select (pick := split) fun i i' same =>
      Subtype.ext (by simpa [split] using congrArg (fun p => update p.1.1 u p.2) same)
    rw [card_insert_of_notMem new, add_one_mul, ← Law.pi_resample_one μ u]
    simp only [Law.bind_map, Law.map_bind, Law.map_map, one_mul] at product ⊢
    refine product.congr (Law.bind_congr _ fun x => Law.map_congr _ fun y => funext fun i => ?_)
    simp only [split, prod_insert new, update_self, PlantedClique.outer, mul_comm]
    exact congrArg _ (prod_congr rfl fun w mem => by simp [ne_of_mem_of_not_mem mem new])

end Tame

end PlantedClique.Params
