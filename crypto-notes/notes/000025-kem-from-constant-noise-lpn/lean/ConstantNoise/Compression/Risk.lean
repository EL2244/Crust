import ConstantNoise.Compression.Exact

/-! # Aborts, leaf by leaf

With uniform offsets, a visit returns independent bits with the given biases, or aborts. So at every node the scaled biases are
independent and have a common law ν, which follows a recursion. The probability of an abort is then at most the sum, over the
coded leaves, of the probability that independently chosen rows are dependent (`abortChance_le`). -/

noncomputable section
namespace ConstantNoise.Compression
variable {α : Type} {a b d l : ℕ} {ν : Law ℤ} (β : Tape)

/-! ## The word that a visit returns -/

theorem ex_merge (φ : Str (l + l) → ℝ) : ((unif _).ex fun u => (unif _).ex fun u' => φ (merge u u')) = (unif _).ex φ := by
  rw [ex_unif_append, Law.ex_comm, Law.ex_comm _ _ fun u u' => φ (Fin.append u u')]
  exact Law.ex_congr _ fun u' => ex_unif_comp (law_add_right u') fun u => φ (Fin.append u u')

/-- Uniform offsets and parts stand for a uniform word. -/
theorem ex_nodeWord (node : Tree d) (φ : Str (positions d) → ℝ) :
    ((unif _).ex fun o => (unif _).ex fun y => φ (nodeWord β node o y)) = (unif _).ex φ := by
  induction node with simp only [nodeWord]
  | plain => exact Law.ex_const _ _
  | @coded d μ =>
    have offset (v : Str (positions d)) :
        ((unif (Str (wholePieces (positions d)))).ex fun o => φ ((tape o).take _ + v)) = (unif _).ex φ :=
      (ex_unif_take (le_wholePieces _) fun o => φ (o + v)).trans (ex_unif_comp (law_add_right v) φ)
    rw [Law.ex_comm]
    refine Eq.trans (Law.ex_congr _ fun y => ?_) (Law.ex_const _ ((unif _).ex φ))
    exact offset fun i => bandMatrix β μ (positions d) i ⬝ᵥ reverse y
  | @inner d left right ihl ihr =>
    let ψ (o o' y y') := φ (merge (nodeWord β left o y) (nodeWord β right o' y'))
    calc _ = (unif _).ex fun o => (unif _).ex fun o' => (unif _).ex fun y => (unif _).ex (ψ o o' y) := by
          refine Eq.trans ?_ (ex_unif_front_back fun o o' => (unif _).ex fun y => (unif _).ex (ψ o o' y))
          exact Law.ex_congr _ fun o => ex_unif_front_back (ψ (front o) (back o))
      _ = (unif _).ex fun o => (unif _).ex fun y => (unif _).ex fun u' => φ (merge (nodeWord β left o y) u') := by
          refine Law.ex_congr _ fun o => ?_
          rw [Law.ex_comm]
          exact Law.ex_congr _ fun y => ihr fun u' => φ (merge (nodeWord β left o y) u')
      _ = _ := (ihl fun u => (unif _).ex fun u' => φ (merge u u')).trans (ex_merge φ)

/-- **A visit returns independent bits with the given biases,** unless it aborts. -/
theorem ex_returned_le (node : Tree d) (Z) {t : Fin (positions d) → ℤ} (scaled : Scaled t) {φ : Str (positions d) → ℝ}
    (nonneg : ∀ u, 0 ≤ φ u) :
    ((unif _).ex fun o => (exactVisit β node o Z t).ex (·.elim 0 fun y => φ (Z + nodeWord β node o y))) ≤
      (biasedWord t).ex φ := by
  rw [ex_biasedWord scaled, ← ex_unif_comp (law_add_left Z), ← ex_nodeWord β node]
  exact Law.ex_mono _ fun o => exactVisit_density β node o Z scaled _ fun _ => nonneg _

/-! ## The recursion -/

def leftLaw (ν : Law ℤ) : Law ℤ := ν.bind fun t => ν.bind (leftBias t)

def rightLaw (ν : Law ℤ) : Law ℤ :=
  ν.bind fun t => ν.bind fun t' => (leftBias t t').bind fun x => (biasedBit x).bind fun u => rightBias u t t'

/-- `ν` is the law of a scaled bias. -/
def InRange (ν : Law ℤ) : Prop := ∀ t ∈ ν.support, |t| ≤ 64

theorem inRange_root : InRange (.pure 56) := by simp [InRange]

theorem InRange.left (h : InRange ν) : InRange (leftLaw ν) := by
  simp only [InRange, leftLaw, Law.mem_support_bind]
  exact fun _ ⟨t, ht, t', ht', mem⟩ => abs_leftBias_le (h t ht) (h t' ht') mem

theorem InRange.right (h : InRange ν) : InRange (rightLaw ν) := by
  simp only [InRange, rightLaw, Law.mem_support_bind]
  exact fun _ ⟨t, ht, t', ht', _, _, _, _, mem⟩ => abs_rightBias_le (h t ht) (h t' ht') mem

/-- The expected number of coded leaves with dependent rows. -/
def risk : {d : ℕ} → Tree d → Law ℤ → ℝ
  | _, .plain, _ => 0
  | d, .coded μ, ν => (chosenRows fun _ => ν.bind isForced).pr (Dependent (bandMatrix β μ (positions d)))
  | _, .inner left right, ν => risk left (leftLaw ν) + risk right (rightLaw ν)

/-- The probability that a visit with exact digits aborts, for uniform offsets. -/
def abortChance (node : Tree d) (Z : Str (positions d)) (t : Fin (positions d) → ℤ) : ℝ :=
  (unif _).ex fun o => (exactVisit β node o Z t).mass none

theorem ex_abort_andThen (first : Law (Option (Str a))) (μ : Law α) (second : α → Str a → Law (Option (Str b))) :
    (μ.ex fun x => (andThen first (second x)).mass none) =
      first.mass none + first.ex (·.elim 0 fun y => μ.ex fun x => (second x y).mass none) := by
  simp only [andThen, Law.mass_bind]
  rw [Law.ex_comm, Law.mass, Law.pr, ← Law.ex_add]
  refine first.ex_congr ?_
  rintro (_ | y)
  · simp [Law.mass_pure]
  · simp [Law.mass]

/-- An inner node aborts at its left child, or else at its right child. -/
theorem abortChance_inner (left right : Tree d) (Z : Str (positions d + positions d))
    {t : Fin (positions d + positions d) → ℤ} (scaled : Scaled t) :
    abortChance β (.inner left right) Z t ≤ (leftBiases t).ex fun t₁ => abortChance β left (front Z + back Z) t₁ +
      (biasedWord t₁).ex fun u => (rightBiases u t).ex (abortChance β right (back Z)) := by
  let first (o) := exactVisit β left o (front Z + back Z)
  let returned (o y) := front Z + back Z + nodeWord β left o y
  let later (u) := (rightBiases u t).ex (abortChance β right (back Z))
  let both (o o') := (andThen ((leftBiases t).bind (first o)) fun y =>
    (rightBiases (returned o y) t).bind (exactVisit β right o' (back Z))).mass none
  calc _ = (unif _).ex fun o => (unif _).ex (both o) := by
        simp only [abortChance, exactVisit]
        exact ex_unif_front_back both
    _ = (unif _).ex fun o => (leftBiases t).ex fun t₁ =>
          (first o t₁).mass none + (first o t₁).ex (·.elim 0 fun y => later (returned o y)) := by
        refine Law.ex_congr _ fun o => ?_
        rw [ex_abort_andThen, Law.ex_add]
        simp only [Law.mass_bind, Law.ex_bind, Law.ex_comm (unif _) (rightBiases _ t)]
        rfl
    _ ≤ _ := by
        rw [Law.ex_comm]
        refine Law.ex_mono_support _ fun t₁ mem => ?_
        rw [Law.ex_add]
        exact add_le_add le_rfl (ex_returned_le β left _ (scaled.left mem) (φ := later) fun _ =>
          Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.mass_nonneg _ _)

theorem abort_codedPart {g : ℕ} (G : Fin l → Str g) (o Z : Str l) (t : Fin l → ℤ) :
    ((forcedRows t).bind fun forced => law (codedPart G o Z t forced)).mass none = (forcedRows t).pr (Dependent G) := by
  refine (forcedRows t).ex_congr fun forced => ?_
  by_cases dependent : Dependent G forced <;> simp [codedPart, dependent]

/-- **The probability of an abort is at most the sum over the coded leaves.** -/
theorem abortChance_le (node : Tree d) (Z : Str (positions d)) (range : InRange ν) :
    (ν.iid _).ex (abortChance β node Z) ≤ risk β node ν := by
  induction node generalizing ν with simp only [risk]
  | plain =>
    refine Law.ex_le_const _ fun t => Law.ex_le_const _ fun o => ?_
    rw [exactVisit]
    exact ((biasedWord t).pr_eq_zero fun _ => Option.some_ne_none _).le
  | coded μ =>
    rw [chosenRows, Law.pi_bind, Law.bind_map, Law.pr_bind]
    refine Law.ex_mono _ fun t => Law.ex_le_const _ fun o => ?_
    rw [exactVisit]
    exact (abort_codedPart _ _ Z t).le
  | @inner d left right ihl ihr =>
    refine (Law.ex_mono_support _ fun t mem =>
      abortChance_inner β left right Z fun i => range _ (Law.mem_support_pi.1 mem i)).trans ?_
    refine le_trans (le_of_eq ?_) (add_le_add (ihl (front Z + back Z) range.left) (ihr (back Z) range.right))
    -- Each pair of positions is treated by itself, so the scaled biases of a child are independent again.
    refine (congrArg (Law.ex · _) (pi_append (a := positions d) (b := positions d) fun _ => ν)).trans ?_
    simp only [leftLaw, rightLaw, leftBiases, rightBiases, biasedWord, Law.iid, Law.pi_bind, Law.ex_bind, Law.ex_map,
      front_append, back_append, Law.ex_add]
    rfl

end ConstantNoise.Compression
