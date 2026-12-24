import MALowerBound.Learning

/-!
# Learning each polynomial from the one before

These are Steps 1 and 2 in the proof of Proposition 9.3. The algorithm computes the table of the first polynomial at the
learner's sample points. From the table of one polynomial it learns any value that it needs to fill in the table of the
next. It is right as long as the earlier polynomials have descriptions, although it is never given one.
-/

noncomputable section

namespace MALowerBound.Family

open Complexity

variable {W : World} (𝓕 : Family W)

section

variable (m s : ℕ)

/-- The parameters for learning the polynomials for the length `m`, if they have circuits of size `s`. -/
abbrev parameters : Parameters := ⟨𝓕.M m, 𝓕.D m, descriptionLength s, 𝓕.I m⟩

variable (ρ : Coins W.𝔽 (𝓕.parameters m s))

/-- The value that the algorithm takes for the polynomial `i` at `p`, given a table for the polynomial before. -/
def value (i : ℕ) (table : List (W.𝔽 (𝓕.parameters m s).κ)) (p : Point W.𝔽 (𝓕.parameters m s)) :
    W.𝔽 (𝓕.parameters m s).κ :=
  if i = 0 then 𝓕.f m _ 0 p else (𝓕.step m (i - 1)).apply (learn W.A (𝓕.parameters m s) ρ table) p

/-- The table that the algorithm has when it comes to the polynomial `i`. -/
def tableBefore : ℕ → List (W.𝔽 (𝓕.parameters m s).κ)
  | 0 => []
  | i + 1 => (samples _ ρ).map (𝓕.value m s ρ i (tableBefore i))

/-- The algorithm `𝒜` with the coins `ρ`, which tries to evaluate the polynomial `i`. -/
def algorithm (i : ℕ) : Point W.𝔽 (𝓕.parameters m s) → W.𝔽 (𝓕.parameters m s).κ :=
  𝓕.value m s ρ i (𝓕.tableBefore m s ρ i)

/-- **If the earlier polynomials have descriptions, then the algorithm evaluates the next one**, for some coins. -/
theorem algorithm_correct {i : ℕ} (hi : i ≤ 𝓕.I m)
    (described : ∀ j < i, HasDescription W.A (descriptionLength s) (𝓕.f m (𝓕.parameters m s).κ j)) :
    ∃ ρ, 𝓕.algorithm m s ρ i = 𝓕.f m _ i := by
  obtain ⟨ρ, learned⟩ := Law.exists_of_pr_pos _ <| one_half_pos.trans_le <|
    learning (A := W.A) (π := 𝓕.parameters m s) (.range i) (𝓕.f m _) (by simpa using hi)
      (fun j hj => 𝓕.degree m _ j ((Finset.mem_range.1 hj).le.trans hi)) (by simpa using described)
  suffices right : ∀ j ≤ i, 𝓕.algorithm m s ρ j = 𝓕.f m _ j from ⟨ρ, right i le_rfl⟩
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => rw [𝓕.f_succ m _ j (by omega), ← learned j (Finset.mem_range.2 hj), ← ih (by omega)]; rfl

end

/-! ## The cost of one stage -/

variable {𝓕} {α : Type} {e : α → Tree} {m s i : α → ℕ} {ρ : ∀ a, Coins W.𝔽 (𝓕.parameters (m a) (s a))}

@[ptime] theorem ptime_parameters (hm : PTime e m) (hs : PTime e s) : PTime e fun a => 𝓕.parameters (m a) (s a) :=
  Parameters.ptime_mk (ptime_M hm) (ptime_D hm) (ptime_descriptionLength hs) (ptime_I hm)

/-- A value takes polynomial time and nonadaptive queries to NP. -/
theorem byCensus_value {table : ∀ a, List (W.𝔽 (𝓕.parameters (m a) (s a)).κ)}
    {p : ∀ a, Fin (𝓕.M (m a)) → W.𝔽 (𝓕.parameters (m a) (s a)).κ}
    (hm : PTime e m) (hs : PTime e s) (hρ : PTime e ρ) (hi : PTime e i) (ht : PTime e table) (hp : PTime e p) :
    ByCensus W.O e fun a => 𝓕.value (m a) (s a) (ρ a) (i a) (table a) (p a) := by
  have hπ := ptime_parameters (𝓕 := 𝓕) hm hs
  have step := ptime_step (𝓕 := 𝓕) (i := fun a => i a - 1) hm (by ptime)
  have first := ptimeWith_first hm (Parameters.ptime_κ hπ) (Parameters.small_field hπ) hp
  have learned {σ : ∀ a, Projection (𝓕.M (m a)) (𝓕.M (m a))} (hσ : PTime e σ) :=
    byCensus_learn (p := fun a => (σ a).apply (p a)) W.A_mem hπ hρ ht (by unfold Projection.apply; ptime)
  have : PTime e fun a => (𝓕.step (m a) (i a - 1)).multiply := PTree.snd (PTree.snd step)
  exact ((ByCensus.of_ptimeWith first).pair
    ((learned (σ := fun a => (𝓕.step (m a) (i a - 1)).left) (PTree.fst step)).pair
      (learned (σ := fun a => (𝓕.step (m a) (i a - 1)).right) (PTree.fst (PTree.snd step))))).apply
    (fun a v => if i a = 0 then v.1 else (𝓕.step (m a) (i a - 1)).combine v.2.1 v.2.2) (by unfold Step.combine; ptime)

/-- All the tables have the same polynomial size. -/
theorem tables_small (hm : PTime e m) (hs : PTime e s) (hρ : PTime e ρ) :
    ∃ b, PBound e b ∧ ∀ a i, (enc (𝓕.tableBefore (m a) (s a) (ρ a) i)).size ≤ b a := by
  obtain ⟨k, hk, le⟩ : Bounded e fun a => W.𝔽 (𝓕.parameters (m a) (s a)).κ := BinaryFields.bounded (by ptime)
  refine ⟨fun a => (samples _ (ρ a)).length * (k a + 1) + 1, by ptime, fun a i =>
    (size_enc_list_le fun x _ => le a x).trans ?_⟩
  cases i <;> simp [tableBefore]

end MALowerBound.Family
