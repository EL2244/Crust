import EarlyWarning.Programs.Calculus
import EarlyWarning.Programs.HashInterface
import EarlyWarning.Programs.Oracles

/-!
# What a reduction can do with an attacker's program

It can see the attacker's queries to `F`, of which there are few. And it can run the attacker without oracles, with a matrix of its
own choice in place of `G(seed)`, and learn whether the attacker has asked for a given point.
-/

noncomputable section
namespace EarlyWarning
open Words (Place write)
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {α β : Type} [Words α] [Words β]

/-- The hash functions that agree with `O₀` at the given seeds and points, and with `O` elsewhere. -/
def Hashes.fix (O O₀ : Hashes) (seeds : Finset Seed) (points : Finset HashInput) : Hashes :=
  (fun p => if p.1 ∈ seeds then O₀.1 p else O.1 p, fun p => if p ∈ points then O₀.2 p else O.2 p)

/-- Replace the matrix `G(seed)` by `A`. -/
def Hashes.withMatrix (O : Hashes) (seed : Seed) (A : Matrix (Fin k) (Fin k) 𝔽) : Hashes :=
  (fun p => if p.1 = seed then A p.2.1 p.2.2 else O.1 p, O.2)

theorem Hashes.fix_withMatrix (O O₀ : Hashes) (seeds points seed A) :
    O.fix (O₀.withMatrix seed A) (insert seed seeds) points = (O.fix O₀ seeds points).withMatrix seed A := by
  simp only [fix, withMatrix, Finset.mem_insert, Prod.mk.injEq, and_true]
  funext p
  by_cases h : p.1 = seed <;> simp only [h, true_or, false_or, ite_true, ite_false]

/-- `W` is an algorithm with running time `T`, together with the set of its queries to `F`. -/
structure IsWatched (ops : Set (ℕ → ℕ → ℕ)) (W : Hashes → α → Law (β × Finset HashInput)) (T : ℝ) : Prop where
  few : ∀ O x, ∀ r ∈ (W O x).support, r.2.card ≤ T
  /-- The value of `F` at `p` makes no difference until `p` is asked. -/
  until_asked : ∀ (O O' : Hashes) p, O.1 = O'.1 → (∀ p' ≠ p, O.F p' = O'.F p') → ∀ x (E : β → Prop),
    ((W O x).pr fun r => E r.1 ∧ p ∉ r.2) = (W O' x).pr fun r => E r.1 ∧ p ∉ r.2
  /-- The simulation is given the algorithm's input, a matrix for `seed`, and a point to watch. The hash values of `m` earlier attempts
  are built into it. Putting a matrix into the table costs 42 for each entry. -/
  simulation : ∀ (m : ℕ) O₀ seeds points seed, seeds.card ≤ m → points.card ≤ m →
    Samples ops (fun z : α × Matrix (Fin k) (Fin k) 𝔽 × HashInput => (unif Hashes).bind fun O =>
        (W ((O.fix O₀ seeds points).withMatrix seed z.2.1) z.1).map fun r => (r.1, decide (z.2.2 ∈ points ∨ z.2.2 ∈ r.2)))
      (T + size β + 43 * 2 ^ 30 * (m + 1))

/-- The two hash functions as one oracle. -/
def Hashes.box : Hashes ≃ ∀ p, hashes.Reply p where
  toFun O | ⟨.G, p⟩ => O.1 p | ⟨.F, p⟩ => O.2 p
  invFun O := (fun p => O ⟨oracleG, p⟩, fun p => O ⟨oracleF, p⟩)
  left_inv _ := rfl
  right_inv _ := funext fun | ⟨.G, _⟩ | ⟨.F, _⟩ => rfl

/-- The queries to `F` among some queries. -/
def queriesToF (S : Finset hashes.Point) : Finset HashInput :=
  S.preimage (fun p : HashInput => ⟨oracleF, p⟩) (sigma_mk_injective (β := hashes.Query) (i := oracleF)).injOn

theorem mem_queriesToF {S : Finset hashes.Point} {p : HashInput} : p ∈ queriesToF S ↔ ⟨oracleF, p⟩ ∈ S :=
  Finset.mem_preimage

/-- The entries of the matrices of some seeds, and some inputs of `F`. -/
def knownPoint (seeds : Finset Seed) (points : Finset HashInput) : (seeds × Fin k × Fin k) ⊕ points → hashes.Point
  | .inl p => ⟨oracleG, (p.1.1, p.2)⟩
  | .inr p => ⟨oracleF, p.1⟩

variable {seeds : Finset Seed} {points : Finset HashInput}

theorem G_mem_range_knownPoint (p : Seed × Fin k × Fin k) : ⟨oracleG, p⟩ ∈ Set.range (knownPoint seeds points) ↔ p.1 ∈ seeds :=
  ⟨by rintro ⟨i | i, ⟨⟩⟩; exact i.1.2, fun h => ⟨.inl (⟨p.1, h⟩, p.2), rfl⟩⟩

theorem F_mem_range_knownPoint (p : HashInput) : ⟨oracleF, p⟩ ∈ Set.range (knownPoint seeds points) ↔ p ∈ points :=
  ⟨by rintro ⟨i | i, ⟨⟩⟩; exact i.2, fun h => ⟨.inr ⟨p, h⟩, rfl⟩⟩

theorem fill_knownPoint (O O₀ : Hashes) :
    (Table.ofOracle (Set.range (knownPoint seeds points)) (Hashes.box O₀)).fill (Hashes.box O) = Hashes.box (O.fix O₀ seeds points) :=
  funext fun
    | ⟨.G, p⟩ => Table.fill_ofOracle (G_mem_range_knownPoint p)
    | ⟨.F, p⟩ => Table.fill_ofOracle (F_mem_range_knownPoint p)

theorem sum_knownPoint (cost : hashes.Name → ℕ) :
    ∑ i, cost (knownPoint seeds points i).1 = seeds.card * (k * k) * cost oracleG + points.card * cost oracleF := by
  rw [Fintype.sum_sum_type]
  simp only [knownPoint, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, smul_eq_mul]

theorem accessSteps_G : hashes.accessSteps oracleG = 21 := by rw [Interface.accessSteps, size_query_G, size_answer_G]

theorem accessSteps_F : hashes.accessSteps oracleF = 983347 := by rw [Interface.accessSteps, size_query_F, size_answer_F]

theorem accessSteps_knownPoint {m : ℕ} (few_seeds : seeds.card ≤ m + 1) (few_points : points.card ≤ m) :
    2 * (∑ i, hashes.accessSteps (knownPoint seeds points i).1 + hashes.accessSteps oracleF) + 2 ≤ 43 * 2 ^ 30 * (m + 1) := by
  rw [sum_knownPoint, accessSteps_G, accessSteps_F]
  generalize seeds.card = a, points.card = b at *
  rw [k_eq]
  linarith [Nat.zero_le m]

/-- A program can be watched. -/
theorem RunsWithHashes.exists_watched [Residues β] {A : Hashes → α → Law β} {T : ℝ} (h : RunsWithHashes ops A T) :
    ∃ W, IsWatched ops W T ∧ ∀ O x, A O x = (W O x).map Prod.fst := by
  obtain ⟨V, program, output, steps, cost, runs⟩ := h
  choose μ run law using runs
  let result (x : α) (s : State V) : β := Words.read fun p => (output p).value (write x) s
  have logged (O : Hashes) (x : α) := Runs.logged (O := Hashes.box O) (run _ x)
  refine ⟨fun O x => ((dialogue (write x) steps program .start).logged (Hashes.box O)).map fun r => (result x r.1, queriesToF r.2),
    ⟨fun O x r hr => ?_, fun O O' p sameG sameF x E => ?_, fun m O₀ seeds points seed few_seeds few_points => ?_⟩,
    fun O x => (law (fun o q => Hashes.box O ⟨o, q⟩) x).trans (by rw [← (logged O x).1]; rfl)⟩
  · obtain ⟨r, possible, rfl⟩ := Law.mem_support_map.1 hr
    have : (queriesToF r.2).card ≤ r.2.card :=
      Finset.card_le_card_of_injOn (fun p => ⟨oracleF, p⟩) (fun _ h => mem_queriesToF.1 h) fun _ _ _ _ h => by cases h; rfl
    exact le_trans (Nat.cast_le.2 (this.trans (((logged O x).2 r possible).trans (by omega)))) cost
  · simp only [Law.pr_map, mem_queriesToF]
    refine Dialogue.until_asked _ ?_ fun s => E (result x s)
    rintro ⟨_ | _, p'⟩ ne
    exacts [congrFun sameG p', sameF p' fun e => ne (e ▸ rfl)]
  have watched : IsWiring fun z : α × Matrix (Fin k) (Fin k) 𝔽 × HashInput => z.2.2 := IsWiring.id.snd.snd
  have simulated := runsIn_simulation (γ := α × Matrix (Fin k) (Fin k) 𝔽 × HashInput) output (fun O x => ⟨_, run O x⟩) IsWiring.id.fst
    (knownPoint (insert seed seeds) points) (box := fun z => Hashes.box (O₀.withMatrix seed z.2.1))
    (fun | ⟨.G, p⟩ => IsWiring.ite (β := 𝔽) _ (IsWiring.id.snd.fst.entry _ _) (.const _)
         | ⟨.F, p⟩ => IsWiring.const (β := Tag × Key) (O₀.2 p))
    (o := oracleF) watched
  refine (simulated.samples.mono ?_).congr fun z => ?_
  · have := accessSteps_knownPoint ((Finset.card_insert_le seed _).trans (Nat.succ_le_succ few_seeds)) few_points
    generalize 2 * (_ + hashes.accessSteps oracleF) = table at this ⊢
    have : (table + 2 : ℝ) ≤ 43 * 2 ^ 30 * (m + 1) := by exact_mod_cast this
    rw [size_prod, size_bool]
    push_cast at cost ⊢
    linarith
  · refine (congrArg (Law.map · fun r : State V × Bool => (result z.1 r.1, r.2))
      (Dialogue.lazy_eq (dialogue (write z.1) steps program .start) _ ⟨oracleF, z.2.2⟩)).trans ?_
    rw [← law_equiv Hashes.box, law_bind, Law.bind_map]
    refine Law.bind_congr _ fun O => ?_
    rw [Law.map_map, Law.map_map, fill_knownPoint, Hashes.fix_withMatrix]
    refine Law.map_congr _ fun r => congrArg (Prod.mk _) (Bool.eq_iff_iff.2 ?_)
    simp only [Bool.or_eq_true, decide_eq_true_eq, mem_queriesToF]
    exact or_congr_left (Table.isSome_ofOracle.trans (F_mem_range_knownPoint _))

end EarlyWarning
