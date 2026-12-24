import ShannonKEM.Quantum.Simulation.Labels
import ShannonKEM.Quantum.Simulation.SharedLookUp
import ShannonKEM.Quantum.Simulation.StoredGadgets
/-!
# From one run to a batch

Every run of a batch makes the same preparation with its own label, and has its own copy of the small
gadgets. Only the look-up in the table is made for all runs together.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω Ω' B In ι κ Y : Type} {R : Ω → RandomFunction} {ν m n g g' d d' : ℕ}

section
variable {π : Ω' → Ω} {K T : Set (Item Ω)} {K' : Set (Item Ω')}

theorem bitsOf_pull (kept : ∀ i ∈ K, i.pull π ∈ K') {v : Ω → Bits ι} (h : bitsOf v ⊆ K) :
    bitsOf (fun ω => v (π ω)) ⊆ K' := bitsOf_subset.2 fun i => kept _ (h ⟨i, rfl⟩)

theorem tableOf_pull (kept : ∀ i ∈ K, i.pull π ∈ K') [Fintype ι] [Fintype κ] {T : Ω → Bits ι → Bits κ}
    (h : tableOf T ∈ K) : tableOf (fun ω => T (π ω)) ∈ K' := kept _ h

private theorem pulled_bits (v : Ω → Bits ι) : Item.pull π '' bitsOf v = bitsOf fun ω => v (π ω) :=
  Set.ext fun _ => ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩, by rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩⟩

/-- A circuit can be repeated in a situation that has more to it. -/
theorem Derives.repeated (h : Derives R n K T) :
    Derives (fun ω => R (π ω)) n (Item.pull π '' K) (Item.pull π '' T) := by
  induction h with
  | none => exact Derives.mono .none le_rfl (Set.empty_subset _) fun _ => .inl
  | const b => rw [pulled_bits]; exact (Derives.const b).mono le_rfl (Set.empty_subset _) fun _ => .inr
  | gate op x => rw [pulled_bits, pulled_bits]; exact .gate op fun ω => x (π ω)
  | query x => rw [pulled_bits, pulled_bits]; exact .query fun ω => x (π ω)
  | load T x =>
    rw [pulled_bits]
    exact (Derives.load (fun ω => T (π ω)) fun ω => x (π ω)).mono le_rfl (Set.insert_subset
      ⟨_, .inl rfl, rfl⟩ (bitsOf_subset.2 fun i => ⟨_, .inr ⟨i, rfl⟩, rfl⟩)) fun _ => .inr
  | trans _ _ first second => exact first.trans second
  | mono _ le sub sub' ih =>
    exact ih.mono le (fun _ ⟨i, hi, same⟩ => ⟨i, sub hi, same⟩)
      fun _ ⟨i, hi, same⟩ => Or.imp (⟨i, ·, same⟩) (⟨i, ·, same⟩) (sub' hi)

/-- So can a preparation. -/
theorem Prepares.repeated {K₀ K₀'} (h : Prepares R K₀ n K) (before : Prepares (fun ω => R (π ω)) K₀' m K')
    (kept : ∀ i ∈ K₀, i.pull π ∈ K') :
    ∃ K'', K' ⊆ K'' ∧ (∀ i ∈ K, i.pull π ∈ K'') ∧ Prepares (fun ω => R (π ω)) K₀' (m + n) K'' := by
  induction h with
  | start => exact ⟨K', fun _ => id, kept, before⟩
  | le _ le ih =>
    obtain ⟨K₁, sub, kept, h⟩ := ih
    exact ⟨K₁, sub, kept, h.le (by omega)⟩
  | @compute _ _ c K u _ known ih =>
    obtain ⟨K₁, sub, kept, h⟩ := ih
    have again : Known (fun ω => R (π ω)) (Item.pull π '' K) c fun ω => u (π ω) := by
      rw [Known, ← pulled_bits]; exact Derives.repeated known
    refine ⟨_, fun _ hi => .inl (sub hi), ?_,
      (h.compute (again.more fun _ ⟨i, hi, same⟩ => same ▸ kept i hi)).le (by omega)⟩
    rintro _ (hi | ⟨i, rfl⟩)
    exacts [.inl (kept _ hi), .inr ⟨i, rfl⟩]
  | store T address _ known support ih =>
    obtain ⟨K₁, sub, kept, h⟩ := ih
    refine ⟨_, fun _ hi => .inr (sub hi), ?_, (Prepares.store (fun ω => T (π ω)) (fun e ω => address e (π ω)) h
      (fun e => bitsOf_pull kept (known e)) fun ω => support (π ω)).le (by omega)⟩
    rintro _ (rfl | hi)
    exacts [.inl rfl, .inr (kept _ hi)]

end

/-- A single run is given its label and the input of the test. -/
abbrev OneRun (B : Type) : Type := Situation (Fin 396 ⊕ B)

abbrev OneRun.label (ω : OneRun B) : Label := fun p => ω.2 (inl p)
abbrev OneRun.input (ω : OneRun B) : Bits B := fun b => ω.2 (inr b)
abbrev OneRun.function (ω : OneRun B) : RunFunction := runFunction ω.1 ω.label

/-- One gadget, with `g` gates for each run, answers a query of each of `ν` runs that have the same input. -/
def CanAddTogether [Fintype κ] (ν : ℕ) (K : Set (Item (OneRun B))) (g d : ℕ)
    (F : OneRun B → Bits ι → Bits κ) : Prop :=
  ∃ φ, Signs (W := Fin ν × BitsIn K) (ν * g) d φ ∧
    ∀ R x (labels : Fin ν → Label) (z : Bits (Fin ν × (ι ⊕ κ))),
      φ R (fun p => p.2.1 (R, labels p.1 ⧺ x)) z =
        ∑ i, ∑ o, z (i, inr o) * F (R, labels i ⧺ x) (fun p => z (i, inl p)) o

section
variable [Fintype κ] {K : Set (Item (OneRun B))} {F F' : OneRun B → Bits ι → Bits κ}

theorem CanAddTogether.congr (h : CanAddTogether ν K g d F) (gates : g ≤ g') (depth : d ≤ d')
    (same : ∀ ω x, F ω x = F' ω x) : CanAddTogether ν K g' d' F' :=
  have ⟨φ, gadget, spec⟩ := h
  ⟨φ, Gadget.mono gadget (mul_le_mul_of_nonneg_left (Nat.cast_le.2 gates) (Nat.cast_nonneg _))
    (Nat.cast_le.2 depth), fun _ _ _ _ => by simp only [spec, same]⟩

/-- Each run answers its own query. -/
theorem CanAdd.together (h : CanAdd Prod.fst K g d F) : CanAddTogether ν K g d F :=
  have ⟨_, gadget, spec⟩ := h
  ⟨_, (Gadget.parallel (J := Fin ν) gadget Prod.mk (fun _ _ h => h) Prod.mk).signs (by simp) le_rfl
    fun _ _ _ => rfl, fun R x labels z => Finset.sum_congr rfl fun i _ =>
    Eq.trans (congrArg _ (funext (by rintro (_ | _) <;> rfl)))
      (spec (R, labels i ⧺ x) (fun p => z (i, inl p)) fun o => z (i, inr o))⟩

/-- **Sharing the look-up.** Each run computes an address, one network fetches all the entries, and each
run finishes its answer. The table may depend on the common input, but not on the label. -/
theorem CanWrite.thenShare [Fintype Y] {address : Bits ι → Bits (Fin 43)}
    {finish : OneRun B → Bits (ι ⊕ Y) → Bits κ} {y ω μ chunks : ℕ}
    (first : CanWrite Prod.fst K g d fun _ => address) (last : CanAdd Prod.fst K g' d' finish)
    (constants : HasConstants K) (table : Bits B → Bits (Fin 43) → Bits Y)
    (stored : ∀ a, bitsOf (fun run : OneRun B => table run.input a) ⊆ K) (length : Fintype.card Y = y)
    (sizes : 0 < ω ∧ ω ≤ 27 ∧ μ ≤ 30 ∧ chunks ≤ 2 ^ 30 ∧ y ≤ 1500) (D : Finset (Bits (Fin 43)))
    (room : D.card < chunks * (2 ^ μ - 2 ^ ω)) (support : ∀ x, ∀ a ∉ D, table x a = 0)
    (share : sharedGates 43 y ω μ chunks ≤ 2 ^ ω * n) :
    CanAddTogether (2 ^ ω) K (g + n + g') (d + 7700 + d')
      fun run q => finish run (q ⧺ table run.input (address q)) := by
  obtain ⟨⟨f, gadget, spec⟩, φ, gadget', spec'⟩ := And.intro first last
  have keeper : Fin (2 ^ ω) := ⟨0, Nat.two_pow_pos ω⟩
  obtain ⟨fetch, network, fetched⟩ := Gadget.sharedLookUp (W := Fin (2 ^ ω) × BitsIn K) (μ := μ)
    (Fintype.card_fin (2 ^ ω)) (Fintype.card_fin 43) length (by omega) D room
    (fun b => (keeper, ⟨_, constants b⟩))
    fun a o => (keeper, ⟨fun run : OneRun B => table run.input a o, stored a ⟨o, rfl⟩⟩)
  have addresses := (Gadget.parallel gadget (fun (i : Fin (2 ^ ω)) p => (i, (inl p : ι ⊕ κ)))
    (by rintro ⟨_, _⟩ ⟨_, _⟩; simp) Prod.mk).congr le_rfl le_rfl (fun _ _ _ _ => rfl)
    (φ' := fun _ _ _ => 0) fun _ _ _ => Finset.sum_const_zero
  have answers := Gadget.parallel gadget' (ι' := Fin (2 ^ ω) × (ι ⊕ κ) ⊕ Fin (2 ^ ω) × Y)
    (fun i => Sum.map (fun p => (i, inl p)) (Prod.mk i) ⧺ fun o => inl (i, inr o))
    (by rintro ⟨_, (_ | _) | _⟩ ⟨_, (_ | _) | _⟩ <;> simp) Prod.mk
  refine ⟨_, ((Gadget.into addresses network).andThen answers).signs ?_ (by push_cast; rfl)
    fun _ _ _ => zero_add _, fun R x labels z => Finset.sum_congr rfl fun i _ => ?_⟩
  · have := (Nat.cast_le (α := ℝ)).2 share
    rw [Fintype.card_fin]
    push_cast at this ⊢
    linarith
  refine Eq.trans (congrArg _ (funext ?_)) (spec' (R, labels i ⧺ x) _ fun o => z (i, inr o))
  rintro ((_ | o) | _)
  · rfl
  · refine (fetched R (fun p => p.2.1 (R, labels p.1 ⧺ x)) (fun _ => rfl)
      (fun a other => congrFun (support x a other)) _ i o).trans ?_
    exact congrArg (table x · o) (spec (R, labels i ⧺ x) fun p => z (i, inl p))
  · rfl

end

variable {I : QuantumInterface} [∀ k, Fintype (I.Query k)] [∀ k, Fintype (I.Answer k)]

/-- **A batch consists of copies of one run.** -/
theorem Prepares.batch {O : RunFunction → Bits B → I.Oracles} {x : RunFunction → Bits B → Bits In}
    {K : Set (Item (OneRun B))} {setup a : ℕ} (prepare : Prepares Prod.fst (bitsOf Prod.snd) setup K)
    (input : bitsOf (fun ω : OneRun B => x ω.function ω.input) ⊆ K)
    (classical : ∀ k, ∃ n, Fintype.card (I.Query k) + n + Fintype.card (I.Answer k) ≤ a * I.cost k ∧
      ∀ (Ω : Type) (π : Ω → OneRun B) (K' : Set (Item Ω)), (∀ j ∈ K, j.pull π ∈ K') →
        Evaluates (fun ω => (π ω).1) K' n fun ω => O (π ω).function (π ω).input k)
    (quantum : CanAddTogether ν K g d fun ω => O ω.function ω.input I.hash) :
    CanSupplyBatch ν O x setup a (g + 2 * Fintype.card (I.Answer I.hash)) (d + 2) := by
  let run (i : Fin ν) (ω : Batch ν B) : OneRun B := (ω.1, (fun p => ω.2 (inl (i, p))) ⧺ commonInput ω)
  have some (s : Finset (Fin ν)) : ∃ K', bitsOf Prod.snd ⊆ K' ∧ (∀ i ∈ s, ∀ j ∈ K, j.pull (run i) ∈ K') ∧
      Prepares Prod.fst (bitsOf Prod.snd) (s.card * setup) K' := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, fun _ => id, by simp, Prepares.start.le (Nat.zero_le _)⟩
    | insert i s new ih =>
      obtain ⟨K₁, given, earlier, h⟩ := ih
      obtain ⟨K₂, sub, kept, h⟩ := prepare.repeated (π := run i) h (by
        rintro _ ⟨p | b, rfl⟩
        exacts [given ⟨inl (i, p), rfl⟩, given ⟨inr b, rfl⟩])
      refine ⟨K₂, fun _ hj => sub (given hj), fun i' hi j hj => ?_,
        h.le (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul])⟩
      rcases Finset.mem_insert.1 hi with rfl | old
      exacts [kept j hj, sub (earlier i' old j hj)]
  obtain ⟨K', -, kept, h⟩ := some Finset.univ
  replace kept (i) := kept i (Finset.mem_univ i)
  obtain ⟨φ, gadget, spec⟩ := quantum
  refine ⟨K', h.le (by simp), fun i => bitsOf_pull (kept i) input, fun i k => ?_, _,
    Gadget.mono (Gadget.within gadget id injective_id
      fun p => (⟨fun ω => p.2.1 (run p.1 ω), kept p.1 _ p.2.2⟩ : BitsIn K')) (by push_cast; linarith)
      (by push_cast; linarith),
    fun ω z => spec ω.1 (commonInput ω) (fun i p => ω.2 (inl (i, p))) z⟩
  obtain ⟨n, cheap, evaluates⟩ := classical k
  exact ⟨n, cheap, fun Ω π K'' pulled => evaluates Ω (fun ω => run i (π ω)) K'' fun j hj => by
    cases j <;> exact pulled _ (kept i _ hj)⟩

end ShannonKEM.KEM.Simulation
