import ShannonKEM.Quantum.Simulation.Network.Switches
/-!
# The sum of the entries below each key

A table has entries with keys in increasing order. Each of many queries is to receive the sum of the
entries whose keys are smaller than its own. We sort the queries, merge them with the entries, take prefix
sums, and send the results back. A long table is cut into chunks, each with its own merge.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Turns
open Sum Function Finset
variable {Ω Y : Type} [Fintype Y] {a b ν L κ n chunks : ℕ}

/-- The sum of many registers is the last of their prefix sums. -/
theorem sum {m : ℕ} (pos : 0 < m) (few : m ≤ 2 ^ n) (v : Ω → Fin m → Bits Y) :
    Turns (Fintype.card Y * (4 * (2 ^ n - 1))) (4 * n) (fun ω => uncurry (v ω)) fun ω o => ∑ i, v ω i o :=
  (prefixSums_of few v).rewire id (Prod.mk ⟨m - 1, by omega⟩) (fun _ _ => rfl)
    fun _ _ => sum_congr rfl fun j _ => ite_eq_left (Nat.le_sub_one_of_lt j.2)

/-- One chunk of `L` entries, and `ν` sorted queries. -/
theorem sumsBelow_sorted (total : ν + L = 2 ^ (b + 1)) (q : Ω → Fin ν → ℕ) (k : Ω → Fin L → ℕ)
    (v : Ω → Fin L → Bits Y) (sorted : ∀ ω, Monotone (q ω) ∧ Monotone (k ω))
    (short : ∀ ω j, q ω j < 2 ^ κ) (short' : ∀ ω i, k ω i < 2 ^ κ) (untied : ∀ ω i j, k ω i ≠ q ω j) :
    Turns (2 ^ (b + 1) * ((b + 1) * (2 * Fintype.card Y + 4 * κ + 14) + 4 * Fintype.card Y))
      (16 * (b + 1) + 8 * κ + Fintype.card Y + 16)
      (fun ω => digits κ (q ω) ⧺ digits κ (k ω) ⧺ uncurry (v ω))
      fun ω => uncurry fun j o => ∑ i, if k ω i < q ω j then v ω i o else 0 := by
  obtain ⟨N, rank, merges⟩ := Network.exists_merger total
  let x ω := q ω ⧺ k ω
  let data ω : Fin ν ⊕ Fin L → Bits Y := 0 ⧺ v ω
  let settings ω := N.settings (b + 1) (x ω)
  -- `item ω i` is the query or entry that comes to stand at place `i`.
  let item ω := rank.trans (N.order (x ω) (b + 1))
  let sums ω (i : Fin (2 ^ (b + 1))) o := ∑ j, if j ≤ i then data ω (item ω j) o else 0
  have start : Turns 0 0 (fun ω => digits κ (q ω) ⧺ digits κ (k ω) ⧺ uncurry (v ω))
      fun ω => uncurry (data ω) ⧺ digits κ (x ω) := by
    refine pad (inr ∘ Prod.map inl id ⧺ inr ∘ Prod.map inr id ⧺ inl ∘ Prod.map inr id)
      (by rintro _ (_ | _ | _) <;> rfl) ?_
    rintro ω (⟨j | i, o⟩ | ⟨j | i, o⟩) unused
    exacts [rfl, (unused (inr (inr (i, o))) rfl).elim, (unused (inl (j, o)) rfl).elim,
      (unused (inr (inl (i, o))) rfl).elim]
  have keys : Turns _ _ (fun ω => uncurry (data ω) ⧺ digits κ (x ω)) fun ω =>
      settings ω ⧺ uncurry (data ω) :=
    ((compare N (b + 1) x fun ω => Sum.forall.2 ⟨short ω, short' ω⟩).beside fun ω =>
      uncurry (data ω)).rewire
      id (inr ∘ inl ⧺ inl) (fun _ _ => rfl) (by rintro _ (_ | _) <;> rfl)
  have middle : Turns _ _ (fun ω => uncurry fun p => data ω (N.order (x ω) (b + 1) p))
      fun ω => uncurry fun p => sums ω ((item ω).symm (N.order (x ω) (b + 1) p)) :=
    (prefixSums_of le_rfl fun ω i => data ω (item ω i)).rewire (Prod.map rank id) (Prod.map rank.symm id)
      (fun _ _ => rfl) (fun ω p => congrArg (sums ω · p.2) (by simp [item]))
      (rank.injective.prodMap injective_id) (rank.symm.injective.prodMap injective_id)
  refine mono (((((start.trans keys).trans (forward N (b + 1) x data)).trans
    (middle.beside settings)).trans
    (backward N (b + 1) x fun ω p => sums ω ((item ω).symm p))).rewire id
      (Prod.map inl id) (fun _ _ => rfl) ?_)
    (by rw [Fintype.card_fin, pow_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Y)])
    (by push_cast; linarith)
  -- An entry stands before a query exactly if its key is smaller.
  rintro ω ⟨j, o⟩
  have ordered (p p') (h : (item ω).symm p ≤ (item ω).symm p') : x ω p ≤ x ω p' := by
    have : x ω (item ω _) ≤ x ω (item ω _) := merges _ _ (sorted ω).1 (sorted ω).2 h
    simpa only [Equiv.apply_symm_apply] using this
  refine ((item ω).symm.sum_comp _).symm.trans ?_
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_sum_type, sum_eq_zero fun _ _ => by simp [data], zero_add]
  exact sum_congr rfl fun i _ => if_congr
    ⟨fun h => lt_of_le_of_ne (ordered (inr i) (inl j) h) (untied ω i j),
      fun h => le_of_not_ge fun h' => h.not_ge (ordered (inl j) (inr i) h')⟩ rfl rfl

/-- **Each query receives the sum of the entries with smaller keys.** -/
theorem sumsBelow (total : 2 ^ (a + 1) + L = 2 ^ (b + 1)) (pos : 0 < chunks) (few : chunks ≤ 2 ^ n)
    (q : Ω → Fin (2 ^ (a + 1)) → ℕ) (k : Fin chunks × Fin L → ℕ) (v : Ω → Fin chunks × Fin L → Bits Y)
    (sorted : ∀ c, Monotone fun i => k (c, i)) (short : ∀ ω j, q ω j < 2 ^ κ) (short' : ∀ e, k e < 2 ^ κ)
    (untied : ∀ ω e j, k e ≠ q ω j) {S : ℕ} (stages : (a + 1) * (a + 1 + 1) / 2 = S) :
    Turns (2 ^ (a + 1) * (S * (Fintype.card Y + 4 * κ + 7) + 2 * chunks * κ +
      4 * (2 ^ n - 1) * Fintype.card Y) +
        chunks * 2 ^ (b + 1) * ((b + 1) * (2 * Fintype.card Y + 4 * κ + 14) + 4 * Fintype.card Y))
      (10 * S + 16 * (b + 1) + 16 * κ + 6 * n + 3 / 2 * Fintype.card Y + 26)
      (fun ω => (digits κ k ⧺ uncurry (v ω)) ⧺ digits κ (q ω))
      fun ω => uncurry fun j o => ∑ e, if k e < q ω j then v ω e o else 0 := by
  obtain ⟨N, sorts⟩ := Network.exists_sorter a
  rw [stages] at sorts
  let table ω := digits κ k ⧺ uncurry (v ω)
  let settings ω := N.settings S (q ω)
  let q' ω j := q ω (N.order (q ω) S j)
  have sort := ((compare N S q short).trans ((fanOut (fun ω => digits κ (q' ω)) (Fin chunks)
    (n := n) (by simpa using few)).beside settings)).beside table
  have merge := ((sumsBelow_sorted total (fun p : Ω × Fin chunks => q' p.1) (fun p i => k (p.2, i))
    (fun p i => v p.1 (p.2, i)) (fun _ => ⟨sorts _, sorted _⟩) (fun _ _ => short ..) (fun _ _ => short' _)
    fun _ _ _ => untied _ _ _).parallel Prod.mk).trans
    (sum pos few fun ω c => uncurry fun j o => ∑ i, if k (c, i) < q' ω j then v ω (c, i) o else 0)
  have connected : Turns _ _
      (fun ω => table ω ⧺ settings ω ⧺ digits κ (q' ω) ⧺ fun p : Fin chunks × _ => digits κ (q' ω) p.2)
      fun ω => settings ω ⧺ uncurry fun j o => ∑ e, if k e < q' ω j then v ω e o else 0 :=
    (merge.beside settings).rewire (inr ∘ inl ⧺ fun p => ((fun r => inr (inr (inr (p.1, r)))) ⧺
      (fun r => inl (inl ((p.1, r.1), r.2))) ⧺ fun r => inl (inr ((p.1, r.1), r.2))) p.2) id
      (by rintro _ (_ | ⟨_, _ | _ | _⟩) <;> rfl)
      (by
        rintro ω (_ | ⟨j, o⟩)
        exacts [rfl, (Fintype.sum_prod_type fun e => if k e < q' ω j then v ω e o else 0).symm])
  refine ((sort.trans connected).trans
    (backward N S q fun ω j o => ∑ e, if k e < q ω j then v ω e o else 0)).mono ?_ (by linarith)
  simp only [Fintype.card_prod, Fintype.card_fin, pow_succ _ a]
  push_cast
  linarith

end ShannonKEM.KEM.Simulation.Turns
