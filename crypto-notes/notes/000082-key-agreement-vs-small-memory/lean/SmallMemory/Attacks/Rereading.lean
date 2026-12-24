import SmallMemory.Attacks.Reachable
import SmallMemory.Attacks.Classical

/-!
# The cost of rereading (Section 5.1)

To look up some names, Eve makes a pass over the table. She opens its rows in `B` batches, and each batch takes a pass over each of
the four children. So a level multiplies her queries by `4 B`, and adds one batch to her memory. Sorting is the case `B = 1`.
-/

noncomputable section
namespace SmallMemory.Attacks
open Finset
variable {n h t v m q k B : ℕ} {τ : Transcript n h}

/-- With `q` queries Eve looks up any names at the vertex `(t, v)`. She needs a cell for each name, and `m` more bits. -/
def HasPass (τ : Transcript n h) (t v m q : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (names : ι → ZMod (size n h (t + 1))),
    Learns (Run.hash (τ := τ)) (Fintype.card ι * cell n + m) q fun r x => r.lookup t v (names x)

/-- With `m` bits Eve opens any `k` rows of the vertex `(t, v)`. She makes a query for each row, and `q` more. -/
def OpensBatches (τ : Transcript n h) (t v k m q : ℕ) : Prop :=
  ∀ batch : Finset (ZMod (size n h t)), #batch ≤ k →
    Learns (Run.hash (τ := τ)) m (q + #batch) fun r (i : batch) => r.content t v i

theorem opensBatches_leaf (hv : v < width n h 0) : OpensBatches τ 0 v k (k * cell n) 0 := fun batch small => by
  obtain ⟨ask, read, opened⟩ := content_leaf τ hv
  have fits : Fits (Unit × (batch → Output n)) (k * cell n) :=
    ((Fits.unit (a := 0)).prod (fits_output.pi batch)).mono (by rw [zero_add, Fintype.card_coe]; gcongr)
  exact (((Learns.const (q := 0) ()).queries fits fun _ i => ask i).mono le_rfl (by simp)).map
    (fun s (i : batch) => read i (s.2 i)) fun r => funext fun i => opened r i

/-- For each batch she makes one pass over each child, and keeps the tokens that the batch needs. -/
theorem opensBatches_parent (ht : t < h) (hv : v < width n h (t + 1)) (children : ∀ ℓ : Fin 4, HasPass τ t (4 * v + ℓ) m q) :
    OpensBatches τ (t + 1) v k (5 * (k * cell n) + m) (4 * q) := fun batch small => by
  obtain ⟨needs, ask, read, opened⟩ := content_parent τ ht hv
  have cells : Fintype.card batch * cell n ≤ k * cell n := by rw [Fintype.card_coe]; gcongr
  have tokens := Learns.tuple (fits_token.pi batch) fun ℓ => children ℓ fun i : batch => needs ℓ i
  have answers := tokens.queries ((((fits_token.pi batch).tuple 4).prod (fits_output.pi batch)).mono (by omega))
    fun tokens (i : batch) => ask i (tokens · i)
  exact (answers.mono (by omega) (by simp)).map (fun s (i : batch) => read i (s.1 · i) (s.2 i))
    fun r => funext fun i => opened r i

/-- Batch number `b` out of `B`. -/
def batch (M : ℕ) [NeZero M] (B b : ℕ) : Finset (ZMod M) := {i | i.val % B = b}

theorem card_batch_le (M : ℕ) [NeZero M] (B b : ℕ) : #(batch M B b) ≤ M / B + 1 := by
  refine (card_le_card_of_injOn (t := range (M / B + 1)) (·.val / B) (fun i _ => ?_) fun i hi j hj e => ?_).trans (card_range _).le
  · exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.val_lt.le))
  · simp only [batch, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj e
    exact ZMod.val_injective M (by rw [← Nat.div_add_mod i.val B, ← Nat.div_add_mod j.val B, hi, hj, e])

/-- A pass opens the batches one after the other, and keeps only the tokens that are wanted. -/
theorem OpensBatches.hasPass (opens : OpensBatches τ t v k m q) (hB : 0 < B) (hk : size n h t / B + 1 ≤ k) :
    HasPass τ t v m (B * q + size n h t) := fun {ι} _ names => by
  have after (b : ℕ) : Learns (Run.hash (τ := τ)) (Fintype.card ι * cell n + m) (∑ c ∈ range b, (q + #(batch (size n h t) B c)))
      fun r x => tokenAmong (r.content t v '' {i | i.val % B < b}) (names x) := by
    induction b with
    | zero => exact (Learns.const ()).map (fun _ _ => none) fun r => by simp [tokenAmong]
    | succ b ih =>
      rw [sum_range_succ]
      refine (ih.pair (fits_token.pi ι) (opens (batch _ B b) ((card_batch_le _ B b).trans hk))).map
        (fun s x => (s.1 x).or (tokenAmong (Set.range s.2) (names x))) fun r => funext fun x => ?_
      have rows : {i : ZMod (size n h t) | i.val % B < b + 1} = {i | i.val % B < b} ∪ ↑(batch (size n h t) B b) :=
        Set.ext fun i => by simp [batch]; omega
      rw [rows, r.tokenAmong_union, Set.image_eq_range _ (batch (size n h t) B b : Set (ZMod (size n h t)))]
      rfl
  have total : ∑ c ∈ range B, #(batch (size n h t) B c) = size n h t :=
    (card_eq_sum_card_fiberwise fun i _ => mem_range.2 (Nat.mod_lt _ hB)).symm.trans (ZMod.card _)
  simpa [sum_add_distrib, total, Nat.mod_lt _ hB, Run.lookup] using after B

/-- `T_t`, the number of queries in a pass at level `t`. -/
def passQueries (n B : ℕ) : ℕ → ℕ
  | 0 => 2 ^ n
  | t + 1 => B * (4 * passQueries n B t) + 2 ^ (n + 1)

theorem passQueries_le (hB : 0 < B) (t : ℕ) : 3 * passQueries n B t + 2 * 2 ^ n ≤ 5 * (2 ^ n * (4 * B) ^ t) := by
  induction t with
  | zero => simp only [passQueries, pow_zero]; omega
  | succ t ih =>
    rw [passQueries, pow_succ, pow_succ]
    linarith [Nat.mul_le_mul_left B ih, Nat.le_mul_of_pos_left (2 ^ n) hB]

/-- At any moment she holds one batch for each level above the leaves, whose rows she opens one at a time. -/
theorem hasPass (τ : Transcript n h) (hB : 0 < B) (ht : t ≤ h) (hv : v < width n h t) :
    HasPass τ t v (t * (5 * ((2 ^ (n + 1) / B + 1) * cell n)) + 2 * cell n) (passQueries n B t) := by
  induction t generalizing v with
  | zero =>
    intro ι _ names
    exact ((opensBatches_leaf (k := 2) hv).hasPass n.two_pow_pos (by simp) names).mono (by simp) (by simp [passQueries])
  | succ t ih =>
    intro ι _ names
    have opens := opensBatches_parent (k := 2 ^ (n + 1) / B + 1) ht hv fun ℓ => ih (by omega) (child_lt_width ht hv ℓ)
    have rows : size n h (t + 1) ≤ 2 ^ (n + 1) := size_le (by omega)
    exact (opens.hasPass hB (Nat.succ_le_succ (Nat.div_le_div_right rows)) names).mono (le_of_eq (by ring))
      (Nat.add_le_add_left rows _)

/-- The bits that the whole attack keeps. -/
def rereadingBits (n h B : ℕ) : ℕ := h * (5 * ((2 ^ (n + 1) / B + 1) * cell n)) + (n + 3) * cell n

/-- One pass over each of the top vertices, and one more query. -/
theorem learns_key (τ : Transcript n h) (hB : 0 < B) :
    Learns (Run.hash (τ := τ)) (rereadingBits n h B) (n * passQueries n B h + 1) Run.key := by
  obtain ⟨ask, key⟩ := key_eq_hash τ
  have tokens := Learns.tuple fits_token fun v : Fin n =>
    (hasPass τ hB le_rfl (v := v) (by simp) fun _ : Unit => τ.names v).map (· ()) fun _ => rfl
  refine ((tokens.query ((fits_token.tuple n).mono (Nat.le_add_right _ _)) ask fun _ y => y).map id key).mono ?_ le_rfl
  rw [rereadingBits, Fintype.card_unit]
  exact le_of_eq (by ring)

theorem rereadingBits_le (hn : 40 ≤ n) (hB : 0 < B) (hBN : B ≤ 2 ^ n) :
    ((2 * n ^ 3 + rereadingBits n h B : ℕ) : ℝ) ≤ 30 * (h * n ^ 2 * N n / B + n ^ 3) := by
  have rows : ((2 ^ (n + 1) / B + 1 : ℕ) : ℝ) ≤ 3 * N n / B := by
    have : (2 ^ (n + 1) / B + 1) * B ≤ 3 * 2 ^ n := by have := Nat.div_mul_le_self (2 ^ (n + 1)) B; rw [Nat.succ_mul]; omega
    rw [le_div_iff₀ (Nat.cast_pos.2 hB), N]
    exact_mod_cast this
  have bits : 2 * n ^ 3 + rereadingBits n h B ≤
      2 * n ^ 3 + (h * (5 * ((2 ^ (n + 1) / B + 1) * (2 * n ^ 2))) + 14 * n * (2 * n ^ 2)) := by
    have := cell_le (n := n) (by omega)
    unfold rereadingBits
    gcongr
    omega
  refine (Nat.cast_le.2 bits).trans ?_
  generalize 2 ^ (n + 1) / B + 1 = k at rows
  push_cast
  calc _ ≤ 2 * (n : ℝ) ^ 3 + (h * (5 * (3 * N n / B * (2 * n ^ 2))) + 14 * n * (2 * n ^ 2)) := by gcongr
    _ = _ := by ring

/-- The attack, for an eavesdropper whose view contains the transcript and who outputs any function of her view and the key. -/
theorem exists_rereader (hn : 40 ≤ n) (hB : 0 < B) (hBN : B ≤ 2 ^ n) {View Out : Type} [Nonempty Out] (fits : Fits Out (cell n))
    (transcript : View → Transcript n h) (output : View → Output n → Out) :
    ∃ E : ClassicalEavesdropper (Input n) (Output n) View Out,
      E.queries ≤ 2 * n * 2 ^ n * (4 * B) ^ h ∧ E.memory ≤ 30 * (h * n ^ 2 * N n / B + n ^ 3) ∧
      ∀ H view, ∀ o ∈ (construction n h H).support, transcript view = o.transcript → E.run H view = output view o.aliceKey := by
  obtain ⟨E, queries, memory, finds⟩ := exists_classicalEavesdropper
    (fun view => (learns_key (transcript view) hB).map (output view) fun _ => rfl)
    (fits.mono (le_add_left (Nat.le_mul_of_pos_left _ (by omega))))
  refine ⟨E, ?_, ((fits_query hn).prod memory).logb_card_le.trans (rereadingBits_le hn hB hBN), fun H view o ho sees => ?_⟩
  · have : passQueries n B h + 1 ≤ 2 * (2 ^ n * (4 * B) ^ h) := by
      have := passQueries_le (n := n) hB h
      have := n.two_pow_pos
      omega
    linarith [Nat.mul_le_mul_left n this]
  · obtain ⟨r, rfl, key⟩ : ∃ r : Run (transcript view), r.hash = H ∧ r.key = o.aliceKey := sees ▸ Run.exists_of_mem_support ho
    rw [finds, key]

end Attacks

open Attacks in
/-- **Proposition 5.1.** -/
theorem rereading : Rereading := fun _ _ _ hn _ hB hBN =>
  (exists_rereader hn hB hBN fits_output id fun _ key => key).imp fun _ ⟨queries, memory, finds⟩ =>
    ⟨queries, memory, fun H o ho => finds H _ o ho rfl⟩

end SmallMemory
