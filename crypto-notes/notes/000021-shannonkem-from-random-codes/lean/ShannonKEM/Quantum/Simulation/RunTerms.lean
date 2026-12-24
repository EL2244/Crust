import ShannonKEM.Quantum.Simulation.Changes
import ShannonKEM.Quantum.Simulation.StoredGadgets
import ShannonKEM.Quantum.Simulation.Terms
import ShannonKEM.Quantum.Solver.Batches
/-!
# The common block and the term of a run

The runs of a batch recombine one input with different matrices `Θ`. So each block of a row is the sum of
a *common block*, its value for `Θ = 0`, and the *term of the run*. The shared table holds the common
block and a few extra bits, from which each run computes its term.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params
variable {Ω B Block ι κ : Type} {P : Params} {width w : ℕ} {R : Ω → RandomFunction} {K : Set (Item Ω)}

/-- The input of the test in the run with the matrix `Θ`. -/
def recombined (cell : B → Block × Fin width) (Θ : Fin width → Bits (Fin w))
    (x : Bits (B ⊕ Block × Fin w)) : Bits B :=
  fun b => x (inl b) + Θ (cell b).2 ⬝ᵥ (fun g => x (inr ((cell b).1, g)))

/-- The term of a run takes `y` extra bits of the table, and `g` gates in `d` layers. -/
structure RunTerm (changes : Bits B → Changes P) (cell : B → Block × Fin width) (w y g d : ℕ) where
  Extra : Type
  [finite : Fintype Extra]
  length : Fintype.card Extra = y
  /-- The extra bits for block `b` of row `i`. -/
  extra (x : Bits (B ⊕ Block × Fin w)) (i b : ℕ) : Bits Extra
  term (Θ : Fin width → Bits (Fin w)) (x : Bits (B ⊕ Block × Fin w)) : Bits Extra → Bits (Fin 1088)
  /-- The other entries of the table have no term. -/
  idle (Θ x) : term Θ x 0 = 0
  correct (Θ x) (i b : ℕ) (o : Fin 1088) : 1088 * b < P.k + P.ℓA →
    rowBit (changes (recombined cell Θ x) i) (1088 * b + o) =
      rowBit (changes (x ∘ inl) i) (1088 * b + o) + term Θ x (extra x i b) o
  known {Ω : Type} {R : Ω → RandomFunction} {K} {x : Ω → Bits _} (i b) :
    Known R K 0 x → Known R K (2 ^ 31) fun ω => extra (x ω) i b
  gadget {Ω : Type} (R : Ω → RandomFunction) {K} {Θ : Ω → Fin width → Bits (Fin w)} {x : Ω → Bits _} :
    HasConstants K → (∀ χ, bitsOf (Θ · χ) ⊆ K) → bitsOf x ⊆ K → CanAdd R K g d fun ω => term (Θ ω) (x ω)

attribute [instance] RunTerm.finite

theorem Known.innerProduct [Fintype ι] {n m : ℕ} {u v : Ω → Bits ι} (hu : Known R K n u)
    (hv : Known R K m v) : KnownBit R K (n + m + 2 * Fintype.card ι + 2) fun ω => ∑ i, u ω i * v ω i :=
  Known.le (Known.zipWith (· * ·) hu hv).sum (by omega)

/-! ## Slot steps -/

theorem known_slotStepChanges (sizes : P.k ≤ 2 ^ 18 ∧ P.slots ≤ 2 ^ 15 ∧ P.ℓA ≤ 128) (H : P.Hash) (seed x)
    {data : Ω → Bits P.SlotData} (known : Known R K 0 data) (i r) :
    KnownBit R K (2 ^ 20) fun ω => slotStepChanges H seed x (data ω) i r := by
  obtain ⟨c, z, linear⟩ := slotStepChanges_linear (by omega) H seed x i
  exact Known.congr (Known.gate (fun a b => a + if (finSumFinEquiv r).1 < P.k ∨ P.k ≤ i then b else 0)
    (.const fun _ => c r) ((Known.const z).innerProduct (known.comp (slotPosition r))))
    (by count_positions) fun _ _ => (linear _ r).symm

/-- A row is a sum of vectors of the input, so its term is `Θ` times the sum of their spare bits. Three
more bits say how much of the last block of the row is used. -/
theorem exists_slotTerm (sizes : P.k ≤ 2 ^ 18 ∧ P.slots ≤ 2 ^ 15 ∧ P.k % 1088 + P.ℓA ≤ 1088)
    (short : w ≤ 1088) (H : P.Hash) (seed x) :
    Nonempty (RunTerm (slotStepChanges H seed x) P.slotCell w (w + 3) (117 * w + 10200) 1400) := by
  choose c z linear using slotStepChanges_linear (by omega) H seed x
  let segment (o : Fin 1088) : Fin 3 :=
    if o.1 < P.k % 1088 then 0 else if o.1 < P.k % 1088 + P.ℓA then 1 else 2
  let used (i b : ℕ) (s : Fin 3) : Prop := b < P.k / 1088 ∨ s.1 = 0 ∨ s.1 = 1 ∧ P.k ≤ i
  have used_iff (i b) (o : Fin 1088) (hb : 1088 * b < P.k + P.ℓA) :
      used i b (segment o) ↔ 1088 * b + o < P.k + P.ℓA ∧ (1088 * b + o < P.k ∨ P.k ≤ i) := by
    simp only [used, segment]
    split_ifs <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, true_or, or_true, true_and, true_iff] <;>
      omega
  refine ⟨{
    Extra := Fin w ⊕ Fin 3
    length := by simp
    extra := fun x i b =>
      (fun g => ∑ v, z i v * x (inr ((v, Fin.ofNat 256 b), g))) ⧺ fun s => truth (used i b s)
    term := fun Θ _ e o => e (inr (segment o)) * (Θ o ⬝ᵥ (e ∘ inl))
    idle := fun _ _ => funext fun _ => zero_mul _
    correct := fun Θ x i b o hb => ?_
    known := fun i b hx => Known.le ((Known.bitwise ((Fintype.card_fin w).le.trans short) fun g =>
      Known.le (m := 2 ^ 20) ((Known.const (z i)).innerProduct
        (hx.comp fun v => inr ((v, Fin.ofNat 256 b), g))) (by count_positions)).append (.const _)) (by omega)
    gadget := fun R _ _ _ _ known _ => (answers_slotTerm (R := R) short known segment).gadget }⟩
  simp only [elim_inr, Sum.elim_comp_inl, used_iff i b o hb]
  obtain ⟨beyond, zero⟩ | ⟨r, place, bit⟩ := rowBit_cases P (1088 * b + o)
  · rw [zero, zero, truth_neg (by omega), zero_mul, add_zero]
  have inside := place ▸ (finSumFinEquiv r).2
  have cell (v) : P.slotCell (slotPosition r v) = ((v, Fin.ofNat 256 b), o) := by
    rw [show P.slotCell (slotPosition r v) = cellOf 1088 v (finSumFinEquiv r) by cases v <;> rfl, place,
      cellOf, show (1088 * b + o.1) / 1088 = b by omega]
    exact congrArg _ (Fin.ext (show (1088 * b + o.1) % 1088 = o.1 by omega))
  rw [bit, bit, linear, linear, place]
  split_ifs with active
  · rw [truth_pos ⟨inside, active⟩, one_mul, add_assoc]
    simp only [recombined, cell, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (z i _), comp_apply]
  · rw [truth_neg fun h => active h.2, zero_mul, add_zero, add_zero]

/-! ## Key steps -/

theorem known_keyStepChanges (H : P.Hash) (seed) {data : Ω → Bits P.KeyData} (known : Known R K 0 data) (i r) :
    KnownBit R K (2 ^ 20) fun ω => keyStepChanges H seed (data ω) i r := by
  unfold keyStepChanges matrixChanges
  split
  · rcases r with r | r
    · exact Known.le (Known.gate (· + ·) (.const fun _ => matrix H seed ⟨i, ‹_›⟩ r)
        (known.bit (inl (⟨i, ‹_›⟩, r)))) (by omega)
    · exact (Known.const fun _ => 0).le (by omega)
  · exact (Known.const fun _ => 0).le (by omega)

theorem CanWrite.indicators (s : ℕ) :
    CanWrite R K (2 ^ s * 4) (2 ^ s * 4) fun _ (x u : Bits (Fin s)) => truth (∀ j, x j = u j) :=
  ⟨_, Gadget.mono (Gadget.decoder s) (by push_cast; rfl) (by push_cast; rfl), fun _ _ => rfl⟩

theorem CanWrite.outer [Fintype ι] [Fintype κ] {a b : ℕ} (ha : Fintype.card ι = a) (hb : Fintype.card κ = b)
    (few : a ≤ 512 ∧ b ≤ 512) :
    CanWrite R K (6 * a * b) 42 fun _ (x : Bits (ι ⊕ κ)) (p : ι × κ) => x (inl p.1) * x (inr p.2) :=
  ⟨_, Gadget.mono (Gadget.outer ha hb few) (by push_cast; rfl) (by norm_num), fun _ _ => rfl⟩

/-- Fetch one of 2^18 rows of `Λ`, and multiply it by one of 2^8 blocks of `S`. -/
theorem canAdd_rowTimesBlock {s t : ℕ} (hs : s = 9) (ht : t = 8) (short : w ≤ 512)
    {Λ : Ω → Bits (Fin s) × Bits (Fin s) → Bits (Fin w)} {S : Ω → Bits (Fin t) × Fin w → Bits (Fin 1088)}
    (hΛ : ∀ i, bitsOf (Λ · i) ⊆ K) (hS : ∀ i, bitsOf (S · i) ⊆ K) :
    CanAdd R K (19000000 + 289000 * w) 9600 fun ω (e : Bits (Fin t ⊕ Fin s ⊕ Fin s)) o =>
      ∑ g, Λ ω (fun j => e (inr (inl j)), fun j => e (inr (inr j))) g * S ω (fun j => e (inl j), g) o := by
  have count (s) : Fintype.card (Bits (Fin s)) = 2 ^ s := by rw [Fintype.card_pi_const, ZMod.card]
  have half := CanWrite.indicators (R := R) (K := K) s
  have row := (((half.within inl inl_injective).pair (half.within inr inr_injective)).into
    (.outer (a := 512) (b := 512) (by rw [count, hs]; rfl) (by rw [count, hs]; rfl) (by omega))).into
    (.timesMatrix (n := 32768) (by rw [Fintype.card_prod, count, hs]; omega) (by omega) (Fintype.card_fin w).le hΛ)
  have block := ((((CanWrite.indicators t).within inl inl_injective).pair (row.within inr inr_injective)).into
    (.outer (a := 256) (by rw [count, ht]; rfl) (Fintype.card_fin w) (by omega))).into
    (.timesMatrix (n := 32 * w) (by rw [Fintype.card_prod, count, ht, Fintype.card_fin]; omega) (by omega)
      (Fintype.card_fin 1088).le hS)
  refine CanAdd.congr (CanWrite.canAdd (block.congr (g' := 18990000 + 289000 * w) (d' := 9599)
    (by subst hs ht; omega) (by subst hs ht; omega) fun ω e o => ?_)) (by count_positions) le_rfl
    fun _ _ => rfl
  simp only [Fintype.sum_prod_type, elim_inl, elim_inr, mul_assoc, ← Finset.mul_sum, sum_indicators,
    truth_pos (Finset.mem_univ _), one_mul]

/-- The term of row `i` is row `i` of `Θ`, times the spare bits of the columns in the block. The extra bits
name the block and the row. -/
theorem exists_keyTerm (sizes : P.k ≤ 2 ^ 18 ∧ P.ℓA ≤ 128) (short : w ≤ 512) (H : P.Hash) (seed) :
    Nonempty (RunTerm (keyStepChanges H seed) P.keyCell w 26 (19000000 + 289000 * w) 9600) := by
  obtain ⟨s, t, hs, ht⟩ : ∃ s t, s = 9 ∧ t = 8 := ⟨_, _, rfl, rfl⟩
  obtain ⟨row⟩ : Nonempty (Fin 262144 ≃ Bits (Fin s) × Bits (Fin s)) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_pi_const]; simp [hs])⟩
  -- The name 0 goes to a block beyond the end of the row.
  obtain ⟨block, last⟩ : ∃ block : Fin 256 ≃ Bits (Fin t), block.symm 0 = 255 := by
    obtain ⟨e⟩ : Nonempty (Fin 256 ≃ Bits (Fin t)) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_pi_const]; simp [ht])⟩
    exact ⟨e.trans (Equiv.swap (e 255) 0), by simp⟩
  let spare (x : Bits (P.KeyData ⊕ ((Fin P.k ⊕ Fin P.ℓA) × Fin 256) × Fin w)) (column : ℕ) (g : Fin w) : Bit :=
    if h : column < P.k then x (inr ((inl ⟨column, h⟩, 0), g)) else 0
  have none (x) (o : Fin 1088) (g) : spare x (1088 * (block.symm fun _ => 0) + o) g = 0 :=
    dite_eq_right (by rw [show (block.symm fun _ => 0) = 255 from last]; show ¬ 1088 * 255 + _ < _; omega)
  refine ⟨{
    Extra := Fin t ⊕ Fin s ⊕ Fin s
    length := by simp [hs, ht]
    extra := fun _ i b => if i < P.k
      then block (Fin.ofNat 256 b) ⧺ (row (Fin.ofNat _ i)).1 ⧺ (row (Fin.ofNat _ i)).2 else 0
    term := fun Θ x e o => ∑ g, Θ (row.symm (fun j => e (inr (inl j)), fun j => e (inr (inr j)))) g *
      spare x (1088 * (block.symm fun j => e (inl j)) + o) g
    idle := fun _ _ => funext fun _ => by simp only [Pi.zero_apply, none, mul_zero, Finset.sum_const_zero]
    correct := fun Θ x i b o hb => ?_
    known := fun _ _ _ => (Known.const _).le (by omega)
    gadget := fun R _ Θ x constants hΘ hx => canAdd_rowTimesBlock hs ht short
      (Λ := fun ω u => Θ ω (row.symm u)) (S := fun ω p o => spare (x ω) (1088 * block.symm p.1 + o) p.2)
      (fun _ => hΘ _) fun p => bitsOf_subset.2 fun o => by
        simp only [spare]
        split_ifs
        exacts [hx ⟨_, rfl⟩, constants 0] }⟩
  simp only [keyStepChanges, matrixChanges]
  split_ifs with first
  swap
  · simp only [Pi.zero_apply, none, mul_zero, Finset.sum_const_zero, add_zero]
  have number : (Fin.ofNat 256 b).1 = b := Nat.mod_eq_of_lt (by omega)
  simp only [elim_inl, elim_inr, Prod.mk.eta, Equiv.symm_apply_apply, number, rowBit, spare,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  split_ifs with inside
  · simp only [bitAt_of_lt _ inside, Pi.add_apply, recombined, keyCell, cellOf, dotProduct, add_assoc,
      show i / 262144 = 0 by omega]
    rfl
  · simp only [mul_zero, Finset.sum_const_zero, add_zero]

end ShannonKEM.KEM.Simulation
