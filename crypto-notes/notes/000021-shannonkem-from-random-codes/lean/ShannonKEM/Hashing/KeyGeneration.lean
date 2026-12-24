import ShannonKEM.GeneralForm.Channel
import ShannonKEM.Hashing.Resampling
/-!
# Key generation in two steps

The master seed is hashed to one block. That block holds ζ and the key seed, which is expanded into a
uniform matrix seed and uniform bits for the 100 candidates.
-/
noncomputable section
namespace ShannonKEM.KEM.Params
open Classical Sum
variable {P : Params}

/-- The input at which the master seed is hashed. -/
def masterInput (s₀ : MasterSeed) : Bits P.HashInput :=
  hashInput 3 0 (slice (bitAt s₀) 0) (slice (bitAt s₀) 320) 0

@[simp] theorem useOf_masterInput (s₀ : MasterSeed) : useOf (P.masterInput s₀) = 3 := useOf_hashInput

theorem masterInput_injective : Function.Injective P.masterInput := fun s s' h => funext fun i => by
  rw [← bitAt_val s, ← bitAt_val s']
  by_cases low : i.1 < 320
  · simpa [masterInput, slice] using congrFun (congrArg seedOf h) ⟨i, low⟩
  · have := congrFun (congrArg linkOf h) ⟨i - 320, by omega⟩
    simpa only [masterInput, linkOf_hashInput, slice, Nat.add_sub_cancel' (Nat.le_of_not_lt low)] using this

/-- An input of 640 bits fills the seed and the point of a hash input. -/
theorem eq_of_fields640 (hm : 64 ≤ P.m) {a b : Bits (Fin 640)}
    (seed : (slice (bitAt a) 0 : Seed) = slice (bitAt b) 0)
    (point : (slice (bitAt a) 320 ⧺ slice (bitAt a) 576 : P.Point) =
      (slice (bitAt b) 320 ⧺ slice (bitAt b) 576)) : a = b := funext fun i => by
  rw [← bitAt_val a, ← bitAt_val b]
  by_cases low : i.1 < 320
  · simpa only [slice, Nat.zero_add] using congrFun seed ⟨i, low⟩
  by_cases middle : i.1 < 576
  · simpa only [elim_inl, slice, Nat.add_sub_cancel' (Nat.le_of_not_lt low)] using
      congrFun point (inl ⟨i - 320, by omega⟩)
  · simpa only [elim_inr, slice, Nat.add_sub_cancel' (Nat.le_of_not_lt middle)] using
      congrFun point (inr ⟨i - 576, by omega⟩)

/-- **Expand**, for the hash of the master seed. It keeps the last candidate if none passes. -/
def expand (H : P.Hash) (master : Bits (Fin 1088)) : P.SecretKey :=
  let out := stream640 H 4 (slice (bitAt master) 0)
  { seed := slice out 0
    vectors := Slots.sampleKey (t := P.t) P.k P.overlap fun r =>
      slice out (1088 * (1 + r * Scheme.blocksFor P.ℓA P.t))
    ζ := slice (bitAt master) 640 }

theorem expand_congr {H H' : P.Hash} (h : Agree 4 H H') : expand H = expand H' := by
  unfold expand
  rw [stream640_congr h]

theorem find?_eq_firstPassing {α : Type} (ok : α → Prop) : ∀ (r : ℕ) (w : ℕ → α),
    ((List.range (r + 1)).map w).find? (ok ·) =
      Option.guard (ok ·) (Scheme.firstPassing ok fun i : Fin (r + 1) => w i)
  | 0, w => by by_cases h : ok (w 0) <;> simp [Scheme.firstPassing, Option.guard, h]
  | r + 1, w => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.find?_cons,
      find?_eq_firstPassing ok r, Scheme.firstPassing]
    by_cases h : ok (w 0) <;> simp [Option.guard, h]

theorem keyGen_eq (H : P.Hash) (s₀ : MasterSeed) :
    keyGen H s₀ = if Slots.PassesOverlapTest P.overlap (expand H (H (masterInput s₀))).vectors
      then some (expand H (H (masterInput s₀))) else none := by
  have block {n : ℕ} (start : ℕ) (h : start + n ≤ 1088) :
      (slice (stream H 3 (slice (bitAt s₀) 0) (slice (bitAt s₀) 320) 0) start : Bits (Fin n)) =
        slice (bitAt (H (masterInput s₀))) start := funext fun i => by
    have lt : start + i < 1088 := by omega
    simp only [slice, stream, masterInput, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
  have guarded {α β : Type} (ok : α → Prop) (a : α) (f : α → β) :
      (Option.guard (ok ·) a).map f = if ok a then some (f a) else none := by
    by_cases h : ok a <;> simp [Option.guard, h]
  unfold keyGen
  dsimp only
  rw [block 0 (by decide), block 640 (by decide), find?_eq_firstPassing _ 99, guarded]
  simp only [expand, Slots.sampleKey, sample]
  exact if_congr Iff.rfl rfl rfl

/-- The key seed expands to a uniform matrix seed and to vectors sampled from uniform bits. -/
theorem ex_expand (small : P.ℓA * P.t ≤ 2 ^ 32) (master : Bits (Fin 1088)) (φ : P.SecretKey → ℝ) :
    (unif P.Hash).ex (fun H => φ (expand H master)) =
      (unif Seed).ex fun seed => (unif (Slots.Samples P.ℓA P.t)).ex fun x =>
        φ ⟨seed, Slots.sampleKey P.k P.overlap x, slice (bitAt master) 640⟩ := by
  have blocks : 64 * (P.ℓA * P.t) ≤ 1088 * Scheme.blocksFor P.ℓA P.t ∧
      Scheme.blocksFor P.ℓA P.t ≤ 2 ^ 32 := by unfold Scheme.blocksFor; omega
  simp only [expand]
  generalize Scheme.blocksFor P.ℓA P.t = B at blocks ⊢
  let position : Fin 320 ⊕ Fin 100 × Fin (64 * (P.ℓA * P.t)) → ℕ :=
    Sum.elim (fun i => 0 + i) fun p => 1088 * (1 + p.1 * B) + p.2
  have apart (r r' : ℕ) (h : r < r') : r * B + B ≤ r' * B :=
    Nat.succ_mul r B ▸ Nat.mul_le_mul_right B h
  have uniform : law (fun (H : P.Hash) i => stream640 H 4 (slice (bitAt master) 0) (position i)) =
      unif _ := by
    refine law_stream (by decide) _ _ _ ?_ ?_
    · rintro (i | ⟨r, i⟩) <;> simp only [position, elim_inl, elim_inr]
      · omega
      · have := apart r 100 r.2; omega
    · rintro (i | ⟨r, i⟩) (j | ⟨r', j⟩) h <;> simp only [position, elim_inl, elim_inr] at h
      · exact congrArg inl (Fin.ext (by omega))
      · omega
      · omega
      · obtain rfl : r = r' := Fin.ext (by have := apart r r'; have := apart r' r; omega)
        rw [show i = j from Fin.ext (by omega)]
  let split : Bits (Fin 320 ⊕ Fin 100 × Fin (64 * (P.ℓA * P.t))) ≃ Seed × Slots.Samples P.ℓA P.t :=
    ⟨fun b => (b ∘ inl, fun r i => b (inr (r, i))), fun p => p.1 ⧺ fun q => p.2 q.1 q.2,
      fun b => by funext i; cases i <;> rfl, fun _ => rfl⟩
  exact (ex_unif_comp ((law_comp uniform split).trans (law_bijective split.bijective))
    fun p => φ ⟨p.1, Slots.sampleKey P.k P.overlap p.2, slice (bitAt master) 640⟩).trans (ex_unif_pair _)

end ShannonKEM.KEM.Params
