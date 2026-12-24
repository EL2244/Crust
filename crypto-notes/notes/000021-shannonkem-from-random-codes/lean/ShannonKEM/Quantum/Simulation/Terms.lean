import ShannonKEM.Quantum.Simulation.LookUp
import ShannonKEM.Quantum.Simulation.Oracles
/-!
# What a run adds to the common table

In a slot step, a run adds `Θ s` to each block of the common table, where the matrix `Θ` is its own and the
spare bits `s` come with the block. The sign for this is `(-1)^⟨y, Θ s⟩`. As in the look-up, we cut `s` into
pieces of seven bits and compute all sums of the bits of each piece. One gate then serves fourteen entries
of `Θ`. The last block of a row is only partly recombined, so three more bits switch its segments on or off.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω W Y : Type} [Fintype Y] [AddCommGroup Y] {w : ℕ}

/-- The sign `(-1)^⟨y, Θ s⟩`, for a stored matrix `Θ`. -/
theorem Gadget.bilinear (rows : Fintype.card Y = 1088) (short : w ≤ 1088) (Θ : Y → Fin w → W) :
    Signs (117 * w + 1490) 1346 fun _ (c : Bits W) (x : Bits (Y ⊕ Fin w)) =>
      ∑ o, x (inl o) * ∑ g, x (inr g) * c (Θ o g) := by
  obtain ⟨lanes, s, hs, low, high⟩ : ∃ lanes s, s = 7 ∧ w ≤ 14 * lanes ∧ 14 * lanes ≤ w + 13 :=
    ⟨(w + 13) / 14, 7, by omega⟩
  obtain ⟨e⟩ : Nonempty (Fin w ↪ (Fin lanes × Bool) × Fin s) :=
    Embedding.nonempty_of_card_le (by simp [hs]; omega)
  have some (p : (Fin lanes × Bool) × Fin s) : Nonempty (Fin w) := ⟨⟨0, by have := p.1.1.2; omega⟩⟩
  have pools := into (within (pad (W := W) e) (inr : Fin w → Y ⊕ Fin w) inr_injective id)
    (parallel (sums (W := W) s) Prod.mk (fun _ _ h => h) fun _ : Fin lanes × Bool => id)
  have cells := (grid (I := Y) (J := Fin lanes) (cell (s := s) (by omega)) (by simp [rows]; omega)
    fun o l p => Θ o (@invFun _ _ (some ((l, p.1), p.2)) e ((l, p.1), p.2))).within
    (ι' := (Y ⊕ Fin w) ⊕ (Fin lanes × Bool) × Bits (Fin s))
    (Sum.map (inl ·.1) fun p => ((p.1, p.2.1), p.2.2))
    (by rintro (⟨_, _⟩ | ⟨_, _, _⟩) (⟨_, _⟩ | ⟨_, _, _⟩) h <;> cases h <;> rfl) id
  have high : (14 : ℝ) * lanes ≤ w + 13 := by exact_mod_cast high
  refine (pools.andThen cells).signs (by norm_num [rows, hs]; linarith [Nat.cast_nonneg (α := ℝ) w])
    (by norm_num [rows, hs]) fun _ c x => ?_
  rw [Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_of_injective e e.injective (fun g => x (inr g) * c (Θ o g))
    (fun p => extend e (fun g => x (inr g)) 0 p * c (Θ o (@invFun _ _ (some p) e p)))
    (fun p hp => by rw [extend_apply' _ _ p hp, Pi.zero_apply, zero_mul])
    fun g => by rw [e.injective.extend_apply, @leftInverse_invFun _ _ ⟨g⟩ _ e.injective g],
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  rfl

/-- Each bit of `y` is multiplied by the switch of its segment. -/
theorem Gadget.switched {Y : Type} [Fintype Y] (rows : Fintype.card Y = 1088) (segment : Y → Fin 3) :
    Writes 8704 26 fun _ (_ : Bits W) (x : Bits (Fin 3 ⊕ Y)) o => x (inr o) * x (inl (segment o)) :=
  ((within (fanOut (W := W) (ι := Fin 3) 11 Y (by omega)) inl inl_injective id).andThen
    (within (bitwise₂ (W := W) (ι := Y) (· * ·)) (Sum.map inr fun o => (o, segment o))
      (inr_injective.sumMap fun _ _ h => congrArg Prod.fst h) id)).keep inr inr_injective
    (by norm_num [rows]) (by norm_num) (fun _ _ _ _ => rfl) fun _ _ _ => rfl

/-- **The term of a run in a slot step.** -/
theorem Gadget.slotTerm (short : w ≤ 1088) (Θ : Fin 1088 → Fin w → W) (segment : Fin 1088 → Fin 3) :
    Signs (117 * w + 10200) 1400 fun _ (c : Bits W) (x : Bits ((Fin w ⊕ Fin 3) ⊕ Fin 1088)) =>
      ∑ o, x (inr o) * (x (inl (inr (segment o))) * ((fun g => c (Θ o g)) ⬝ᵥ (fun g => x (inl (inl g))))) := by
  refine ((within (switched (W := W) (Fintype.card_fin _) segment) (Sum.map inr id)
      (inr_injective.sumMap injective_id) id).andThen
    (within (bilinear (Fintype.card_fin _) short Θ) (inr ⧺ inl ∘ inl ∘ inl)
      (by rintro (_ | _) (_ | _) <;> simp) id)).signs (by linarith) (by norm_num) fun _ c x => ?_
  rw [zero_add]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [dotProduct, ← mul_assoc]
  exact congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun _ _ => mul_comm ..)

/-- The same, together with a classical circuit. -/
theorem answers_slotTerm {R : Ω → RandomFunction} {K : Set (Item Ω)} (short : w ≤ 1088)
    {Θ : Ω → Fin 1088 → Bits (Fin w)} (known : ∀ o, bitsOf (Θ · o) ⊆ K) (segment : Fin 1088 → Fin 3) :
    Answers R K (117 * w + 10200) 1400
      fun ω (x : Bits (Fin w ⊕ Fin 3)) o => x (inr (segment o)) * (Θ ω o ⬝ᵥ (x ∘ inl)) := by
  refine ⟨⟨_, Gadget.mono (Gadget.slotTerm short (fun o g => (⟨(Θ · o g), known o ⟨g, rfl⟩⟩ : BitsIn K))
    segment) (by simp) (by simp), fun _ _ _ => Finset.sum_congr rfl fun _ _ => rfl⟩, fun _ sub _ hx => ?_⟩
  simp only [dotProduct]
  exact (Known.bitwise (Fintype.card_fin 1088).le fun o => Known.gate (· * ·) (hx.bit (inr (segment o)))
    (Known.zipWith (· * ·) ((Known.given (known o)).more sub) (hx.comp inl)).sum).le
    (by rw [Fintype.card_fin]; omega)

end ShannonKEM.KEM.Simulation
