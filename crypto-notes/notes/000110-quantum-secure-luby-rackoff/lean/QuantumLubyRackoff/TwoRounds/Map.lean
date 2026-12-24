import QuantumLubyRackoff.TwoRounds.Graph
import QuantumLubyRackoff.TwoRounds.OneBlock

/-! # The map Ψ from ideal to real databases (Sections 3 and 9.2)

Ψ replaces each edge of the cipher by a path, in superposition over its hidden word. As in (3.1), every hidden word gets the
amplitude 1/√N, although a few words are excluded. Section 9.2 normalizes the sum exactly. Our choice loses a little of the
norm, and in return we only need upper bounds on the number of real databases with a given reading. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Finset Shared.Quantum
variable {G : Type} [Fintype G] [DecidableEq G] {D I : Graph G} {s d : Bool} {x y b : G} {t : ℕ}

local notation "N" => Fintype.card G

/-! ## Counting the real databases with a given reading -/

/-- The edges of the cipher. -/
def encryptions (I : Graph G) : Graph G := {e ∈ I | e.1 = none}

open Classical in
def preimages (I : Graph G) : Finset (Graph G) := {D | IsReal D ∧ reading D = I}

theorem mem_preimages : D ∈ preimages I ↔ IsReal D ∧ reading D = I := by simp [preimages]

/-- The preimages of `I` in which the encryption `e` has the hidden word `b` are among these. -/
def through (I : Graph G) (e : Edge G) (b : G) : Finset (Graph G) :=
  (preimages (I.erase e)).image fun D => insert (some false, e.2.1, b) (insert (some true, e.2.2, b) D)

theorem mem_through (h : D ∈ preimages I) (first : (some false, x, b) ∈ D) (second : (some true, y, b) ∈ D) :
    D ∈ through I (none, x, y) b := by
  obtain ⟨real, rfl⟩ := mem_preimages.1 h
  refine mem_image.2 ⟨_, mem_preimages.2 ⟨real.mono ((erase_subset _ _).trans (erase_subset _ _)),
    real.reading_erase_path first second⟩, ?_⟩
  rw [insert_erase (by simpa using second), insert_erase first]

omit [Fintype G] in
theorem card_encryptions_erase {e : Edge G} (h : e ∈ encryptions I) : #(encryptions (I.erase e)) + 1 = #(encryptions I) := by
  rw [encryptions, filter_erase]
  exact card_erase_add_one h

/-- A preimage is determined by its hidden words. -/
theorem card_preimages_le (I : Graph G) : #(preimages I) ≤ N ^ #(encryptions I) := by
  induction I using Finset.strongInduction with | H I ih => ?_
  by_cases encrypts : ∃ x y, (none, x, y) ∈ I
  · obtain ⟨x, y, mem⟩ := encrypts
    have cover : preimages I ⊆ univ.biUnion (through I (none, x, y)) := fun D h => by
      obtain ⟨b, first, second⟩ := cipher_mem_reading.1 ((mem_preimages.1 h).2 ▸ mem)
      exact mem_biUnion.2 ⟨b, mem_univ b, mem_through h first second⟩
    rw [← card_encryptions_erase (e := (none, x, y)) (mem_filter.2 ⟨mem, rfl⟩), pow_succ']
    exact (card_le_card cover).trans
      (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (ih _ (erase_ssubset mem)))
  · simp only [not_exists] at encrypts
    have empty : encryptions I = ∅ := filter_eq_empty_iff.2 (by rintro ⟨_, x, y⟩ mem rfl; exact encrypts x y mem)
    rw [empty]
    refine card_le_card (t := {I}) fun D h => ?_
    obtain ⟨real, rfl⟩ := mem_preimages.1 h
    exact mem_singleton.2 (real.reading_eq_self encrypts).symm

open Classical in
/-- Fixing one hidden word saves a factor N. -/
theorem card_hidden_le (I : Graph G) (b : G) : #{D ∈ preimages I | Hidden D b} * N ≤ #I * N ^ #(encryptions I) := by
  have cover : {D ∈ preimages I | Hidden D b} ⊆ (encryptions I).biUnion (through I · b) := fun D h => by
    obtain ⟨h, x, y, first, second⟩ := mem_filter.1 h
    exact mem_biUnion.2 ⟨(none, x, y), mem_filter.2 ⟨(mem_preimages.1 h).2 ▸ cipher_mem_reading.2 ⟨b, first, second⟩, rfl⟩,
      mem_through h first second⟩
  calc _ ≤ (∑ e ∈ encryptions I, #(through I e b)) * N := Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ _e ∈ encryptions I, N ^ #(encryptions I) := by
      rw [sum_mul]
      refine sum_le_sum fun e mem => ?_
      rw [← card_encryptions_erase mem]
      exact Nat.mul_le_mul_right _ (card_image_le.trans (card_preimages_le _))
    _ ≤ _ := by
      rw [sum_const]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-! ## The map -/

open Classical in
/-- The amplitude of `D` in the image of its reading: 1/√N for each hidden word. -/
def weight (D : Graph G) : ℂ := if IsReal D then ((√N : ℝ) : ℂ)⁻¹ ^ #(encryptions (reading D)) else 0

variable (G) in
def Ψ : Op (Graph G) := of fun D I => if I = reading D then weight D else 0

theorem Ψ_mulVec (h : Ket (Graph G)) (D : Graph G) : (Ψ G *ᵥ h) D = weight D * h (reading D) := by
  simp [Ψ, mulVec, dotProduct]

omit [DecidableEq G] in
theorem weight_of_not_real (h : ¬IsReal D) : weight D = 0 := ite_eq_right h

theorem of_Ψ_mulVec_ne_zero {h : Ket (Graph G)} (ne : (Ψ G *ᵥ h) D ≠ 0) : IsReal D ∧ h (reading D) ≠ 0 := by
  rw [Ψ_mulVec] at ne
  exact ⟨not_not.1 (mt weight_of_not_real (left_ne_zero_of_mul ne)), right_ne_zero_of_mul ne⟩

theorem Ψ_empty : Ψ G *ᵥ ket ∅ = ket ∅ := by
  ext D
  by_cases h : D = ∅
  · have real : IsReal (∅ : Graph G) := ⟨by simp, by simp⟩
    rw [Ψ_mulVec, h, weight, ite_eq_left real, real.reading_eq_self (by simp)]
    simp [encryptions]
  · rw [ket_of_ne h]
    by_contra ne
    obtain ⟨real, ne⟩ := of_Ψ_mulVec_ne_zero ne
    have empty : reading D = ∅ := not_not.1 (mt ket_of_ne ne)
    exact h ((real.reading_eq_self (by simp only [empty]; simp)).symm.trans empty)

theorem Ψ_insert_lone (real : IsReal D) (hx : Isolated D (some s, d, x)) (hy : Isolated D (some s, !d, y))
    (h : Ket (Graph G)) :
    (Ψ G *ᵥ h) (insert (edge (some s, d, x) y) D) = weight D * h (insert (edge (some s, d, x) y) (reading D)) := by
  rw [Ψ_mulVec, weight, weight, ite_eq_left real, ite_eq_left ((real.insert_iff hx.1).2 hy.1), reading_insert_lone hx hy, encryptions,
    filter_insert, ite_eq_right (by exact Option.some_ne_none s), encryptions]

theorem Ψ_insert_path (real : IsReal (insert (some (!s), y, b) (insert (some s, x, b) D)))
    (hx : Free D (some s, false, x)) (hb : Isolated D (some s, true, b)) (h : Ket (Graph G)) :
    (Ψ G *ᵥ h) (insert (some (!s), y, b) (insert (some s, x, b) D)) =
      weight D / (√N : ℝ) * h (insert (edge (none, s, x) y) (reading D)) := by
  rw [Ψ_mulVec, weight, weight, ite_eq_left real, ite_eq_left (real.mono ((subset_insert _ _).trans (subset_insert _ _))),
    reading_insert_path hb, encryptions, filter_insert, ite_eq_left (by rfl),
    card_insert_of_notMem fun mem => hx.reading_cipher y (mem_filter.1 mem).1, pow_succ, div_eq_mul_inv, encryptions]

/-- After decompression, the ideal database records the queried point. -/
theorem Ψ_compress_eq_zero {p : Endpoint G} {h : Ket (Graph G)} (valid : ValidAlong ((triangle G).forget p) h)
    (free : IsReal D → Free (reading D) p) : (Ψ G *ᵥ (triangle G).compress p *ᵥ h) D = 0 := by
  by_contra ne
  obtain ⟨real, ne⟩ := of_Ψ_mulVec_ne_zero ne
  exact ne (IdealOracle.compress_mulVec_of_not_defined valid real.isDatabase_reading (free real).not_defined)

/-! ## Ψ does not increase norms -/

theorem sum_weight (P : Graph G → Prop) [DecidablePred P] (F : Graph G → ℝ) :
    ∑ D with P D, ‖weight D‖ ^ 2 * F (reading D) = ∑ I, #{D ∈ preimages I | P D} / N ^ #(encryptions I) * F I := by
  classical
  rw [← sum_fiberwise _ reading]
  refine sum_congr rfl fun I _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, ← nsmul_eq_mul, ← sum_const]
  simp only [preimages, sum_filter]
  refine sum_congr rfl fun D _ => ?_
  by_cases real : IsReal D <;> by_cases same : reading D = I <;>
    simp [weight, real, same, pow_right_comm _ _ 2, div_eq_inv_mul]

theorem sum_weight_le {F : Graph G → ℝ} (nonneg : ∀ I, 0 ≤ F I) : ∑ D, ‖weight D‖ ^ 2 * F (reading D) ≤ ∑ I, F I := by
  have total := sum_weight (fun _ => True) F
  simp only [filter_true] at total
  exact total.trans_le <| sum_le_sum fun I _ =>
    mul_le_of_le_one_left (nonneg I) (div_le_one_of_le₀ (mod_cast card_preimages_le I) (by positivity))

/-- An error that is proportional to the weight of each ideal block adds up over the real blocks. -/
theorem sum_weight_blocks (p : Endpoint G) (h : Ket (Graph G)) {c : ℝ} (nonneg : 0 ≤ c) :
    ∑ D, c * (‖weight D‖ ^ 2 * onBlock (triangle G) p h (reading D)) ≤ c * normSq h := by
  rw [← mul_sum, ← sum_onBlock (triangle G) p]
  exact mul_le_mul_of_nonneg_left (sum_weight_le fun _ => onBlock_nonneg) nonneg

/-- A property of the reading is no more likely after Ψ than before. -/
theorem outcomeProb_reading_le (h : Ket (Graph G)) (P : Graph G → Prop) :
    outcomeProb (Ψ G *ᵥ h) (fun D => P (reading D)) ≤ outcomeProb h P := by
  classical
  have le := sum_weight_le (F := fun I => if P I then ‖h I‖ ^ 2 else 0) fun I => by split_ifs <;> positivity
  simpa only [outcomeProb_eq, Ψ_mulVec, norm_mul, mul_pow, mul_ite, mul_zero] using le

/-- A real database has only one reading, so different ideal databases have orthogonal images. -/
theorem norm₂_Ψ_le (h : Ket (Graph G)) : ‖Ψ G *ᵥ h‖₂ ≤ ‖h‖₂ :=
  norm₂_le_norm₂.2 (by simpa using outcomeProb_reading_le h fun _ => True)

/-- A given word is unlikely to be a hidden word. -/
theorem outcomeProb_hidden_le {h : Ket (Graph G)} (small : ∀ {I}, h I ≠ 0 → #I ≤ t) (b : G) :
    outcomeProb (Ψ G *ᵥ h) (Hidden · b) ≤ t / N * normSq h := by
  classical
  have pos : (0 : ℝ) < N := mod_cast Fintype.card_pos_iff.2 ⟨b⟩
  simp only [outcomeProb_eq, ← sum_filter, Ψ_mulVec, norm_mul, mul_pow]
  rw [sum_weight _ fun I => ‖h I‖ ^ 2, normSq, mul_sum]
  refine sum_le_sum fun I _ => ?_
  by_cases zero : h I = 0
  · simp [zero]
  refine mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) pos).2 ?_) (by positivity)
  exact mod_cast (card_hidden_le I b).trans (Nat.mul_le_mul_right _ (small zero))

end QuantumLubyRackoff.EvenMansour
