import RandomizedEncodings.Narrowing.Narrow
import RandomizedEncodings.Narrowing.Wires

/-! # Crossing slices (the recursion of Lemma 11.2)

To cross a slice is to lead every parity of its outputs into one fixed set of parities of its inputs. Because that set
does not depend on the parity, the number of predicates does not grow from one slice to the next. A wide slice is
crossed by narrowing it, cutting the narrow circuits into thinner slices, and crossing those. -/

noncomputable section

namespace RandomizedEncodings.Narrowing

open Complexity Finset

variable {Y : Type}

/-- Chains of `τ` links and of width `2 ^ w` lead from every parity of `O` into one set of `2 ^ n` parities of `S`. -/
def Crosses (ϰ ρ w τ n : ℕ) (O S : Set (Y → F2)) : Prop :=
  ∃ Z : Finset (Y → F2), (∀ z ∈ Z, z ∈ parities S) ∧ #Z ≤ 2 ^ n ∧ ∀ ψ ∈ parities O, Chain ϰ ρ w τ {ψ} ↑Z

/-- Every slice of depth `h` with `2 ^ (m h)` outputs is crossed by `τ` links, through sets of `2 ^ n` predicates. -/
def CrossesSlices (ϰ ρ n τ m h : ℕ) : Prop :=
  ∀ (Y : Type) (O : Finset (Y → F2)) (S : Set (Y → F2)), IsSlice (m * h) h O S → Crosses ϰ ρ n τ n ↑O S

variable {ϰ ρ w n n' τ τ' m h h' j D : ℕ}

theorem Crosses.trans {O V S : Set (Y → F2)} (upper : Crosses ϰ ρ (n + n) τ n O V) (lower : Crosses ϰ ρ n τ' n V S) :
    Crosses ϰ ρ (n + n) (τ + τ') n O S :=
  let ⟨_, hM, hcard, upper⟩ := upper
  let ⟨Z, hZ, hZcard, lower⟩ := lower
  ⟨Z, hZ, hZcard, fun ψ hψ => (upper ψ hψ).bind hcard le_rfl fun φ hφ => lower φ (hM φ hφ)⟩

theorem Crosses.mono {O S : Set (Y → F2)} {w' : ℕ} (h : Crosses ϰ ρ w τ n O S) (hw : w ≤ w') (hτ : τ ≤ τ')
    (hn : n ≤ n') : Crosses ϰ ρ w' τ' n' O S :=
  let ⟨Z, hZ, hcard, h⟩ := h
  ⟨Z, hZ, hcard.trans (Nat.pow_le_pow_right two_pos hn), fun ψ hψ => ((h ψ hψ).lengthen hτ).mono hw subset_rfl⟩

namespace CrossesSlices

theorem mono (cross : CrossesSlices ϰ ρ n τ m h) (hn : n ≤ n') (hτ : τ ≤ τ') : CrossesSlices ϰ ρ n' τ' m h :=
  fun Y O S hO => (cross Y O S hO).mono hn hτ hn

/-- A narrow circuit is cut into `j` slices, which are crossed from the top. -/
theorem narrow_circuit (cross : CrossesSlices ϰ ρ n τ m h) (hj : 1 ≤ j) (width : D + j * h ≤ m * h)
    {O : Finset (Y → F2)} {S : Set (Y → F2)} (hO : IsSlice D (j * h) O S) : Crosses ϰ ρ (n + n) (j * τ) n ↑O S := by
  induction j, hj using Nat.le_induction generalizing S with
  | base =>
    exact (cross Y O S ⟨hO.card_le.trans (Nat.pow_le_pow_right two_pos (by omega)), by simpa using hO.hasDepth⟩).mono
      (by omega) (by omega) le_rfl
  | succ j _ ih =>
    rw [Nat.succ_mul] at width hO ⊢
    obtain ⟨V, hcard, lower, upper⟩ := HasDepth.exists_layer (d := h) (e := j * h) fun f hf =>
      (hO.hasDepth f hf).mono (add_comm _ _).le
    refine (ih (by omega) ⟨hO.card_le, upper⟩).trans (cross Y V S ⟨?_, lower⟩)
    calc #V ≤ 2 ^ D * 2 ^ (j * h) := hcard.trans (Nat.mul_le_mul_right _ hO.card_le)
      _ ≤ 2 ^ (m * h) := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

/-- **One round.** If thin slices can be crossed, so can a slice that narrows to `j` of them. -/
theorem of_narrows (cross : CrossesSlices ϰ ρ n τ m h) (narrow : Narrows ϰ ρ w τ' m h' (j * h)) (hj : 1 ≤ j)
    (hm : 2 * j ≤ m) : CrossesSlices ϰ ρ (w + (n + n)) (τ' + j * τ) m h' := by
  classical
  intro Y O S hO
  obtain ⟨𝒪, h𝒪, slices, chain⟩ := narrow Y O S hO
  choose! Z hZ hcard rest using fun O' hO' => cross.narrow_circuit hj (by nlinarith) (slices O' hO')
  refine ⟨𝒪.biUnion Z, fun z hz => ?_, ?_, fun ψ hψ => ?_⟩
  · obtain ⟨O', hO', hz⟩ := mem_biUnion.1 hz
    exact parities_parities (hZ O' hO' z hz)
  · calc _ ≤ 2 ^ w * 2 ^ n := (card_biUnion_le_card_mul 𝒪 Z _ hcard).trans (Nat.mul_le_mul_right _ h𝒪)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · obtain ⟨M, hM, links, sums⟩ := chain ψ hψ
    refine links.bind hM (Nat.le_add_right _ _) fun φ hφ => ?_
    obtain ⟨O', hO', hφ⟩ := sums φ hφ
    exact (rest O' hO' φ hφ).mono le_rfl (coe_subset.2 (subset_biUnion_of_mem Z hO'))

/-- **Many rounds.** Let `m = t²`, and suppose that narrowing multiplies the depth by `L`. Then each round reaches
slices that are `t` times deeper, with at most `2 L t` times as many links. -/
theorem rounds {t L C : ℕ} (hL : 2 ≤ L) (ht : 2 * L ≤ t) (base : CrossesSlices ϰ ρ n 1 (t ^ 2) (t ^ 4)) (s : ℕ)
    (narrow : ∀ i ≤ s, ∃ τ ≤ L * t ^ i, Narrows ϰ ρ (C * t ^ (i + 6)) τ (t ^ 2) (t ^ (i + 4)) (L * t ^ (i + 4))) :
    CrossesSlices ϰ ρ (2 * C * t ^ (s + 6) + 2 ^ s * n) ((2 * L * t) ^ s) (t ^ 2) (t ^ (s + 4)) := by
  induction s with
  | zero => exact base.mono (by omega) le_rfl
  | succ s ih =>
    obtain ⟨τ, hτ, round⟩ := narrow (s + 1) le_rfl
    rw [show L * t ^ (s + 1 + 4) = L * t * t ^ (s + 4) by ring] at round
    refine ((ih fun i hi => narrow i (by omega)).of_narrows round (by nlinarith) (by nlinarith)).mono ?_ ?_
    · have : 4 * (C * t ^ (s + 6)) ≤ t * (C * t ^ (s + 6)) := Nat.mul_le_mul_right _ (by omega)
      rw [show t ^ (s + 1 + 6) = t * t ^ (s + 6) by ring, pow_succ 2 s]
      linarith
    · have : t ^ s ≤ (2 * L * t) ^ s := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left t (by omega)) s
      rw [pow_succ] at hτ ⊢
      linarith [Nat.mul_le_mul_left (L * t) this]

/-- A whole circuit is cut into `j` slices. One more link drops the constant terms of the parities at the bottom. -/
theorem circuit (cross : CrossesSlices ϰ ρ n τ m h) {ℓ k u : ℕ} {depth : ℝ} {f : Str ℓ → Str k}
    (hf : HasSizeDepth f (2 ^ u) depth) (hu : u < m * h) (hj : 1 ≤ j) (hdepth : ⌊depth⌋₊ ≤ j * h) (hτ : j * τ < τ') :
    Chain ϰ ρ (u + (n + n)) τ' (Set.range (outputBit f)) (linearForms ℓ) := by
  obtain ⟨V, hcard, inputs, levels, outputs⟩ := hf.exists_levels hdepth
  have slice (i : ℕ) : Crosses ϰ ρ n τ n ↑(V (i + h)) (V i : Set (Str ℓ → F2)) :=
    cross _ _ _ ⟨(hcard _).trans ((pow_succ' 2 u).ge.trans (Nat.pow_le_pow_right two_pos hu)), levels i h⟩
  have slices (j : ℕ) (hj : 1 ≤ j) :
      ∀ i, Crosses ϰ ρ (n + n) (j * τ) n ↑(V (i + j * h)) (V i : Set (Str ℓ → F2)) := by
    induction j, hj using Nat.le_induction with
    | base => simpa using fun i => (slice i).mono (Nat.le_add_right n n) le_rfl le_rfl
    | succ j _ ih =>
      intro i
      rw [Nat.succ_mul j τ, show i + (j + 1) * h = i + h + j * h by ring]
      exact (ih (i + h)).trans (slice i)
  obtain ⟨Z, hZ, hZcard, chain⟩ := slices j hj 0
  rw [zero_add] at chain
  rw [inputs] at hZ
  have linear (z) (hz : z ∈ Z) : Chain ϰ ρ n 1 {z} (linearForms ℓ) := by
    obtain ⟨c, form, hform, rfl⟩ := Submodule.mem_span_insert.1 (hZ z hz)
    exact .of_link (.of_label (φ := form) Nat.one_le_two_pow hform fun y y' e => by simp [e])
  exact (Chain.each (I := univ) (φ := outputBit f) hf.2.1 fun i _ =>
    ((chain _ (mem_parities_of_hasDepth_zero (outputs i))).bind hZcard le_rfl linear).lengthen hτ).of_subset
      fun _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩

end CrossesSlices

end RandomizedEncodings.Narrowing
