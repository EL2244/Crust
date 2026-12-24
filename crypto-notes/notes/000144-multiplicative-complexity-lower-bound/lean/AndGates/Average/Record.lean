import AndGates.Average.Cut
import AndGates.Average.Gates
import Shared.Algebra.Hamming
import Shared.Probability.Basic

/-!
# The blurred record (Section 5.4)

The *record* of an input lists the values of the wires `uᵢ` of the early gates. The *blurred record* `κ` is the record
with the places in a set `S` flipped; we write `S` as a string of bits, so that `κ = record + S`. From `κ` and `S` alone we
define a subspace of *directions*, with two properties.

* `slide`: moving the input in one of these directions keeps the record, and changes every wire by a linear function
  that depends only on `κ`.
* `law_directions`: for a uniform input, the subspace has the same distribution under every key.
-/

noncomputable section

namespace AndGates.Average

open Complexity LinearMap Module

variable {Ω : Type} {q M : ℕ}

/-! ## One gate -/

section
variable {U V : Submodule 𝔽₂ (Vec q)} {u v u' v' : Form q} {flipped : 𝔽₂}

/-- A gate costs one dimension, or two at a flipped place. -/
def narrow (u v : Form q) (flipped : 𝔽₂) (U : Submodule 𝔽₂ (Vec q)) : Submodule 𝔽₂ (Vec q) :=
  if flipped = 0 then cut u v U else cut u v (cut u v U)

theorem narrow_le_cut : narrow u v flipped U ≤ cut u v U := by
  rw [narrow]
  split_ifs
  exacts [le_rfl, cut_le]

/-- At a flipped place, both incoming wires are fixed. -/
theorem mul_eq_zero_of_mem_narrow {a : Vec q} (ha : a ∈ narrow u v flipped U) : flipped * v a = 0 := by
  rw [narrow] at ha
  split_ifs at ha with h
  · rw [h, zero_mul]
  · rw [show v a = 0 from cut_le_ker_right cut_le_ker_left ha, mul_zero]

theorem narrow_congr (hu : ∀ a ∈ U, u a = u' a) (hv : ∀ a ∈ U, v a = v' a) :
    narrow u v flipped U = narrow u' v' flipped U := by
  rw [narrow, narrow, cut_congr hu hv, cut_congr (fun a ha => hu a (cut_le ha)) fun a ha => hv a (cut_le ha)]

end

/-! ## Records, slopes and directions -/

/-- The linear part of a wire, given the linear parts `g` of the gates. -/
def Wire.slope (w : Wire Ω q M) (g : Fin M → Form q) : Form q := w.input + ∑ j, w.gates j • g j

theorem Wire.slope_apply (w : Wire Ω q M) (g : Fin M → Form q) (a : Vec q) :
    w.slope g a = w.input a + ∑ j, w.gates j * g j a := by
  simp [slope]

theorem Wire.eval_add (w : Wire Ω q M) (ω : Ω) (x a : Vec q) (values : Vec M) (g : Fin M → Form q) :
    w.eval ω (x + a) (fun j => values j + g j a) = w.eval ω x values + w.slope g a := by
  simp only [eval, slope_apply, map_add, mul_add, Finset.sum_add_distrib]
  ring

namespace Gates

/-- The values of the first incoming wires of the gates. -/
def record : ∀ {M}, Gates Ω q M → Ω → Vec q → Vec M
  | _, nil, _, _ => 0
  | _, gate G u _, ω, x => Fin.cons (G.wire u ω x) (G.record ω x)

/-- The linear parts of the gates when each `uᵢ vᵢ` is replaced by `κᵢ vᵢ`, as in (5.5). -/
def slopes : ∀ {M}, Gates Ω q M → Vec M → Fin M → Form q
  | _, nil, _ => 0
  | _, gate G _ v, κ => Fin.cons (κ 0 • v.slope (G.slopes (Fin.tail κ))) (G.slopes (Fin.tail κ))

/-- The paper's space `U`, for the blurred record `κ` and the flipped places `S`. For `S = 0` it is the paper's `V`. -/
def directions : ∀ {M}, Gates Ω q M → (κ S : Vec M) → Submodule 𝔽₂ (Vec q)
  | _, nil, _, _ => ⊤
  | _, gate G u v, κ, S =>
    narrow (u.slope (G.slopes (Fin.tail κ))) (v.slope (G.slopes (Fin.tail κ))) (S 0)
      (G.directions (Fin.tail κ) (Fin.tail S))

variable (G : Gates Ω q M)

theorem directions_le (κ S : Vec M) : G.directions κ S ≤ G.directions κ 0 := by
  induction G with
  | nil => exact le_rfl
  | gate G u v ih => exact narrow_le_cut.trans (cut_mono (ih _ _))

theorem finrank_directions (κ S : Vec M) : finrank 𝔽₂ (G.directions κ S) = q - M - hammingNorm S := by
  induction G with
  | nil =>
    rw [directions]
    simp [hammingNorm]
  | gate G u v ih =>
    have weight : hammingNorm S = (if S 0 = 0 then 0 else 1) + hammingNorm (Fin.tail S) := by
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, ite_not]
      rfl
    by_cases h : S 0 = 0
    · rw [directions, narrow, weight, ite_eq_left h, ite_eq_left h, finrank_cut, ih]
      omega
    · rw [directions, narrow, weight, ite_eq_right h, ite_eq_right h, finrank_cut, finrank_cut, ih]
      omega

theorem record_gate_add (u v : Wire Ω q M) (ω : Ω) (x : Vec q) (S : Vec (M + 1)) :
    (G.gate u v).record ω x + S = Fin.cons (G.wire u ω x + S 0) (G.record ω x + Fin.tail S) :=
  funext (Fin.cases rfl fun _ => rfl)

/-! ## Sliding along a cell -/

/-- What we need of the paper's (5.6). Adding a direction `a` keeps the record, and adds its slope to each gate. -/
theorem slide {ω : Ω} {x a : Vec q} {S : Vec M} (ha : a ∈ G.directions (G.record ω x + S) S) :
    G.record ω (x + a) = G.record ω x ∧
      G.values ω (x + a) = fun j => G.values ω x j + G.slopes (G.record ω x + S) j a := by
  induction G with
  | nil => exact ⟨rfl, funext nofun⟩
  | gate G u v ih =>
    rw [record_gate_add] at ha ⊢
    simp only [directions, slopes, Fin.tail_cons, Fin.cons_zero] at ha ⊢
    obtain ⟨same, moved⟩ := ih (cut_le (narrow_le_cut ha))
    have left := mem_ker.1 (cut_le_ker_left (narrow_le_cut ha))
    have right := mul_eq_zero_of_mem_narrow ha
    simp only [record, values, wire, same, moved, Wire.eval_add, left, add_zero, true_and]
    refine funext (Fin.cases ?_ fun _ => rfl)
    simp only [Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -right

theorem wire_slide {ω : Ω} {x a : Vec q} {S : Vec M} (ha : a ∈ G.directions (G.record ω x + S) S) (w : Wire Ω q M) :
    G.wire w ω (x + a) = G.wire w ω x + w.slope (G.slopes (G.record ω x + S)) a := by
  rw [wire, (G.slide ha).2, Wire.eval_add, wire]

/-! ## The directions do not depend on the key -/

/-- Two blurred records lead to the same state of the paper's Markov chain: the same directions, and the same slopes
along them. -/
structure SameState (S κ κ' : Vec M) : Prop where
  directions : G.directions κ S = G.directions κ' S
  slopes : ∀ a ∈ G.directions κ S, ∀ j, G.slopes κ j a = G.slopes κ' j a

variable {G} in
/-- The next state is determined by the present state and the next bit of the blurred record. If the wire `u` is already
constant along the directions, even that bit does not matter. -/
theorem SameState.gate {S : Vec (M + 1)} {κ κ' : Vec M} (h : G.SameState (Fin.tail S) κ κ') (u v : Wire Ω q M) {b b' : 𝔽₂}
    (next : b = b' ∨ G.directions κ (Fin.tail S) ≤ ker (u.slope (G.slopes κ))) :
    (G.gate u v).SameState S (Fin.cons b κ) (Fin.cons b' κ') := by
  have same (w : Wire Ω q M) (a) (ha : a ∈ G.directions κ (Fin.tail S)) :
      w.slope (G.slopes κ) a = w.slope (G.slopes κ') a := by
    simp only [Wire.slope_apply, h.slopes a ha]
  constructor <;> simp only [Gates.directions, Gates.slopes, Fin.tail_cons, Fin.cons_zero]
  · rw [narrow_congr (same u) (same v), h.directions]
  · intro a ha
    have old := cut_le (narrow_le_cut ha)
    refine Fin.cases ?_ (h.slopes a old)
    simp only [Fin.cons_zero, LinearMap.smul_apply, ← same v a old]
    obtain rfl | constant := next
    · rfl
    · rw [mem_ker.1 (cut_le_ker_right constant (narrow_le_cut ha)), smul_zero, smul_zero]

/-- As far as the state can tell, the last bit of the blurred record may be flipped. For either that bit does not
matter, or some direction flips it and keeps the earlier bits. -/
theorem ex_flip_last (u v : Wire Ω q M) (ω : Ω) (S : Vec (M + 1)) {φ : Vec (M + 1) → ℝ}
    (hφ : ∀ κ κ', (G.gate u v).SameState S κ κ' → φ κ = φ κ') (b : 𝔽₂) :
    ((unif (Vec q)).ex fun x => φ (Fin.cons (G.wire u ω x + b + 1) (G.record ω x + Fin.tail S))) =
      (unif (Vec q)).ex fun x => φ (Fin.cons (G.wire u ω x + b) (G.record ω x + Fin.tail S)) := by
  have (κ : Vec M) : ∃ a ∈ G.directions κ (Fin.tail S),
      ∀ b, φ (Fin.cons (b + u.slope (G.slopes κ) a) κ) = φ (Fin.cons (b + 1) κ) := by
    by_cases constant : G.directions κ (Fin.tail S) ≤ ker (u.slope (G.slopes κ))
    · exact ⟨0, zero_mem _, fun b => hφ _ _ (SameState.gate ⟨rfl, fun _ _ _ => rfl⟩ u v (.inr constant))⟩
    · obtain ⟨a, ha, flips⟩ := SetLike.not_le_iff_exists.1 constant
      exact ⟨a, ha, fun b => by rw [F2.eq_one_of_ne_zero flips]⟩
  choose a ha flips using this
  have involution : Function.Involutive fun x => x + a (G.record ω x + Fin.tail S) := fun x => by
    simp only [(G.slide (ha _)).1, add_add_cancel_right]
  refine Eq.trans (Law.ex_congr _ fun x => ?_) (ex_unif_comp (law_bijective involution.bijective) _)
  rw [(G.slide (ha _)).1, G.wire_slide (ha _), add_right_comm _ _ b, flips]

/-- The state of a uniform input has the same distribution as the state of a uniform string `κ`. -/
theorem ex_state (ω : Ω) (S : Vec M) {φ : Vec M → ℝ} (hφ : ∀ κ κ', G.SameState S κ κ' → φ κ = φ κ') :
    ((unif (Vec q)).ex fun x => φ (G.record ω x + S)) = (unif (Vec M)).ex φ := by
  induction G with
  | nil =>
    rw [show φ = fun _ => φ 0 from funext fun _ => congrArg φ (Subsingleton.elim ..)]
    simp
  | gate G u v ih =>
    have both (b : 𝔽₂) (κ) : φ (Fin.cons b κ) + φ (Fin.cons (b + 1) κ) = φ (Fin.cons 0 κ) + φ (Fin.cons 1 κ) := by
      obtain rfl | rfl := F2.eq_zero_or_one b
      exacts [rfl, add_comm ..]
    have earlier (b : 𝔽₂) := ih (Fin.tail S) (φ := fun κ => φ (Fin.cons b κ)) fun _ _ h => hφ _ _ (h.gate u v (.inl rfl))
    have sum := Law.ex_congr (unif (Vec q)) fun x => both (G.wire u ω x + S 0) (G.record ω x + Fin.tail S)
    rw [Law.ex_add, Law.ex_add, G.ex_flip_last u v ω S hφ, earlier, earlier] at sum
    have split : (unif (Vec _)).ex φ = (unif 𝔽₂).ex fun b => (unif (Vec _)).ex fun κ => φ (Fin.cons b κ) :=
      congrArg (·.ex id) (law_finCons φ)
    simp only [record_gate_add, split, ex_unif_F2]
    linarith

/-- The first half of **Lemma 5.7**: the distribution of the directions does not depend on the key. -/
theorem law_directions (ω : Ω) (S : Vec M) :
    (law fun x => G.directions (G.record ω x + S) S) = law fun κ => G.directions κ S :=
  Law.ext' fun φ => G.ex_state ω S (φ := fun κ => φ (G.directions κ S)) fun _ _ h => congrArg φ h.directions

end Gates

end AndGates.Average
