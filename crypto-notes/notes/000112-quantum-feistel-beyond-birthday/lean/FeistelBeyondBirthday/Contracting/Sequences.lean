import FeistelBeyondBirthday.Contracting.Collisions

/-! # A set that cannot be peeled (Lemma 10.1, Steps 1 and 2)

Cut the rounds into windows of `2 n` rounds. If nobody in a set is alone for `n` rounds, then everybody collides in each half of each
window. In each half, take a longest sequence of disjoint collisions, and let `v` be the least of their lengths. The shortest
sequence cannot be extended, so it touches every member of the set. Here `u h x` is the entry that `x` reads in round `h`. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Equiv Finset Function

def window (n w : ℕ) : Finset ℕ := Ico (2 * n * w) (2 * n * w + 2 * n)

def half (n w : ℕ) (second : Bool) : Finset ℕ :=
  if second then Ico (2 * n * w + n) (2 * n * w + n + n) else Ico (2 * n * w) (2 * n * w + n)

theorem half_subset (n w : ℕ) (second : Bool) : half n w second ⊆ window n w := by
  cases second <;> exact Ico_subset_Ico (by omega) (by omega)

@[simp] theorem card_half (n w : ℕ) (second : Bool) : #(half n w second) = n := by cases second <;> simp [half]

variable {V U : Type} {u u' : ℕ → V → U} {T : Finset V} {W H : Finset ℕ} {C : Finset (Collision V)}

/-- In one of the rounds `W`, the plaintext `x` shares an entry with a plaintext of the collision `c`. -/
def Touches (u : ℕ → V → U) (W : Finset ℕ) (c : Collision V) (x : V) : Prop := ∃ j ∈ W, u j x = u j c.x ∨ u j x = u j c.partner

/-- A collision sequence: collisions of `T` in the rounds `H`, listed so that no `x` is touched by an earlier collision. -/
structure IsSequence (u : ℕ → V → U) (T : Finset V) (W H : Finset ℕ) (C : Finset (Collision V)) : Prop where
  occurs : ∀ c ∈ C, c.Occurs u T
  round_mem : ∀ c ∈ C, c.round ∈ H
  separate : ∃ order : Collision V → ℕ, ∀ c ∈ C, ∀ c' ∈ C, c' ≠ c → order c' ≤ order c → ¬Touches u W c' c.x

theorem IsSequence.card_le (h : IsSequence u T W H C) (hH : H ⊆ W) : #C ≤ #T := by
  refine card_le_card_of_injOn (·.x) (fun c hc => (h.occurs c hc).x_mem) fun c hc c' hc' (e : c.x = c'.x) => ?_
  obtain ⟨order, separate⟩ := h.separate
  by_contra ne
  rcases le_total (order c) (order c') with le | le
  · exact separate c' hc' c hc ne le ⟨_, hH (h.round_mem c hc), .inl (by rw [e])⟩
  · exact separate c hc c' hc' (Ne.symm ne) le ⟨_, hH (h.round_mem c hc), .inl (by rw [e])⟩

variable [DecidableEq V]

theorem IsSequence.extend (h : IsSequence u T W H C) (hH : H ⊆ W) {c : Collision V} (occurs : c.Occurs u T) (mem : c.round ∈ H)
    (untouched : ∀ c' ∈ C, ¬Touches u W c' c.x) : ∃ C', IsSequence u T W H C' ∧ #C' = #C + 1 := by
  have new : c ∉ C := fun hc => untouched c hc ⟨_, hH mem, .inl rfl⟩
  obtain ⟨order, separate⟩ := h.separate
  refine ⟨insert c C, ⟨(forall_mem_insert ..).2 ⟨occurs, h.occurs⟩, (forall_mem_insert ..).2 ⟨mem, h.round_mem⟩,
    update order c (C.sup order + 1), fun d hd d' hd' ne le => ?_⟩, card_insert_of_notMem new⟩
  rcases mem_insert.1 hd with rfl | hd
  · exact untouched d' (mem_of_mem_insert_of_ne hd' ne)
  rw [update_of_ne (ne_of_mem_of_not_mem hd new)] at le
  have := le_sup (f := order) hd
  rcases mem_insert.1 hd' with rfl | hd'
  · rw [update_self] at le
    omega
  · exact separate d hd d' hd' ne (by rwa [update_of_ne (ne_of_mem_of_not_mem hd' new)] at le)

/-- A set of at most `D` plaintexts has a sequence of `v` collisions in each half of each of `p` windows, and the sequence in the given
half of window `w` touches all its members. -/
def Stuck (u : ℕ → V → U) (n p D v w : ℕ) (second : Bool) : Prop :=
  ∃ (T : Finset V) (C : ℕ → Bool → Finset (Collision V)), #T ≤ D ∧
    (∀ w' < p, ∀ s, IsSequence u T (window n w') (half n w' s) (C w' s) ∧ #(C w' s) = v) ∧
    ∀ x ∈ T, ∃ c ∈ C w second, Touches u (window n w) c x

variable {n p D v w : ℕ} {second : Bool}

theorem exists_stuck (hp : 0 < p) (hT : T.Nonempty) (hD : #T ≤ D)
    (collide : ∀ w < p, ∀ s, ∀ x ∈ T, ∃ h ∈ half n w s, ∃ x' ∈ T, x' ≠ x ∧ u h x' = u h x) :
    ∃ v ∈ Icc 1 D, ∃ w ∈ range p, ∃ second, Stuck u n p D v w second := by
  let AllReach (v : ℕ) := ∀ w < p, ∀ s, ∃ C, IsSequence u T (window n w) (half n w s) C ∧ #C = v
  have start : AllReach 0 := fun _ _ _ => ⟨∅, ⟨by simp, by simp, 0, by simp⟩, rfl⟩
  have bounded : ¬AllReach (#T + 1) := fun all => by
    obtain ⟨C, hC, card⟩ := all 0 hp false
    have := hC.card_le (half_subset _ _ _)
    omega
  obtain ⟨v, reach, last⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (¬AllReach ·)) (not_not.2 start) ⟨_, bounded⟩
  rw [not_not] at reach
  simp only [AllReach, not_forall] at reach last
  obtain ⟨w, hw, s, longest⟩ := last
  choose! C sequence card using reach
  have touches (x) (hx : x ∈ T) : ∃ c ∈ C w s, Touches u (window n w) c x := by
    by_contra! untouched
    obtain ⟨h, hh, x', hx', ne, eq⟩ := collide w hw s x hx
    exact longest (card w hw s ▸ (sequence w hw s).extend (half_subset _ _ _) (c := ⟨x, x', h⟩) ⟨hx, hx', ne, eq⟩ hh untouched)
  obtain ⟨x, hx⟩ := hT
  obtain ⟨c, hc, -⟩ := touches x hx
  exact ⟨v, card w hw s ▸ mem_Icc.2 ⟨card_pos.2 ⟨c, hc⟩, ((sequence w hw s).card_le (half_subset _ _ _)).trans hD⟩,
    w, mem_range.2 hw, s, T, C, hD, fun w hw s => ⟨sequence w hw s, card w hw s⟩, touches⟩

/-- The plaintexts may be given other names. -/
theorem Stuck.rename (h : Stuck u n p D v w second) (π : Perm V) : Stuck (fun j y => u j (π⁻¹ y)) n p D v w second := by
  obtain ⟨T, C, hD, sequence, touches⟩ := h
  let move (π : Perm V) (c : Collision V) : Collision V := ⟨π c.x, π c.partner, c.round⟩
  have back : LeftInverse (move π⁻¹) (move π) := fun c => by simp [move]
  have touch (W c x) : Touches (fun j y => u j (π⁻¹ y)) W (move π c) (π x) ↔ Touches u W c x := by simp [Touches, move]
  refine ⟨T.image π, fun w s => (C w s).image (move π), card_image_le.trans hD, fun w hw s => ?_,
    forall_mem_image.2 fun x hx => ?_⟩
  · obtain ⟨⟨occurs, mem, order, separate⟩, card⟩ := sequence w hw s
    refine ⟨⟨forall_mem_image.2 fun c hc => ?_, forall_mem_image.2 mem, order ∘ move π⁻¹, ?_⟩,
      (card_image_of_injective _ back.injective).trans card⟩
    · obtain ⟨h₁, h₂, ne, eq⟩ := occurs c hc
      exact ⟨mem_image_of_mem _ h₁, mem_image_of_mem _ h₂, π.injective.ne ne, by simpa [move] using eq⟩
    · refine forall_mem_image.2 fun c hc => forall_mem_image.2 fun c' hc' ne le => mt (touch ..).1 ?_
      exact separate c hc c' hc' (mt (congrArg _) ne) (by simpa only [comp_apply, back _] using le)
  · obtain ⟨c, hc, h⟩ := touches x hx
    exact ⟨_, mem_image_of_mem _ hc, (touch ..).2 h⟩

end FeistelBeyondBirthday.Contracting
