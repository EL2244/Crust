import TweakableRounds.Sampling.Forward

/-!
# The backward phase (Section 6.2)

The paper keeps partial tables G₁, …, Gᵣ. A history here carries complete S-boxes, of which only the `known` entries count. The
step for a query `j` draws all other entries afresh, conditioned on the network's mapping the plaintext of `j` to its ciphertext.
That is the paper's step: `History.Next.ex_joins` shows that it conditions the backward path on not being blocked.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting

/-- An outcome of the forward phase in which every query has stopped. -/
structure Outcome (τ : Setting) where
  T : τ.Layers
  S : τ.SBoxes
  contains : τ.Agree τ.asked τ.Q S
  stopped : τ.active T S τ.r = ∅

variable {τ : Setting} {o : Outcome τ} {j ℓ : τ.ι} {i : ℕ} {S' : τ.SBoxes}

namespace Outcome

/-- The round in front of which query `ℓ` stops, and in which it will be joined. -/
def m (o : Outcome τ) (ℓ : τ.ι) : ℕ := Nat.find (p := fun i => ℓ ∉ τ.active o.T o.S i) ⟨τ.r, by simp [o.stopped]⟩

theorem mem_active : ℓ ∈ τ.active o.T o.S i ↔ i < o.m ℓ := by
  rw [m, Nat.lt_find_iff]
  exact ⟨fun h k le => not_not.2 (active_anti le h), fun h => not_not.1 (h i le_rfl)⟩

theorem one_le_m (o : Outcome τ) (ℓ : τ.ι) : 1 ≤ o.m ℓ := mem_active.1 mem_active_zero
theorem m_le (o : Outcome τ) (ℓ : τ.ι) : o.m ℓ ≤ τ.r := not_lt.1 fun h => by simpa [o.stopped] using mem_active.2 h

end Outcome

/-- The S-boxes so far, and the set of completed queries. -/
structure History (o : Outcome τ) where
  S : τ.SBoxes
  done : Finset τ.ι

/-- The history at the end of the forward phase. -/
def Outcome.start (o : Outcome τ) : History o := ⟨o.S, ∅⟩

namespace History

variable (h : History o)

/-- The state v_ℓ^i. It is meaningful if `ℓ` is completed or `i < m ℓ`. -/
abbrev state (ℓ : τ.ι) (i : ℕ) : τ.State := τ.output o.T h.S ℓ i

/-- The outputs of the entries in Gᵢ: the attacker's, the forward entries, and those of the completed queries. -/
def known (i : ℕ) : Finset τ.X := τ.used o.T h.S (τ.active o.T o.S i ∪ h.done) i

/-- The S-boxes `S'` contain G₁, …, Gᵣ. -/
def Allows (S' : τ.SBoxes) : Prop := τ.Agree h.known h.S S'

/-- Uniform S-boxes that contain G₁, …, Gᵣ. -/
def fill : Law τ.SBoxes := τ.fill h.known h.S

/-- The history in which `j` has been completed with the entries of `S'`. -/
def after (j : τ.ι) (S' : τ.SBoxes) : History o := ⟨S', insert j h.done⟩

/-- The step for query `j`. -/
def step (j : τ.ι) : Law (History o) := (h.fill.cond (τ.Joins o.T · j)).map (h.after j)

/-- What every history of the procedure satisfies. The queries that got furthest are completed first. -/
structure Valid : Prop where
  keeps_forward : o.start.Allows h.S
  joins : ∀ ℓ ∈ h.done, τ.Joins o.T h.S ℓ
  furthest_first : ∀ ℓ ∈ h.done, ∀ ℓ', o.m ℓ < o.m ℓ' → ℓ' ∈ h.done

/-- The history is valid, and `j` can be the next query. -/
structure Next (j : τ.ι) : Prop where
  valid : h.Valid
  not_done : j ∉ h.done
  furthest : ∀ ℓ, o.m j < o.m ℓ → ℓ ∈ h.done

/-! ## The two sources of error -/

/-- The set Vᵢ of states that `j` can take: it avoids the completed queries with the same tweak. -/
def possible (j : τ.ι) (i : ℕ) : Finset τ.State := {v | ∀ ℓ ∈ h.done, (τ.t j, v) ≠ (τ.t ℓ, h.state ℓ i)}

/-- The set Cᵢ of possible states that are not fresh. -/
def colliding (j : τ.ι) (i : ℕ) : Finset τ.State := {v ∈ h.possible j i | ¬Fresh (h.known i) v}

/-- Definition 6.3. The states `v` run backward through the S-boxes `S'`, from `first` in round `top` down to round `m j`, and
collide in every round. In any round the walk may restart from the state that `ω` offers. -/
structure CollidingWalk (j : τ.ι) (S' : τ.SBoxes) (ω : τ.ι × ℕ → τ.State) (top : ℕ) (first : τ.State) (v : ℕ → τ.State) :
    Prop where
  collides : ∀ i, o.m j ≤ i → i ≤ top → v i ∈ h.colliding j i
  start : v top = first ∨ v top = ω (j, top)
  step : ∀ i, o.m j ≤ i → i < top → v i = (o.T i (τ.t j)).symm ((S' (i + 1)).symm ∘ v (i + 1)) ∨ v i = ω (j, i)

/-- The set Lᵢ of the outputs of left entries, which are the forward and the adapted entries. -/
def left (i : ℕ) : Finset τ.X := τ.used o.T h.S (τ.active o.T o.S i ∪ h.done.filter (o.m · = i)) i \ τ.asked i

/-- In round `i`, query `ℓ` collides neither with the attacker's entries, nor with itself, nor with another completed query. -/
def NonColliding (ℓ : τ.ι) (i : ℕ) : Prop := Fresh (τ.used o.T h.S (h.done.erase ℓ) i) (h.state ℓ i)

/-- Definition 6.5. Query `ℓ` has collided all the way from its ciphertext into a left entry of round `κ`, before its own join. -/
structure BadAt (ℓ : τ.ι) (κ : ℕ) : Prop where
  done : ℓ ∈ h.done
  m_lt : o.m ℓ < κ
  le_r : κ ≤ τ.r
  hits : Hits (h.left κ) (h.state ℓ κ)
  collides : ∀ i, κ < i → i ≤ τ.r → ¬h.NonColliding ℓ i

/-- Some query is bad. -/
def Bad : Prop := ∃ ℓ κ, h.BadAt ℓ κ

instance : Decidable h.Bad := Classical.dec _

/-! ## Invariants (Lemma 6.2) -/

variable {h}

theorem start_known (i : ℕ) : o.start.known i = τ.used o.T o.S (τ.active o.T o.S i) i := by simp [known, Outcome.start]

theorem start_valid (o : Outcome τ) : o.start.Valid := ⟨.refl _ _, by simp [Outcome.start], by simp [Outcome.start]⟩

theorem mem_known {b : τ.X} :
    b ∈ h.known i ↔ b ∈ τ.asked i ∨ ∃ ℓ, (i < o.m ℓ ∨ ℓ ∈ h.done) ∧ ∃ a, h.state ℓ i a = b := by
  simp only [known, mem_used, mem_union, Outcome.mem_active]

theorem mem_left {b : τ.X} :
    b ∈ h.left i ↔ b ∉ τ.asked i ∧ ∃ ℓ, (i < o.m ℓ ∨ ℓ ∈ h.done ∧ o.m ℓ = i) ∧ ∃ a, h.state ℓ i a = b := by
  simp only [left, mem_sdiff, mem_used, mem_union, Outcome.mem_active, mem_filter]
  grind

theorem allows_of_mem_fill (mem : S' ∈ h.fill.support) : h.Allows S' := agree_of_mem_fill mem

namespace Allows

theorem output_eq (allows : h.Allows S') (hi : i ≤ τ.r) (hℓ : i < o.m ℓ ∨ ℓ ∈ h.done) : τ.output o.T S' ℓ i = h.state ℓ i :=
  Agree.output_eq (B := fun i => τ.active o.T o.S i ∪ h.done) allows
    (fun i => union_subset_union (active_anti i.le_succ) Subset.rfl) hi (by rwa [mem_union, Outcome.mem_active])

theorem used_eq (allows : h.Allows S') (hi : i ≤ τ.r) {A : Finset τ.ι} (hA : ∀ ℓ ∈ A, i < o.m ℓ ∨ ℓ ∈ h.done) :
    τ.used o.T S' A i = τ.used o.T h.S A i :=
  congrArg (τ.asked i ∪ ·) (biUnion_congr rfl fun ℓ hℓ => by rw [allows.output_eq hi (hA ℓ hℓ)])

theorem known_after (allows : h.Allows S') (hi : i ≤ τ.r) :
    (h.after j S').known i = h.known i ∪ blocks (τ.output o.T S' j i) := by
  rw [known, known, ← allows.used_eq hi (by simp [Outcome.mem_active])]
  simp only [after, used, union_insert, biUnion_insert, union_assoc, union_comm (blocks _)]

theorem known_subset (allows : h.Allows S') (hi : i ≤ τ.r) : h.known i ⊆ (h.after j S').known i :=
  subset_union_left.trans (allows.known_after hi).ge

end Allows

namespace Valid

theorem contains (valid : h.Valid) : τ.Agree τ.asked τ.Q h.S :=
  o.contains.trans (Agree.anti valid.keeps_forward fun _ _ => asked_subset_used)

theorem contains_of_allows (valid : h.Valid) (allows : h.Allows S') : τ.Agree τ.asked τ.Q S' :=
  valid.contains.trans (Agree.anti allows fun _ _ => asked_subset_used)

/-- The states of the forward phase never change. -/
theorem state_eq_forward (valid : h.Valid) (hi : i < o.m ℓ) : h.state ℓ i = τ.output o.T o.S ℓ i :=
  valid.keeps_forward.output_eq (hi.le.trans (o.m_le ℓ)) (.inl hi)

theorem joins_of_allows (valid : h.Valid) (allows : h.Allows S') (hℓ : ℓ ∈ h.done) : τ.Joins o.T S' ℓ := by
  rw [Joins, allows.output_eq le_rfl (.inr hℓ)]
  exact valid.joins ℓ hℓ

/-- In the round where it stops, a query collides with none of the others that have come as far. -/
theorem fresh_at_stop (valid : h.Valid) (ℓ : τ.ι) {A : Finset τ.ι} (hA : ∀ ℓ' ∈ A, ℓ' ≠ ℓ ∧ o.m ℓ ≤ o.m ℓ') :
    Fresh (τ.used o.T h.S A (o.m ℓ)) (h.state ℓ (o.m ℓ)) := by
  obtain ⟨i, e⟩ : ∃ i, o.m ℓ = i + 1 := ⟨o.m ℓ - 1, by have := o.one_le_m ℓ; omega⟩
  have hi : i + 1 ≤ τ.r := e ▸ o.m_le ℓ
  have same : τ.Agree (fun i => τ.used o.T o.S (τ.active o.T o.S i) i) o.S h.S :=
    Agree.anti valid.keeps_forward fun i _ => (start_known i).ge
  have mem {k ℓ'} (hk : k ≤ τ.r) : ℓ' ∈ τ.active o.T h.S k ↔ k < o.m ℓ' := by rw [same.active_eq hk, Outcome.mem_active]
  have stops : ¬τ.Clashes o.T h.S i (τ.active o.T h.S i) ℓ := fun clash =>
    ((mem hi).1 (mem_active_succ.2 ⟨(mem (by omega)).2 (by omega), clash⟩)).ne' e
  rw [clashes_iff (valid.contains _ (mem_Icc.2 ⟨by omega, hi⟩)), not_not] at stops
  rw [e]
  exact stops.anti (used_mono fun ℓ' hℓ' => mem_erase.2 ⟨(hA ℓ' hℓ').1, (mem (by omega)).2 (by have := (hA ℓ' hℓ').2; omega)⟩)

end Valid

namespace Next

theorem m_le (next : h.Next j) (hℓ : ℓ ∈ h.done) : o.m j ≤ o.m ℓ :=
  not_lt.1 fun lt => next.not_done (next.valid.furthest_first ℓ hℓ j lt)

/-- Lemma 6.2(a). -/
theorem known_eq (next : h.Next j) (hi : o.m j ≤ i) : h.known i = τ.used o.T h.S h.done i := by
  rw [known, union_eq_right.2 fun ℓ hℓ => next.furthest ℓ (hi.trans_lt (Outcome.mem_active.1 hℓ))]

theorem room (next : h.Next j) (hi : o.m j ≤ i) : #(h.known i) + τ.w ≤ τ.p + τ.w * τ.q := by
  have : τ.w * (#h.done + 1) ≤ τ.w * τ.q := Nat.mul_le_mul_left _ (card_lt_univ_of_notMem next.not_done)
  have := next.known_eq hi ▸ card_used_le (T := o.T) (S := h.S) (A := h.done) (i := i)
  linarith

/-- Lemma 6.2(b): the input at which `j` waits is still fresh. -/
theorem fresh_input (next : h.Next j) : Fresh (h.known (o.m j)) (h.state j (o.m j)) := by
  rw [next.known_eq le_rfl]
  exact next.valid.fresh_at_stop j fun ℓ hℓ => ⟨fun e => next.not_done (e ▸ hℓ), next.m_le hℓ⟩

theorem valid_after (next : h.Next j) (allows : h.Allows S') (joins : τ.Joins o.T S' j) : (h.after j S').Valid where
  keeps_forward := Agree.trans next.valid.keeps_forward <| Agree.anti allows fun i hi => by
    rw [start_known]
    exact (next.valid.keeps_forward.used_eq (mem_Icc.1 hi).2 fun ℓ hℓ => .inl (Outcome.mem_active.1 hℓ)).ge.trans
      (used_mono subset_union_left)
  joins := (forall_mem_insert ..).2 ⟨joins, fun _ => next.valid.joins_of_allows allows⟩
  furthest_first := (forall_mem_insert ..).2 ⟨fun ℓ lt => mem_insert_of_mem (next.furthest ℓ lt),
    fun ℓ hℓ ℓ' lt => mem_insert_of_mem (next.valid.furthest_first ℓ hℓ ℓ' lt)⟩

end Next
end History
end TweakableRounds
