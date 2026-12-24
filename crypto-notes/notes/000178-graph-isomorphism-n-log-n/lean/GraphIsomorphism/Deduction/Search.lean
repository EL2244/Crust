import GraphIsomorphism.Deduction.Progress
import GraphIsomorphism.Deduction.Reading

/-!
# The search for an asymmetry (Proposition 7.4)

With nothing pinned, the search reads as much as it can. At an obstruction it tries every choice of six more pins, and
keeps one that has made progress. Each such round lowers `Λ < 3 log n`, so no more than `18 log n` points are ever
pinned.

A round solves `k ^ 6` times as many instances as the one before, but their price has fallen by the factor `D ≥ k ^ 8`.
So all rounds together cost at most twice as much as the first. This takes the place of Lemma 7.9.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise Deduction

namespace Deduction

variable {V Ω X L : Type} [MulAction (Perm V) Ω] [MulAction (Perm V) X] [DecidableEq X] [DecidableEq Ω] [Fintype Ω]
  (I : Instance V Ω L) (parts : Finset (Finset X)) (P : Pattern V Ω X) (p : Ω)

/-- The state between two rounds. The orbit of `p` is an obstruction, and six pins are left for each unit of its `Λ`. -/
structure Stuck : Prop where
  admissible : Admissible I parts P
  mem : p ∈ I.window
  obstructs : Obstructs I parts P (orb P.group p)
  few : #P.pins + 6 + 6 * height P.group p ≤ 18 * lg (Fintype.card Ω)

/-- What a round achieves. With six more pins, the pattern does not occur everywhere, or it has an obstruction inside
the old one with a lower `Λ`. These are the cases (i) and (ii) of Lemma 7.8. -/
structure Advances (next : Pattern V Ω X × Ω) : Prop where
  admissible : Admissible I parts next.1
  pins : #next.1.pins ≤ #P.pins + 6
  lower : next.1.Everywhere parts → Obstructs I parts next.1 (orb next.1.group next.2) ∧
    orb next.1.group next.2 ⊆ orb P.group p ∧ height next.1.group next.2 < height P.group p

/-- The result of the search: a pattern with at most `18 log n` pins that does not occur everywhere, unless its window
is the whole string. -/
structure Found : Prop where
  admissible : Admissible I parts P
  few : #P.pins ≤ 18 * lg (Fintype.card Ω)
  read : P.Everywhere parts → I.window ⊆ P.window

/-- There is only one part, or every part has `t + s` points, where `s` is the number of parts. -/
def RoomFor (t : ℕ) : Prop := #parts = 1 ∨ ∀ Δ ∈ parts, t + #parts ≤ #Δ

/-- The price of a round: `k ^ (|τ| + O(1))` reduced instances on the obstruction. -/
def roundPrice (D unit : ℕ) : ℕ := #(ground parts) ^ (#P.pins + 16) * (unit * weight D P.group (orb P.group p))

variable {I parts P p} {next : Pattern V Ω X × Ω}

theorem Stuck.orb_subset (h : Stuck I parts P p) (inv : Invariant I.group I.window) : orb P.group p ⊆ I.window :=
  (inv.mono h.admissible.group_le).orb_subset h.mem

/-- The hypothesis of Lemma 7.8 is met in every round. -/
theorem Stuck.room (h : Stuck I parts P p) (room : RoomFor parts (18 * lg (Fintype.card Ω))) :
    #parts = 1 ∨ ∀ Δ ∈ parts, #parts + 5 ≤ #(Δ \ P.pins) := Or.imp_right (fun large Δ hΔ => by
  have := large Δ hΔ
  have := h.few
  have := le_card_sdiff P.pins Δ
  omega) room

theorem Advances.stuck (h : Advances I parts P p next) (old : Stuck I parts P p) (inv : Invariant I.group I.window)
    (all : next.1.Everywhere parts) : Stuck I parts next.1 next.2 :=
  let ⟨obstructs, subset, _⟩ := h.lower all
  ⟨h.admissible, old.orb_subset inv (subset mem_orb_self), obstructs, by have := h.pins; have := old.few; omega⟩

variable [Fintype V] [DecidableEq V]

/-- By Theorem 6.2, there are enough pins for the first obstruction. -/
theorem Stuck.of_no_pins (schreier : Schreier) (adm : Admissible I parts P) (mem : p ∈ I.window)
    (obstructs : Obstructs I parts P (orb P.group p)) (none : P.pins = ∅) : Stuck I parts P p := by
  refine ⟨adm, mem, obstructs, ?_⟩
  have := height_lt (G := P.group) (p := p) schreier (card_le_univ _)
  rw [none, card_empty, lg]
  omega

/-- **Lemma 7.9.** Each round costs at most half as much as the one before. -/
theorem Advances.cheaper {D unit : ℕ} (h : Advances I parts P p next) (all : next.1.Everywhere parts)
    (two : 2 ≤ #(ground parts)) (base : #(ground parts) ^ 8 ≤ D) :
    2 * roundPrice parts next.1 next.2 D unit ≤ roundPrice parts P p D unit := by
  obtain ⟨-, subset, lower⟩ := h.lower all
  have pins := h.pins
  simp only [roundPrice, weight_orb]
  generalize #(ground parts) = k at two base
  have pos : 0 < k := by omega
  calc _ ≤ k ^ 2 * (k ^ (#P.pins + 6 + 16) * (unit * (#(orb P.group p) * D ^ height next.1.group next.2))) :=
        Nat.mul_le_mul (two.trans (Nat.le_self_pow (by omega) k)) (Nat.mul_le_mul (Nat.pow_le_pow_right pos (by omega))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_card subset))))
    _ = k ^ (#P.pins + 16) * (unit * (#(orb P.group p) * (D ^ height next.1.group next.2 * k ^ 8))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ base).trans
        (Nat.pow_le_pow_right (i := _ + 1) ((Nat.pow_pos pos).trans_le base) lower))))

end Deduction

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω X L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)]
  [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {parts : ∀ a, Finset (Finset (X a))} {D unit : α → ℕ}
  {P : ∀ a, Pattern (V a) (Ω a) (X a)} {p : ∀ a, Ω a} {U : ∀ a, Finset (Ω a)} {N : ∀ a, Finset (X a)}

/-! ## The tests take polynomial time -/

omit [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, MulAction (Perm (V a)) (Ω a)] in
@[ptime] theorem Deduction.pdec_everywhere (act : PAct e V X) (hP : PTime e P) (hparts : PTime e parts) :
    PDec e fun a => (P a).Everywhere (parts a) :=
  .congr (p := fun a => ∀ t ∈ triples (parts a), ∃ g ∈ (P a).inX, ∀ z ∈ (P a).pins, g • z = rotate t z)
    (by polytime [PDec.bex]) fun a => forall_cycles (P := fun c => ∃ g ∈ (P a).inX, ∀ z ∈ (P a).pins, g • z = c z)

@[ptime] theorem Deduction.pdec_reveals (hΩ : Listed e Ω) (act : PAct e V Ω) (actX : PAct e V X) (hP : PTime e P)
    (hU : PTime e U) (hN : PTime e N) : PDec e fun a => (P a).Reveals (U a) (N a) :=
  .congr (p := fun a => ∀ r ∈ (P a).inX, (∀ z ∈ (P a).pins \ N a, r • z = z) → r • N a = N a →
      (transporter ((P a).group : Set (Perm (V a))) (U a) fun p => r⁻¹ • p).Nonempty → ∀ z ∈ N a, r • z = z)
    (by polytime) fun _ => .rfl

@[ptime] theorem Deduction.pdec_progress (hΩ : Listed e Ω) (act : PAct e V Ω) (actX : PAct e V X) (hP : PTime e P)
    (hparts : PTime e parts) (hU : PTime e U) (hN : PTime e N) (hp : PTime e p) :
    PDec e fun a => (P a).Progress (parts a) (U a) (N a) (p a) := by polytime

namespace GiantCase

/-! ## One round -/

/-- A trial is carried out for each of the at most `k ^ 6` choices of pins. -/
theorem try_all (h : GiantCase O e I parts D unit) (hP : PTime e P) (hp : PTime e p)
    (stuck : ∀ a, Stuck (I a) (parts a) (P a) (p a)) :
    Finds O e (fun a => roundPrice (parts a) (P a) (p a) (D a) (unit a))
      fun a (table : {N // N ∈ choices (parts a) (P a).pins} → Pattern (V a) (Ω a) (X a) × Option (Ω a)) =>
        ∀ N, Tried (I a) (parts a) (P a) (orb (P a).group (p a)) N.1 (table N) := by
  obtain ⟨hV, hΩ, act, -⟩ := h.effective
  have hparts := h.ptime_parts
  have unpinned : PTime e fun a => ground (parts a) \ (P a).pins := by polytime
  have hchoices : PTime e fun a => choices (parts a) (P a).pins := .powersetCard (by polytime) unpinned
    ((unpinned.card.succ.pbound.pow 6).of_le fun _ => Nat.pow_le_pow_right (Nat.succ_pos _) (min_le_left ..))
  let Choice (a N) := N ∈ choices (parts a) (P a).pins
  have one := (h.given Choice).trial (P := fun q : With Choice => P q.1.1)
    (U := fun q => orb (P q.1.1).group (p q.1.1)) (N := fun q => q.1.2) (by polytime) (by polytime) (by polytime)
    (fun q => (stuck q.1.1).admissible) (fun _ => invariant_orb) (fun q => (stuck q.1.1).orb_subset (h.invariant _))
    (fun q => (mem_powersetCard.1 q.2).1) (fun q => card_le_six q.2)
    fun q => Nat.le_of_add_right_le (stuck q.1.1).few
  refine (Finds.each (O := O) (P := fun a => Tried (I a) (parts a) (P a) (orb (P a).group (p a))) (c := fun a _ =>
    #(ground (parts a)) ^ (#(P a).pins + 10) * (unit a * weight (D a) (P a).group (orb (P a).group (p a))))
    hchoices one).mono fun a => ?_
  rw [sum_const, smul_eq_mul, roundPrice]
  exact (Nat.mul_le_mul_right _ (card_choices_le (Nat.zero_lt_of_lt (h.eight_le a)))).trans_eq (by ring)

/-- One of the trials has advanced, and it can be recognized. -/
theorem exists_advance (h : GiantCase O e I parts D unit)
    {table : ∀ a, {N // N ∈ choices (parts a) (P a).pins} → Pattern (V a) (Ω a) (X a) × Option (Ω a)} (hP : PTime e P)
    (hp : PTime e p) (htable : PTime e table) (stuck : ∀ a, Stuck (I a) (parts a) (P a) (p a))
    (room : ∀ a, RoomFor (parts a) (18 * lg (Fintype.card (Ω a))))
    (tried : ∀ a N, Tried (I a) (parts a) (P a) (orb (P a).group (p a)) (Subtype.val N) (table a N)) :
    ∃ next : ∀ a, Pattern (V a) (Ω a) (X a) × Ω a,
      PTime e next ∧ ∀ a, Advances (I a) (parts a) (P a) (p a) (next a) := by
  obtain ⟨hV, hΩ, act, -⟩ := h.effective
  have hparts := h.ptime_parts
  have actX := h.action
  -- Some trial shows a sign of progress,
  obtain ⟨best, hbest, good⟩ := PDec.exists_ptime (p := fun a (c : {N // N ∈ choices (parts a) (P a).pins} × Ω a) =>
    (table a c.1).1.Everywhere (parts a) →
      (table a c.1).2 = some c.2 ∧ (table a c.1).1.Progress (parts a) (orb (P a).group (p a)) c.1.1 c.2)
    (htable.listed.prod hΩ) (by polytime) fun a => by
    obtain ⟨N, hN, good⟩ := (stuck a).admissible.exists_choice (stuck a).obstructs ((stuck a).room (room a))
    by_cases all : (table a ⟨N, hN⟩).1.Everywhere (parts a)
    · obtain ⟨q, progress⟩ := good _ _ (tried a ⟨N, hN⟩).trial (tried a ⟨N, hN⟩).stopped all
      exact ⟨(⟨N, hN⟩, q), fun _ => progress⟩
    · exact ⟨(⟨N, hN⟩, p a), fun h => (all h).elim⟩
  -- and any trial that does has lowered `Λ`.
  refine ⟨fun a => ((table a (best a).1).1, (best a).2), by polytime, fun a => ?_⟩
  obtain ⟨trial, stopped⟩ := tried a (best a).1
  refine ⟨trial.new, trial.card_pins_le.trans (Nat.add_le_add_left (card_le_six (best a).1.2) _), fun all => ?_⟩
  rw [(good a all).1] at stopped
  exact ⟨stopped.2.1, (trial.orb_subset stopped.1).trans sdiff_subset,
    (trial.height_lt stopped all (good a all).2).trans_eq (height_eq (mem_sdiff.1 stopped.1).1)⟩

/-- **Lemma 7.8.** Try every choice of six more pins, and keep one that has advanced. -/
theorem round (h : GiantCase O e I parts D unit) (hP : PTime e P) (hp : PTime e p)
    (stuck : ∀ a, Stuck (I a) (parts a) (P a) (p a)) (room : ∀ a, RoomFor (parts a) (18 * lg (Fintype.card (Ω a)))) :
    Finds O e (fun a => roundPrice (parts a) (P a) (p a) (D a) (unit a))
      fun a => Advances (I a) (parts a) (P a) (p a) := by
  obtain ⟨table, htable, tried⟩ := h.try_all hP hp stuck
  have code := PTree.self (e := fun a => .node (e a) (enc (table a)))
  obtain ⟨next, hnext, advances⟩ := (h.pull (fun a => a) code.fst).exists_advance (table := table)
    (hP.pull (fun a => a) code.fst) (hp.pull (fun a => a) code.fst) code.snd stuck room tried
  exact ⟨next, (htable.seq (c' := fun _ => 0) hnext.computes).mono fun _ => (Nat.add_zero _).le, advances⟩

/-! ## All rounds -/

/-- Rounds are repeated until the pattern does not occur everywhere. Together they cost twice as much as the first. -/
theorem rounds (h : GiantCase O e I parts D unit) (hP : PTime e P) (hp : PTime e p)
    (stuck : ∀ a, Stuck (I a) (parts a) (P a) (p a)) (room : ∀ a, RoomFor (parts a) (18 * lg (Fintype.card (Ω a)))) :
    Finds O e (fun a => 2 * roundPrice (parts a) (P a) (p a) (D a) (unit a)) fun a => Found (I a) (parts a) := by
  classical
  have hΩ := h.effective.positions
  have hparts := h.ptime_parts
  have act := h.action
  let Inv (a) (s : Pattern (V a) (Ω a) (X a) × Ω a) := Stuck (I a) (parts a) s.1 s.2
  have small : Small e Inv := ((h.small.prod (.of_bounded (P := fun _ _ => True) hΩ.bounded)).mono
    fun a s (stuck : Inv a s) => ⟨⟨stuck.admissible, by have := stuck.few; omega⟩, trivial⟩).bounded_subtype
  have short : PBound e fun a => height (P a).group (p a) :=
    .of_le (n := fun a => 18 * lg (Fintype.card (Ω a))) (by polytime) fun a => by have := (stuck a).few; omega
  have step := (h.given Inv).round (P := fun q : With Inv => q.1.2.1) (p := fun q => q.1.2.2) (by polytime)
    (by polytime) (fun q => q.2) fun _ => room _
  refine Finds.loop Inv (rank := fun _ s => height s.1.group s.2)
    (credit := fun a s => 2 * roundPrice (parts a) s.1 s.2 (D a) (unit a)) (fun a => (P a, p a)) _ small (hP.pair hp)
    stuck short (fun _ => Nat.le_mul_of_pos_left _ two_pos)
    (step.finish (fun q s => if s.1.Everywhere (parts q.1.1) then .inl s else .inr s.1) (by polytime) ?_)
  rintro ⟨⟨a, s⟩, stuck : Inv a s⟩ next advances
  dsimp only at advances ⊢
  split
  next all =>
    have := advances.cheaper (unit := unit a) all (le_trans (by omega) (h.eight_le a)) (h.base a)
    exact ⟨advances.stuck stuck (h.invariant a) all, (advances.lower all).2.2, by omega⟩
  next fails =>
    exact ⟨advances.admissible, by have := advances.pins; have := stuck.few; omega, fun all => (fails all).elim⟩

/-- With nothing pinned, the search reads the whole string or comes to its first obstruction. -/
theorem first_reading (h : GiantCase O e I parts D unit) (schreier : Schreier) :
    Finds O e (fun a => #(ground (parts a)) ^ 10 * (unit a * weight (D a) (I a).group (I a).window)) fun a =>
      Sum.elim (Found (I a) (parts a))
        fun s : Pattern (V a) (Ω a) (X a) × Ω a => Stuck (I a) (parts a) s.1 s.2 ∧ s.1.pins = ∅ := by
  have hV := h.effective.points
  have hI := h.ptime_instance
  have read := h.trial (P := fun a => .empty (I a).group) (U := fun a => (I a).window) (N := fun _ => ∅) (by polytime)
    (by polytime) .empty (fun a => admissible_empty (h.giant a)) h.invariant (fun _ => Subset.rfl)
    (fun _ => empty_subset _) (by simp) fun a => by
      have := lg_pos (Fintype.card (Ω a))
      rw [Pattern.empty, card_empty]
      omega
  refine (read.finish (fun _ r => r.2.elim (.inl r.1) fun p => .inr (r.1, p)) (by polytime) ?_).mono
    fun a => by simp only [Pattern.empty, card_empty, zero_add, le_rfl]
  rintro a ⟨P, _ | p⟩ ⟨trial, stopped⟩ <;> have pins : P.pins = ∅ := trial.pins_eq.trans (union_empty _)
  · exact ⟨trial.new, by simp [pins], fun _ => stopped⟩
  · exact ⟨.of_no_pins schreier trial.new (mem_sdiff.1 stopped.1).1 stopped.2.1 pins, pins⟩

/-- **Proposition 7.4.** The search finds a pattern with at most `18 log n` pins that does not occur everywhere, unless
it can read the whole string. -/
theorem exists_pattern (h : GiantCase O e I parts D unit) (schreier : Schreier)
    (room : ∀ a, RoomFor (parts a) (18 * lg (Fintype.card (Ω a)))) :
    Finds O e (fun a => D a ^ 4 * (unit a * weight (D a) (I a).group (I a).window)) fun a => Found (I a) (parts a) := by
  let First (a) (s : Pattern (V a) (Ω a) (X a) × Ω a) := Stuck (I a) (parts a) s.1 s.2 ∧ s.1.pins = ∅
  have rest := (h.given First).rounds (P := fun q : With First => q.1.2.1) (p := fun q => q.1.2.2) (by polytime)
    (by polytime) (fun q => q.2.1) fun _ => room _
  refine ((h.first_reading schreier).cases
    (c' := fun a => 2 * (#(ground (parts a)) ^ 16 * (unit a * weight (D a) (I a).group (I a).window)))
    (Computes.finds (f := fun q => q.1.2) (PTime.computes (by polytime)) fun q => q.2)
    (rest.mono fun q => ?_)).mono fun a => ?_
  · obtain ⟨stuck, pins⟩ := q.2
    simp only [roundPrice, pins, card_empty, zero_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (weight_mono (h.base_pos _) stuck.admissible.group_le (stuck.orb_subset (h.invariant _)))))
  · have eight := h.eight_le a
    have pos := Nat.zero_lt_of_lt eight
    rw [← mul_assoc 2, ← add_mul]
    refine Nat.mul_le_mul_right _ ?_
    calc _ ≤ #(ground (parts a)) ^ 16 * 8 := by have := Nat.pow_le_pow_right pos (show 10 ≤ 16 by decide); omega
      _ ≤ #(ground (parts a)) ^ (16 + 1) := Nat.mul_le_mul_left _ eight
      _ ≤ (#(ground (parts a)) ^ 8) ^ 4 := (Nat.pow_le_pow_right pos (by decide)).trans_eq (pow_mul ..)
      _ ≤ _ := Nat.pow_le_pow_left (h.base a) 4

end GiantCase

end GraphIsomorphism
