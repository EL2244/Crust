import AnyHardCode.Calculus.Sizes.Linear

/-! # The length and the work of a long derivation -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α β F : Type} [Field F] [Fintype F] [Coded F] {Λ j k K : α → ℕ}

namespace Derivation

section
variable {A B C : Line F}

/-- The rounds after the end only repeat the last line. -/
theorem sum_size_le (d : A ⊢ B) (M : ℕ) : ∑ i ∈ Finset.range M, (d.round i).size ≤ d.work + M * (2 * width B.Data) := by
  calc _ ≤ ∑ i ∈ Finset.range (d.length + M), (d.round i).size := by gcongr; omega
    _ = d.work + M * (Round.id B).size := by simp [Finset.sum_range_add, work, d.done]
    _ = _ := by rw [two_mul]; rfl

theorem work_trans (d : A ⊢ B) (d' : B ⊢ C) : (d ≫ d').work = d.work + d'.work :=
  (Finset.sum_range_add ..).trans <| congrArg₂ _ (Finset.sum_congr rfl fun _ h => congrArg _ (ite_eq_left (Finset.mem_range.1 h)))
    (Finset.sum_congr rfl fun _ _ => by simp [trans])

theorem work_iterate {L : ℕ → Line F} {m l w b : ℕ} (d : ∀ i : Fin m, L i ⊢ L (i + 1))
    (h : ∀ i, (d i).length ≤ l ∧ (d i).work ≤ w ∧ width (L (i + 1)).Data ≤ b) :
    (iterate L m d).length ≤ m * (l + 1) ∧ (iterate L m d).work ≤ m * (w + (l + 1) * (2 * b)) := by
  have short : Finset.univ.sup (fun i => (d i).length) + 1 ≤ l + 1 := Nat.succ_le_succ (Finset.sup_le fun i _ => (h i).1)
  have pos := Nat.add_one_pos (Finset.univ.sup fun i => (d i).length)
  refine ⟨Nat.mul_le_mul_left _ short, ?_⟩
  dsimp only [iterate, inTurn, work]
  generalize Finset.univ.sup (fun i => (d i).length) + 1 = M at short pos
  suffices ∀ n ≤ m, ∑ i ∈ Finset.range (n * M), (if h : i / M < m then (d ⟨i / M, h⟩).round (i % M) else .id (L m)).size ≤
    n * (w + (l + 1) * (2 * b)) from this m le_rfl
  intro n le
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∑ i ∈ Finset.range M, ((d ⟨n, le⟩).round i).size ≤ w + (l + 1) * (2 * b) := by
      grw [sum_size_le, (h _).2.1, (h ⟨n, le⟩).2.2, short]
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.succ_mul n]
    refine add_le_add (ih (by omega)) ((Finset.sum_congr rfl fun i hi => ?_).trans_le step)
    obtain ⟨quotient, rest⟩ := (Nat.div_mod_unique (a := n * M + i) (d := n) (c := i) pos).2 ⟨by ring, Finset.mem_range.1 hi⟩
    rw [quotient, rest, dite_eq_left (Nat.lt_of_succ_le le)]

end

variable {A B C : α → Line F} {l w : α → ℕ}

/-- The derivation has `Õ(2^l)` rounds, which send `Õ(2^w)` bits in all. -/
structure Costs (Λ : α → ℕ) (d : ∀ a, A a ⊢ B a) (l w : α → ℕ) : Prop where
  length : Soft Λ (fun a => (d a).length) l
  work : Soft Λ (fun a => (d a).work) w

variable {d : ∀ a, A a ⊢ B a} {d' : ∀ a, B a ⊢ C a}

theorem Small.costs (h : Small Λ d k) (polynomial : ∀ a, k a ≤ 15 * Λ a := by intro; beta_reduce; omega) :
    Costs Λ d (fun _ => 0) k := by
  have short : Soft Λ (fun a => (d a).length) fun _ => 0 :=
    h.length.weaken 4 (fun a => by have := polynomial a; omega) fun _ => le_rfl
  obtain ⟨b, hb, le⟩ := h.size
  exact ⟨short, (short.mul' hb).of_le fun a => (Finset.sum_le_card_nsmul _ _ _ fun i _ => le a i).trans (by simp)⟩

theorem Costs.mono (h : Costs Λ d j k) (le : ∀ a, j a ≤ l a ∧ k a ≤ w a := by intro; beta_reduce; omega) : Costs Λ d l w :=
  ⟨h.length.mono fun a => (le a).1, h.work.mono fun a => (le a).2⟩

theorem Costs.trans (h : Costs Λ d l w) (h' : Costs Λ d' l w) : Costs Λ (fun a => d a ≫ d' a) l w :=
  ⟨h.length.add h'.length, (h.work.add h'.work).of_le fun _ => (work_trans ..).le⟩

variable {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)]

/-- Derivations one after another. -/
theorem Costs.induct [∀ a, DecidableEq (ι a)] {L : ∀ a, Finset (ι a) → Line F}
    {d : ∀ a (S : Finset (ι a)) (i : (Finset.univ : Finset (ι a))), i.1 ∉ S → (L a S ⊢ L a (insert i.1 S))} (count : Count Λ ι j)
    (hL : Line.Small (fun p : Σ a, Finset (ι a) => Λ p.1) (fun p => L p.1 p.2) fun p => k p.1)
    (h : Costs (fun p : Σ (a : α) (S : Finset (ι a)), {i : ι a // i ∉ S} => Λ p.1)
      (fun p => d p.1 p.2.1 ⟨p.2.2.1, Finset.mem_univ _⟩ p.2.2.2) (fun p => l p.1) fun p => w p.1)
    (le : ∀ a, l a + k a ≤ w a) :
    Costs Λ (fun a => Derivation.induct (L a) Finset.univ (d a)) (fun a => j a + l a) fun a => j a + w a := by
  obtain ⟨l', hl, short⟩ := h.length.exists_bound
  obtain ⟨w', hw, cheap⟩ := h.work.exists_bound
  obtain ⟨b, hb, small⟩ := hL.soft.exists_bound
  let m (a : α) := (sorted (Finset.univ : Finset (ι a))).length
  have bounds (a : α) : (Derivation.induct (L a) Finset.univ (d a)).length ≤ m a * (l' a + 1) ∧
      (Derivation.induct (L a) Finset.univ (d a)).work ≤ m a * (w' a + (l' a + 1) * (2 * b a)) := by
    have none {A B : Line F} (same : A = B) : (ofEq same).length = 0 ∧ (ofEq same).work = 0 := ⟨rfl, rfl⟩
    have length {A B C : Line F} (d : A ⊢ B) (d' : B ⊢ C) : (d ≫ d').length = d.length + d'.length := rfl
    simp only [Derivation.induct, length, work_trans, none, zero_add, add_zero]
    refine work_iterate (L := fun i => L a (firstOf _ i)) _ fun i => ?_
    simp only [length, work_trans, none, add_zero]
    have new := get_notMem_firstOf Finset.univ i
    exact ⟨short ⟨a, _, _, new⟩, cheap ⟨a, _, _, new⟩, small ⟨a, _⟩⟩
  have steps : Soft Λ m j := count.card.of_le (by simp [m])
  exact ⟨(steps.mul (hl.add (.const' 1))).of_le fun a => (bounds a).1,
    (steps.mul (hw.add ((hl.add (.const' 1)).mul' ((Soft.const 2).mul hb) (by simpa using le)))).of_le fun a => (bounds a).2⟩

/-- Derivations side by side. -/
theorem Costs.inGate {Ξ : ∀ a, Gate F (ι a)} {A : ∀ a, ι a → Line F} {B : Line F} {d : ∀ a i, A a i ⊢ B} (count : Count Λ ι j)
    (h : Costs (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) (fun p => l p.1) fun p => w p.1) (le : ∀ a, l a ≤ w a) :
    Costs Λ (fun a => AnyHardCode.inGate (Ξ a) (d a)) l fun a => j a + w a := by
  obtain ⟨l', hl, short⟩ := h.length.exists_bound
  obtain ⟨w', hw, cheap⟩ := h.work.exists_bound
  have length : Soft Λ (fun a => (AnyHardCode.inGate (Ξ a) (d a)).length) l :=
    (hl.add (.const' 1)).of_le fun a => Nat.succ_le_succ (Finset.sup_le fun i _ => short ⟨a, i⟩)
  refine ⟨length, ((count.card.mul ((hw.add (length.mul' (.const (2 * width B.Data)) le)).add (length.mul' (.const 2) le))).add
    (length.mul' (.const (2 * width F + 4)) fun a => le_add_left (le a))).of_le fun a => ?_⟩
  refine (Finset.sum_le_sum fun i hi => (congrArg Round.size (ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))).trans_le
    (Round.size_inGate ..)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_) (by simp [AnyHardCode.inGate])
  grw [Finset.sum_add_distrib, sum_size_le, cheap ⟨a, i⟩]
  simp [AnyHardCode.inGate]

/-- Refutations of all the cases of a disjunction. -/
theorem Costs.byCases {A : ∀ a, ι a → Line F} {B : Line F} {d : ∀ a i, A a i ⊢ B} (count : Count Λ ι j)
    (h : Costs (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) (fun p => l p.1) fun p => w p.1)
    (le : ∀ a, l a ≤ w a) (polynomial : ∀ a, j a ≤ 15 * Λ a) :
    Costs Λ (fun a => AnyHardCode.byCases (d a)) l fun a => j a + w a :=
  (Costs.inGate (A := A) (d := d) count h le).trans ((Small.contract count (.const B)).costs polynomial).mono

end Derivation

end AnyHardCode
