import EKEM.Straight.Definition

/-! # Putting straight-line computations together

Costs add. Rearranging bits is free, and every Boolean circuit can be used, at five instructions for a gate. -/

noncomputable section
namespace EKEM
open Complexity

namespace Stores
variable {X Y : Type} {A S T : Set (X → F2)} {s t : ℕ}

theorem subset (h : Stores A t S) : A ⊆ S := by
  induction h with
  | start => exact le_rfl
  | products _ _ _ _ _ ih => exact fun _ hx => .inr (ih hx)
  | lookups _ _ _ _ _ _ ih => exact fun _ hx => .inl (ih hx)

theorem trans (h : Stores A s S) (h' : Stores S t T) : Stores A (s + t) T := by
  induction h' with
  | start => exact h
  | products a b _ ha hb ih => rw [← Nat.add_assoc]; exact ih.products a b ha hb
  | lookups u v short _ hu hv ih => rw [← Nat.add_assoc]; exact ih.lookups u v short hu hv

/-- A computation can be run on any bits that are already stored. -/
theorem substitute (h : Stores A t S) (f : Y → X) {B : Set (Y → F2)} (hB : ∀ a ∈ A, (fun y => a (f y)) ∈ B) :
    ∃ T, Stores B t T ∧ ∀ a ∈ S, (fun y => a (f y)) ∈ T := by
  induction h with
  | start => exact ⟨B, .start, hB⟩
  | products a b _ ha hb ih =>
    obtain ⟨T, hT, mem⟩ := ih
    refine ⟨_, hT.products _ _ (fun i => mem _ (ha i)) fun i => mem _ (hb i), ?_⟩
    rintro c (rfl | hc)
    exacts [.inl rfl, .inr (mem c hc)]
  | lookups u v short _ hu hv ih =>
    obtain ⟨T, hT, mem⟩ := ih
    refine ⟨_, hT.lookups _ _ short (fun i j => mem _ (hu i j)) fun i j => mem _ (hv i j), ?_⟩
    rintro c (hc | ⟨p, rfl⟩)
    exacts [.inl (mem c hc), .inr ⟨p, rfl⟩]

end Stores

variable {α β γ δ ι : Type} [Bits α] [Bits β] [Bits γ] [Bits δ] {s t u : ℕ}

namespace Straight

theorem mono {f : α → β} (h : Straight f s) (le : s ≤ t) : Straight f t :=
  let ⟨r, hr, h⟩ := h
  ⟨r, hr.trans le, h⟩

theorem congr {f g : α → β} (h : Straight f t) (eq : ∀ x, f x = g x) : Straight g t := funext eq ▸ h

/-- Rearranging bits is free. -/
theorem free (f : α → β) (h : IsProj f := by fun_prop) : Straight f 0 := ⟨0, le_rfl, _, .start, h⟩

theorem const (c : β) : Straight (fun _ : α => c) 0 := free _

/-- Run `g` on a value whose bits are stored. -/
theorem extend {g : β → γ} (hg : Straight g t) {f : α → β} {S : Set (α → F2)} (hS : Stores (inputs α) s S)
    (hf : ∀ j, (fun x => bit j (f x)) ∈ S) :
    ∃ r ≤ t, ∃ T, Stores (inputs α) (s + r) T ∧ S ⊆ T ∧ ∀ j, (fun x => bit j (g (f x))) ∈ T := by
  obtain ⟨r, hr, S', hS', out⟩ := hg
  obtain ⟨T, hT, mem⟩ := hS'.substitute f (B := S) fun _ =>
    comp_mem_of_mem_inputs hf fun c => hS.subset (const_mem_inputs c)
  exact ⟨r, hr, T, hS.trans hT, hT.subset, fun j => mem _ (out j)⟩

theorem comp {g : β → γ} {f : α → β} (hg : Straight g t) (hf : Straight f s) : Straight (fun x => g (f x)) (s + t) := by
  obtain ⟨r, hr, S, hS, out⟩ := hf
  obtain ⟨r', hr', T, hT, -, out'⟩ := hg.extend hS out
  exact ⟨_, Nat.add_le_add hr hr', T, hT, out'⟩

theorem pair {f : α → β} {g : α → γ} (hf : Straight f s) (hg : Straight g t) :
    Straight (fun x => (f x, g x)) (s + t) := by
  obtain ⟨r, hr, S, hS, out⟩ := hf
  obtain ⟨r', hr', T, hT, sub, out'⟩ := hg.extend (f := id) hS fun j => hS.subset (bit_mem_inputs j)
  exact ⟨_, Nat.add_le_add hr hr', T, hT, Sum.rec (fun j => sub (out j)) out'⟩

/-- Rearrange the result. -/
theorem then_free {f : α → β} (hf : Straight f t) (g : β → γ) (hg : IsProj g := by fun_prop) :
    Straight (fun x => g (f x)) t :=
  (free g hg).comp hf

/-- Compute `f x` once, and then use it together with `x`. -/
theorem bind {f : α → β} {g : α × β → γ} (hf : Straight f s) (hg : Straight g t) :
    Straight (fun x => g (x, f x)) (s + t) :=
  (hg.comp ((free fun x => x).pair hf)).mono (by omega)

theorem pi [Fintype ι] {f : α → ι → β} (h : ∀ i, Straight (fun x => f x i) t) : Straight f (Fintype.card ι * t) := by
  classical
  have part (I : Finset ι) :
      ∃ s ≤ I.card * t, ∃ S, Stores (inputs α) s S ∧ ∀ i ∈ I, ∀ j, (fun x => bit j (f x i)) ∈ S := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp, _, .start, by simp⟩
    | insert i I hi ih =>
      obtain ⟨s, hs, S, hS, out⟩ := ih
      obtain ⟨r, hr, T, hT, sub, out'⟩ := (h i).extend (f := id) hS fun j => hS.subset (bit_mem_inputs j)
      refine ⟨s + r, by rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]; omega, T, hT, fun i' hi' => ?_⟩
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      exacts [out', fun j => sub (out i' hi' j)]
  obtain ⟨s, hs, S, hS, out⟩ := part Finset.univ
  exact ⟨s, hs, S, hS, fun j => out j.1 (Finset.mem_univ _) j.2⟩

theorem vector {m : ℕ} {f : α → Fin m → β} (h : ∀ i, Straight (fun x => f x i) t) : Straight f (m * t) :=
  (pi h).mono (by simp)

/-- A loop of `m` rounds. -/
theorem loop (f : ℕ → α → β) (step : ℕ → α × β → β) (m : ℕ) (start : Straight (f 0) s)
    (cost : ∀ i < m, Straight (step i) t) (next : ∀ i < m, ∀ x, step i (x, f i x) = f (i + 1) x) :
    Straight (f m) (s + m * t) := by
  induction m with
  | zero => exact start.mono (by omega)
  | succ m ih =>
    refine (((ih (fun i h => cost i (by omega)) fun i h => next i (by omega)).bind (cost m (by omega))).congr
      (next m (by omega))).mono (by rw [Nat.succ_mul]; omega)

/-- A loop that keeps the value before each round. -/
theorem scan (f : ℕ → α → β) (step : ℕ → α × β → β) (m : ℕ) (start : Straight (f 0) s)
    (cost : ∀ i < m, Straight (step i) t) (next : ∀ i < m, ∀ x, step i (x, f i x) = f (i + 1) x) :
    Straight (fun x (i : Fin (m + 1)) => f i x) (s + m * t) := by
  refine (loop (s := s) (t := t) (fun k x (i : Fin (m + 1)) => f (min i k) x)
    (fun k p i => if i.val ≤ k then p.2 i else step k (p.1, p.2 (Fin.last m))) m ?_ (fun k hk => ?_) ?_).congr
    fun x => funext fun i => by rw [min_eq_left i.is_le]
  · exact (start.then_free fun b (_ : Fin (m + 1)) => b).congr (by simp)
  · have := ((cost k hk).comp (free fun p : α × (Fin (m + 1) → β) => (p.1, p.2 (Fin.last m)))).bind
      (free fun (p : (α × (Fin (m + 1) → β)) × β) (i : Fin (m + 1)) => if i.val ≤ k then p.1.2 i else p.2)
    exact this.mono (by omega)
  · intro k hk x
    funext i
    dsimp only
    split_ifs with h
    · rw [min_eq_left h, min_eq_left (by omega)]
    · rw [Fin.val_last, min_eq_right hk.le, next k hk, min_eq_right (by omega)]

/-- A gate is a sum of four products. -/
theorem of_circuit {f : α → β} (h : HasCirc f t) : Straight f (5 * t) := by
  obtain ⟨m, hm, S, hS, out⟩ := h
  refine ⟨5 * m, by omega, S, ?_, out⟩
  clear out hm
  induction hS with
  | start => exact .start
  | @gate m S a b op _ ha hb ih =>
    have hc (c : F2) : (fun _ => c) ∈ S := ih.subset (const_mem_inputs c)
    have hca (c : F2) : (fun x => c * a x) ∈ S := by
      rcases F2.eq_zero_or_one c with rfl | rfl
      · simpa using hc 0
      · simpa using ha
    have expand : ∀ (op : F2 → F2 → F2) (a b : F2), op 0 0 * 1 + ((op 1 0 + op 0 0) * a + ((op 0 1 + op 0 0) * b +
        (op 1 1 + op 1 0 + op 0 1 + op 0 0) * a * b)) = op a b := by
      intro op a b
      rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;>
        generalize op 0 0 = p, op 0 1 = q, op 1 0 = r, op 1 1 = s <;> revert p q r s <;> decide
    have := ih.products
      ![fun _ => op 0 0, fun _ => op 1 0 + op 0 0, fun _ => op 0 1 + op 0 0,
        fun x => (op 1 1 + op 1 0 + op 0 1 + op 0 0) * a x] ![fun _ => 1, a, b, b]
      (by intro i; fin_cases i; exacts [hc _, hc _, hc _, hca _]) (by intro i; fin_cases i; exacts [hc _, ha, hb, hb])
    convert this using 2
    funext x
    rw [← expand op]
    simp [Fin.sum_univ_succ]

end Straight

theorem straight_comap {α : Type} (f : α → β) : @Straight α β (.comap f) _ f 0 :=
  let _ := Bits.comap f
  .free f fun j => bit_mem_inputs (α := α) j

theorem Straight.of_comap {f : α → β} {g : α → γ} (hf : Straight f s)
    (hg : @Straight α γ (.comap f) _ g t) : Straight g (s + t) := by
  obtain ⟨r, hr, S, hS, out⟩ := hf
  obtain ⟨r', hr', S', hS', out'⟩ := hg
  obtain ⟨T, hT, mem⟩ := hS'.substitute id (B := S) <| by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [out j, hS.subset (const_mem_inputs c)]
  exact ⟨_, Nat.add_le_add hr hr', T, hS.trans hT, fun j => mem _ (out' j)⟩

/-- A computation in two stages. The second has the result `f x` of the first at no cost, and nothing else. -/
theorem Straight.stage {f : α → β} {g : α → γ} (hf : Straight f s)
    (hg : ∀ _ : Bits α, Straight f 0 → Straight g t) : Straight g (s + t) :=
  hf.of_comap (hg (.comap f) (straight_comap f))

end EKEM
