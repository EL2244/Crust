import Shared.Complexity.Circuit.Numbers

/-!
# Circuits on numbers

A wire is described by the bit that it carries on each input `γ : Γ` of the whole circuit. In the same way a number in
a circuit is a function `Γ → ℕ`, and occupies one wire for each of its binary digits. `Yields A s C` says that `s` gates
lead from the numbers in `A` to those in `C`.

The adder and the comparator of the shared library give a subtraction. All other arithmetic will be built from that.
-/

noncomputable section
namespace MerklePuzzles.Circuits
open Complexity

variable {Γ : Type} {A A' C D : Set (Γ → ℕ)} {s t : ℕ} {f g : Γ → ℕ}

/-- The wire that carries a truth value. -/
def wire (p : Γ → Bool) : Γ → F2 := fun γ => F2.ofBool (p γ)

/-- The two constants and all digits of the numbers in `A` are among the wires `S`. -/
def Holds (S : Set (Γ → F2)) (A : Set (Γ → ℕ)) : Prop :=
  (∀ b, wire (fun _ => b) ∈ S) ∧ ∀ f ∈ A, ∀ k, wire (fun γ => (f γ).testBit k) ∈ S

theorem Holds.mono {S T : Set (Γ → F2)} (h : Holds S A) (le : S ⊆ T) : Holds T A :=
  ⟨fun b => le (h.1 b), fun f hf k => le (h.2 f hf k)⟩

/-- A circuit that holds the numbers `A` also holds the numbers `C` after at most `s` more gates. -/
def Yields (A : Set (Γ → ℕ)) (s : ℕ) (C : Set (Γ → ℕ)) : Prop :=
  ∀ S, Holds S A → ∃ n ≤ s, ∃ T, AddGates S n T ∧ Holds T C

namespace Yields

theorem of_wires (h : ∀ S, Holds S A → ∀ f ∈ C, ∀ k, wire (fun γ => (f γ).testBit k) ∈ S) : Yields A s C :=
  fun S hS => ⟨0, Nat.zero_le _, S, .start, hS.1, h S hS⟩

theorem of_subset (h : C ⊆ A) : Yields A s C := of_wires fun _ hS f hf => hS.2 f (h hf)

theorem of_const (h : ∀ f ∈ C, ∃ c, f = fun _ => c) : Yields A s C := of_wires fun _ hS f hf _ => by
  obtain ⟨c, rfl⟩ := h f hf
  exact hS.1 _

theorem mono (h : Yields A s C) (le : s ≤ t) : Yields A t C := fun S hS =>
  let ⟨n, hn, rest⟩ := h S hS
  ⟨n, hn.trans le, rest⟩

/-- One circuit after another. -/
theorem trans (h : Yields A s C) (h' : Yields C t D) : Yields A (s + t) D := fun S hS => by
  obtain ⟨n, hn, T, gates, hT⟩ := h S hS
  obtain ⟨m, hm, U, more, hU⟩ := h' T hT
  obtain ⟨V, all, -, le⟩ := gates.append more (fun γ => γ) fun _ h => h
  exact ⟨_, Nat.add_le_add hn hm, V, all, hU.mono fun w hw => le w hw⟩

/-- Two circuits side by side. -/
theorem union (h : Yields A s C) (h' : Yields A t D) : Yields A (s + t) (C ∪ D) := fun S hS => by
  obtain ⟨n, hn, T, gates, hT⟩ := h S hS
  obtain ⟨m, hm, U, more, hU⟩ := h' S hS
  obtain ⟨V, all, left, right⟩ := gates.union more
  exact ⟨_, Nat.add_le_add hn hm, V, all, (hT.mono left).1,
    fun f hf => hf.elim ((hT.mono left).2 f) ((hU.mono right).2 f)⟩

theorem subset (h : Yields A s C) (le : D ⊆ C) : Yields A s D := h.trans (of_subset (s := 0) le)

theorem from_more (h : Yields A s C) (le : A ⊆ A') : Yields A' s C :=
  ((of_subset (s := 0) le).trans h).mono (Nat.zero_add s).le

/-- `m` circuits side by side. -/
theorem iUnion {C : ℕ → Set (Γ → ℕ)} {m : ℕ} (h : ∀ i < m, Yields A s (C i)) :
    Yields A (m * s) {f | ∃ i < m, f ∈ C i} := by
  induction m with
  | zero => exact of_subset fun _ ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    rw [Nat.succ_mul]
    refine ((ih fun i hi => h i (by omega)).union (h m m.lt_succ_self)).subset ?_
    rintro f ⟨i, hi, hf⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [.inl ⟨i, hi, hf⟩, .inr hf]

/-- Rearranging digits is free. -/
theorem rewire (h : ∀ k, (∀ γ, (g γ).testBit k = false) ∨ ∃ f ∈ A, ∃ l, ∀ γ, (g γ).testBit k = (f γ).testBit l) :
    Yields A 0 {g} := of_wires fun S hS g' hg k => by
  obtain rfl : g' = g := hg
  rcases h k with zero | ⟨f, hf, l, same⟩
  · simpa only [zero] using hS.1 false
  · simpa only [same] using hS.2 f hf l

end Yields

/-! ## Using a circuit on bits -/

/-- A circuit can be attached wherever the bits of its input are wires. -/
theorem Holds.attach {α β : Type} [Bits α] [Bits β] {S : Set (Γ → F2)} {φ : α → β} (hS : Holds S A) (h : HasCirc φ s)
    (x : Γ → α) (given : ∀ i, (fun γ => bit i (x γ)) ∈ S) :
    ∃ n ≤ s, ∃ T, AddGates S n T ∧ ∀ j, (fun γ => bit j (φ (x γ))) ∈ T := by
  obtain ⟨n, le, T, gates, outputs⟩ := h
  obtain ⟨U, all, -, hU⟩ := (AddGates.start (A := S)).append gates x <| by
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [given i, F2.ofBool_toBool c ▸ hS.1 (F2.toBool c)]
  exact ⟨_, by omega, U, all, fun j => hU _ (outputs j)⟩

/-- A circuit on words of `w` bits is applied to the numbers `x i`. -/
theorem Yields.of_hasCirc {ι κ : Type} [Finite ι] [Finite κ] {w : ℕ} {φ : (ι → Fin w → F2) → κ → Fin w → F2}
    (h : HasCirc φ s) (x : ι → Γ → ℕ) (mem : ∀ i, x i ∈ A) :
    Yields A s (Set.range fun j γ => num (φ (fun i => bin w (x i γ)) j)) := fun S hS => by
  obtain ⟨n, le, T, gates, outputs⟩ := hS.attach h (fun γ i => bin w (x i γ)) fun ⟨i, k, _⟩ => hS.2 _ (mem i) k
  refine ⟨n, le, T, gates, (hS.mono gates.subset).1, ?_⟩
  rintro _ ⟨j, rfl⟩ k
  rcases lt_or_ge k w with low | high
  · exact Set.mem_of_eq_of_mem (funext fun γ => congrFun (bin_num _) ⟨k, low⟩) (outputs ⟨j, ⟨k, low⟩, ()⟩)
  · have zero (y : Fin w → F2) : (num y).testBit k = false :=
      Nat.testBit_lt_two_pow ((num_lt y).trans_le (Nat.pow_le_pow_right two_pos high))
    simpa only [zero] using gates.subset (hS.1 false)

/-! ## Subtraction -/

/-- The number of gates for a subtraction of numbers of `w` bits. -/
def stepSize (w : ℕ) : ℕ := 14 * w

/-- Negating every digit subtracts from the largest word. -/
theorem hasCirc_complement (w : ℕ) : HasCirc (fun x : Fin w → F2 => bin w (2 ^ w - (num x + 1))) w := by
  have negate : HasCirc (fun (x : Fin w → F2) i => x i + 1) w :=
    (HasCirc.pi_const fun i => (IsProj.apply i).op (· + ·) (.const 1)).mono (by simp)
  refine negate.congr fun x => funext fun i => ?_
  rw [← congrFun (bin_num x) i]
  simp only [bin, binDigit, Nat.testBit_two_pow_sub_succ (num_lt x), i.2]
  cases (num x).testBit i <;> rfl

/-- Subtraction, cut off at zero: complement the first number, add the second, and complement again. -/
theorem hasCirc_sub (w : ℕ) :
    HasCirc (fun p : (Fin w → F2) × (Fin w → F2) => bin w (num p.1 - num p.2)) (stepSize w) := by
  have add : HasCirc (fun p : (Fin w → F2) × (Fin w → F2) => bin w (num p.1 + num p.2)) (5 * w) :=
    (IsProj.pi fun i : Fin w => .apply i.castSucc).comp_circ (hasCirc_num_add w)
  have difference := (hasCirc_complement w).comp
    (add.comp (((hasCirc_complement w).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))))
  refine (((hasCirc_num_lt w).ifThenElse ((IsProj.const (bin w 0)).hasCirc (s := 0)) difference).congr
    fun p => ?_).mono (by simp only [len_fun, len_F2, Fintype.card_fin, stepSize]; omega)
  have := num_lt p.1
  split_ifs
  · exact congrArg _ (by omega)
  · dsimp only
    rw [num_bin (n := 2 ^ w - _) (by omega), num_bin (by omega)]
    exact congrArg _ (by omega)

end MerklePuzzles.Circuits
