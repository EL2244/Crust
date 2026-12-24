import SpnFromLpn.Decoder.Layers
import SpnFromLpn.Decoder.Products
import SpnFromLpn.Definitions
import Shared.LinearAlgebra.Growth

/-!
# The deck is a computer (Definition 7.2 and Lemma 7.3)

An instruction reads a bit and, if that is 1, exchanges some cards. The commutator of two programs is an AND gate, and in a
perfect group such gates can be nested. This is Barrington's theorem for our kind of instruction.
-/

noncomputable section
namespace SpnFromLpn.Decoder
open Complexity Finset Shared

variable {Γ ρ X ι α : Type} [Group Γ] {τ : (ρ → F2) → Γ} {w : X → ι → F2} {Φ Ψ : X → Γ} {m n : ℕ}

/-- What the cut `v` does to the cards when the deck is in the order `u`. -/
def exchange (τ : (ρ → F2) → Γ) (u : Γ) (v : ρ → F2) : Γ := u * τ v * u⁻¹

theorem exchange_zero (hτ : IsCut τ) (u : Γ) : exchange τ u 0 = 1 := by
  have : τ 0 = 1 := mul_left_cancel (a := τ 0) (by rw [← hτ.map_add, add_zero, mul_one])
  simp [exchange, this]

theorem exchange_inv (hτ : IsCut τ) (u : Γ) (v : ρ → F2) : (exchange τ u v)⁻¹ = exchange τ u v := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← exchange_zero hτ u, ← ZModModule.add_self v]
  simp only [exchange, hτ.map_add]
  group

/-- Wait until the deck is in a certain order, read a bit, and make a certain cut if the bit is 1. -/
structure Instruction (Γ ρ ι : Type) where
  order : Γ
  cut : ρ → F2
  reads : Option ι

/-- The cut that an instruction makes on the string `w`. -/
def Instruction.switch (a : Instruction Γ ρ ι) (w : ι → F2) : ρ → F2 := wire w a.reads • a.cut

/-- Its effect on the cards. -/
def Instruction.value (a : Instruction Γ ρ ι) (τ : (ρ → F2) → Γ) (w : ι → F2) : Γ := exchange τ a.order (a.switch w)

/-- A program of at most `n` instructions has the value `Φ x` on the string `w x`. -/
def Program (τ : (ρ → F2) → Γ) (w : X → ι → F2) (Φ : X → Γ) (n : ℕ) : Prop :=
  ∃ l : List (Instruction Γ ρ ι), l.length ≤ n ∧ ∀ x, (l.map fun a => a.value τ (w x)).prod = Φ x

namespace Program

theorem congr (h : Program τ w Φ n) (eq : ∀ x, Ψ x = Φ x) : Program τ w Ψ n := (funext eq : Ψ = Φ) ▸ h

theorem mono (h : Program τ w Φ m) (le : m ≤ n) : Program τ w Φ n := Exists.imp (fun _ h => ⟨h.1.trans le, h.2⟩) h

theorem one : Program τ w (fun _ => 1) n := ⟨[], by simp⟩

theorem mul : Program τ w Φ m → Program τ w Ψ n → Program τ w (fun x => Φ x * Ψ x) (m + n) := by
  rintro ⟨l, hm, hl⟩ ⟨l', hn, hl'⟩
  exact ⟨l ++ l', by rw [List.length_append]; omega, fun x => by rw [List.map_append, List.prod_append, hl, hl']⟩

theorem inv (hτ : IsCut τ) (h : Program τ w Φ n) : Program τ w (fun x => (Φ x)⁻¹) n := by
  obtain ⟨l, hn, hl⟩ := h
  refine ⟨l.reverse, by simpa using hn, fun x => ?_⟩
  simp only [← hl, List.prod_inv_reverse, List.map_map, List.map_reverse, Function.comp_def, Instruction.value,
    exchange_inv hτ]

theorem concat {Φ : X → Fin m → Γ} (h : ∀ i, Program τ w (fun x => Φ x i) n) :
    Program τ w (fun x => total (Φ x)) (n * m) := by
  induction m with
  | zero => exact one.congr fun _ => total_eq_one nofun
  | succ m ih => exact (((h 0).mul (ih fun i => h i.succ)).mono (by linarith)).congr fun x => total_succ (Φ x)

/-- Run one program for each case. -/
theorem by_cases [Fintype α] (f : X → α) (h : ∀ a, Program τ w (fun x => onlyIf (f x = a) (Φ x)) n) :
    Program τ w Φ (n * Fintype.card α) := by
  classical
  have (s : Finset α) : Program τ w (fun x => onlyIf (f x ∈ s) (Φ x)) (n * #s) := by
    induction s using Finset.induction with
    | empty => exact one.congr (by simp)
    | insert a s ha ih =>
      rw [card_insert_of_notMem ha]
      exact (ih.mul (h a)).congr fun x => by by_cases e : f x = a <;> simp [e, ha]
  exact (this univ).congr (by simp)

/-- A program may be padded to its full length. -/
theorem exists_padded (hτ : IsCut τ) (h : Program τ w Φ n) :
    ∃ p : Fin n → Instruction Γ ρ ι, ∀ x, (total fun i => (p i).value τ (w x)) = Φ x := by
  obtain ⟨l, hn, hl⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨Fin.append l.get fun _ => ⟨1, 0, none⟩, fun x => ?_⟩
  rw [total, List.ofFn_comp' _ fun a : Instruction Γ ρ ι => a.value τ (w x), List.ofFn_fin_append, List.ofFn_get,
    List.map_append, List.prod_append, hl]
  simp [Instruction.value, Instruction.switch, exchange_zero hτ]

/-- A program need not read the bits on which its value does not depend. -/
theorem exists_reading (hτ : IsCut τ) {Φ : (ι → F2) → Γ} (h : Program τ (fun w => w) Φ n) {J : Set ι}
    (depends : DependsOn Φ J) : ∃ p : Fin n → Instruction Γ ρ ι,
      (∀ w, (total fun i => (p i).value τ w) = Φ w) ∧ ∀ i j, (p i).reads = some j → j ∈ J := by
  classical
  obtain ⟨p, hp⟩ := h.exists_padded hτ
  refine ⟨fun i => { p i with reads := (p i).reads.filter (· ∈ J) }, fun w => ?_, fun i j h => ?_⟩
  · rw [← depends (J.piecewise_eqOn w 1), ← hp]
    refine total_congr fun i => congrArg (fun b : F2 => exchange τ (p i).order (b • (p i).cut)) ?_
    dsimp only
    cases (p i).reads with
    | none => rfl
    | some j => by_cases hj : j ∈ J <;> simp [wire, Option.filter, hj]
  · exact of_decide_eq_true (Option.filter_eq_some_iff.1 h).2

end Program

/-! ## Barrington's theorem -/

variable [Finite Γ]

/-- If a condition can switch each generator, then it can switch any element, at a constant factor in length. -/
theorem exists_factor_of_generates (hτ : IsCut τ) {s : Set Γ} (generates : Subgroup.closure s = ⊤) :
    ∃ K : ℕ, ∀ {X ι : Type} {w : X → ι → F2} {φ : X → Prop} {n : ℕ},
      (∀ γ ∈ s, Program τ w (fun x => onlyIf (φ x) γ) n) → ∀ γ, Program τ w (fun x => onlyIf (φ x) γ) (n * K) := by
  have each (γ : Γ) (hγ : γ ∈ Subgroup.closure s) : ∃ K : ℕ, ∀ {X ι : Type} {w : X → ι → F2} {φ : X → Prop} {n : ℕ},
      (∀ γ ∈ s, Program τ w (fun x => onlyIf (φ x) γ) n) → Program τ w (fun x => onlyIf (φ x) γ) (n * K) := by
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ => exact ⟨1, fun h => (h γ hγ).mono (by omega)⟩
    | one => exact ⟨0, fun _ => Program.one.congr fun _ => onlyIf_one⟩
    | mul a b _ _ ha hb =>
      obtain ⟨K, hK⟩ := ha
      obtain ⟨K', hK'⟩ := hb
      exact ⟨K + K', fun {_ _ _ φ n} h => (((hK h).mul (hK' h)).mono (Nat.mul_add n K K').ge).congr fun x => by
        by_cases h : φ x <;> simp [h]⟩
    | inv a _ ha =>
      obtain ⟨K, hK⟩ := ha
      exact ⟨K, fun {_ _ _ φ _} h => ((hK h).inv hτ).congr fun x => by by_cases h : φ x <;> simp [h]⟩
  choose K hK using fun γ => each γ (generates ▸ Subgroup.mem_top γ)
  have := Fintype.ofFinite Γ
  exact ⟨univ.sup K, fun h γ => (hK γ h).mono (Nat.mul_le_mul_left _ (le_sup (mem_univ γ)))⟩

/-- A bit can switch any element, since the exchanges generate the group. -/
theorem exists_input_length (hτ : IsCut τ) : ∃ K : ℕ, ∀ {X ι : Type} (w : X → ι → F2) (i : Option ι) (γ : Γ),
    Program τ w (fun x => onlyIf (wire (w x) i = 1) γ) K := by
  obtain ⟨K, hK⟩ := exists_factor_of_generates hτ hτ.generates
  refine ⟨1 * K, fun w i => hK fun γ conjugate => ?_⟩
  obtain ⟨v, u, rfl⟩ : ∃ v u, exchange τ u v = γ := by simpa [Group.mem_conjugatesOfSet_iff, exchange] using conjugate
  refine ⟨[⟨u, v, i⟩], le_rfl, fun x => ?_⟩
  obtain h | h := F2.eq_zero_or_one (wire (w x) i) <;> simp [Instruction.value, Instruction.switch, h, exchange_zero hτ]

/-- Commutators compute AND, and they generate the group. -/
theorem exists_and_factor (hτ : IsCut τ) : ∃ K : ℕ, ∀ {X ι : Type} {w : X → ι → F2} {φ ψ : X → Prop} {n : ℕ},
    (∀ γ, Program τ w (fun x => onlyIf (φ x) γ) n) → (∀ γ, Program τ w (fun x => onlyIf (ψ x) γ) n) →
      ∀ γ, Program τ w (fun x => onlyIf (φ x ∧ ψ x) γ) (4 * n * K) := by
  obtain ⟨K, hK⟩ := exists_factor_of_generates hτ ((commutator_eq_closure Γ).symm.trans hτ.perfect.commutator_eq_top)
  refine ⟨K, fun {_ _ _ φ ψ n} hφ hψ => hK ?_⟩
  rintro _ ⟨a, b, rfl⟩
  refine (((((hφ a).mul (hψ b)).mul (hφ a⁻¹)).mul (hψ b⁻¹)).mono (by omega)).congr fun x => ?_
  by_cases h : φ x <;> by_cases h' : ψ x <;> simp [h, h', commutatorElement_def]

/-- **Lemma 7.3.** A formula of depth `d` gives a program of length `K ^ (d + 1)`. -/
theorem barrington (hτ : IsCut τ) : ∃ K : ℕ, ∀ {X ι α : Type} {w : X → ι → F2} {d : ℕ} {f : X → α},
    Depth w d f → ∀ F : α → Γ, Program τ w (fun x => F (f x)) (K ^ (d + 1)) := by
  have := Fintype.ofFinite Γ
  obtain ⟨K₁, input⟩ := exists_input_length hτ
  obtain ⟨K₂, conj⟩ := exists_and_factor hτ
  obtain ⟨K, pos, h₁, h₂⟩ : ∃ K, 0 < K ∧ K₁ + K₁ ≤ K ∧ 4 * K₂ * Fintype.card Γ * 5 ≤ K :=
    ⟨K₁ + K₁ + 4 * K₂ * Fintype.card Γ * 5 + 1, by omega⟩
  refine ⟨K, fun {X _ _ w _ _} h => ?_⟩
  induction h with
  | input i G =>
    intro F
    refine (((input w none (F (G 0))).mul (input w i ((F (G 0))⁻¹ * F (G 1)))).mono
      (h₁.trans (Nat.le_self_pow (by omega) K))).congr fun x => ?_
    rw [onlyIf_pos (show wire (w x) none = 1 from rfl)]
    obtain h | h := F2.eq_zero_or_one (wire (w x) i) <;> simp [h]
  | @gate d _ _ f g op _ _ hf hg =>
    intro F
    have : Program τ w (fun x => F (op (f x) (g x))) (4 * K ^ (d + 1) * K₂ * Fintype.card Γ * Fintype.card (Fin 5)) := by
      refine .by_cases f fun a => .by_cases (fun x => F (op a (g x))) fun γ => ?_
      refine (conj (fun γ' => hf fun a' => onlyIf (a' = a) γ') (fun γ' => hg fun b => onlyIf (F (op a b) = γ) γ') γ).congr ?_
      exact fun x => by by_cases h : f x = a <;> by_cases h' : F (op a (g x)) = γ <;> simp [h, h']
    refine this.mono (le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (K ^ (d + 1)) h₂))
    rw [Fintype.card_fin]
    ring

/-- A constant number of layers gives a program of polynomial length. -/
theorem exists_program_of_layers (hτ : IsCut τ) (d : ℕ) : ∃ length : ℕ → ℕ, PolyBounded length ∧
    ∀ {X ι : Type} {w : X → ι → F2} {B : ℕ} {Φ : X → Γ},
      (∀ γ ≠ 1, Layers w B d fun x => Φ x = γ) → Program τ w Φ (length B) := by
  have := Fintype.ofFinite Γ
  obtain ⟨K, hK⟩ := barrington hτ
  refine ⟨fun B => K ^ (layer B * d + 1) * Fintype.card Γ, ?_, fun {_ _ _ _ Φ} h => .by_cases Φ fun γ => ?_⟩
  · refine .mul (.const_pow K (4 * d + 1) fun B => ?_) (.const _)
    unfold layer
    nlinarith [Nat.zero_le (d * Nat.log 2 B), Nat.zero_le (Nat.log 2 B)]
  · by_cases one : γ = 1
    · exact Program.one.congr fun x => (onlyIf_congr fun e => e.trans one).trans onlyIf_one
    · exact (hK (h γ one).depth (onlyIf · γ)).congr fun x => onlyIf_congr id

end SpnFromLpn.Decoder
