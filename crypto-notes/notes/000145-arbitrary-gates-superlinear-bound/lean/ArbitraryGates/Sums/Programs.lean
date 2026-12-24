import ArbitraryGates.Sums.Kernels
import ArbitraryGates.Background.Cost

/-! # Programs with calls (Section 8.2)

A program is a sequence of steps, each a signed sum or a call to a fixed function. The paper's three resources are
measured in one unit, the *cost*: a gate costs 1, a call has a price, and so has each factor 2 in the norm bound, which
we call a guessed bit.

`Program` is a normal form, which only the removal of the calls (`Sums/ErrorReduction`) looks into. Everything else is
built with the rules for `Runs`, in the second half of this file. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096

/-- The function that programs may call, with the price of a call and the price of a guessed bit. -/
structure Oracle : Type 1 where
  {In Out : Type}
  [input : Strings In]
  [output : Strings Out]
  [inputs : Fintype In]
  [outputs : Fintype Out]
  kernel : In → Out → ℝ
  (price guessPrice : ℕ)
  /-- The price of a call covers the handling of its input and output. -/
  short : 3 * (len In + len Out) + 2 ≤ price

attribute [instance] Oracle.input Oracle.output Oracle.inputs Oracle.outputs

variable {O : Oracle} {α β γ δ ι : Type} {N N' c c' s M : ℕ}

/-! ## The normal form -/

/-- The kernel of a program in which the call `i` is answered by the kernel `K i`. We sum over the inputs and outputs
`q` of all calls, and `steps` is the weight that the other steps give to them. -/
def withCalls [Fintype ι] [DecidableEq ι] (steps : (α × β) × (ι → O.In × O.Out) → ℝ) (K : ι → O.In → O.Out → ℝ)
    (x : α) (y : β) : ℝ :=
  ∑ q, steps ((x, y), q) * ∏ i, K i (q i).1 (q i).2

variable [Strings α] [Strings β] [Strings γ] [Strings δ] {F G : α → β → ℝ}

/-- `F` is the kernel of a program with the calls `ι`, other steps of size `s` and the norm bound `2 ^ M`. Each of these
three resources costs at most `c` in total. The norm bound holds whatever the calls return, so it owes nothing to
cancellation. -/
def Program (O : Oracle) (F : α → β → ℝ) (c : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (steps : (α × β) × (ι → O.In × O.Out) → ℝ) (s M : ℕ),
    IsSignedSum steps s ∧ F = withCalls steps (fun _ => O.kernel) ∧
    (∀ K (a : ι → ℝ), (∀ i, NormLE (K i) (a i)) → NormLE (withCalls steps K) (2 ^ M * ∏ i, a i)) ∧
    s + len β + 2 ≤ c ∧ O.price * Fintype.card ι ≤ c ∧ O.guessPrice * M ≤ c

namespace Program

theorem finish (h : Program O F c) (eq : ∀ x y, G x y = F x y) (le : c ≤ c') : Program O G c' := by
  obtain ⟨ι, _, _, steps, s, M, cheap, rfl, norm, cost⟩ := h
  exact ⟨ι, _, _, steps, s, M, cheap, funext₂ eq, norm, by omega⟩

/-- A program without calls. -/
theorem step (h : IsSignedSum (fun p : α × β => F p.1 p.2) s) (norm : NormLE F (2 ^ M)) :
    Program O F (s + len β + 2 + O.guessPrice * M) := by
  have value (K : Empty → O.In → O.Out → ℝ) : withCalls (fun p => F p.1.1 p.1.2) K = F :=
    funext₂ fun x y => by simp [withCalls]
  exact ⟨Empty, inferInstance, inferInstance, fun p => F p.1.1 p.1.2, s, M, h.comp (Circ.fst Circ.id), (value _).symm,
    fun K a _ => by simpa [value] using norm, by omega, by simp, by omega⟩

/-- A program that consists of calls, side by side. -/
theorem calls (Λ : Type) [Fintype Λ] [Nonempty Λ] : Program O (tensor Λ O.kernel) (Fintype.card Λ * O.price) := by
  classical
  have asks : HasCirc (fun p : ((Λ → O.In) × (Λ → O.Out)) × (Λ → O.In × O.Out) => p.2 = fun l => (p.1.1 l, p.1.2 l))
    (2 * (Fintype.card Λ * (len O.In + len O.Out))) := by gates
  refine ⟨Λ, inferInstance, inferInstance, _, _, 0, .test asks, ?_, fun K a norms => ?_, ?_, (mul_comm _ _).le, by simp⟩
  · funext x y
    simp only [withCalls, sum_ind_eq, tensor]
  · exact ((NormLE.side_by_side norms).congr fun x y => by simp only [withCalls, sum_ind_eq]).mono (by simp)
  · have covered := Nat.mul_le_mul_left (Fintype.card Λ) O.short
    lengths
    linarith [Fintype.card_pos (α := Λ), Nat.zero_le (Fintype.card Λ * len O.In)]

/-- Gates prepare the input, and the output is rewired. -/
theorem substitute (h : Program O F c) (f : γ → α) (g : δ ≃ β) (input : HasCirc f s)
    (output : HasCirc (fun y => g y) 0) : Program O (fun x y => F (f x) (g y)) (c + s) := by
  obtain ⟨ι, _, _, steps, t, M, cheap, rfl, norm, cost⟩ := h
  have same : len δ = len β := by
    have := Fintype.ofFinite β
    have := Fintype.ofFinite δ
    exact Nat.pow_right_injective le_rfl (by simpa only [card_strings] using Fintype.card_congr g)
  have wiring : HasCirc (fun p : (γ × δ) × (ι → O.In × O.Out) => ((f p.1.1, g p.1.2), p.2)) s := by gates
  exact ⟨ι, _, _, _, _, M, cheap.comp wiring, rfl, fun K a norms => (norm K a norms).comp f g.injective, by omega⟩

/-- One program after another. -/
theorem bind [Fintype β] {H : α × β → γ → ℝ} (h : Program O F c) (h' : Program O H c') :
    Program O (fun x z => ∑ y, F x y * H (x, y) z) (c + c') := by
  obtain ⟨ι, _, _, steps, s, M, cheap, rfl, norm, cost⟩ := h
  obtain ⟨κ, _, _, steps', s', M', cheap', rfl, norm', cost'⟩ := h'
  -- The calls are those of both programs, and the steps sum over the intermediate result.
  let Run := (α × γ) × (ι ⊕ κ → O.In × O.Out)
  let both (p : Run) : ℝ :=
    ∑ y, steps ((p.1.1, y), fun i => p.2 (.inl i)) * steps' (((p.1.1, y), p.1.2), fun i => p.2 (.inr i))
  have first : HasCirc (fun p : Run × β => ((p.1.1.1, p.2), fun i => p.1.2 (.inl i))) 0 := by gates
  have second : HasCirc (fun p : Run × β => (((p.1.1.1, p.2), p.1.1.2), fun i => p.1.2 (.inr i))) 0 := by gates
  have size : IsSignedSum both _ := ((cheap.comp first).mul (cheap'.comp second)).sum
  have value (K : ι ⊕ κ → O.In → O.Out → ℝ) (x z) : withCalls both K x z =
      ∑ y, withCalls steps (fun i => K (.inl i)) x y * withCalls steps' (fun i => K (.inr i)) (x, y) z := by
    simp only [withCalls, both, sum_mul_sum]
    simp only [sum_mul]
    refine sum_comm.trans (sum_congr rfl fun y _ => ?_)
    rw [← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow ι κ _).sum_comp]
    exact sum_congr rfl fun q _ => by rw [Fintype.prod_sum_type]; exact mul_mul_mul_comm _ _ _ _
  refine ⟨ι ⊕ κ, _, _, both, _, M + M', size, (funext₂ (value fun _ => O.kernel)).symm, fun K a norms => ?_, ?_⟩
  · have earlier := norm _ _ fun i => norms (.inl i)
    have later := norm' _ _ fun i => norms (.inr i)
    rw [Fintype.prod_sum_type, pow_add, mul_mul_mul_comm]
    exact (earlier.bind (fun x => later.pre (Prod.mk x)) (later.nonneg (blank _))).congr (value K)
  · simp only [Fintype.card_sum, Nat.mul_add]
    omega

end Program

/-! ## Many copies of a program -/

/-- `F` has a program that costs `c` for each copy, provided that the copies come in batches of `N`. This proviso is
needed because one call handles many arrays at once. -/
def Runs (O : Oracle) (N : ℕ) (F : α → β → ℝ) (c : ℕ) : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [Nonempty Λ], N ∣ Fintype.card Λ → Program O (tensor Λ F) (Fintype.card Λ * c)

namespace Runs

/-- A single copy. -/
theorem program (h : Runs O 1 F c) : Program O F c := by
  have output : HasCirc (fun (y : β) (_ : Unit) => y) 0 := by gates
  have single := (h Unit (one_dvd _)).substitute (s := 0) (fun x _ => x) (Equiv.funUnique Unit β).symm (by gates) output
  exact single.finish (fun x y => (Fintype.prod_unique fun _ : Unit => F x y).symm) (by simp)

/-- The last step in building a program: say what its kernel is, and bound its cost. -/
theorem finish (h : Runs O N F c) (eq : ∀ x y, G x y = F x y) (le : c ≤ c' := by cost) : Runs O N G c' :=
  fun Λ _ _ batch => (h Λ batch).finish (fun x y => by simp only [tensor, eq]) (by gcongr)

theorem le (h : Runs O N F c) (le : c ≤ c' := by cost) : Runs O N F c' := h.finish (fun _ _ => rfl) le

theorem batch (h : Runs O N F c) (batch : N ∣ N') : Runs O N' F c := fun Λ _ _ batch' => h Λ (batch.trans batch')

/-- A call to the oracle. -/
theorem call : Runs O N O.kernel O.price := fun Λ _ _ _ => .calls Λ

/-- Any signed sum is a step. If its norm is `2 ^ M`, it counts as `M` guessed bits. -/
theorem step (h : IsSignedSum (fun p : α × β => F p.1 p.2) s) (norm : NormLE F (2 ^ M)) :
    Runs O N F (s + len β + 4 + O.guessPrice * M) := fun Λ _ _ _ => by
  have norms : NormLE (tensor Λ F) (2 ^ (M * Fintype.card Λ)) :=
    (NormLE.side_by_side fun _ => norm).mono (by rw [prod_const, card_univ, pow_mul])
  refine (Program.step (isSignedSum_tensor Λ h) norms).finish (fun _ _ => rfl) ?_
  lengths
  linarith [Fintype.card_pos (α := Λ)]

/-- Gates prepare the input. -/
theorem pre (h : Runs O N F c) (f : γ → α) (circuit : HasCirc f s := by gates) :
    Runs O N (fun x => F (f x)) (c + s) := fun Λ _ _ batch => by
  have input : HasCirc (fun (x : Λ → γ) l => f (x l)) (Fintype.card Λ * s) := by gates
  exact ((h Λ batch).substitute _ (.refl _) input Circ.id).finish (fun _ _ => rfl) (Nat.mul_add _ _ _).ge

/-- One program after another. The second sees the input and the result of the first. -/
theorem bind [Fintype β] {H : α × β → γ → ℝ} (h : Runs O N F c) (h' : Runs O N H c') :
    Runs O N (fun x z => ∑ y, F x y * H (x, y) z) (c + c') := fun Λ _ _ batch => by
  classical
  have zip : HasCirc (fun (p : (Λ → α) × (Λ → β)) l => (p.1 l, p.2 l)) 0 := by gates
  have second := (h' Λ batch).substitute _ (.refl _) zip Circ.id
  refine ((h Λ batch).bind second).finish (fun x z => ?_) (Nat.mul_add _ _ _).ge
  simp only [tensor, Fintype.prod_sum, prod_mul_distrib, Equiv.refl_apply]

/-- Copies side by side count towards the batch. -/
theorem each (h : Runs O N F c) (Γ : Type) [Fintype Γ] [Nonempty Γ] (batch : N ∣ N' * Fintype.card Γ) :
    Runs O N' (tensor Γ F) (Fintype.card Γ * c) := fun Λ _ _ batch' => by
  have all := h (Λ × Γ) (by simpa using batch.trans (Nat.mul_dvd_mul_right batch' _))
  have flatten (γ : Type) [Strings γ] : HasCirc (fun (x : Λ → Γ → γ) (l : Λ × Γ) => x l.1 l.2) 0 := by gates
  have nested := all.substitute _ (Equiv.curry Λ Γ β).symm (flatten α) (flatten β)
  refine nested.finish (fun x y => ?_) (by lengths; linarith)
  exact (Fintype.prod_prod_type fun l : Λ × Γ => F (x l.1 l.2) (y l.1 l.2)).symm

/-- Conversely, a program for `N` copies is a program for one copy in batches of `N`. -/
theorem apart (h : Runs O 1 (tensor (Fin N) F) (N * c)) : Runs O N F c := by
  rintro Λ _ _ ⟨k, size⟩
  have e : Fin k × Fin N ≃ Λ := Fintype.equivOfCardEq (by rw [size]; lengths; ring)
  have : Nonempty (Fin k) := Nonempty.map (fun l => (e.symm l).1) inferInstance
  have split (γ : Type) [Strings γ] : HasCirc (fun (x : Λ → γ) i g => x (e (i, g))) 0 := by gates
  let outputs := (e.symm.arrowCongr (.refl β)).trans (Equiv.curry _ _ β)
  have batches := (h (Fin k) (one_dvd _)).substitute _ outputs (split α) (split β)
  refine batches.finish (fun x y => ?_) (by rw [size]; lengths; linarith)
  rw [tensor, ← e.prod_comp, Fintype.prod_prod_type]
  rfl

/-- A circuit is a program. -/
theorem of_gates (f : α → β) (circuit : HasCirc f s := by gates) :
    Runs O N (fun x y => 𝟙[y = f x]) (s + 3 * len β + 4) :=
  (step (s := s + 2 * len β) (M := 0) (.test (by gates)) ((normLE_function f).mono (by simp))).le (by omega)

/-- Multiplying the weight of a run by a signed sum. -/
theorem mul {w : α → ℝ} (h : Runs O N F c) (cheap : IsSignedSum w s) (bounded : ∀ x, |w x| ≤ 2 ^ M) :
    Runs O N (fun x y => w x * F x y) (s + 4 + O.guessPrice * M + c) := by
  have factor : Runs O N (fun x (_ : Unit) => w x) _ :=
    step (M := M) (cheap.comp (Circ.fst Circ.id)) (.of_sum fun x => by simpa using bounded x)
  exact (factor.bind (h.pre (s := 0) fun p : α × Unit => p.1)).finish (fun x y => by simp) (by simp)

/-- Uniformly random bits have norm 1, so they are not guessed bits. -/
theorem average [Fintype γ] {H : α × γ → β → ℝ} (h : Runs O N H c) :
    Runs O N (fun x y => (unif γ).ex fun r => H (x, r) y) (8 * len γ + 4 + c) := by
  have coins : Runs O N (fun (_ : α) (_ : γ) => ((1 : ℕ) : ℝ) / 2 ^ len γ) _ :=
    step (M := 0) (.const (k := len γ) Nat.one_le_two_pow le_rfl) (.of_sum fun x => by simp [card_strings])
  refine (coins.bind h).finish (fun x y => ?_) (by omega)
  rw [ex_unif, card_strings, ← mul_sum]
  push_cast
  ring

end Runs

end ArbitraryGates
