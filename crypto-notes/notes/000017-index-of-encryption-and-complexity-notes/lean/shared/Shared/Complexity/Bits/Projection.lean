import Shared.Complexity.Bits.Basic
import Shared.Complexity.Math.Counting

/-! Projections, the maps in which each output bit is either an input bit or a constant. They cost nothing in
any of the models, and the property is proved by `fun_prop`. -/

noncomputable section

namespace Complexity

variable {α β γ : Type}

/-- Each bit of the output is either a bit of the input or a constant. -/
@[fun_prop] def IsProj [Bits α] [Bits β] (f : α → β) : Prop := ∀ j, (fun x => bit j (f x)) ∈ inputs α

section Proj
variable [Bits α] [Bits β] [Bits γ]
theorem bit_mem_inputs (i : Idx α) : (bit i : α → F2) ∈ inputs α := .inl ⟨i, rfl⟩
theorem const_mem_inputs (c : F2) : (fun _ : α => c) ∈ inputs α := .inr ⟨c, rfl⟩

/-- The input wire designated by either a bit position or a constant. -/
def wire (w : Idx α ⊕ F2) (x : α) : F2 := w.elim (bit · x) id

theorem mem_inputs_iff {v : α → F2} : v ∈ inputs α ↔ ∃ w, wire w = v :=
  (Sum.exists (p := fun w => wire w = v)).symm
theorem wire_mem_inputs (w : Idx α ⊕ F2) : wire w ∈ inputs α := mem_inputs_iff.2 ⟨w, rfl⟩

/-- If a set contains the bits of `f` and the constants, then it contains every input wire of `β` composed
with `f`. -/
theorem comp_mem_of_mem_inputs {X : Type} {S : Set (X → F2)} {f : X → β} (hf : ∀ j, (fun x => bit j (f x)) ∈ S)
    (hc : ∀ c, (fun _ => c) ∈ S) {w : β → F2} (hw : w ∈ inputs β) : (fun x => w (f x)) ∈ S := by
  rcases hw with ⟨j, rfl⟩ | ⟨c, rfl⟩
  exacts [hf j, hc c]

@[fun_prop] theorem IsProj.id : IsProj fun x : α => x := fun j => bit_mem_inputs j

@[fun_prop] theorem IsProj.const (c : β) : IsProj fun _ : α => c := fun _ => const_mem_inputs _
@[fun_prop] theorem IsProj.comp {g : β → γ} {f : α → β} (hg : IsProj g) (hf : IsProj f) :
    IsProj fun x => g (f x) := fun j => comp_mem_of_mem_inputs hf const_mem_inputs (hg j)
@[fun_prop] theorem IsProj.apply {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] (i : ι) :
    IsProj fun x : ∀ i, δ i => x i := fun j => bit_mem_inputs (α := ∀ i, δ i) (Sigma.mk i j)
@[fun_prop] theorem IsProj.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, IsProj fun x => f x i) : IsProj fun x i => f x i := fun p => h p.1 p.2
@[fun_prop] theorem IsProj.fst {f : α → β × γ} (h : IsProj f) : IsProj fun x => (f x).1 := fun j => h (.inl j)
@[fun_prop] theorem IsProj.snd {f : α → β × γ} (h : IsProj f) : IsProj fun x => (f x).2 := fun j => h (.inr j)
@[fun_prop] theorem IsProj.prodMk {f : α → β} {g : α → γ} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => (f x, g x) := by
  rintro (j | j)
  exacts [hf j, hg j]

@[fun_prop] theorem IsProj.ite (c : Prop) [Decidable c] {f g : α → β} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => if c then f x else g x := by
  by_cases hc : c
  · simpa only [hc, ite_true] using hf
  · simpa only [hc, ite_false] using hg

@[fun_prop] protected theorem IsProj.dite (c : Prop) [Decidable c] {f : α → c → β} {g : α → ¬c → β}
    (hf : ∀ h, IsProj fun x => f x h) (hg : ∀ h, IsProj fun x => g x h) :
    IsProj fun x => if h : c then f x h else g x h := by
  split_ifs with h
  exacts [hf h, hg h]

@[fun_prop] protected theorem IsProj.swap {f : α → β × γ} (h : IsProj f) : IsProj fun x => (f x).swap := h.snd.prodMk h.fst
@[fun_prop] theorem IsProj.prodMap {δ : Type} [Bits δ] {f : α → β} {g : γ → δ} (hf : IsProj f) (hg : IsProj g) :
    IsProj (Prod.map f g) := (hf.comp IsProj.id.fst).prodMk (hg.comp IsProj.id.snd)
@[fun_prop] protected theorem IsProj.curry {ι κ : Type} [Finite ι] [Finite κ] {f : α → ι × κ → β} (h : IsProj f) :
    IsProj fun x => Function.curry (f x) := fun j => h ⟨(j.1, j.2.1), j.2.2⟩

@[fun_prop] theorem IsProj.bit (j : Idx β) {f : α → β} (h : IsProj f) : IsProj fun x => bit j (f x) := fun _ => h j
@[fun_prop] theorem IsProj.bits {f : α → β} (h : IsProj f) : IsProj fun x => bits (f x) := fun p => h p.1
@[fun_prop] theorem IsProj.sumElim {ι κ : Type} [Finite ι] [Finite κ] {f : α → ι → β} {g : α → κ → β}
    (hf : IsProj f) (hg : IsProj g) : IsProj fun x => Sum.elim (f x) (g x) := by
  rintro ⟨i | i, j⟩
  exacts [hf ⟨i, j⟩, hg ⟨i, j⟩]

@[fun_prop] theorem IsProj.update {ι : Type} [Finite ι] [DecidableEq ι] {δ : ι → Type} [∀ i, Bits (δ i)]
    {f : α → ∀ i, δ i} (i : ι) {g : α → δ i} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => Function.update (f x) i (g x) := by
  rintro ⟨k, j⟩
  change (fun x => Bits.bit j (Function.update (f x) i (g x) k)) ∈ inputs α
  by_cases hk : k = i
  · subst hk
    simpa only [Function.update_self] using hg j
  · simp only [Function.update_of_ne hk]
    exact hf ⟨k, j⟩

/-- Multiplying a projection by a constant gives a projection. -/
@[fun_prop] theorem IsProj.const_mul (c : F2) {f : α → F2} (h : IsProj f) : IsProj fun x => c * f x := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · simpa only [zero_mul] using IsProj.const (0 : F2)
  · simpa only [one_mul] using h

/-- The choice, fixed by `o`, of a letter of the projection `f` or of the value of the projection `c` is a projection. -/
@[fun_prop] theorem IsProj.elim {ι : Type} [Finite ι] (o : Option ι) {c : α → β} {f : α → ι → β} (hc : IsProj c)
    (hf : IsProj f) : IsProj fun x => o.elim (c x) (f x) := by
  cases o with
  | none => exact hc
  | some i => exact (IsProj.apply i).comp hf

@[fun_prop] theorem IsProj.extend {I J : Type} [Finite I] [Finite J] (e : I → J) {g : α → I → β} {f : α → J → β}
    (hg : IsProj g) (hf : IsProj f) : IsProj fun x => Function.extend e (g x) (f x) := by
  classical
  refine IsProj.pi fun j => ?_
  simp only [Function.extend_def]
  split_ifs
  exacts [(IsProj.apply _).comp hg, (IsProj.apply j).comp hf]

@[fun_prop] theorem IsProj.submatrix {m n m' n' : Type} [Finite m] [Finite n] [Finite m']
    [Finite n'] (r : m' → m) (c : n' → n) {f : α → Matrix m n β} (hf : IsProj f) :
    IsProj fun x => (f x).submatrix r c := fun j => hf ⟨r j.1, c j.2.1, j.2.2⟩

@[fun_prop] theorem IsProj.matrixOf {m n : Type} [Finite m] [Finite n] {f : α → m → n → β} (hf : IsProj f) :
    IsProj fun x => Matrix.of (f x) := hf

@[fun_prop] protected theorem IsProj.transpose {m n : Type} [Finite m] [Finite n] {f : α → Matrix m n β} (hf : IsProj f) :
    IsProj fun x => (f x).transpose := fun j => hf ⟨j.2.1, j.1, j.2.2⟩

variable {m n : ℕ}

@[fun_prop] theorem IsProj.tail {w : α → Fin (n + 1) → β} (hw : IsProj w) : IsProj fun a => Fin.tail (w a) := by
  unfold Fin.tail
  fun_prop

@[fun_prop] theorem IsProj.cons {b : α → β} {w : α → Fin n → β} (hb : IsProj b) (hw : IsProj w) :
    IsProj fun a => (Fin.cons (b a) (w a) : Fin (n + 1) → β) :=
  IsProj.pi fun i => Fin.cases hb (fun i => (IsProj.apply i).comp hw) i

@[fun_prop] protected theorem IsProj.vecCons {b : α → β} {w : α → Fin n → β} (hb : IsProj b) (hw : IsProj w) :
    IsProj fun a => Matrix.vecCons (b a) (w a) := hb.cons hw

@[fun_prop] protected theorem IsProj.init {w : α → Fin (n + 1) → β} (hw : IsProj w) : IsProj fun a => Fin.init (w a) :=
  fun j => hw ⟨j.1.castSucc, j.2⟩

@[fun_prop] theorem IsProj.append {f : α → Fin m → β} {g : α → Fin n → β} (hf : IsProj f) (hg : IsProj g) :
    IsProj fun x => Fin.append (f x) (g x) := by
  refine IsProj.pi fun i => ?_
  induction i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using (IsProj.apply i).comp hf
  | right i => simpa only [Fin.append_right] using (IsProj.apply i).comp hg

@[fun_prop] theorem IsProj.snoc {w : α → Fin n → β} {b : α → β} (hw : IsProj w) (hb : IsProj b) :
    IsProj fun a => (Fin.snoc (w a) (b a) : Fin (n + 1) → β) := by
  refine IsProj.pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hb
  | cast i => simpa only [Fin.snoc_castSucc] using (IsProj.apply i).comp hw

/-- The input bits together with the two constants can be placed on a given, large enough set of wires. -/
theorem exists_isProj_inputs {W : Type} [Fintype W] (hW : len α + 2 ≤ Fintype.card W) :
    ∃ enc : α → W → F2, IsProj enc ∧ ∀ w ∈ inputs α, ∃ v, ∀ x, w x = enc x v := by
  obtain ⟨e⟩ : Nonempty (Idx α ⊕ F2 ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa [card_idx] using hW)
  refine ⟨fun x v => Function.extend e wire 0 v x, fun v => ?_, ?_⟩
  · exact forall_extend (p := (· ∈ inputs α)) e.injective wire_mem_inputs (fun _ => const_mem_inputs 0) v.1
  · intro w hw
    obtain ⟨w, rfl⟩ := mem_inputs_iff.1 hw
    exact ⟨e w, fun x => by simp only [e.injective.extend_apply]⟩

end Proj

end Complexity
