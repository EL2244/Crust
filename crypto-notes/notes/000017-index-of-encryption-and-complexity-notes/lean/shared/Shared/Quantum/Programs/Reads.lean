import Shared.Quantum.Programs.Runs

/-! # Circuits that read a register, and circuits that prepare a state -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsWiring.empty [IsEmpty ι] (α : ι → Type) [∀ i, Register (α i)] :
    IsWiring (⟨fun _ => (), fun _ => isEmptyElim, fun _ => funext isEmptyElim, fun _ => rfl⟩ : (∀ i, α i) ≃ Unit) :=
  ⟨⟨fun j => isEmptyElim j.1, Empty.elim, fun j => isEmptyElim j.1, fun j => Empty.elim j⟩, fun j => isEmptyElim j.1⟩

theorem IsWiring.splitAt (i : ι) (α : ι → Type) [∀ i, Register (α i)] : IsWiring (Equiv.piSplitAt i α) := by
  let w : Idx (α i) ⊕ (Σ j : {j // j ≠ i}, Idx (α j)) ≃ Σ j, Idx (α j) :=
    .ofBijective (Sum.elim (⟨i, ·⟩) fun p => ⟨p.1, p.2⟩) ⟨by
      rintro (k | ⟨⟨j, hj⟩, k⟩) (k' | ⟨⟨j', hj'⟩, k'⟩) e
      · cases e; rfl
      · exact (hj' (congrArg Sigma.fst e).symm).elim
      · exact (hj (congrArg Sigma.fst e)).elim
      · cases e; rfl, by
      rintro ⟨j, k⟩
      rcases eq_or_ne j i with rfl | hj
      exacts [⟨.inl k, rfl⟩, ⟨.inr ⟨⟨j, hj⟩, k⟩, rfl⟩]⟩
  have same (a : ∀ j, α j) : ∀ j, bit (α := α i × ∀ j : {j // j ≠ i}, α j) j (Equiv.piSplitAt i α a) = bit (w j) a := by
    rintro (_ | _) <;> rfl
  exact ⟨w.symm, fun j a => (same a _).trans (congrArg (bit (α := ∀ j, α j) · a) (w.apply_symm_apply j))⟩

variable [Model] {α β γ δ X Y : Type} [Register α] [Register β] [Register γ] [Register δ] [Register X] [Register Y]
  {c c' : ℝ}

theorem Runs.reads {V : Oracle → Matrix β α ℂ} (h : Runs c V) : Reads c fun H (_ : X) => V H :=
  ((runs_one.kronecker h).mono (zero_add c).le).congr fun _ => (controlled_const _).symm

namespace Reads
variable {V : Oracle → X → Matrix β α ℂ}

theorem mono (h : Reads c V) (hc : c ≤ c') : Reads c' V := Runs.mono h hc

theorem congr {W : Oracle → X → Matrix β α ℂ} (h : Reads c V) (e : ∀ H x, V H x = W H x) : Reads c W :=
  (funext fun H => funext (e H) : V = W) ▸ h

theorem isIsometry (h : Reads c V) (H : Oracle) (x : X) : IsIsometry (V H x) := by
  have := (Runs.isIsometry h H).conjTranspose_mul
  rw [conjTranspose_controlled, controlled_mul] at this
  exact Matrix.ext fun a b => by simpa [controlled_apply, one_apply] using congrFun (congrFun this (x, a)) (x, b)

theorem andThen {W : Oracle → X → Matrix γ β ℂ} (h : Reads c V) (h' : Reads c' W) :
    Reads (c + c') fun H x => W H x * V H x := (Runs.andThen h h').congr fun _ => controlled_mul _ _

theorem cancel {W : Oracle → X → Matrix α γ ℂ} (h : Reads c V) (h' : Reads c' fun H x => V H x * W H x) : Reads (c' + c) W :=
  Runs.cancel h (Runs.congr h' fun _ => (controlled_mul _ _).symm)

theorem inverse (h : Reads c V) (hV : ∀ H x, V H x * (V H x)ᴴ = 1) : Reads c fun H x => (V H x)ᴴ :=
  (Runs.inverse h (by simp [conjTranspose_controlled, controlled_mul, hV])).congr fun _ => conjTranspose_controlled _

theorem conjTranspose {U : Oracle → X → Op α} (h : Reads c U) : Reads c fun H x => (U H x)ᴴ :=
  h.inverse fun H x => (h.isIsometry H x).mul_conjTranspose

theorem regroup (h : Reads c V) {e : γ ≃ β} {f : δ ≃ α} (he : IsWiring e) (hf : IsWiring f) :
    Reads c fun H x => (V H x).submatrix e f := Runs.rewire h (IsWiring.refl.prod he) (IsWiring.refl.prod hf)

theorem frame (h : Reads c V) (γ : Type) [Register γ] : Reads c fun H x => V H x ⊗ₖ (1 : Op γ) :=
  ((Runs.frame h γ).rewire IsWiring.assoc.symm IsWiring.assoc.symm).congr fun _ => by ext; simp [controlled_apply]

theorem kronecker {W : Oracle → X → Matrix δ γ ℂ} (h : Reads c V) (h' : Reads c' W) :
    Reads (c + c') fun H x => V H x ⊗ₖ W H x := by
  have : Reads c' fun H x => (1 : Op β) ⊗ₖ W H x :=
    ((h'.frame β).regroup .comm .comm).congr fun _ _ => Matrix.ext fun _ _ => mul_comm _ _
  exact ((h.frame γ).andThen this).congr (by simp [← mul_kronecker_mul])

/-- A circuit may read one register and ignore another. -/
theorem fst (h : Reads c V) : Reads c fun H (x : X × Y) => V H x.1 :=
  ((Runs.frame h Y).rewire .rightComm .rightComm).congr fun _ => by
    ext y x
    by_cases h : y.1.2 = x.1.2 <;> simp [controlled_apply, one_apply, Prod.ext_iff, h]

theorem wire (h : Reads c V) {e : Y ≃ X} (he : IsWiring e) : Reads c fun H y => V H (e y) :=
  (Runs.rewire h (he.prod .refl) (he.prod .refl)).congr fun _ => by ext; simp [controlled_apply]

theorem snd (h : Reads c V) : Reads c fun H (x : Y × X) => V H x.2 :=
  (h.fst (Y := Y)).wire (IsWiring.comm (α := Y) (β := X))

/-- Of two registers that are read, one may be counted among those that are acted on. -/
theorem uncurry {V : Oracle → X × Y → Matrix β α ℂ} (h : Reads c V) : Reads c fun H x => controlled fun y => V H (x, y) :=
  (Runs.rewire h IsWiring.assoc.symm IsWiring.assoc.symm).congr fun _ => by
    ext y x
    by_cases h : y.1 = x.1 <;> simp [controlled_apply, h]

theorem curry {V : Oracle → X × Y → Matrix β α ℂ} (h : Reads c fun H x => controlled fun y => V H (x, y)) : Reads c V :=
  (Runs.rewire h .assoc .assoc).congr fun _ => by
    ext ⟨⟨x, y⟩, b⟩ ⟨⟨x', y'⟩, a⟩
    by_cases h : x = x' <;> simp [controlled_apply, h]

theorem at_blank (h : Reads c V) {x : X} (hx : Blank x) : Runs c fun H => V H x :=
  (Runs.rewire h .comm .comm).hide hx hx (by simp +contextual [controlled_apply])

theorem runs {V : Oracle → Unit → Matrix β α ℂ} (h : Reads c V) : Runs c fun H => V H () := h.at_blank .unit

/-- Circuits side by side, which all read the same register. -/
theorem dpi {α β : ι → Type} [∀ i, Register (α i)] [∀ i, Register (β i)] {c : ι → ℝ}
    {V : ∀ i, Oracle → X → Matrix (β i) (α i) ℂ} (h : ∀ i, Reads (c i) (V i)) :
    Reads (∑ i, c i) fun H x => tensorPi fun i => V i H x := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ n ih => ?_
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ((runs_one.reads.regroup (.empty β) (.empty α)).mono (by simp)).congr fun _ _ => by ext; simp [tensorPi_apply]
  · have rest := ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)) (fun j : {j // j ≠ i} => h j) rfl
    refine ((((h i).kronecker rest).regroup (.splitAt i β) (.splitAt i α)).mono (le_of_eq ?_)).congr
      fun H _ => Matrix.ext fun y x => ?_
    · rw [← Finset.add_sum_erase _ c (Finset.mem_univ i),
        Finset.sum_subtype (Finset.univ.erase i) (p := (· ≠ i)) (F := inferInstance) (by simp)]
    · rw [tensorPi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Finset.prod_subtype (Finset.univ.erase i) (p := (· ≠ i)) (F := inferInstance) (by simp)]
      rfl

theorem pi {V : ι → Oracle → X → Matrix β α ℂ} (h : ∀ i, Reads c (V i)) :
    Reads (Fintype.card ι * c) fun H x => tensorPi fun i => V i H x := (dpi h).mono (by simp)

end Reads

theorem Runs.pi {α β : ι → Type} [∀ i, Register (α i)] [∀ i, Register (β i)] {c : ι → ℝ}
    {V : ∀ i, Oracle → Matrix (β i) (α i) ℂ} (h : ∀ i, Runs (c i) (V i)) :
    Runs (∑ i, c i) fun H => tensorPi fun i => V i H := (Reads.dpi fun i => (h i).reads).runs

namespace Creates
variable {u : Ket α}

theorem mono (h : Creates c u) (hc : c ≤ c') : Creates c' u := Runs.mono h hc

theorem congr {v : Ket α} (h : Creates c u) (e : ∀ a, u a = v a) : Creates c v := funext e ▸ h

theorem isState (h : Creates c u) : IsState u := by
  simpa using (Runs.isIsometry h (Classical.arbitrary _)).isState_mulVec (isState_ket ())

theorem tensor {v : Ket β} (h : Creates c u) (h' : Creates c' v) : Creates (c + c') (tensor u v) :=
  (Runs.kronecker h h').rewire .refl .withUnit

theorem andThen {V : Matrix β α ℂ} (h : Creates c u) (h' : Runs c' fun _ => V) : Creates (c + c') (V *ᵥ u) :=
  Runs.andThen h h'

theorem hide {b : β} (h : Creates c (Quantum.tensor u (ket b))) (hb : Blank b) : Creates c u :=
  (Runs.rewire h .refl IsWiring.withUnit.symm).hide .unit hb (by simp [ket_apply])

end Creates

theorem Blank.creates {a : α} (h : Blank a) : Creates 0 (ket a) :=
  (IsWiring.comm (α := Unit) (β := α)).runs.hide h .unit (by simp [basisMap_apply, ket_apply])

end Shared.Quantum
