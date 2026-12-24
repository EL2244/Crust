import LogDepthKeys.Circuits.Depth

/-!
# Circuits as sets of quantities

Beyond logarithmic depth the size of a circuit matters, and gates must be shared. We describe a circuit by the set of
quantities that its gates compute. Any kind of gate is allowed, since the decoding circuits of Section 11 have gates
that add up a codeword.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

/-- `gate A f` says that one gate computes `f` from the quantities in `A`. -/
abbrev GateKind (X : Type) : Type := Set (X → F2) → (X → F2) → Prop

variable {X X' ι : Type} {kind kind' : GateKind X} {S S' O O' V V' : Set (X → F2)} {n n' k k' d : ℕ} {f : X → F2}

/-- `f` is a wire of depth at most `k` in the circuit with the inputs `S` and the gates `V`. -/
inductive Wire (kind : GateKind X) (S V : Set (X → F2)) : ℕ → (X → F2) → Prop
  | input {k : ℕ} {f : X → F2} : f ∈ S → Wire kind S V k f
  | const {k : ℕ} (c : F2) : Wire kind S V k fun _ => c
  | gate {k : ℕ} {f : X → F2} {A : Set (X → F2)} :
      f ∈ V → kind A f → (∀ g ∈ A, Wire kind S V k g) → Wire kind S V (k + 1) f

/-- A circuit of at most `size` gates and the given depth computes all quantities in `O` from those in `S`. -/
def Computes (kind : GateKind X) (S : Set (X → F2)) (size depth : ℕ) (O : Set (X → F2)) : Prop :=
  ∃ V : Finset (X → F2), #V ≤ size ∧ ∀ f ∈ O, Wire kind S ↑V depth f

/-- The gates that are formulas of depth `d`. -/
def formula (d : ℕ) : GateKind X := fun A f => HasDepth A d f

/-- `Computes`, with the usual gates of two arguments. -/
abbrev Circ (S : Set (X → F2)) (size depth : ℕ) (O : Set (X → F2)) : Prop := Computes (formula 1) S size depth O

namespace Wire

theorem mono (h : Wire kind S V k f) (hV : V ⊆ V') (hk : k ≤ k') : Wire kind S V' k' f := by
  induction h generalizing k' with
  | input hf => exact .input hf
  | const c => exact .const c
  | gate hf hA _ ih =>
    obtain ⟨k', rfl⟩ : ∃ e, k' = e + 1 := ⟨k' - 1, by omega⟩
    exact .gate (hV hf) hA fun g hg => ih g hg (by omega)

theorem trans (h : Wire kind S V k f) (hS : ∀ g ∈ S, Wire kind S' V k' g) : Wire kind S' V (k' + k) f := by
  induction h with
  | input hf => exact (hS _ hf).mono subset_rfl (by omega)
  | const c => exact .const c
  | gate hf hA _ ih => exact .gate hf hA ih

/-- Each gate can be given one set of arguments, which serves at every depth at which the gate occurs. -/
theorem exists_arguments (kind : GateKind X) (S V : Set (X → F2)) (f : X → F2) :
    ∃ A, ∀ k, Wire kind S V (k + 1) f → Wire kind S V 0 f ∨ f ∈ V ∧ kind A f ∧ ∀ g ∈ A, Wire kind S V k g := by
  classical
  by_cases occurs : ∃ k, Wire kind S V (k + 1) f
  · have first := Nat.find_spec occurs
    have least (k) := Nat.find_min' occurs (m := k)
    generalize Nat.find occurs = k₀ at first least
    cases first with
    | input hf => exact ⟨∅, fun _ _ => .inl (.input hf)⟩
    | const c => exact ⟨∅, fun _ _ => .inl (.const c)⟩
    | gate hf hA args => exact ⟨_, fun k hk => .inr ⟨hf, hA, fun g hg => (args g hg).mono subset_rfl (least k hk)⟩⟩
  · exact ⟨∅, fun k hk => absurd ⟨k, hk⟩ occurs⟩

end Wire

namespace Computes

theorem of_subset (h : O ⊆ S) : Computes kind S n k O := ⟨∅, by simp, fun _ hf => .input (h hf)⟩

theorem const (c : F2) : Computes kind S n k {fun _ => c} := ⟨∅, by simp, fun _ hf => hf ▸ .const c⟩

theorem gate (h : kind S f) : Computes kind S 1 1 {f} :=
  ⟨{f}, by simp, forall_eq.2 (.gate (by simp) h fun _ => .input)⟩

theorem mono (h : Computes kind S n k O) (hn : n ≤ n') (hk : k ≤ k') : Computes kind S n' k' O :=
  let ⟨V, hV, wires⟩ := h
  ⟨V, hV.trans hn, fun f hf => (wires f hf).mono subset_rfl hk⟩

theorem mono_outputs (h : Computes kind S n k O) (hO : O' ⊆ O) : Computes kind S n k O' :=
  let ⟨V, hV, wires⟩ := h
  ⟨V, hV, fun f hf => wires f (hO hf)⟩

theorem mono_inputs (h : Computes kind S n k O) (hS : S ⊆ S') : Computes kind S' n k O :=
  let ⟨V, hV, wires⟩ := h
  ⟨V, hV, fun f hf => ((wires f hf).trans (k' := 0) fun _ hg => .input (hS hg)).mono subset_rfl (by omega)⟩

theorem mono_kind (h : Computes kind S n k O) (more : ∀ A f, kind A f → kind' A f) : Computes kind' S n k O := by
  obtain ⟨V, hV, wires⟩ := h
  refine ⟨V, hV, fun f hf => ?_⟩
  have wire := wires f hf
  clear wires hf
  induction wire with
  | input hf => exact .input hf
  | const c => exact .const c
  | gate hf hA _ ih => exact .gate hf (more _ _ hA) ih

/-- Two circuits side by side. -/
theorem union (h : Computes kind S n k O) (h' : Computes kind S n' k O') : Computes kind S (n + n') k (O ∪ O') := by
  classical
  obtain ⟨V, hV, wires⟩ := h
  obtain ⟨V', hV', wires'⟩ := h'
  refine ⟨V ∪ V', (card_union_le _ _).trans (by omega), ?_⟩
  rintro f (hf | hf)
  exacts [(wires f hf).mono (by simp) le_rfl, (wires' f hf).mono (by simp) le_rfl]

/-- Many circuits side by side. -/
theorem iUnion [Fintype ι] {O : ι → Set (X → F2)} (h : ∀ i, Computes kind S n k (O i)) :
    Computes kind S (Fintype.card ι * n) k (⋃ i, O i) := by
  classical
  choose V hV wires using h
  refine ⟨univ.biUnion V, card_biUnion_le_card_mul _ _ _ fun i _ => hV i, fun f hf => ?_⟩
  obtain ⟨i, hf⟩ := Set.mem_iUnion.1 hf
  exact (wires i f hf).mono (coe_subset.2 (subset_biUnion_of_mem V (mem_univ i))) le_rfl

/-- A circuit for each output. -/
theorem range [Fintype ι] {f : ι → X → F2} (h : ∀ i, Computes kind S n k {f i}) :
    Computes kind S (Fintype.card ι * n) k (Set.range f) :=
  (iUnion h).mono_outputs (Set.range_subset_iff.2 fun i => Set.mem_iUnion.2 ⟨i, rfl⟩)

/-- One layer of gates. -/
theorem layer [Fintype ι] {f : ι → X → F2} (h : ∀ i, kind S (f i)) : Computes kind S (Fintype.card ι) 1 (Set.range f) :=
  (range fun i => gate (h i)).mono (by omega) le_rfl

/-- One circuit after another. The second may also read the inputs of the first. -/
theorem trans (h : Computes kind S n k O) (h' : Computes kind (S ∪ O) n' k' O') :
    Computes kind S (n + n') (k + k') O' := by
  classical
  obtain ⟨V, hV, wires⟩ := h
  obtain ⟨V', hV', wires'⟩ := h'
  refine ⟨V ∪ V', (card_union_le _ _).trans (by omega), fun f hf => ((wires' f hf).mono (by simp) le_rfl).trans ?_⟩
  rintro g (hg | hg)
  exacts [.input hg, (wires g hg).mono (by simp) le_rfl]

/-- One circuit after another. -/
theorem comp (h' : Computes kind O n' k' O') (h : Computes kind S n k O) : Computes kind S (n + n') (k + k') O' :=
  h.trans (h'.mono_inputs Set.subset_union_right)

/-- Every gate is replaced by a circuit with gates of another kind. -/
theorem change_gates (h : Computes kind S n k O) (simulate : ∀ A f, kind A f → Computes kind' A n' k' {f}) :
    Computes kind' S (n * n') (k * k') O := by
  classical
  obtain ⟨V, hV, wires⟩ := h
  choose A arguments using Wire.exists_arguments kind S ↑V
  choose! W hW inner using fun f => simulate (A f) f
  refine ⟨V.biUnion fun f => if kind (A f) f then W f else ∅, ?_, fun f hf => ?_⟩
  · refine (card_biUnion_le_card_mul _ _ n' fun f _ => ?_).trans (Nat.mul_le_mul_right n' hV)
    split_ifs with hf
    exacts [hW f hf, by simp]
  have bottom {V' k f} (h : Wire kind S ↑V 0 f) : Wire kind' S V' k f := by
    cases h with
    | input hf => exact .input hf
    | const c => exact .const c
  have wire := wires f hf
  clear wires hf
  induction k generalizing f with
  | zero => exact bottom wire
  | succ k ih =>
    rcases arguments f k wire with low | ⟨hf, hA, args⟩
    · exact bottom low
    rw [Nat.succ_mul]
    exact ((inner f hA f rfl).mono (fun g hg => mem_coe.2 (mem_biUnion.2 ⟨f, hf, by rwa [ite_eq_left hA]⟩)) le_rfl).trans
      fun g hg => ih g (args g hg)

/-- A change of the state. -/
theorem comap (h : Computes (formula d) S n k O) (π : X' → X) :
    Computes (formula d) ((fun f x => f (π x)) '' S) n k ((fun f x => f (π x)) '' O) := by
  classical
  obtain ⟨V, hV, wires⟩ := h
  refine ⟨V.image fun f x => f (π x), card_image_le.trans hV, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have wire := wires f hf
  clear wires hf
  induction wire with
  | input hf => exact .input ⟨_, hf, rfl⟩
  | const c => exact .const c
  | @gate _ _ A hf hA _ ih =>
    refine .gate (A := (fun f x => f (π x)) '' A) (mem_coe.2 (mem_image_of_mem _ hf))
      (HasDepth.comap hA π fun w hw => ⟨w, hw, rfl⟩) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ih g hg

/-- A change of the state, in a circuit from one string to another. -/
theorem comap_bits {κ : Type} {s : X → ι → F2} {t : X → κ → F2} (h : Computes (formula d) (bitsOf s) n k (bitsOf t))
    (π : X' → X) : Computes (formula d) (bitsOf fun x => s (π x)) n k (bitsOf fun x => t (π x)) := by
  have := h.comap π
  rwa [bitsOf, bitsOf, ← Set.range_comp, ← Set.range_comp] at this

end Computes

/-- A formula is a circuit. -/
theorem HasDepth.circ (h : HasDepth S d f) : Circ S (2 ^ d) d {f} := by
  refine Computes.mono (n := 2 ^ d - 1) ?_ (Nat.sub_le _ _) le_rfl
  induction h with
  | input hf => exact .of_subset (by simpa using hf)
  | const c => exact .const c
  | @gate d f g op _ _ ihf ihg =>
    have := Nat.two_pow_pos d
    exact ((Computes.gate (kind := formula 1) (S := {f} ∪ {g})
      (HasDepth.gate op (.input (.inl rfl)) (.input (.inr rfl)))).comp (ihf.union ihg)).mono (by omega) le_rfl

/-- A circuit whose gates have depth `d` is a circuit in the usual sense. -/
theorem Computes.circ (h : Computes kind S n k O) (shallow : ∀ A f, kind A f → HasDepth A d f) :
    Circ S (n * 2 ^ d) (k * d) O :=
  h.change_gates fun A f hf => (shallow A f hf).circ

/-- A circuit can be unfolded into a formula. -/
theorem Computes.hasDepth (h : Circ S n k O) (hf : f ∈ O) : HasDepth S k f := by
  obtain ⟨V, -, wires⟩ := h
  have wire := wires f hf
  clear wires hf
  induction wire with
  | input hf => exact .input hf
  | const c => exact .const c
  | gate _ hA _ ih => exact HasDepth.trans hA ih

end LogDepthKeys
