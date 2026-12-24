import AnyHardCode.Tactic.Efficient

/-! # Tuples that are written without their indices

The code of a function lists each argument next to its value. Messages leave the arguments out, so that the length of a
message is the sum of the lengths of its parts. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- One entry of type `D i` for each index `i`. -/
@[ext] structure Tuple {ι : Type} (D : ι → Type) : Type where
  get : ∀ i, D i

section
variable {ι : Type} [Finite ι] {D : ι → Type}

instance [∀ i, Finite (D i)] : Finite (Tuple D) := .of_injective Tuple.get fun _ _ => Tuple.ext

instance [Coded ι] [∀ i, Coded (D i)] : Coded (Tuple D) :=
  ⟨fun d => .ofList ((allOf ι).map fun i => enc (d.get i)), fun _ _ h => Tuple.ext <| funext fun i =>
    enc_injective (List.map_inj_left.1 (Tree.ofList_injective h) i (mem_allOf i))⟩

theorem Tuple.encode_eq [Coded ι] [∀ i, Coded (D i)] (d : Tuple D) :
    encode d = ((allOf ι).flatMap fun i => true :: encode (d.get i)) ++ [false] := by
  change (Tree.ofList _).word = _
  induction allOf ι <;> simp [Tree.ofList, Tree.word, encode, *]

end

/-! ## The length of data -/

/-- The greatest length in bits of an element of a finite type. -/
def width (D : Type) [Finite D] [Coded D] : ℕ := (@Finset.univ D (Fintype.ofFinite D)).sup codeLength

theorem codeLength_le_width {D : Type} [Finite D] [Coded D] (d : D) : codeLength d ≤ width D :=
  Finset.le_sup (@Finset.mem_univ D (Fintype.ofFinite D) d)

theorem width_le {D : Type} [Finite D] [Coded D] {b : ℕ} (h : ∀ d : D, codeLength d ≤ b) : width D ≤ b :=
  Finset.sup_le fun d _ => h d

theorem width_prod (D D' : Type) [Finite D] [Coded D] [Finite D'] [Coded D'] : width (D × D') ≤ width D + width D' + 1 :=
  width_le fun d => (congrArg (· + 1) List.length_append).trans_le
    (Nat.succ_le_succ (add_le_add (codeLength_le_width d.1) (codeLength_le_width d.2)))

theorem width_tuple {ι : Type} [Fintype ι] [Coded ι] (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Coded (D i)] :
    width (Tuple D) ≤ ∑ i, (width (D i) + 1) + 1 := width_le fun d =>
  calc codeLength d = ∑ i, (codeLength (d.get i) + 1) + 1 := by simp [codeLength, d.encode_eq, allOf_eq, sum_map_sorted]
    _ ≤ _ := by gcongr; exact codeLength_le_width _

/-! ## Polynomial time -/

variable {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Finite (ι a)] [∀ a, Coded (ι a)] {D : ∀ a, ι a → Type}
  [∀ a i, Coded (D a i)]

@[ptime] theorem Tuple.ptime_mk {f : ∀ a i, D a i} (hf : PTime e f) : PTime e fun a => Tuple.mk (f a) := by
  have entry : PTime (ext e ι) fun p => enc (f p.1 p.2) := hf.unlam
  have h := (PTime.allOf hf.listed).map (f := fun a i => enc (f a i)) entry
  exact PTree.congr h fun a => congrArg Tree.ofList (List.map_id _).symm

@[ptime] theorem Tuple.ptime_get {d : ∀ a, Tuple (D a)} (hι : Listed e ι) (hd : PTime e d) :
    PTime e fun a => (d a).get := by
  have list : PTime e fun a => (allOf (ι a)).map fun i => enc ((d a).get i) :=
    PTree.congr hd fun a => congrArg Tree.ofList (List.map_id _)
  have graph : PTime e fun a => (allOf (ι a)).zip ((allOf (ι a)).map fun i => enc ((d a).get i)) := by polytime
  have same (a : α) (l : List (ι a)) : (l.map fun i => (⟨i, (d a).get i⟩ : Σ i, D a i)).map enc =
      (l.zip (l.map fun i => enc ((d a).get i))).map enc := by
    induction l with
    | nil => rfl
    | cons i l ih => exact congrArg (List.cons _) ih
  exact PTree.congr graph fun a => congrArg Tree.ofList (same a _)

@[ptime] theorem Tuple.bounded (hD : Bounded e fun a => ∀ i, D a i) : Bounded e fun a => Tuple (D a) := by
  have h : PTime (ext e fun a => ∀ i, D a i) fun p => Tuple.mk p.2 := Tuple.ptime_mk .var
  obtain ⟨b, hb, le⟩ := h.size.exists_forall_le hD
  exact ⟨b, hb, fun a d => le ⟨a, d.get⟩⟩

end AnyHardCode
