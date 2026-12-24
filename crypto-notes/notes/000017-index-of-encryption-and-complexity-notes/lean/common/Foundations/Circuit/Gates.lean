import Foundations.Circuit.Boolean

/-! Circuits represented as data, namely as lists of gates. -/

noncomputable section

namespace Pke

/-- Every gate has an operation and two wires (inputs, constants or gates), and every output has a wire. -/
structure Gates (ι κ : Type) (s : ℕ) : Type where
  op : Fin s → F2 → F2 → F2
  (left right : Fin s → ι ⊕ F2 ⊕ Fin s)
  out : κ → ι ⊕ F2 ⊕ Fin s

namespace Gates
variable {ι κ : Type} {s : ℕ} (C : Gates ι κ s) (x : ι → F2)

/-- The value computed by a gate; a wire from a gate that does not precede it counts as zero. -/
def value (g : Fin s) : F2 :=
  let read (v : ι ⊕ F2 ⊕ Fin s) : F2 := v.elim x (Sum.elim id fun g' => if g' < g then value g' else 0)
  C.op g (read (C.left g)) (read (C.right g))
termination_by g

/-- The values at the outputs. -/
def run : κ → F2 := fun k => (C.out k).elim x (Sum.elim id (C.value x))

/-- The value that gate `g` sees on a wire when the gates carry the values `w`. -/
def read (w : Fin s → F2) (g : Fin s) (v : ι ⊕ F2 ⊕ Fin s) : F2 :=
  v.elim x (Sum.elim id fun g' => if g' < g then w g' else 0)

theorem value_eq (g : Fin s) :
    C.value x g = C.op g (read x (C.value x) g (C.left g)) (read x (C.value x) g (C.right g)) := by
  rw [value]
  rfl

theorem run_apply (k : κ) : C.run x k = (C.out k).elim x (Sum.elim id (C.value x)) := rfl

/-- What a gate reads depends only on the values of the gates preceding it. -/
theorem read_congr {w w' : Fin s → F2} {g : Fin s} (h : ∀ g' < g, w g' = w' g') (v : ι ⊕ F2 ⊕ Fin s) :
    read x w g v = read x w' g v := by
  rcases v with i | c | g'
  exacts [rfl, rfl, ite_congr rfl (h g') fun _ => rfl]

/-- The gate equations have no solution other than the values of the gates. -/
theorem value_unique {w : Fin s → F2} (h : ∀ g, w g = C.op g (read x w g (C.left g)) (read x w g (C.right g))) :
    C.value x = w := by
  funext g
  induction g using WellFoundedLT.induction with
  | ind g ih => rw [value_eq, h g, read_congr x ih, read_congr x ih]

/-- If all gates are evaluated simultaneously `n` times, the first `n` gates carry their correct values. -/
theorem iterate_eq_value (w : Fin s → F2) (n : ℕ) (g : Fin s) (hg : g < n) :
    (fun w g => C.op g (read x w g (C.left g)) (read x w g (C.right g)))^[n] w g = C.value x g := by
  induction n generalizing g with
  | zero => exact absurd hg (Nat.not_lt_zero _)
  | succ n ih =>
    have earlier (g') (lt : g' < g) := ih g' (lt_of_lt_of_le lt (Nat.le_of_lt_succ hg))
    rw [Function.iterate_succ_apply', value_eq, read_congr x earlier, read_congr x earlier]

/-- Renaming: input `i` becomes `φ i`, and the new output `k` is the original output `ψ k`. -/
def rename {ι' κ' : Type} (φ : ι → ι') (ψ : κ' → κ) : Gates ι' κ' s where
  op := C.op
  left g := (C.left g).map φ id
  right g := (C.right g).map φ id
  out k := (C.out (ψ k)).map φ id

theorem run_rename {ι' κ' : Type} (φ : ι → ι') (ψ : κ' → κ) (x : ι' → F2) :
    (C.rename φ ψ).run x = fun k => C.run (fun i => x (φ i)) (ψ k) := by
  have wire (w : F2 ⊕ Fin s → F2) (v : ι ⊕ F2 ⊕ Fin s) : (v.map φ id).elim x w = v.elim (fun i => x (φ i)) w := by
    cases v <;> rfl
  have value : (C.rename φ ψ).value x = C.value fun i => x (φ i) :=
    value_unique _ _ fun g => by simpa only [rename, read, wire] using C.value_eq _ g
  funext k
  rw [run_apply, value]
  exact wire _ (C.out (ψ k))

end Gates

section
variable {X : Type} {A S : Set (X → F2)} {n s : ℕ}

/-- A circuit can be padded with additional gates. -/
theorem Circuit.pad (h : Circuit A n S) (hA : A.Nonempty) (hs : n ≤ s) : ∃ S', Circuit A s S' ∧ S ⊆ S' := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨S, h, subset_rfl⟩
  | succ s _ ih =>
    obtain ⟨S', h', sub⟩ := ih
    have ha := h'.subset hA.some_mem
    exact ⟨_, h'.gate (fun _ _ => 0) ha ha, sub.trans (Set.subset_insert _ _)⟩

/-- The gates of a circuit, listed in order as a sequence. -/
theorem Circuit.exists_seq (h : Circuit A n S) : ∃ w : ℕ → X → F2, S ⊆ A ∪ w '' Set.Iio n ∧
    ∀ g < n, ∃ op : F2 → F2 → F2, ∃ a ∈ A ∪ w '' Set.Iio g, ∃ b ∈ A ∪ w '' Set.Iio g,
      w g = fun x => op (a x) (b x) := by
  induction h with
  | start => exact ⟨0, Set.subset_union_left, by simp⟩
  | @gate n S a b op _ ha hb ih =>
    obtain ⟨w, sub, hw⟩ := ih
    have earlier (g) (hg : g ≤ n) : Function.update w n (fun x => op (a x) (b x)) '' Set.Iio g = w '' Set.Iio g :=
      Set.image_congr fun i hi => Function.update_of_ne (hi.trans_le hg).ne ..
    refine ⟨Function.update w n fun x => op (a x) (b x), Set.insert_subset (.inr ⟨n, by simp, by simp⟩)
      (sub.trans (Set.union_subset_union_right _ ?_)), fun g hg => ?_⟩
    · exact earlier n le_rfl ▸ Set.image_mono (Set.Iio_subset_Iio n.le_succ)
    · rw [earlier g (Nat.le_of_lt_succ hg)]
      rcases (Nat.le_of_lt_succ hg).eq_or_lt with rfl | lt
      · exact ⟨op, a, sub ha, b, sub hb, Function.update_self ..⟩
      · rw [Function.update_of_ne lt.ne]
        exact hw g lt

end

variable {α β : Type} [Bits α] [Bits β] {s : ℕ}

/-- The first `n` gates of a list of gates make up a circuit. -/
theorem Gates.exists_circuit {κ : Type} (C : Gates (Idx α) κ s) {n : ℕ} (hn : n ≤ s) :
    ∃ S, Circuit (inputs α) n S ∧ ∀ g : Fin s, g < n → (fun x => C.value (bits x) g) ∈ S := by
  induction n with
  | zero => exact ⟨_, .start, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, hg⟩ := ih (Nat.le_of_succ_le hn)
    have wire (v) : (fun x => read (bits x) (C.value (bits x)) ⟨n, hn⟩ v) ∈ S := by
      rcases v with i | c | g
      · exact hS.subset (bit_mem_inputs i)
      · exact hS.subset (const_mem_inputs c)
      · by_cases lt : g < ⟨n, hn⟩
        · simpa [read, lt] using hg g lt
        · simpa [read, lt] using hS.subset (const_mem_inputs 0)
    refine ⟨_, hS.gate (C.op ⟨n, hn⟩) (wire (C.left ⟨n, hn⟩)) (wire (C.right ⟨n, hn⟩)), fun g lt => ?_⟩
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | lt
    · exact .inl (funext fun x => C.value_eq _ g)
    · exact .inr (hg g lt)

/-- A function that is an input, a constant or among the first `n` terms of a sequence is named by a wire index. -/
private theorem exists_wire {w : ℕ → α → F2} {a : α → F2} {n : ℕ} (hn : n ≤ s) (ha : a ∈ inputs α ∪ w '' Set.Iio n) :
    ∃ v : Idx α ⊕ F2 ⊕ Fin s, ∀ x,
      a x = v.elim (bits x) (Sum.elim id fun g : Fin s => if g < n then w g x else 0) := by
  rcases ha with (⟨i, rfl⟩ | ⟨c, rfl⟩) | ⟨g, hg, rfl⟩
  exacts [⟨.inl i, fun _ => rfl⟩, ⟨.inr (.inl c), fun _ => rfl⟩,
    ⟨.inr (.inr ⟨g, hg.trans_le hn⟩), fun _ => (ite_eq_left hg).symm⟩]

theorem hasCirc_iff_gates {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} :
    HasCirc f s ↔ ∃ C : Gates (Idx α) (Idx β) s, ∀ x, C.run (bits x) = bits (f x) := by
  constructor
  · rintro ⟨n, hn, S, hS, hf⟩
    obtain ⟨S', hS', sub⟩ := hS.pad ⟨_, const_mem_inputs 0⟩ hn
    obtain ⟨w, wires, gate⟩ := hS'.exists_seq
    choose op a ha b hb hw using fun g : Fin s => gate g g.2
    choose left hl using fun g : Fin s => exists_wire g.2.le (ha g)
    choose right hr using fun g : Fin s => exists_wire g.2.le (hb g)
    choose out hout using fun j => exists_wire le_rfl (wires (sub (hf j)))
    refine ⟨⟨op, left, right, out⟩, fun x => funext fun j => ?_⟩
    rw [Gates.run_apply, Gates.value_unique (w := fun g => w g x) _ _ fun g => by simp only [hw g, hl, hr]; rfl]
    simpa [bits] using (hout j x).symm
  · rintro ⟨C, hC⟩
    obtain ⟨S, hS, hg⟩ := C.exists_circuit le_rfl
    refine ⟨s, le_rfl, S, hS, fun j => ?_⟩
    rw [show (fun x => bit j (f x)) = fun x => C.run (bits x) j from funext fun x => (congrFun (hC x) j).symm]
    simp only [Gates.run_apply]
    rcases C.out j with i | c | g
    exacts [hS.subset (bit_mem_inputs i), hS.subset (const_mem_inputs c), hg g g.2]

end Pke
