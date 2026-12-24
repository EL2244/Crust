import UnconditionalEncryption.Attack.RAM.Formula

/-!
# Finding things in the input

From the address of a tuple or a table we get the addresses of its parts.
-/

noncomputable section
namespace UnconditionalEncryption.RAM
open Complexity Finset
open Function (update)
open FinEnum (equiv)

variable {V ι κ α β : Type} {γ : ι → Type} [DecidableEq V] [FinEnum ι] [FinEnum κ] [Words α] [Words β] [∀ i, Words (γ i)]

@[simp] theorem finEnum_card_str (v : ℕ) : FinEnum.card (Str v) = 2 ^ v := rfl
@[simp] theorem finEnum_card_prod : FinEnum.card (ι × κ) = FinEnum.card ι * FinEnum.card κ := rfl

@[simp] theorem words_nat (n : ℕ) : words n = [n] := rfl
@[simp] theorem words_fin {n : ℕ} (i : Fin n) : words i = [i.val] := rfl
@[simp] theorem words_bit (b : F2) : words b = [b.val] := rfl
@[simp] theorem words_prod (x : α × β) : words x = words x.1 ++ words x.2 := rfl

theorem words_table (f : ∀ i, γ i) : words f = (List.ofFn fun i => words (f (equiv.symm i))).flatten := by
  rw [List.ofFn_eq_map, ← List.flatMap_def]
  exact List.flatMap_map ..

@[simp] theorem length_words_table [Fintype ι] (f : ∀ i, γ i) : (words f).length = ∑ i, (words (f i)).length := by
  rw [words_table, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact equiv.symm.sum_comp fun i => (words (f i)).length

@[simp] theorem length_words_layout {k : ℕ} (Λ : Layout k) : (words Λ).length = 6 := rfl

@[simp] theorem length_words_wire {k s : ℕ} (w : Fin k ⊕ F2 ⊕ Fin s) : (words w).length = 2 := by
  rcases w with _ | _ | _ <;> rfl

theorem words_system {H L : ℕ} (S : PuzzleSystem H L) : words S = words (2 ^ S.m, S.blocks, S.pos, S.vec) := rfl

theorem words_netlist {k ℓ : ℕ} (C : Netlist (Fin k) (Fin ℓ)) :
    words C = words (gates C, C.2.op, C.2.left, C.2.right, C.2.out) := rfl

theorem length_words_system {H L : ℕ} (S : PuzzleSystem H L) : (words S).length = 2 + 2 ^ S.m * S.blocks * (L + 2) := by
  simp [words_system]
  ring

theorem length_words_netlist {k ℓ : ℕ} (C : Netlist (Fin k) (Fin ℓ)) : (words C).length = 1 + gates C * 8 + ℓ * 2 := by
  simp [words_netlist, gates]
  ring

theorem forall_mem_words_table {f : ∀ i, γ i} {p : ℕ → Prop} : (∀ a ∈ words f, p a) ↔ ∀ i, ∀ a ∈ words (f i), p a := by
  simp only [words_table, List.forall_mem_flatten, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  exact (equiv.symm.surjective.forall (p := fun i => ∀ a ∈ words (f i), p a)).symm

/-- The list stands in the input from the address `p` on. -/
def Stands (input : ℕ → ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | p, a :: l => input p = a ∧ Stands input (p + 1) l

section
variable {input : ℕ → ℕ} {p : ℕ}

theorem stands_append {l l' : List ℕ} : Stands input p (l ++ l') ↔ Stands input p l ∧ Stands input (p + l.length) l' := by
  induction l generalizing p with
  | nil => simp [Stands]
  | cons a l ih => simp [Stands, ih, and_assoc, add_assoc, add_comm 1]

theorem stands_suffix (l l' : List ℕ) : Stands (fun i => (l ++ l').getD i 0) l.length l' := by
  induction l' generalizing l with
  | nil => trivial
  | cons a l' ih => exact ⟨by simp, by simpa using ih (l ++ [a])⟩

theorem Stands.part {n : ℕ} {l : Fin n → List ℕ} {length : ℕ → ℕ} (h : Stands input p (List.ofFn l).flatten)
    (lengths : ∀ i : Fin n, length i = (l i).length) (i : Fin n) : Stands input (p + ∑ j ∈ range i, length j) (l i) := by
  induction n generalizing p length with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, stands_append, ← lengths] at h
    induction i using Fin.cases with
    | zero => simpa using h.1
    | succ i =>
      rw [Fin.val_succ, sum_range_succ', add_comm _ (length 0), ← add_assoc]
      exact ih (length := fun j => length (j + 1)) h.2 (fun j => lengths j.succ) i

end

namespace Formula
variable {M : Memory} {ρ : V → ℕ} {v : V} {p q n a : Formula V}

/-- The formula `p` computes an address at which `x` is written in the input. -/
structure Points (p : Formula V) (M : Memory) (ρ : V → ℕ) (x : α) : Prop where
  stands : Stands M.input (p.eval M ρ) (words x)

namespace Points

theorem congr {x : α} (h : p.Points M ρ x) (same : q.eval M ρ = p.eval M ρ) : q.Points M ρ x := ⟨same ▸ h.stands⟩

theorem fst {x : α × β} (h : p.Points M ρ x) : p.Points M ρ x.1 := ⟨(stands_append.1 h.stands).1⟩

theorem snd {x : α × β} (h : p.Points M ρ x) (length : n.eval M ρ = (words x.1).length) : (p + n).Points M ρ x.2 :=
  ⟨by rw [eval_add, length]; exact (stands_append.1 h.stands).2⟩

/-- An entry of a table whose entries have different lengths. -/
theorem nth {f : ∀ i, γ i} {i : ι} (h : p.Points M ρ f) (index : a.Is M ρ i)
    (lengths : ∀ j, n.eval M (update ρ v (number j)) = (words (f j)).length) : (p + total v a n).Points M ρ (f i) := by
  have found := Stands.part (length := fun j => n.eval M (update ρ v j)) (words_table f ▸ h.stands)
    (fun j => by rw [← lengths, number, Equiv.apply_symm_apply]) (equiv i)
  rw [Equiv.symm_apply_apply] at found
  exact ⟨by rw [eval_add, eval, index.eq]; exact found⟩

/-- An entry of a table whose entries have the length `n`. -/
theorem apply [Inhabited V] {f : ι → α} {i : ι} (h : p.Points M ρ f) (index : a.Is M ρ i)
    (length : ∀ j, n.eval M ρ = (words (f j)).length) : (p + a * n).Points M ρ (f i) :=
  (h.nth (v := default) (n := literal (n.eval M ρ)) index length).congr (by simp [eval])

/-- An entry of a table of bits or of numbers. -/
theorem read [Inhabited V] [Words κ] {f : ι → κ} {i : ι} (h : p.Points M ρ f) (index : a.Is M ρ i)
    (oneWord : ∀ y : κ, words y = [number y] := by exact fun _ => rfl) : (input (p + a)).Is M ρ (f i) := by
  have found := (h.apply (n := 1) index fun j => by simp [oneWord]).stands
  rw [oneWord] at found
  exact ⟨Eq.trans (congrArg M.input (by simp)) found.1⟩

/-- The bit that follows `x.1`. -/
theorem last {x : α × F2} (h : p.Points M ρ x) (length : n.eval M ρ = (words x.1).length) : (input (p + n)).Is M ρ x.2 :=
  ⟨(h.snd length).stands.1⟩

end Points
end Formula
end UnconditionalEncryption.RAM
