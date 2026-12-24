import Shared.Complexity.WordRAM.Fast.Lists
import Shared.Complexity.Definitions.Netlist

/-! # Evaluating a circuit in time nearly linear in its size -/

noncomputable section

namespace Complexity.WordRAM

instance {β γ : Type} [Stored β] [Stored γ] : Stored (β ⊕ γ) := .comap fun s : β ⊕ γ => (s.getLeft?, s.getRight?)

instance {ι : Type} [Stored ι] {m s : ℕ} : Stored (Gates ι (Fin m) s) :=
  .comap fun C : Gates ι (Fin m) s => (C.op, C.left, C.right, C.out)

variable {α : Type} [Stored α] {β γ : α → Type} [∀ a, Stored (β a)] [∀ a, Stored (γ a)] {T m n : α → ℕ}

@[fast_rule] theorem Fast.inl {f : ∀ a, β a} (h : Fast T f) : Fast T fun a => (Sum.inl (f a) : β a ⊕ γ a) :=
  (h.some.pair (Fast.none (β := γ))).same
@[fast_rule] theorem Fast.inr {f : ∀ a, γ a} (h : Fast T f) : Fast T fun a => (Sum.inr (f a) : β a ⊕ γ a) :=
  ((Fast.none (β := β)).pair h.some).same

@[fast_rule] theorem Fast.sumElim {δ : α → Type} [∀ a, Stored (δ a)] {s : ∀ a, β a ⊕ γ a} {f : ∀ a, β a → δ a} {g : ∀ a, γ a → δ a}
    (hs : Fast T s) (hf : Fast (fun p : Σ a, β a => T p.1) fun p => f p.1 p.2)
    (hg : Fast (fun p : Σ a, γ a => T p.1) fun p => g p.1 p.2) : Fast T fun a => Sum.elim (f a) (g a) (s a) :=
  have parts : Fast T fun a => ((s a).getLeft?, (s a).getRight?) := hs.same
  .of_some ((parts.fst.optionElim (φ := fun a b => Option.some (f a b)) (parts.snd.optionMap (φ := g) hg) hf.some).congr
    fun a => by cases s a <;> rfl)

section
variable {k : α → ℕ} {C : ∀ a, Gates (β a) (Fin (m a)) (k a)}

theorem Fast.gateParts (h : Fast T C) : Fast T fun a => ((C a).op, (C a).left, (C a).right, (C a).out) := h.same
theorem Fast.ofGateParts (h : Fast T fun a => ((C a).op, (C a).left, (C a).right, (C a).out)) : Fast T C := h.same
end

/-- A table with two entries. -/
@[fast_rule] theorem Fast.lamBit {f : ∀ a, F2 → β a} (h : Fast (fun p : Σ _ : α, F2 => T p.1) fun p => f p.1 p.2) :
    Fast T fun a b => f a b :=
  have entry (b : F2) : Fast T fun a => f a b := (Fast.const b).bind f h
  have table : Fast T fun a (i : Fin 2) => f a i :=
    ((Fast.const 1).snoc ((Fast.const 0).snoc (.emptyArray (F := fun _ => Fin.elim0)) (entry 0)) (entry 1)).congr
      fun _ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  table.same

theorem Fast.gatesRun {k : α → ℕ} {C : ∀ a, Gates (Fin (n a)) (Fin (m a)) (k a)} {x : ∀ a, Fin (n a) → F2} (hk : Fast T k)
    (hm : Fast T m) (hC : Fast T C) (hx : Fast T x) (gates : ∀ a, k a ≤ T a) (outputs : ∀ a, m a ≤ T a) :
    Fast T fun a => (C a).run (x a) := by
  have core {α : Type} [Stored α] {T n m k : α → ℕ} {C : ∀ a, Gates (Fin (n a)) (Fin (m a)) (k a)} {x : ∀ a, Fin (n a) → F2}
      (h : Fast (fun _ => 0) fun a => (k a, m a, C a, x a)) (gates : ∀ a, k a ≤ T a) (outputs : ∀ a, m a ≤ T a) :
      Fast T fun a => (C a).run (x a) := by
    have hk : Fast (fun _ => 0) k := h.fst
    have hm : Fast (fun _ => 0) m := h.snd.fst
    have hx : Fast (fun _ => 0) x := h.snd.snd.snd
    have op : Fast (fun _ => 0) fun a => (C a).op := h.snd.snd.fst.gateParts.fst
    have left : Fast (fun _ => 0) fun a => (C a).left := h.snd.snd.fst.gateParts.snd.fst
    have right : Fast (fun _ => 0) fun a => (C a).right := h.snd.snd.fst.gateParts.snd.snd.fst
    have out : Fast (fun _ => 0) fun a => (C a).out := h.snd.snd.fst.gateParts.snd.snd.snd
    have values : Fast T fun a => (C a).value (x a) := by
      refine (Fast.forRange (n := k) (fun a i (g : Fin (k a)) => if g.val < i then (C a).value (x a) g else 0)
        (fun a i v => if h : i < k a then Function.update v ⟨i, h⟩ ((C a).op ⟨i, h⟩
          (((C a).left ⟨i, h⟩).elim (x a) (Sum.elim (fun b => b) v)) (((C a).right ⟨i, h⟩).elim (x a) (Sum.elim (fun b => b) v))) else v)
        (fun _ _ => 0) (by fast) ?_ (Fast.self.small_one fun _ _ two _ _ v _ g => (v g).val_lt.le.trans two) (by fast) ?_
        (Within.self.mono (by simpa using gates))).congr fun a => by simp
      · exact (Fast.lam (f := fun _ _ => (0 : F2)) (by fast) (.const 0) gates).congr fun _ => by simp
      · intro a i lt
        rw [dite_eq_left lt]
        funext g
        rcases eq_or_ne g ⟨i, lt⟩ with rfl | ne
        · rw [Function.update_self, ite_eq_left (Nat.lt_succ_self _), Gates.value]
          rfl
        · rw [Function.update_of_ne ne]
          exact if_congr (by have : g.val ≠ i := Fin.val_ne_of_ne ne; omega) rfl rfl
    exact values.bind (fun a v j => ((C a).out j).elim (x a) (Sum.elim (fun b => b) v)) (.lam (by fast) (by fast) fun _ => outputs _)
  exact (hk.pair (hm.pair (hC.pair hx))).given (core (Fast.known fun a => (k a, m a, C a, x a)) (fun _ => gates _) fun _ => outputs _)

end Complexity.WordRAM
