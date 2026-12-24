import OneWayHelp.World.Implementation
import Shared.Cryptography.Ideal.Basic

/-!
# Adversaries that make few queries

An adversary has two oracles: the helper, and a table `t` that holds answers of the inverter. Its computation is free,
and only its queries are counted.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Function

variable {I α β : Type} {R : I → Type}

/-- `f Z t` can be found with `q` adaptive queries to the helper and to the allowed entries of the table `t`. -/
inductive Reads (allowed : I → Prop) : ℕ → (World → (∀ i, R i) → α) → Prop
  | const {q : ℕ} (a : α) : Reads allowed q fun _ _ => a
  | askHelper {q : ℕ} (x : Query (∀ κ, Helper κ)) (f : Answer (∀ κ, Helper κ) → World → (∀ i, R i) → α) :
    (∀ r, Reads allowed q (f r)) → Reads allowed (q + 1) fun Z t => f (ask Z.toHelper x) Z t
  | askTable {q : ℕ} (i : I) (f : R i → World → (∀ i, R i) → α) :
    allowed i → (∀ r, Reads allowed q (f r)) → Reads allowed (q + 1) fun Z t => f (t i) Z t

namespace Reads
variable {allowed allowed' : I → Prop} {p q : ℕ} {f g : World → (∀ i, R i) → α}

theorem congr (h : Reads allowed q f) (e : ∀ Z t, f Z t = g Z t) : Reads allowed q g :=
  (funext fun Z => funext (e Z) : f = g) ▸ h

theorem helper (x : Query (∀ κ, Helper κ)) : Reads (R := R) allowed 1 fun Z _ => ask Z.toHelper x :=
  askHelper x (fun r _ _ => r) const

theorem table {i : I} (h : allowed i) : Reads (R := R) allowed 1 fun _ t => t i := askTable i (fun r _ _ => r) h const

theorem mono_allowed (h : Reads allowed q f) (le : ∀ i, allowed i → allowed' i) : Reads allowed' q f := by
  induction h with
  | const a => exact const a
  | askHelper x f _ ih => exact askHelper x f ih
  | askTable i f hi _ ih => exact askTable i f (le i hi) ih

theorem mono (h : Reads allowed p f) (le : p ≤ q) : Reads allowed q f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  clear le
  induction h with
  | const a => exact const a
  | askHelper x f _ ih => exact askHelper x f ih
  | askTable i f hi _ ih => exact askTable i f hi ih

theorem bind {g : α → World → (∀ i, R i) → β} (hf : Reads allowed p f) (hg : ∀ a, Reads allowed q (g a)) :
    Reads allowed (p + q) fun Z t => g (f Z t) Z t := by
  rw [Nat.add_comm]
  induction hf with
  | const a => exact (hg a).mono (Nat.le_add_right ..)
  | askHelper x f _ ih => exact askHelper x (fun r Z t => g (f r Z t) Z t) ih
  | askTable i f hi _ ih => exact askTable i (fun r Z t => g (f r Z t) Z t) hi ih

theorem map (h : Reads allowed q f) (g : α → β) : Reads allowed q fun Z t => g (f Z t) :=
  h.bind (q := 0) (g := fun a _ _ => g a) fun _ => const _

theorem pi {ι : Type} [Fintype ι] {γ : ι → Type} {f : ∀ j, World → (∀ i, R i) → γ j} [∀ j, Nonempty (γ j)]
    (h : ∀ j, Reads allowed q (f j)) : Reads allowed (Fintype.card ι * q) fun Z t j => f j Z t := by
  classical
  suffices ∀ s : Finset ι, Reads allowed (s.card * q) fun Z t => s.piecewise (f · Z t) (Classical.arbitrary _) by
    simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const _
  | insert j s hj ih =>
    simp only [Finset.card_insert_of_notMem hj, Nat.succ_mul, Finset.piecewise_insert]
    exact ih.bind fun v => (h j).map (update v j)

end Reads
end OneWayHelp
