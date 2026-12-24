import EarlyWarning.Definitions.Programs
import Shared.Probability.Basic

/-!
# Values as words

Every type that the programs handle is a product of residues, one for each word. A map that only rearranges words and inserts
constants is a *wiring*, and costs nothing.
-/

noncomputable section
namespace EarlyWarning
open Words (Place write)

variable {α β γ ι κ : Type} [Words α] [Words β] [Words γ]

/-- The number `m` can be a modulus of the machine. -/
class IsModulus (m : ℕ) : Prop where
  pos : 0 < m
  le : m ≤ 2 ^ 16

instance : IsModulus (2 ^ 16) := ⟨by norm_num, le_rfl⟩

/-- The values of `α` are exactly the tuples of residues, one for each word. -/
class Residues (α : Type) [Words α] where
  modulus : Place α → Modulus
  read_write : ∀ x : α, Words.read (write x) = x
  write_read : ∀ (w : Place α → ℕ) p, write (Words.read w : α) p = w p % modulus p

export Residues (read_write write_read)
open Residues (modulus)

instance {m : ℕ} [h : IsModulus m] : Residues (ZMod m) where
  modulus _ := ⟨m, h.pos, h.le⟩
  read_write x := have : NeZero m := ⟨h.pos.ne'⟩; ZMod.natCast_zmod_val x
  write_read w _ := ZMod.val_natCast m (w ())

instance {m : ℕ} [NeZero m] [h : IsModulus m] : Residues (Fin m) where
  modulus _ := ⟨m, h.pos, h.le⟩
  read_write x := Fin.ext (Nat.mod_eq_of_lt x.2)
  write_read _ _ := rfl

instance : Residues Bool where
  modulus _ := ⟨2, by norm_num, by norm_num⟩
  read_write := by decide
  write_read w _ := by
    show (decide (w () % 2 = 1)).toNat = w () % 2
    rcases Nat.mod_two_eq_zero_or_one (w ()) with h | h <;> simp [h]

instance [Residues α] [Residues β] : Residues (α × β) where
  modulus := Sum.elim modulus modulus
  read_write x := Prod.ext (read_write x.1) (read_write x.2)
  write_read w := by
    rintro (p | p)
    exacts [write_read (α := α) (w ∘ .inl) p, write_read (α := β) (w ∘ .inr) p]

instance [Fintype ι] [Residues α] : Residues (ι → α) where
  modulus p := modulus p.2
  read_write x := funext fun i => read_write (x i)
  write_read w p := write_read (α := α) (fun j => w (p.1, j)) p.2

instance [Fintype ι] [Fintype κ] [Residues α] : Residues (Matrix ι κ α) := inferInstanceAs (Residues (ι → κ → α))

/-! ## Sizes -/

@[simp] theorem size_zmod (m : ℕ) : size (ZMod m) = 1 := rfl
@[simp] theorem size_fin (m : ℕ) [NeZero m] : size (Fin m) = 1 := rfl
@[simp] theorem size_bool : size Bool = 1 := rfl
@[simp] theorem size_prod : size (α × β) = size α + size β := Fintype.card_sum
@[simp] theorem size_fun [Fintype ι] : size (ι → α) = Fintype.card ι * size α := Fintype.card_prod _ _

@[simp] theorem size_matrix [Fintype ι] [Fintype κ] : size (Matrix ι κ α) = Fintype.card ι * (Fintype.card κ * size α) :=
  (size_fun (ι := ι) (α := κ → α)).trans (by rw [size_fun])

/-! ## Residues -/

section
variable [Residues α]

theorem write_lt_modulus (x : α) (p : Place α) : write x p < modulus p := by
  rw [← read_write x, write_read]
  exact Nat.mod_lt _ (modulus p).2.1

theorem write_lt (x : α) (p : Place α) : write x p < 2 ^ 16 := (write_lt_modulus x p).trans_le (modulus p).2.2

theorem write_injective : Function.Injective (write : α → _) := Function.LeftInverse.injective read_write

/-- A uniform number below `m`. -/
def Modulus.unif (m : Modulus) : Law ℕ := unifOn (Finset.range m) (Finset.nonempty_range_iff.2 m.2.1.ne')

/-- The words of a uniform value are independent and uniform. -/
theorem pi_unif_modulus [Finite α] [Nonempty α] : (Law.pi fun p : Place α => (modulus p).unif) = (unif α).map write := by
  set μ := Law.pi fun p : Place α => (modulus p).unif
  have reduced : ∀ w ∈ μ.support, write (Words.read w : α) = w := fun w hw => funext fun p => by
    have := Law.mem_support_pi.1 hw p
    rw [Modulus.unif, support_unifOn, Finset.mem_range] at this
    rw [write_read, Nat.mod_eq_of_lt this]
  have back : (μ.map (Words.read : _ → α)).map write = μ := Law.map_congr_support μ reduced
  have mass (x : α) : (μ.map Words.read).mass x = ∏ p : Place α, 1 / ((modulus p).1 : ℝ) := by
    rw [← Law.mass_map_of_injective _ write_injective, back, Law.mass_pi]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Modulus.unif, mass_unifOn, ite_eq_left (Finset.mem_range.2 (write_lt_modulus x p)), Finset.card_range]
  rw [← back, Law.eq_unif_of_mass_eq fun a b => (mass a).trans (mass b).symm]

end

/-! ## Wirings -/

/-- Each word of the result is a word of the argument or a constant. The tactic `fun_prop` proves this. -/
@[fun_prop] def IsWiring (f : α → β) : Prop :=
  ∀ p, (∃ i, ∀ x, write (f x) p = write x i) ∨ ∃ c : Fin (2 ^ 16), ∀ x, write (f x) p = c

namespace IsWiring

@[fun_prop] theorem id : IsWiring fun x : α => x := fun p => .inl ⟨p, fun _ => rfl⟩

@[fun_prop] theorem const [Residues β] (c : β) : IsWiring fun _ : α => c := fun p => .inr ⟨⟨_, write_lt c p⟩, fun _ => rfl⟩

@[fun_prop] theorem comp {g : β → γ} {f : α → β} (hg : IsWiring g) (hf : IsWiring f) : IsWiring fun x => g (f x) := fun p => by
  rcases hg p with ⟨i, h⟩ | ⟨c, h⟩
  · simpa only [h] using hf i
  · exact .inr ⟨c, fun x => h _⟩

@[fun_prop] theorem apply [Fintype ι] (i : ι) : IsWiring fun x : ι → α => x i := fun p => .inl ⟨(i, p), fun _ => rfl⟩

@[fun_prop] theorem pi [Fintype ι] {f : α → ι → β} (h : ∀ i, IsWiring fun x => f x i) : IsWiring fun x i => f x i :=
  fun p => h p.1 p.2

@[fun_prop] theorem fst {f : α → β × γ} (h : IsWiring f) : IsWiring fun x => (f x).1 := fun p => h (.inl p)

@[fun_prop] theorem snd {f : α → β × γ} (h : IsWiring f) : IsWiring fun x => (f x).2 := fun p => h (.inr p)

@[fun_prop] theorem prodMk {f : α → β} {g : α → γ} (hf : IsWiring f) (hg : IsWiring g) : IsWiring fun x => (f x, g x) := by
  rintro (p | p)
  exacts [hf p, hg p]

@[fun_prop] theorem ite (c : Prop) [Decidable c] {f g : α → β} (hf : IsWiring f) (hg : IsWiring g) :
    IsWiring fun x => if c then f x else g x := by
  split_ifs
  exacts [hf, hg]

theorem eval [Fintype ι] {f : α → ι → β} (h : IsWiring f) (i : ι) : IsWiring fun x => f x i := (apply i).comp h

@[fun_prop] theorem sumElim [Fintype ι] [Fintype κ] {f : α → ι → β} {g : α → κ → β} (hf : IsWiring f) (hg : IsWiring g) :
    IsWiring fun x => Sum.elim (f x) (g x) := pi fun
  | .inl i => hf.eval i
  | .inr i => hg.eval i

@[fun_prop] theorem update [Fintype ι] [DecidableEq ι] {f : α → ι → β} (i : ι) {g : α → β} (hf : IsWiring f) (hg : IsWiring g) :
    IsWiring fun x => Function.update (f x) i (g x) := pi fun j => by
  simpa only [Function.update_apply] using ite (j = i) hg (hf.eval j)

/-- An entry of a matrix. -/
theorem entry [Fintype ι] [Fintype κ] {f : α → Matrix ι κ β} (h : IsWiring f) (i : ι) (j : κ) : IsWiring fun x => f x i j :=
  fun p => h (i, j, p)

/-- A matrix, entry by entry. -/
theorem matrix [Fintype ι] [Fintype κ] {f : α → Matrix ι κ β} (h : ∀ i j, IsWiring fun x => f x i j) : IsWiring f :=
  fun p => h p.1 p.2.1 p.2.2

/-- The words of the result are operands that do not depend on the state. -/
theorem exists_operands {f : α → β} (h : IsWiring f) (V : Type) :
    ∃ a : Place β → Operand (Place α) V, ∀ x s p, (a p).value (write x) s = write (f x) p := by
  have (p : Place β) : ∃ a : Operand (Place α) V, ∀ x s, a.value (write x) s = write (f x) p := by
    rcases h p with ⟨i, h⟩ | ⟨c, h⟩
    exacts [⟨.input i, fun x _ => (h x).symm⟩, ⟨.const c, fun x _ => (h x).symm⟩]
  choose a ha using this
  exact ⟨a, fun x s p => ha p x s⟩

end IsWiring
end EarlyWarning
