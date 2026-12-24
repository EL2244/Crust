import OneUnknown.Definitions.Reductions
import Shared.Probability.Basic

/-!
# Building programs

Rules that follow the syntax of a Lean term. The tactic `program` applies them.
-/

noncomputable section
namespace OneUnknown
open Fintype (card)

variable {q k c k' c' : ℕ} {X Y α β γ ι κ : Type} [Data X] [Data Y] [Data α] [Data β] [Data γ]

/-- The randomized map `f` takes `c` steps, and no calls. -/
structure Runs (q : ℕ) (f : α → Law β) (c : ℕ) : Prop where
  program {X Y : Type} [Data X] [Data Y] : Program q (fun (_ : Solver X Y) x => f x) 0 c

/-- The function `f` takes `c` steps. -/
structure Computes (q : ℕ) (f : α → β) (c : ℕ) : Prop where
  runs : Runs q (fun x => .pure (f x)) c

/-- A draw from `μ` takes `c` steps. -/
structure Draws (q : ℕ) (μ : Law β) (c : ℕ) : Prop where
  runs {α : Type} [Data α] : Runs q (fun _ : α => μ) c

/-! ## Programs with calls -/

namespace Program

theorem congr {V W : Solver X Y → α → Law β} (h : Program q V k c) (e : ∀ D x, V D x = W D x) : Program q W k c :=
  (funext₂ e : V = W) ▸ h

theorem bind {V : Solver X Y → α → Law β} {W : Solver X Y → α → β → Law γ} (hV : Program q V k c)
    (hW : Program q (fun D (x : α × β) => W D x.1 x.2) k' c') :
    Program q (fun D x => (V D x).bind (W D x)) (k + k') (c + c') :=
  ((input.pair hV).andThen hW).mono (by omega) (by omega)

theorem comp {W : Solver X Y → β → Law γ} (f : α → β) (hW : Program q W k c) (hf : Computes q f c') :
    Program q (fun D x => W D (f x)) k (c' + c) :=
  (hf.runs.program.andThen hW).mono (by omega) le_rfl

theorem ask {f : α → X} (hf : Computes q f c) : Program q (fun (D : Solver X Y) x => D (f x)) 1 c :=
  call.comp f hf

/-- Each call of one program may be answered by running another. -/
theorem substitute {X' Y' : Type} [Data X'] [Data Y'] {V : Solver X' Y' → α → Law β} {W : Solver X Y → Solver X' Y'}
    (hV : Program q V k c) (hW : Program q W k' c') : Program q (fun D => V (W D)) (k * k') (c + k * c') := by
  induction hV with
  | call => simpa using hW
  | operation h => simpa using operation h
  | flip μ => simpa using flip μ
  | draw μ h => simpa using draw μ h
  | input => simpa using input
  | fst => simpa using fst
  | snd => simpa using snd
  | entry i => simpa using entry i
  | andThen _ _ first second => exact (first.andThen second).mono (le_of_eq (by ring)) (le_of_eq (by ring))
  | pair _ _ first second => exact (first.pair second).mono (le_of_eq (by ring)) (le_of_eq (by ring))
  | array _ each => exact (array each).mono (le_of_eq (by ring)) (le_of_eq (by ring))
  | mono _ calls steps h => exact h.mono (by gcongr) (by gcongr)

end Program

/-! ## Programs without calls -/

theorem Runs.mono {f : α → Law β} (h : Runs q f c) (le : c ≤ c') : Runs q f c' := ⟨h.program.mono le_rfl le⟩

theorem Runs.congr {f g : α → Law β} (h : Runs q f c) (e : ∀ x, f x = g x) : Runs q g c := (funext e : f = g) ▸ h

theorem Runs.bind {f : α → Law β} {g : α → β → Law γ} (hf : Runs q f c) (hg : Runs q (fun x : α × β => g x.1 x.2) c') :
    Runs q (fun x => (f x).bind (g x)) (c + c') :=
  ⟨hf.program.bind (W := fun _ => g) hg.program⟩

theorem Runs.comp {g : β → Law γ} (f : α → β) (hg : Runs q g c) (hf : Computes q f c') :
    Runs q (fun x => g (f x)) (c' + c) :=
  ⟨hg.program.comp f hf⟩

theorem Runs.pi [Fintype ι] {f : α → ι → Law β} (h : ∀ i, Runs q (fun x => f x i) c) :
    Runs q (fun x => .pi (f x)) (card ι * c) :=
  ⟨Program.array (a := 0) fun i => (h i).program⟩

theorem Draws.mono {μ : Law β} (h : Draws q μ c) (le : c ≤ c') : Draws q μ c' := ⟨h.runs.mono le⟩

theorem Draws.pi [Fintype ι] {μ : ι → Law β} (h : ∀ i, Draws q (μ i) c) : Draws q (.pi μ) (card ι * c) :=
  ⟨.pi fun i => (h i).runs⟩

namespace Computes

theorem mono {f : α → β} (h : Computes q f c) (le : c ≤ c') : Computes q f c' := ⟨h.runs.mono le⟩

theorem congr {f g : α → β} (h : Computes q f c) (e : ∀ x, f x = g x) : Computes q g c := (funext e : f = g) ▸ h

theorem operation {f : α → β} (h : Operation q f) : Computes q f 1 := ⟨⟨.operation h⟩⟩

theorem input : Computes q (fun x : α => x) 0 := ⟨⟨.input⟩⟩

theorem comp {g : β → γ} (f : α → β) (hg : Computes q g c) (hf : Computes q f c') :
    Computes q (fun x => g (f x)) (c' + c) :=
  ⟨hg.runs.comp f hf⟩

theorem pair {f : α → β} {g : α → γ} (hf : Computes q f c) (hg : Computes q g c') :
    Computes q (fun x => (f x, g x)) (c + c') :=
  ⟨⟨hf.runs.program.pair hg.runs.program⟩⟩

theorem fst {f : α → β × γ} (h : Computes q f c) : Computes q (fun x => (f x).1) c := comp (c := 0) f ⟨⟨.fst⟩⟩ h

theorem snd {f : α → β × γ} (h : Computes q f c) : Computes q (fun x => (f x).2) c := comp (c := 0) f ⟨⟨.snd⟩⟩ h

theorem entry [Finite ι] (f : α → ι → β) (i : ι) (h : Computes q f c) : Computes q (fun x => f x i) c :=
  comp (c := 0) (g := fun y : ι → β => y i) f ⟨⟨.entry i⟩⟩ h

theorem row [Finite ι] [Finite κ] (f : α → Matrix ι κ β) (i : ι) (h : Computes q f c) : Computes q (fun x => f x i) c :=
  entry f i h

theorem array [Fintype ι] {f : α → ι → β} (h : ∀ i, Computes q (fun x => f x i) c) :
    Computes q (fun x i => f x i) (card ι * c) :=
  ⟨(Runs.pi (f := fun x i => .pure (f x i)) fun i => (h i).runs).congr fun _ => Law.pi_pure _⟩

/-- A value that is used many times is computed once. -/
theorem share (f : α → β) (g : α → β → γ) (hf : Computes q f c) (hg : Computes q (fun x : α × β => g x.1 x.2) c') :
    Computes q (fun x => g x (f x)) (c + c') :=
  ⟨hf.runs.bind (g := fun x y => .pure (g x y)) hg.runs⟩

end Computes

/-! ## Data of a known size -/

/-- The rules find the bound `r ≤ q` on a modulus as a `Fact`. -/
scoped instance : Fact (q ≤ q) := ⟨le_rfl⟩

theorem fact_le_of_eq_mul {p : ℕ} [NeZero k] (h : q = k * p) : Fact (p ≤ q) :=
  ⟨h ▸ Nat.le_mul_of_pos_left p (NeZero.pos k)⟩

/-- A value of the type `α` consists of `c` residues, each with a modulus of at most `q`. -/
class Residues (q : ℕ) (α : Type) [Data α] (c : outParam ℕ) : Prop where
  const (y : α) : Draws q (.pure y) c
  uniform [Finite α] [Nonempty α] : Draws q (unif α) c
  select : Computes q (fun x : Bool × α × α => if x.1 then x.2.1 else x.2.2) c

theorem Draws.residue {r : ℕ} [NeZero r] [Fact (r ≤ q)] (μ : Law (ZMod r)) : Draws q μ 1 := ⟨⟨.draw μ Fact.out⟩⟩

instance {r : ℕ} [NeZero r] [Fact (r ≤ q)] : Residues q (ZMod r) 1 where
  const _ := .residue _
  uniform := .residue _
  select := .operation (.select Fact.out)

instance Residues.array [Fintype ι] [Finite α] [Nonempty α] [h : Residues q α c] : Residues q (ι → α) (card ι * c) where
  const y := Law.pi_pure y ▸ .pi fun i => h.const (y i)
  uniform := unif_fun ι α ▸ .pi fun _ => h.uniform
  select := by
    refine (Computes.array fun i => h.select.comp (fun x : Bool × (ι → α) × (ι → α) => (x.1, x.2.1 i, x.2.2 i))
      (.pair Computes.input.fst
        (.pair (.entry _ i Computes.input.snd.fst) (.entry _ i Computes.input.snd.snd)))).congr ?_ |>.mono (by simp)
    rintro ⟨_ | _, _⟩ <;> rfl

instance [Fintype ι] [Fintype κ] [Finite α] [Nonempty α] [Residues q α c] :
    Residues q (Matrix ι κ α) (card ι * (card κ * c)) :=
  Residues.array (ι := ι) (α := κ → α)

instance [Finite α] [Nonempty α] [Finite β] [Nonempty β] [h : Residues q α c] [h' : Residues q β c'] :
    Residues q (α × β) (c + c') where
  const y := ⟨⟨(h.const y.1).runs.program.pair (h'.const y.2).runs.program⟩⟩
  uniform := unif_prod_unif (Ξ := α) (Ω := β) ▸ ⟨⟨h.uniform.runs.program.pair h'.uniform.runs.program⟩⟩
  select := by
    have x := Computes.input (q := q) (α := Bool × (α × β) × (α × β))
    refine ((h.select.comp _ (x.fst.pair (x.snd.fst.fst.pair x.snd.snd.fst))).pair
      (h'.select.comp _ (x.fst.pair (x.snd.fst.snd.pair x.snd.snd.snd)))).congr ?_ |>.mono (by simp)
    rintro ⟨_ | _, _⟩ <;> rfl

theorem Runs.bit (μ : Law Bool) : Runs q (fun _ : α => μ) 1 := ⟨.flip μ⟩

theorem Runs.residue {r : ℕ} [NeZero r] [Fact (r ≤ q)] (μ : Law (ZMod r)) : Runs q (fun _ : α => μ) 1 :=
  (Draws.residue μ).runs

theorem Runs.uniform [Finite β] [Nonempty β] [h : Residues q β c] : Runs q (fun _ : α => unif β) c := h.uniform.runs

theorem Computes.const [h : Residues q β c] (y : β) : Computes q (fun _ : α => y) c := ⟨(h.const y).runs⟩

theorem Computes.constBit (b : Bool) : Computes q (fun _ : α => b) 1 := ⟨.bit _⟩

end OneUnknown
