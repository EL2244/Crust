import RefutingSat.Circuits.Sampling

/-!
# Long outputs, one bit at a time

A small circuit reads only few bits of its input. So to feed it a long string, it is enough that each bit is easy, and the
length of the string never has to be estimated.
-/

noncomputable section
namespace RefutingSat
open Complexity

variable {X Y Z α ι : Type} [Bits X] [Bits Y] [Bits Z] {N d e : ℕ} {f : X → Y}

/-- Each bit of the output of `f` is easy. -/
def Bitwise (N d : ℕ) (f : X → Y) : Prop := ∀ j, Easy N d fun x => bit j (f x)

theorem Easy.bitwise (h : Easy N d f) : Bitwise N d f := fun j => h.map (Bits.bit j)

theorem Cheap.bitwise (h : Cheap N d f) : Bitwise N (d + 1) f := fun j => (Easy.bit (IsProj.id.bit j)).comp h

namespace Bitwise

theorem mono (h : Bitwise N e f) (le : e ≤ d := by omega) : Bitwise N d f := fun j => (h j).mono le

theorem proj (h : IsProj f) : Bitwise N d f := fun j => .bit (h.bit j)

theorem pair {g : X → Z} (hf : Bitwise N d f) (hg : Bitwise N d g) : Bitwise N d fun x => (f x, g x)
  | .inl j => hf j
  | .inr j => hg j

theorem fst {f : X → Y × Z} (h : Bitwise N d f) : Bitwise N d fun x => (f x).1 := fun j => h (.inl j)

theorem snd {f : X → Y × Z} (h : Bitwise N d f) : Bitwise N d fun x => (f x).2 := fun j => h (.inr j)

theorem easy {f : X → F2} (h : Bitwise N d f) : Easy N d f := h ()

theorem pi [Finite ι] {f : X → ι → Y} (h : ∀ i, Bitwise N d fun x => f x i) : Bitwise N d f := fun j => h j.1 j.2

end Bitwise

/-- Case distinction on an easy quantity. -/
theorem Easy.select {which : X → α} {g : α → X → Y} (h : Easy N d which) (hg : ∀ a, Bitwise N d (g a)) :
    Bitwise N (d + 1) fun x => g (which x) x :=
  fun j => h.bind (g := fun a x => Bits.bit j (g a x)) fun a => hg a j

theorem Easy.comp_bitwise {g : Y → α} (hg : Easy N d g) (hf : Bitwise N d f) : Easy N (d + 1) fun x => g (f x) :=
  ⟨(hg.mono d.le_succ).few.imp fun _ hT => ⟨hT.1, fun _ => hT.2 _⟩,
    fun Q => ((hg.decide Q).comp_local fun j => (hf j).hasCirc).mono
      (by nlinarith [sq_le_budget_succ N d, sixteen_le_budget N d])⟩

theorem Sampled.pair {β : Type} {k : X → Law α} {l : X → Law β} (hk : Sampled (Easy N d) k) (hl : Sampled (Easy N d) l) :
    Sampled (Easy N (d + 1)) fun x => (k x).prod (l x) :=
  hk.bind (g := fun x a => (l x).map (a, ·)) fun f hf => hl.map (g := fun x b => (f x, b)) fun _ => hf.pair

end RefutingSat
