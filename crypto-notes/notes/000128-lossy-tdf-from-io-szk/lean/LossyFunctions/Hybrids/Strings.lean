import LossyFunctions.Hybrids.Small
import LossyFunctions.Background

/-!
# Small circuits for strings and tuples
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] {s : Scale} {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] {m n : Index → ℕ}

namespace Small

@[small_rule] theorem fit {f : ∀ i, X i → Str (n i)} (hm : Poly s m) (hf : Small s f) :
    Small s fun i x => LossyFunctions.fit (m i) (f i x) :=
  hf.wires (fun i y => LossyFunctions.fit (m i) y) (fun _ => isProj_resize) (.tuple hm .const)

@[small_rule] theorem append {f : ∀ i, X i → Str (m i)} {g : ∀ i, X i → Str (n i)} (hf : Small s f) (hg : Small s g) :
    Small s fun i x => Fin.append (f i x) (g i x) :=
  (hf.pair hg).wires (fun _ y => Fin.append y.1 y.2) (fun _ => .append (.fst .id) (.snd .id))
    (.tuple (hf.cod.length.add hg.cod.length) .const)

@[small_rule] theorem left {f : ∀ i, X i → Str (m i + n i)} (hf : Small s f) : Small s fun i x => Complexity.left (f i x) :=
  hf.wires (fun _ y => Complexity.left y) (fun _ => isProj_left) (.tuple (hf.cod.length.of_le (by simp)) .const)

@[small_rule] theorem right {f : ∀ i, X i → Str (m i + n i)} (hf : Small s f) : Small s fun i x => Complexity.right (f i x) :=
  hf.wires (fun _ y => Complexity.right y) (fun _ => isProj_right) (.tuple (hf.cod.length.of_le (by simp)) .const)

@[small_rule] theorem tail {f : ∀ i, X i → Str (m i + 1)} (hf : Small s f) : Small s fun i x => (Fin.tail (f i x) : Str (m i)) :=
  hf.wires (Z := fun i => Str (m i)) (fun _ y => Fin.tail y) (fun _ => .tail .id) (.tuple (hf.cod.length.of_le (by simp)) .const)

@[small_rule] theorem cons {b : ∀ i, X i → F2} {f : ∀ i, X i → Str (m i)} (hb : Small s b) (hf : Small s f) :
    Small s fun i x => (Fin.cons (b i x) (f i x) : Str (m i + 1)) :=
  (hb.pair hf).wires (Z := fun i => Str (m i + 1)) (fun _ y => Fin.cons y.1 y.2) (fun _ => .cons (.fst .id) (.snd .id))
    (.tuple (hf.cod.length.add (.const 1)) .const)

@[small_rule] theorem add [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)] {f g : ∀ i, X i → Y i} (hf : Small s f)
    (hg : Small s g) : Small s fun i x => f i x + g i x := by
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro hf.circuit hg.circuit
  exact ⟨hf.dom, hf.cod, _, (pa.add pb).add hf.cod.poly, (ha.and hb).mono fun _ h => h.1.add h.2⟩

@[small_rule] theorem smul {f : ∀ i, X i → F2} {g : ∀ i, X i → Str (m i)} (hf : Small s f) (hg : Small s g) :
    Small s fun i x => f i x • g i x := by
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro hf.circuit hg.circuit
  exact ⟨hf.dom, hg.cod, _, (pa.add pb).add hg.cod.poly, (ha.and hb).mono fun _ h => h.1.smul h.2⟩

/-- A tuple is computed entry by entry. -/
@[small_rule] theorem tuple {f : ∀ i, X i → Fin (m i) → Y i} (hm : Poly s m) (hf : Small₂ s f) :
    Small s fun i x j => f i x j := by
  obtain ⟨a, pa, ha⟩ := hf.circuit
  exact ⟨hf.dom.left, .tuple hm hf.cod, _, hm.mul pa, ha.mono fun i h =>
    (HasCirc.pi_const fun j => h.comp_proj (f := fun x => (x, j)) (.prodMk .id (.const j))).mono (by simp)⟩

/-- An entry of a tuple is selected. -/
theorem entry {f : ∀ i, X i → Fin (m i) → Y i} {j : ∀ i, X i → Fin (m i)} (hm : Poly s m) (hf : Small s f)
    (hj : Small s j) (hY : Short s Y) : Small s fun i x => f i x (j i x) := by
  obtain ⟨⟨a, pa, ha⟩, b, pb, hb⟩ := And.intro hf.circuit hj.circuit
  exact ⟨hf.dom, hY, _, (pa.add pb).add (hm.mul (hj.cod.poly.add ((Poly.const 2).mul hY.poly))), (ha.and hb).mono fun _ h =>
    (h.1.lookup h.2).mono (by simp)⟩

@[small_rule] theorem all {p : ∀ i, X i → Fin (m i) → Prop} (hm : Poly s m) (hp : Small₂ s p) :
    Small s fun i x => ∀ j, p i x j :=
  ((tuple hm hp).eq (const (fun _ _ => True) hp.dom.left (.tuple hm .const))).congr fun i x => by simp [funext_iff]

@[small_rule] theorem any {p : ∀ i, X i → Fin (m i) → Prop} (hm : Poly s m) (hp : Small₂ s p) :
    Small s fun i x => ∃ j, p i x j := (all (p := fun i x j => ¬ p i x j) hm (Small.not hp)).not.congr fun i x => by simp

@[small_rule] theorem sum [∀ i, AddCommGroup (Y i)] [∀ i, LinearBits (Y i)] {f : ∀ i, X i → Fin (m i) → Y i} (hm : Poly s m)
    (hf : Small₂ s f) : Small s fun i x => ∑ j, f i x j := by
  obtain ⟨a, pa, ha⟩ := hf.circuit
  exact ⟨hf.dom.left, hf.cod, _, hm.mul (pa.add hf.cod.poly), ha.mono fun i h =>
    (HasCirc.sum Finset.univ fun j _ => h.comp_proj (f := fun x => (x, j)) (.prodMk .id (.const j))).mono (by simp)⟩

end Small

end LossyFunctions
