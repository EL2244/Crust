import RangeAvoidance.Checksums.Translates
import RangeAvoidance.Layers.Rules

/-!
# Summing over all translates at once

A sum over a translate has exponentially many terms. As a function of the position it is a convolution, so three
Walsh–Hadamard transforms compute it, each in `h` layers (Lemma 10.2). The paper computes with integers. Any ring in
which 2 is invertible will do, and we use the integers modulo 3.
-/

noncomputable section

namespace RangeAvoidance.Checksum

open Complexity Finset Pointwise

section
variable {h : ℕ}

/-- `(-1) ^ c`, modulo 3. -/
def sign (c : F2) : ZMod 3 := if c = 0 then 1 else 2

/-- The Walsh–Hadamard transform in the first `t` coordinates. -/
def walshUpTo (t : ℕ) (ψ : Str h → ZMod 3) (a : Str h) : ZMod 3 :=
  ∑ b, ψ b * ∏ i : Fin h, if i.val < t then sign (a i * b i) else if a i = b i then 1 else 0

/-- The Walsh–Hadamard transform. -/
def walsh (ψ : Str h → ZMod 3) (a : Str h) : ZMod 3 := ∑ b, ψ b * ∏ i, sign (a i * b i)

/-- The layer that transforms the coordinate `t`. -/
def butterfly (t : ℕ) (a : Str h) (v : Around h (ZMod 3)) : ZMod 3 :=
  if ht : t < h then v (some ⟨t, ht⟩) + sign (a ⟨t, ht⟩) * v none else 0

theorem layer_butterfly (ψ : Str h → ZMod 3) {t : ℕ} (ht : t ≤ h) : layer butterfly ψ t = walshUpTo t ψ := by
  induction t with
  | zero => exact funext fun a => by simp [layer, walshUpTo, Fintype.prod_boole, ← funext_iff]
  | succ t ih =>
    funext a
    have one (x y : F2) : sign (x * y) = (if x + 1 = y then 1 else 0) + sign x * if x = y then 1 else 0 := by
      revert x y; decide
    simp only [layer, ih (by omega), butterfly, dite_eq_left (show t < h from ht), around, neighbour_none, walshUpTo, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    have rest (a' : Str h) (same : ∀ i, i ≠ ⟨t, ht⟩ → a' i = a i) :
        (∏ i ∈ univ.erase (⟨t, ht⟩ : Fin h), if i.val < t then sign (a' i * b i) else if a' i = b i then 1 else 0) =
        ∏ i ∈ univ.erase (⟨t, ht⟩ : Fin h), if i.val < t + 1 then sign (a i * b i) else if a i = b i then 1 else 0 :=
      prod_congr rfl fun i hi => by
        have ne := ne_of_mem_erase hi
        have : i.val ≠ t := Fin.ext_iff.not.1 ne
        simp only [same i ne, show i.val < t + 1 ↔ i.val < t by omega]
    simp only [← mul_prod_erase _ _ (mem_univ (⟨t, ht⟩ : Fin h))]
    rw [rest a fun _ _ => rfl, rest (neighbour a _) fun i ne => by simp [neighbour, ne.symm]]
    simp only [neighbour, lt_irrefl, Nat.lt_succ_self, ite_true, ite_false, one (a ⟨t, ht⟩)]
    ring

theorem walshUpTo_all : walshUpTo h = walsh (h := h) := by
  funext ψ a
  simp [walshUpTo, walsh]

/-- The convolution theorem. The factor `2 ^ h` is its own inverse modulo 3. -/
theorem walsh_mul (ψ φ : Str h → ZMod 3) (a : Str h) :
    2 ^ h * walsh (fun y => walsh ψ y * walsh φ y) a = ∑ b, ψ b * φ (a + b) := by
  have one (x y z : F2) : ∑ c : F2, 2 * (sign (c * y) * sign (c * z) * sign (x * c)) = if x + y = z then 1 else 0 := by
    rw [F2.sum_univ]; revert x y z; decide
  have orthogonal (b s : Str h) : ∑ y : Str h, ∏ i, 2 * (sign (y i * b i) * sign (y i * s i) * sign (a i * y i)) =
      if a + b = s then 1 else 0 := by
    rw [← Fintype.prod_sum fun i c => 2 * (sign (c * b i) * sign (c * s i) * sign (a i * c))]
    simp only [one, Fintype.prod_boole, funext_iff, Pi.add_apply]
    congr
  calc _ = ∑ y : Str h, ∑ b, ∑ s, ψ b * φ s * ∏ i, 2 * (sign (y i * b i) * sign (y i * s i) * sign (a i * y i)) := by
        rw [walsh, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [walsh, walsh, sum_mul_sum]
        simp only [sum_mul, mul_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        exact sum_congr rfl fun b _ => sum_congr rfl fun s _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp only [← mul_sum, orthogonal]
      simp

end

variable {α : Type} {e : α → Tree} {h : α → ℕ}

theorem inLayers_walsh (hh : PTime e h) : InLayers e fun p => walsh (h := h p) :=
  (InLayers.iterate hh (.const _) hh (fun _ => butterfly) (by unfold butterfly sign; ptime)).congr fun p ψ a => by
    rw [layer_butterfly ψ le_rfl, walshUpTo_all]

/-- The sums over all translates of a set can be computed in layers, if membership in the set is easy. -/
theorem inLayers_sum_translate {S : ∀ p, Finset (Str (h p))} (hh : PTime e h)
    (hS : PDec (ext e fun p => Str (h p)) fun x => x.2 ∈ S x.1) :
    InLayers e fun p (ψ : Str (h p) → ZMod 3) a => ∑ b ∈ a +ᵥ S p, ψ b := by
  have member : PDec (ext e fun p => Str (h p) × Around (h p) (ZMod 3)) fun x => x.2.1 ∈ S x.1 :=
    hS.pull (fun x : Σ p, Str (h p) × Around (h p) (ZMod 3) => ⟨x.1, x.2.1⟩) (PTree.self.fst.node PTree.self.snd.fst)
  have indicator := InLayers.of_local hh (.const (ZMod 3)) (fun p a _ => if a ∈ S p then (1 : ZMod 3) else 0)
    (.ite member (.const _) (.const _))
  have W := inLayers_walsh hh
  refine ((((W.pair (indicator.andThen W hh) hh).map (fun _ (x : ZMod 3 × ZMod 3) => x.1 * x.2) (by ptime)).andThen W hh).map
    (fun p (x : ZMod 3) => 2 ^ h p * x) (by ptime)).congr fun p ψ a => ?_
  rw [walsh_mul, sum_translate, ← Equiv.sum_comp (Equiv.addLeft a)]
  simp [add_add_cancel_left]

end RangeAvoidance.Checksum
