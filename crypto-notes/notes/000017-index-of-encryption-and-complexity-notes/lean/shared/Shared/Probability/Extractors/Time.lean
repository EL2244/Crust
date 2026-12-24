import Shared.Probability.Extractors.Trevisan
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# The polynomial hash and Trevisan's extractor take polynomial time

The parameters are in unary, so the time is polynomial in the logarithm of the inverse of the error.
-/

noncomputable section

namespace Complexity

open PolynomialHash WeakDesign

universe u

variable {α : Type u} {e : α → Tree} {t n d m l b ν i T : α → ℕ}

@[ptime] theorem PTime.hashHalf (ht : PTime e t) : PTime e fun a => half (t a) :=
  PTime.powNat (.const 3) (by ptime) <| (show PTime e fun a => 3 * t a + 1 by ptime).pbound.of_le fun a => by
    obtain h | h := (t a).eq_zero_or_pos
    exacts [by simp [h], (half_lt h).le.trans (Nat.le_succ _)]

@[ptime] theorem PTime.hashWidth (ht : PTime e t) : PTime e fun a => width (t a) := by
  unfold width
  ptime

@[ptime] theorem PTime.hashPower (ht : PTime e t) (hi : PTime e i) : PTime e fun a => power (t a) (i a) := by
  unfold power
  ptime

@[ptime] theorem PTime.hashShift {v : ∀ a, Word (t a)} (ht : PTime e t) (hv : PTime e v) :
    PTime e fun a => PolynomialHash.shift (v a) := by
  unfold PolynomialHash.shift
  polytime

@[ptime] theorem PTime.hashMul {v w : ∀ a, Word (t a)} (ht : PTime e t) (hv : PTime e v) (hw : PTime e w) :
    PTime e fun a => PolynomialHash.mul (v a) (w a) := by
  unfold PolynomialHash.mul
  polytime

@[ptime] protected theorem PTime.polynomialHash {key : ∀ a, Word (t a)} {x : ∀ a, Fin (n a) → ZMod 2} (ht : PTime e t)
    (hkey : PTime e key) (hx : PTime e x) : PTime e fun a => polynomialHash (key a) (x a) := by
  have hn := of_listed_fin hx.listed
  unfold polynomialHash
  polytime

/-- The costs are compared in binary. -/
@[ptime] theorem PTime.designBest {D : ∀ a, Fin (m a) → Choice (l a) (b a)} {c : ∀ a, Choice (l a) (b a)}
    (hb : PTime e b) (hD : PTime e D) (hi : PTime e i) (hT : PTime e T) (hc : PTime e c) :
    PTime e fun a => best (D a) (i a) (T a) (c a) := by
  have hm := of_listed_fin hD.listed
  have hl := of_listed_fin hc.listed
  have cost : BTime (ext e fun a => Fin (b a + 1)) fun p =>
      cost (D p.1) (i p.1) (T p.1 + 1) (setRow (c p.1) (T p.1) p.2) := by
    unfold cost setRow
    polytime
  unfold best
  polytime

@[ptime] theorem PTime.designNext {D : ∀ a, Fin (m a) → Choice (l a) (b a)} (hl : PTime e l) (hb : PTime e b)
    (hD : PTime e D) (hi : PTime e i) (hT : PTime e T) : PTime e fun a => nextSet (D a) (i a) (T a) :=
  PTime.recurrence (σ := fun a => nextSet (D a) (i a)) (f := fun a T c => setRow c T (best (D a) (i a) T c))
    (by ptime) (fun _ _ _ => rfl) hT (by unfold nextSet; polytime) (by unfold setRow; polytime)

@[ptime] protected theorem PTime.weakDesign (hm : PTime e m) (hl : PTime e l) (hb : PTime e b) :
    PTime e fun a => weakDesign (m a) (l a) (b a) :=
  PTime.recurrence (σ := fun a => firstSets (m a) (l a) (b a))
    (f := fun a i D j => if j.val = i then nextSet D i (l a) else D j) (by ptime) (fun _ _ _ => rfl) hm
    (by unfold firstSets; polytime) (by polytime)

@[ptime] protected theorem PTime.trevisan {x : ∀ a, Fin (n a) → ZMod 2} {seed : ∀ a, Fin (d a) → ZMod 2}
    (hν : PTime e ν) (hb : PTime e b) (hm : PTime e m) (hx : PTime e x) (hseed : PTime e seed) :
    PTime e fun a => trevisan (ν a) (b a) (m a) (x a) (seed a) := by
  obtain ⟨D, hD, eq⟩ : ∃ D : ∀ a, Fin (m a) → Choice (width (3 * ν a) + width (3 * ν a)) (b a),
      PTime e D ∧ ∀ a, weakDesign (m a) _ (b a) = D a :=
    ⟨_, PTime.weakDesign hm (by ptime) hb, fun _ => rfl⟩
  simp only [trevisan, eq]
  unfold NisanWigderson.generator Trevisan.code
  polytime

end Complexity
