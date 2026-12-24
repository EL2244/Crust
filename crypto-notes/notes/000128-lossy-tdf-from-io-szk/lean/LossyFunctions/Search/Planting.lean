import LossyFunctions.Search.Problems
import LossyFunctions.Sorting.Reduction

/-!
# Planting an instance in a table

The instance is extended to the length of a row and repeated in every row, and the inputs are permuted. The reduction
knows the permutation, so it can carry a collision of the result back to a row, and from there to the instance.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

section
variable {Y Z : Type} {n ℓ v m N a c u : ℕ}

theorem _root_.LossyFunctions.Regular.comp_perm {X : Type} {f : X → Y} {d : ℕ} (h : Regular d f) (π : Equiv.Perm X) :
    Regular d fun x => f (π x) := fun x => (Nat.card_congr (π.subtypeEquiv fun _ => Iff.rfl)).trans (h (π x))

/-! ## Extending a circuit -/

/-- `g` applies `f` to the first bits of its input, copies the others up to position `c`, and ignores the rest. -/
def Extends (g : Str v → Z) (f : Str a → Y) (c : ℕ) : Prop :=
  ∀ w w', g w = g w' ↔ f (fit a w) = f (fit a w') ∧ ∀ j : Fin v, a ≤ j.val → j.val < c → w j = w' j

/-- A collision of the extension gives one of `f`, unless it differs only in the bits that are ignored. -/
theorem Extends.collides {g : Str v → Z} {f : Str a → Y} (h : Extends g f c) {w w' : Str v} (same : g w = g w')
    (differ : fit c w ≠ fit c w') : Collides f (fit a w, fit a w') := by
  obtain ⟨values, copied⟩ := (h w w').1 same
  exact ⟨fun e => differ (fit_eq_iff.2 fun j lt => (lt_or_ge j.val a).elim (fit_eq_iff.1 e j) (copied j · lt)), values⟩

/-! ## Rows -/

/-- The paper's `f̂`, padded to `N` bits: copy the first `ℓ` bits, which name the row, and apply `f` to the rest. -/
def hat (n ℓ N : ℕ) (f : Str v → Str m) (x : Str n) : Str N := fit N (Fin.append (cut ℓ v x).1 (f (cut ℓ v x).2))

theorem hat_eq_iff (room : ℓ + m ≤ N) {f f' : Str v → Str m} {x x' : Str n} :
    hat n ℓ N f x = hat n ℓ N f' x' ↔ (cut ℓ v x).1 = (cut ℓ v x').1 ∧ f (cut ℓ v x).2 = f' (cut ℓ v x').2 :=
  (fit_injective room).eq_iff.trans append_eq_append_iff

/-- A collision of `f̂` is a collision of `f` in one row. -/
theorem Collides.of_hat {f : Str v → Str m} {x : Str n × Str n} (h : Collides (hat n ℓ N f) x) (rows : n = ℓ + v)
    (room : ℓ + m ≤ N) : Collides f ((cut ℓ v x.1).2, (cut ℓ v x.2).2) :=
  let ⟨row, value⟩ := (hat_eq_iff room).1 h.2
  ⟨fun e => h.1 ((cut_bijective rows).1 (Prod.ext row e)), value⟩

theorem hat_injective {f : Str v → Str m} (hf : Injective f) (rows : n = ℓ + v) (room : ℓ + m ≤ N) :
    Injective (hat n ℓ N f) := fun _ _ e =>
  let ⟨row, value⟩ := (hat_eq_iff room).1 e
  (cut_bijective rows).1 (Prod.ext row (hf value))

theorem truncation_eq_iff (cm : c ≤ m) {w w' : Str v} :
    (truncation c w : Str m) = truncation c w' ↔ ∀ j : Fin v, j.val < c → w j = w' j :=
  (fit_injective cm).eq_iff.trans fit_eq_iff

theorem regular_truncation (cv : c ≤ v) (cm : c ≤ m) : Regular (2 ^ (v - c)) (truncation c : Str v → Str m) :=
  (regular_fit cv).congr fun _ _ => (fit_injective cm).eq_iff.symm

/-- A truncation in every row is a truncation. -/
theorem hat_truncation (rows : n = ℓ + v) (cm : c ≤ m) :
    hat n ℓ N (truncation c : Str v → Str m) = truncation (ℓ + c) := by
  subst rows
  funext x
  rw [truncation, ← fit_fit (m := ℓ + m) (.inl (Nat.add_le_add_left cm ℓ))]
  refine congrArg (fit N) (funext (Fin.addCases (fun j => ?_) fun j => ?_))
  · have := j.2
    simp [cut, Complexity.left, fit_apply, Nat.lt_add_right, Fin.castAdd, Fin.castLE, Fin.append, Fin.addCases]
  · rw [Fin.append_right]
    simp [truncation, cut, Complexity.right, fit_apply, Fin.natAdd]

/-- The reduction's answer: the first bits of two positions within their rows. -/
def answer (ℓ v u : ℕ) (x : Str n × Str n) : Str u × Str u := (fit u (cut ℓ v x.1).2, fit u (cut ℓ v x.2).2)

theorem isCollision_answer {f : AnyCircuit} (short : codeLength f ≤ u) {x : Str n × Str n}
    (h : Collides f.run (fit f.1 (cut ℓ v x.1).2, fit f.1 (cut ℓ v x.2).2)) : IsCollision u f (answer ℓ v u x) := by
  simpa only [IsCollision, answer, fit_fit (.inr (arities_le short).1)] using h

end

/-! ## The input permutation -/

variable [Regime] {s t : Scale} {n : Index → ℕ} {K Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Coins (K i)]
  {π : ∀ i, K i → Equiv.Perm (Str (n i))} {A : ∀ i, (Str (n i) → Y i) → Law (Str (n i) × Str (n i))}

/-- The finder `A`, behind a random permutation of the inputs. -/
def onInputs (π : ∀ i, K i → Equiv.Perm (Str (n i))) (A : ∀ i, (Str (n i) → Y i) → Law (Str (n i) × Str (n i)))
    (i : Index) : (Str (n i) → Y i) → Law (Str (n i) × Str (n i)) := disguise (A i) (fun k x => π i k x) fun _ y => y

theorem success_onInputs (i : Index) (g : Str (n i) → Y i) :
    success (onInputs π A i) g = permuteInputs π (fun i => success (A i)) i g :=
  success_disguise _ (fun k => (π i k).injective) (fun _ => injective_id) g

theorem Finder.onInputs [Attackers] [∀ i, Bits (Y i)] (hA : Finder t A) (hπ : IsPermutable s t π) (hY : Short t Y) :
    Finder t (onInputs π A) := hA.disguise (fun i k x => π i k x) (fun _ _ y => y) hπ.forward (by small [hπ.forward])

end LossyFunctions.Search
