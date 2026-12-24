import Common.Dist
/-! # Values written into a uniform string: definitions

A reduction plants values in the answer of a random oracle by overwriting part of it. `Swap` is the reason why the result
is again uniform. -/
noncomputable section
namespace Vrf.Streams
open Common Finset
variable {α β : Type}

/-- Two independent draws. -/
def both (p : PMF α) (p' : PMF β) : PMF (α × β) := p.bind fun a => p'.map (a, ·)
/-- `fill s a` writes `a` into `s`, and `back s a` is what was overwritten. Doing both twice changes nothing. -/
structure Swap (S A : Type) where
  fill : S → A → S
  back : S → A → A
  fill_fill : ∀ s a, fill (fill s a) (back s a) = s
  back_back : ∀ s a, back (fill s a) (back s a) = a
/-- Replaces the entries that pass `p`, in order, by those of the second list, until either list ends. -/
def refill (p : α → Bool) : List α → List α → List α
  | a :: l, v :: vs => if p a then v :: refill p l vs else a :: refill p l (v :: vs)
  | l, _ => l
/-- `n` independent draws from `p`, followed by the sequence `tail`. -/
def iid (p : PMF α) (tail : ℕ → α) : ℕ → PMF (ℕ → α)
  | 0 => pure tail
  | n + 1 => p.bind fun a => (iid p tail n).map fun f i => i.casesOn a f
/-- On independent draws from `p`, the map `r` has the law `law` and reads only the first `w` of them. -/
def Reads (p : PMF α) (w : ℕ) (r : (ℕ → α) → β) (law : PMF β) : Prop :=
  ∀ tail n, (iid p tail (w + n)).map (fun f => (r f, fun i => f (w + i))) = both law (iid p tail n)
/-- The uniform law on -1, 0, 1. -/
def tern : PMF ℤ := interval (-1) 2
/-- The uniform law on ternary vectors with `w` nonzero entries. -/
def weighted (n w : ℕ) : PMF (Fin n → ℤ) := given (each n fun _ => tern) fun v => #{i | v i ≠ 0} = w
end Vrf.Streams
