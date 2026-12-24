import RefutingSat.Dense.Locks.FromWalks
import RefutingSat.Circuits.Bitwise

/-! # Small circuits make and open the locks -/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Finset

variable {X I L : Type} [Bits X] [Fintype I] [Fintype L] [DecidableEq L] {n N d t : ℕ}

/-- For fixed coins, a small circuit computes each bit of a lock from the formula. -/
theorem sampled_lock {walk : X → Fin n → Law (Walk (Fin n) I)} (walks : ∀ p, Sampled (Bitwise N d) (walk · p))
    {β : X → Ballot (Fin n) L} (ballot : Easy N d β) (few : Fintype.card L * (2 * t) ≤ N) (b m : F2) :
    Sampled (Bitwise N (d + 5)) fun Φ => lock t (walk Φ) (β Φ) b m := by
  have pad (p guess) : Sampled (Bitwise N (d + 1)) fun Φ => (walk Φ p).map (Walk.pad guess) :=
    (walks p).map (g := fun _ => Walk.pad guess) fun _ h =>
      .pair h.fst.mono (h.snd.fst.easy.map₂ h.snd.snd.easy fun ℓ σ => guess.elim 0 (ℓ + · * σ)).bitwise
  have sum (var : L → Fin n) (guess) : Sampled (Bitwise N (d + 4)) fun Φ => padFor t (walk Φ) var guess :=
    (Sampled.pi fun k : L × Fin (2 * t) => pad (var k.1) (guess k.1)).map
      (g := fun _ c => (fun k => (c k).1, ∑ k, (c k).2)) fun _ h =>
        .pair (.pi fun k => (h k).fst.mono) (Easy.sum (by simpa using few) fun k _ => (h k).snd.easy).bitwise
  refine Sampled.select (P := Bitwise N (d + 4)) (k := fun β Φ => lock t (walk Φ) β b m) (fun β => ?_) β
    fun _ => ballot.mono.select
  exact (Sampled.pi fun guess => Sampled.pi fun _ : Fin (32 * t) => (sum β.1 guess).map (Q := Bitwise N (d + 4))
    (g := fun _ c => (c.1, c.2 + truth (Implies β.2 b guess) * m))
    fun _ h => .pair h.fst (h.snd.easy.map (· + _)).bitwise).mono fun _ h => .pi fun guess => .pi (h guess)

/-- A small circuit opens it, given an assignment. -/
theorem easy_unlock (few_walks : Fintype.card L * (2 * t) ≤ N) (few_copies : 32 * t ≤ N) (few_variables : n ≤ N)
    (few_slots : Fintype.card (I ⊕ I) ≤ N) (few_guesses : Fintype.card (L → Option F2) ≤ N) :
    Easy N 14 (unlock : Locked (Fin n) I L t × Str n → F2) := by
  have copy (guess r) : IsProj fun p : Locked (Fin n) I L t × Str n => p.1 guess r :=
    (IsProj.apply r).comp ((IsProj.apply guess).comp IsProj.id.fst)
  have ends (guess r k o) : Easy N 4 fun p : Locked (Fin n) I L t × Str n => readEnds p.2 o ((p.1 guess r).1 k) := by
    cases o with
    | none => exact .const 0
    | some _ =>
      refine Easy.sum few_slots fun i _ => ?_
      exact (Easy.fin ((IsProj.apply i).comp ((IsProj.apply k).comp (copy guess r).fst)) few_variables).bind
        (g := fun a p => p.2 a) fun a => .bit ((IsProj.apply a).comp IsProj.id.snd)
  refine (Easy.exists few_guesses fun guess => ?_).map truth
  refine (Easy.card (by simpa using few_copies) fun r _ => ?_).map (24 * t ≤ ·)
  exact (Easy.bit (copy guess r).snd).map₂
    (Easy.sum (s := univ) (by simpa using few_walks) fun k _ => ends guess r k (guess k.1)) (· + · = 1)

end RefutingSat.Dense
