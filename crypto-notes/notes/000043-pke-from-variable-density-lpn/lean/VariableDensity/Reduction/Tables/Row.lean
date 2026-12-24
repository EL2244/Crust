import VariableDensity.Reduction.Program
import VariableDensity.Reduction.Samples

/-!
# One row (Section 4.6)

A row has an entry for each node `v` and guess `y`. The entry is the sum of the pad of `v`, a mask, and the contribution of
every path that it sends into the next step. If the true paths close up, then everything cancels along them except the noise
of the masks and the pad of the node `o`. That pad is the label of the row.

The paper adds the label to the entries of `o` and discards the other loops by its (Projection). Here a path that arrives at
the cut simply contributes no pad, which has the same effect. Also, nodes share their input whenever they have the same
state, even at different times. Thus each key is applied to each input exactly once.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset

variable {Time State Block Guess Locks : Type} [Bits Locks] {w l : ℕ}

/-- Each term of a mask needs only one string of the key. -/
theorem F_eq_sum_terms (k x : Strings w l) : F k x = ∑ p, if stringAt x p = stringAt k p then 1 else 0 := by
  simp only [F, stringAt, Fintype.sum_prod_type, fun i : Fin l => (resize_injective i.isLt).eq_iff]

/-- The entries of a row, and its label. -/
abbrev Row (Time State Guess : Type) (l : ℕ) : Type := (Node Time State l × Guess → F2) × F2

namespace Program
variable (P : Program Time State Block Guess Locks w l)

section
variable (κ : Keys Time Guess w l) (locks : Locks) (x : State → Strings w l) (pad : Node Time State l → F2)

open Classical in
/-- A path contributes the pad of the node at which it arrives, or one term of that node's mask. This is the paper's `g`. -/
def contribution : Node Time State l × Name w l → F2
  | (v, none) => if P.cut v then 0 else pad v
  | (v, some p) => if stringAt (x v.state) p = v.index then 1 else 0

/-- An entry without its mask. -/
def unmasked (v : Node Time State l) (y : Guess) : F2 :=
  pad v + ∑ q, P.contribution x pad (P.step κ (P.read v y locks) v y q)

/-- An entry without the noise of its mask. -/
def entry (v : Node Time State l) (y : Guess) : F2 := P.unmasked κ locks x pad v y + F (κ (v.key y)) (x v.state)

/-- Together, the paths that carry the key `k` to a node contribute its pad and its mask. -/
theorem sum_contribution_carry (k : Strings w l) (v : Node Time State l) :
    ∑ q, P.contribution x pad ({ v with index := carry k v.index q }, q) =
      P.contribution x pad (v, none) + F k (x v.state) := by
  rw [Fintype.sum_option, F_eq_sum_terms]
  rfl

variable {P κ locks} in
/-- **The entries of the secret add up to the label,** apart from the noise. -/
theorem ClosesUp.sum_entries {r : Block → Guess} {secret : Finset (Node Time State l)} (h : P.ClosesUp κ locks r secret) :
    ∑ v ∈ secret, P.entry κ locks x pad v (r (P.block v.time)) = pad P.start := by
  obtain ⟨start_mem, start_cut⟩ := (h.crosses_once P.start).2 rfl
  calc _ = ∑ v ∈ secret, (pad v + P.contribution x pad (v, none)) := by
        simp only [entry, unmasked, sum_add_distrib, h.cancel, sum_contribution_carry]
        rw [← add_assoc, CharTwo.add_cancel_right]
    _ = pad P.start + P.contribution x pad (P.start, none) := sum_eq_single_of_mem _ start_mem fun v mem other => by
        rw [contribution, ite_eq_right fun cut => other ((h.crosses_once v).1 ⟨mem, cut⟩), CharTwo.add_self_eq_zero]
    _ = _ := by rw [contribution, ite_eq_left start_cut, add_zero]

end

variable [Fintype Time] [Fintype State] [Fintype Guess]

/-- One row, with new inputs, pads and noise. The masks under the key `κ a` draw their noise from `noise a`. In the reduction
this is the same law for all keys. The proof replaces a mask by a fresh uniform bit by making its noise uniform. -/
def row (noise : Time × Guess × Str l → Law F2) (κ : Keys Time Guess w l) (locks : Locks) : Law (Row Time State Guess l) :=
  (unif (State → Strings w l)).bind fun x => (unif (Node Time State l → F2)).bind fun pad =>
    (Law.pi fun i : Node Time State l × Guess => noise (i.1.key i.2)).map fun e =>
      (fun i => P.entry κ locks x pad i.1 i.2 + e i, pad P.start)

/-- The output of the reduction: it draws the keys, locks some of them, and draws many rows with the same keys and locks. -/
def rows (ι : Type) [Finite ι] (lock : Keys Time Guess w l → Law Locks) (noise : Time × Guess × Str l → Law F2) :
    Law (ι → Row Time State Guess l) :=
  (unif _).bind fun κ => (lock κ).bind fun locks => (P.row noise κ locks).iid ι

open Classical in
/-- The noise that keeps the tables of some guesses as they are, and overwrites all other tables with coin flips. -/
def keeping (kept : Block → Guess → Prop) (χ : Law F2) : Time × Guess × Str l → Law F2 :=
  fun (t, y, _) => if kept (P.block t) y then χ else unif F2

/-- An entry depends on the locks through one bit only, so indistinguishable locks give indistinguishable rows. -/
theorem rows_indist_of_locks {ι : Type} [Finite ι] {lock lock' : Keys Time Guess w l → Law Locks} {S : ℕ} {ε : ℝ}
    (h : ∀ κ, lock κ ≈[S, ε] lock' κ) (noise : Time × Guess × Str l → Law F2) :
    P.rows ι lock noise ≈[S, ε] P.rows ι lock' noise := by
  refine .bind _ fun κ => ?_
  let coins := (unif (State → Strings w l)).prod <| (unif (Node Time State l → F2)).prod <|
    Law.pi fun i : Node Time State l × Guess => noise (i.1.key i.2)
  have fixed (μ : Law Locks) : (μ.bind fun locks => (P.row noise κ locks).iid ι) = (coins.iid ι).bind fun ω =>
      μ.map fun locks j => (fun i => P.entry κ locks (ω j).1 (ω j).2.1 i.1 i.2 + (ω j).2.2 i, (ω j).2.1 P.start) :=
    (μ.bind_congr fun locks => Law.pi_map (fun _ : ι => coins) fun _ ω =>
      (fun i => P.entry κ locks ω.1 ω.2.1 i.1 i.2 + ω.2.2 i, ω.2.1 P.start)).trans (μ.bind_comm (coins.iid ι) _)
  rw [fixed, fixed]
  refine .bind _ fun ω => (h κ).map_shift (.pi fun j => .prodMk (.pi fun i => ?_) (.const _))
  exact (IsShift.of_F2 fun b => (ω j).2.1 i.1 + ∑ q, P.contribution (ω j).1 (ω j).2.1 (P.step κ b i.1 i.2 q) +
    F (κ (i.1.key i.2)) ((ω j).1 i.1.state) + (ω j).2.2 i).comp (P.read_isProj i.1 i.2).isShift

end Program
end VariableDensity
