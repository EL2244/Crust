import Shared.Probability.Triangular
import VariableDensity.Reduction.Tables.Row

/-!
# The tables of the right guesses are uniform (Section 4.7)

This needs no assumption, and it would hold if the masks hid nothing. Each node has one entry for the right guess, and that
entry contains the pad of the node. Apart from it, the entry contains only pads of later nodes.
-/

noncomputable section
namespace VariableDensity.Program
open Complexity Cryptography Finset

variable {Time State Block Guess Locks : Type} [Fintype Time] [Fintype State] [Bits Locks] {w l : ℕ}
  (P : Program Time State Block Guess Locks w l) (κ : Keys Time Guess w l) (locks : Locks)

/-- For fixed inputs `x` and noise `e`, the pads make the entries of the right guesses jointly uniform. -/
theorem right_entries_uniform (r : Block → Guess) (x : State → Strings w l) (e : Node Time State l → F2) :
    (law fun (pad : Node Time State l → F2) v => P.entry κ locks x pad v (r (P.block v.time)) + e v) = unif _ := by
  obtain ⟨rank, forward⟩ := P.acyclic
  simp only [entry, unmasked, add_assoc]
  refine law_triangular_add (K := fun _ : Node Time State l => F2) (fun v => univ.sup rank - rank v)
    fun v pad pad' later => congrArg (· + _) (sum_congr rfl fun q _ => ?_)
  match arrival : P.step κ (P.read v (r (P.block v.time)) locks) v (r (P.block v.time)) q with
  | (_, some _) => rfl
  | (v', none) =>
    simp only [contribution]
    split_ifs with cut
    exacts [rfl, later v' (Nat.sub_lt_sub_left ((forward _ _ _ _ _ _ arrival cut).trans_le (le_sup (mem_univ v')))
      (forward _ _ _ _ _ _ arrival cut))]

variable [Fintype Guess]

/-- If no table is kept, then the row and its label are uniform. -/
theorem row_keeping_none (χ : Law F2) : P.row (P.keeping (fun _ _ => False) χ) κ locks = unif _ :=
  calc _ = (unif (State → Strings w l)).bind fun _ => (unif (Node Time State l → F2)).bind fun pad =>
          law fun a : Node Time State l × Guess → F2 => (a, pad P.start) := by
        simp only [row, keeping, ite_false, ← unif_pi]
        exact Law.bind_congr _ fun x => Law.bind_congr _ fun pad =>
          law_comp (law_add_left fun i : Node Time State l × Guess => P.entry κ locks x pad i.1 i.2) (·, pad P.start)
    _ = (law fun pad : Node Time State l → F2 => pad P.start).bind fun τ =>
          law fun a : Node Time State l × Guess → F2 => (a, τ) := Law.bind_const _ _
    _ = _ := by rw [law_apply (K := fun _ => F2)]; exact (law_prod' id).symm

variable {P κ locks}

/-- **If only the tables of the right guesses are kept, then a row is exactly a sample of LPN.** Its secret lies on the true
paths, and its noise is that of their masks. -/
theorem ClosesUp.row_keeping_right {r : Block → Guess} {secret : Finset (Node Time State l)}
    (h : P.ClosesUp κ locks r secret) (χ : Law F2) : P.row (P.keeping (fun B y => y = r B) χ) κ locks =
      sample (fun a => ∑ v ∈ secret, a (v, r (P.block v.time))) (noiseSum χ #secret) := by
  classical
  -- A row is put together from its entries `a` for the right guesses, and its other entries `z`.
  let join (a : Node Time State l → F2) (z : Node Time State l × Guess → F2) (i : Node Time State l × Guess) : F2 :=
    if i.2 = r (P.block i.1.time) then a i.1 else z i
  have split (χ : Law F2) : (Law.pi fun i : Node Time State l × Guess => P.keeping (fun B y => y = r B) χ (i.1.key i.2)) =
      (χ.iid _).bind fun e => law (join e) := by
    simp only [law, unif_pi]
    exact pi_ite (fun i : Node Time State l × Guess => i.2 = r (P.block i.1.time)) Prod.fst
      (fun v => (v, r (P.block v.time))) (fun _ => rfl) (fun i right => Prod.ext rfl right.symm) χ fun _ => unif F2
  -- The label is the sum of the secret's entries and of their noise `e`, and the other entries stay uniform.
  let lpn (e a : Node Time State l → F2) := law fun z => (join a z, ∑ v ∈ secret, a v + ∑ v ∈ secret, e v)
  have cancel (x pad e) : (law fun z => (fun i => P.entry κ locks x pad i.1 i.2 + join e z i, pad P.start)) =
      lpn e fun v => P.entry κ locks x pad v (r (P.block v.time)) + e v := by
    refine Eq.trans (law_congr fun z => Prod.ext (funext fun i => ?_) ?_)
      (law_comp (law_add_left fun i : Node Time State l × Guess => P.entry κ locks x pad i.1 i.2) _)
    · simp only [join]
      split_ifs with right
      exacts [by rw [right], rfl]
    · simp only [sum_add_distrib, h.sum_entries, CharTwo.add_cancel_right]
  -- The pads make the entries `a` uniform, whatever the inputs and the noise are.
  calc _ = (unif (State → Strings w l)).bind fun x => (χ.iid _).bind fun e =>
          (law fun (pad : Node Time State l → F2) v => P.entry κ locks x pad v (r (P.block v.time)) + e v).bind (lpn e) := by
        simp only [row, split, Law.bind_map, law_map, cancel, law_bind]
        exact Law.bind_congr _ fun x => Law.bind_comm _ _ _
    _ = (χ.iid _).bind fun e => (unif _).bind (lpn e) := by simp only [right_entries_uniform, Law.bind_const]
    _ = _ := by
      have uniform : unif (Node Time State l × Guess → F2) = (unif _).bind fun a => law (join a) := by
        simpa only [keeping, ite_self, ← unif_pi] using split (unif F2)
      rw [sample, ← iid_map_sum]
      refine Eq.trans ?_ ((χ.iid (Node Time State l)).bind_comm (unif (Node Time State l × Guess → F2)) fun e a =>
        .pure (a, ∑ v ∈ secret, a (v, r (P.block v.time)) + ∑ v ∈ secret, e v))
      rw [uniform]
      simp only [Law.bind_bind, law_bind, join, ite_true, lpn]
      rfl

end VariableDensity.Program
