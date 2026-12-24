import Superlinear.Routing.Sparse
import Superlinear.Levels.Cells
import Superlinear.Levels.SignedMeasure

/-! # Moving the masks (Lemma 18.7, Step 1)

A mask is needed both where its item starts and where it arrives, and it is as long as a word. But all except a few
masks come from short seeds. So the oracle moves only the seeds, and the masks are generated again on arrival. The few
exceptional masks go by sparse mail (Lemma 17.6). This is the saving on which the whole recursion rests. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {ι A U : Type} [Fintype ι] [Fintype A] [Fintype U] {v : ℕ}

/-! ## Mail within cells -/

section Mail
/- A position is named by its array, its cell within the array and its index within the cell. -/
variable {B : Type} [Fintype B] (name : U × B × A ≃ ι) (α : ι → A) (sends asks : ι → Bool) (word : ι → Word v)

/-- The post of the array `u`. The items marked by `sends` address their words to the positions given by the labels `α`,
and the positions marked by `asks` ask for their mail. -/
def cellPost (u : U) : Post (B × A) (B × A) v :=
  (fun j => (sends (name (u, j)), (j.1, α (name (u, j))), word (name (u, j))), fun j => asks (name (u, j)))

theorem sum_traffic_cellPost : ∑ u, traffic (cellPost name α sends asks word u) = #{i | sends i} + #{p | asks p} := by
  have byArrays (marked : ι → Bool) : ∑ u, #{j | marked (name (u, j))} = #{i | marked i} := by
    simp only [card_filter]
    rw [← name.sum_comp, Fintype.sum_prod_type]
  rw [← byArrays sends, ← byArrays asks, ← sum_add_distrib]
  rfl

omit [Fintype ι] [Fintype U] in
/-- With valid labels, no other letter has the same address, so a word that is sent and asked for arrives intact. -/
theorem mail_cellPost [DecidableEq A] [DecidableEq B] {C : Cells ι A}
    (named : ∀ p a, C.move (name p) a = name (p.1, p.2.1, a)) (valid : Function.Bijective (C.goal α)) (i : ι)
    (sent : sends i) (asked : asks (C.goal α i)) :
    mail (cellPost name α sends asks word (name.symm (C.goal α i)).1) (name.symm (C.goal α i)).2 = word i := by
  obtain ⟨⟨u, j⟩, rfl⟩ := name.surjective i
  have address (j : B × A) : C.goal α (name (u, j)) = name (u, j.1, α (name (u, j))) := named _ _
  have alone (j' : B × A) (same : (j'.1, α (name (u, j'))) = (j.1, α (name (u, j)))) : j' = j := by
    have collide : C.goal α (name (u, j')) = C.goal α (name (u, j)) := by rw [address, address, same]
    exact congrArg Prod.snd (name.injective (valid.1 collide))
  have received : inbox (cellPost name α sends asks word u).1 (j.1, α (name (u, j))) = num (word (name (u, j))) :=
    (total_single (x := (cellPost name α sends asks word u).1) (i := j) (fun j' _ => alone j') num).trans (ite_eq_left sent)
  rw [address] at asked ⊢
  rw [name.symm_apply_apply]
  exact (ite_eq_left asked).trans ((congrArg (bin v) received).trans (Complexity.bin_num _))

end Mail

/-! ## The masks -/

variable [Strings A] {Seed Ω : Type} [Strings Seed] [Strings Ω]

/-- A program of cost `c` reads labels, exception bits and coins, and outputs the masks twice: where the items start,
and where they arrive. It may assume that the labels are valid and that at most `t` items are exceptional. -/
def MovesMasks (O : Oracle) (C : Cells ι A) (G : Seed → Ω) (t c : ℕ) : Prop :=
  ComputesOn O 1
    (fun x : (ι → A) × (ι → Bool) × (ι → Seed × Ω) => Function.Bijective (C.goal x.1) ∧ #{i | x.2.1 i} ≤ t)
    (fun x => (masks G x.2.1 x.2.2, fun p => masks G x.2.1 x.2.2 (origin (C.goal x.1) p))) c

/-- **The masks can be moved at the price of their seeds.** The arrays `U` have `2 ^ k` cells with `b` address bits.
The oracle permutes a cell at the cost `κ` for each bit, if the words have `w` bits, and that is enough for a seed and
an exception bit. A mask has up to `v` bits, and in the total cost `v` is not multiplied by `κ`. -/
theorem movesMasks [DecidableEq A] [Nonempty U] {O : Oracle} {N b k κ w t mailCost generatorSize : ℕ}
    (P : Permutes O N b κ w) (sparse : SendsSparsely O U (k + b) (2 * t) v mailCost) (C : Cells ι A) {G : Seed → Ω}
    (generator : HasCirc G generatorSize) (length : len A = b) (size : Fintype.card ι = Fintype.card U * 2 ^ k * 2 ^ b)
    (batch : N ∣ Fintype.card U) (seeds : len Seed < w) (fits : len Ω ≤ v) :
    MovesMasks O C G t
      (2 * (κ * Fintype.card ι * w) + mailCost + Fintype.card ι * (2 * generatorSize + 15 * v + 3 * w) + 4) := by
  have cell : Fintype.card A = 2 ^ b := by rw [card_strings, length]
  obtain ⟨name, named⟩ : ∃ name : U × Word k × A ≃ ι, ∀ p a, C.move (name p) a = name (p.1, p.2.1, a) := by
    obtain ⟨name, named⟩ := C.exists_names (U × Word k) (by rw [size, cell]; lengths)
    exact ⟨(Equiv.prodAssoc _ _ _).symm.trans name, fun p a => named _ a⟩
  -- The oracle moves the exception bits and the seeds.
  have oracle : ComputesOn O 1 (fun x : (ι → A) × (ι → Bool × Seed) => Function.Bijective (C.goal x.1))
      (fun x p => x.2 (origin (C.goal x.1) p)) (κ * Fintype.card ι * w) := by
    have cells : Fintype.card ι = Fintype.card (U × Word k) * 2 ^ b := by rw [size]; lengths
    have batches : N ∣ 1 * Fintype.card (U × Word k) := by simpa using batch.mul_right _
    have short : len (Bool × Seed) ≤ w := by lengths; omega
    refine ⟨_, P.within C (Bool × Seed) (U × Word k) length cells batches le_rfl short, fun x valid Y => ?_⟩
    rw [moves_eq, ind_pos valid, one_mul]
  have moved := oracle.on
    (fun x : (ι → A) × (ι → Bool) × (ι → Seed × Ω) => Function.Bijective (C.goal x.1) ∧ #{i | x.2.1 i} ≤ t)
    (fun x => (x.1, fun i => (x.2.1 i, (x.2.2 i).1))) fun _ promise => promise.1
  -- The exceptional items mail their masks, and a position asks for mail if an exception bit has reached it.
  have mailed := moved.call (s := 0)
    (sparse (Word k × A) (Word k × A) (by simp [length]) (by rw [card_strings]; lengths; rw [length]; omega))
    (fun z => cellPost name z.1.1 z.1.2.1 (fun p => (z.2 p).1) fun i => recode (Word v) (z.1.2.2 i).2)
    (circuit := by unfold cellPost; gates) fun x ⟨_, few⟩ => by
      have asMany : #{p | x.2.1 (origin (C.goal x.1) p)} = #{i | x.2.1 i} :=
        card_equiv (origin (C.goal x.1)) (by simp)
      rw [sum_traffic_cellPost, Nat.two_mul]
      exact Nat.add_le_add few (asMany.trans_le few)
  -- Gates generate the other masks, at the start and at the destination.
  have program := (moved.pair mailed).map fun z =>
    (fun i => if z.1.2.1 i then (z.1.2.2 i).2 else G (z.1.2.2 i).1,
      fun p => if (z.2.1 p).1 then recode Ω (z.2.2 (name.symm p).1 (name.symm p).2) else G (z.2.1 p).2)
  refine program.finish ?_ ?_ <;> clear program mailed moved
  · -- Only the mailed masks need an argument.
    rintro ⟨α, exceptional, coins⟩ ⟨valid, -⟩
    refine Prod.ext rfl (funext fun p => ite_congr rfl (fun flagged => ?_) fun _ => rfl)
    obtain ⟨i, rfl⟩ := valid.2 p
    dsimp only at flagged valid ⊢
    rw [mail_cellPost name α _ _ _ named valid i (origin_apply valid i ▸ flagged) flagged, origin_apply valid,
      recode_recode (by simpa using fits)]
  · have positions : Fintype.card U * (2 ^ k * Fintype.card A * v) = Fintype.card ι * v := by rw [size, cell]; ring
    lengths
    linarith [Nat.mul_le_mul_left (Fintype.card ι) fits,
      Nat.mul_le_mul_left (Fintype.card ι) (show len Seed + 1 ≤ w from seeds)]

end Superlinear.Recursion
