import SmallMemory.Attacks.Grover.Blocks
import SmallMemory.Attacks.Grover.Placement

/-!
# Finding all the wanted rows of a table

Eve has a subroutine that opens as many rows as there are blocks. In one search she spreads the rows over the blocks at random and
runs Grover's algorithm in all of them. That finds a given wanted row with probability `1 / 4`, so enough searches find them all.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover.Placement
open Finset
variable {I J P C : Type} [Nonempty I] {a k : ℕ} {ε : ℝ} (pl : Placement I J P a ε)

/-- The row at a place. At an empty place it is some row or other. -/
def row (κ : pl.Key) (j : J) (x : P) : I := Function.invFun (pl.place κ) (j, x)

theorem row_place (κ : pl.Key) (i : I) : pl.row κ (pl.place κ i).1 (pl.place κ i).2 = i :=
  Function.leftInverse_invFun (pl.place κ).injective i

/-- A place with the content `c` is marked if it is not empty and `c` is wanted. -/
def Marked (wanted : Set C) (κ : pl.Key) (j : J) (x : P) (c : C) : Prop := pl.place κ (pl.row κ j x) = (j, x) ∧ c ∈ wanted

variable [Fintype J] [Fintype P] [DecidableEq P] [Nonempty P]

/-- One search: its key, the place where it ends in each block, and what it finds there. -/
def search (wanted : Set C) (steps : ℕ) (content : I → C) : Law (pl.Key × (J → P) × (J → C)) :=
  pl.keys.bind fun κ => (Law.pi fun j => blockLaw (fun x => pl.Marked wanted κ j x (content (pl.row κ j x))) steps).map
    fun x => (κ, x, fun j => content (pl.row κ j (x j)))

variable [Fintype I] {wanted : Set C} [DecidablePred (· ∈ wanted)] {steps : ℕ}

section
variable {content : I → C} (finds : ∀ x : P, 1 / 2 ≤ (blockLaw (· = x) steps).mass x)
  (few : #{i | content i ∈ wanted} ≤ k + 1) (hε : 0 ≤ ε) (sparse : k * ε ≤ 1 / 2)
include finds few hε sparse

/-- Half of the time a wanted row is alone in its block, and then it is found half of the time. -/
theorem quarter_le_pr_found {i : I} (hi : content i ∈ wanted) :
    1 / 4 ≤ (pl.search wanted steps content).pr fun z => content i ∈ Set.range z.2.2 := by
  classical
  let others := ({i | content i ∈ wanted} : Finset I).erase i
  have fewer : #others ≤ k := Nat.le_of_succ_le_succ ((card_erase_add_one (by simpa)).trans_le few)
  have alone := pl.half_le_pr_alone others (notMem_erase i _) ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 fewer) hε).trans sparse)
  calc 1 / 4 ≤ pl.keys.ex fun κ => if ¬∃ i' ∈ others, (pl.place κ i').1 = (pl.place κ i).1 then 1 / 2 else 0 := by
        rw [Law.ex_ite]; linarith
    _ ≤ _ := Law.ex_mono _ fun κ => ?_
  by_cases shared : ∃ i' ∈ others, (pl.place κ i').1 = (pl.place κ i).1
  · exact (ite_eq_right (not_not.2 shared)).trans_le (Law.pr_nonneg _ _)
  have only : (fun x => pl.Marked wanted κ (pl.place κ i).1 x (content (pl.row κ (pl.place κ i).1 x))) =
      (· = (pl.place κ i).2) := by
    refine funext fun x => propext ⟨fun ⟨there, wants⟩ => ?_, by rintro rfl; simpa [Marked, row_place]⟩
    have same : pl.row κ (pl.place κ i).1 x = i := by_contra fun ne =>
      shared ⟨pl.row κ (pl.place κ i).1 x, by simp [others, ne, wants], by rw [there]⟩
    exact (congrArg Prod.snd ((congrArg _ same).symm.trans there)).symm
  rw [ite_eq_left shared]
  refine (finds (pl.place κ i).2).trans ?_
  rw [← only, Law.mass_def, ← Law.pr_pi_apply fun j => blockLaw (fun x => pl.Marked wanted κ j x (content (pl.row κ j x))) steps]
  exact Law.pr_mono _ (E' := fun x : J → P => content i ∈ Set.range fun j => content (pl.row κ j (x j)))
    fun x hx => ⟨(pl.place κ i).1, by simp only [hx, row_place]⟩

/-- Independent searches rarely miss a wanted row. -/
theorem pr_missed_le (times : ℕ) :
    (((pl.search wanted steps content).iid (Fin times)).pr fun z =>
      wanted ∩ {c | ∃ s, c ∈ Set.range (z s).2.2} ≠ wanted ∩ Set.range content) ≤ (k + 1) * (3 / 4) ^ times :=
  calc _ ≤ ((pl.search wanted steps content).iid (Fin times)).pr fun z =>
        ∃ i ∈ ({i | content i ∈ wanted} : Finset I), ∀ s, content i ∉ Set.range (z s).2.2 := by
        refine Law.pr_mono_support _ fun z hz wrong => ?_
        have genuine (s : Fin times) : Set.range (z s).2.2 ⊆ Set.range content := by
          obtain ⟨κ, -, found⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 hz s)
          obtain ⟨x, -, e⟩ := Law.mem_support_map.1 found
          exact e ▸ Set.range_comp_subset_range _ content
        contrapose! wrong
        refine Set.ext fun c => and_congr_right fun wants => ⟨fun ⟨s, seen⟩ => genuine s seen, ?_⟩
        rintro ⟨i, rfl⟩
        exact wrong i (by simpa)
    _ ≤ #{i | content i ∈ wanted} * (3 / 4) ^ times := Law.pr_exists_mem_le_card_mul _ _ fun i hi => by
        rw [Law.pr_iid_forall _ fun z : pl.Key × (J → P) × (J → C) => content i ∉ Set.range z.2.2, Fintype.card_fin]
        refine pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ _
        rw [Law.pr_not]
        linarith [pl.quarter_le_pr_found finds few hε sparse (i := i) (by simpa using hi)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)

end

variable {W X Y β : Type} [Fintype X] [DecidableEq X] [Inhabited X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [DecidableEq J]
  [Fintype C] [Fintype β] {H : W → X → Y} {δ : NNReal} {m q times : ℕ}

include pl in
/-- **Searching a table in blocks of `B` places takes about `√B` openings.** Eve computes any function of the wanted contents. -/
theorem computes_wanted {content : W → I → C} (opens : ∀ rows : J → I, Computes H δ m q fun w j => content w (rows j))
    (few : ∀ w, #{i | content w i ∈ wanted} ≤ k + 1) (hε : 0 ≤ ε) (sparse : k * ε ≤ 1 / 2)
    (enough : 2 * ((k + 1) * (3 / 4) ^ times) ≤ (δ : ℝ)) (places : Fits (J → P) a) (contents : Fits (J → C) a) (result : Fits β a)
    (out : Set C → β) :
    Computes H δ (3 * (times + 1) * a + m) (1 + 2 * (times * (2 * q * (Fintype.card P).sqrt + q)))
      fun w => out (wanted ∩ Set.range (content w)) := by
  obtain ⟨steps, short, finds⟩ := exists_steps P
  have once : Samples H δ (a + (a + m)) (0 + (2 * q * steps + q)) fun w => pl.search wanted steps (content w) :=
    (Samples.const pl.keys).bind pl.fits fun κ =>
      (samples_blocks (content := fun w j x => content w (pl.row κ j x)) places (fun _ => opens _) (pl.Marked wanted κ) steps).bind
        places fun x => opens fun j => pl.row κ j (x j)
  have all := Samples.tuple (k := times) (pl.fits.prod (places.prod contents)) fun _ => once
  refine Samples.mono (all.computes result (fun z => out (wanted ∩ {c | ∃ s, c ∈ Set.range (z s).2.2})) fun w => ?_)
    (le_of_eq (by ring)) (by rw [zero_add]; gcongr)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) enough
  exact (Law.pr_mono _ fun z => mt (congrArg out)).trans (pl.pr_missed_le finds (few w) hε sparse times)

end SmallMemory.Attacks.Grover.Placement
