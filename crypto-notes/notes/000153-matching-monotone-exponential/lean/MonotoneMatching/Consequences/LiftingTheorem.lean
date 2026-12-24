import Shared.ProofSystems.Resolution.Width
import MonotoneMatching.Statements
import MonotoneMatching.Consequences.RectangleDags
import MonotoneMatching.Lifting.Labeling
import MonotoneMatching.Lifting.LongTables
import MonotoneMatching.Removal.Decoys

/-!
# Proposition 5.3: lifting linear width

This is the proof of the lower bound once more, with the plain tables of bits of Section 2 in place of the blocks of a graph.
The sum of two bits is their exclusive or. The liar's strategy comes from the width of resolution, by the theorem of Atserias and
Dalmau.
-/

noncomputable section

namespace MonotoneMatching

open Finset Function ProofSystems

variable {V : Type} [DecidableEq V]

/-- The assignment `z` falsifies the clause `C` of `F`. -/
def Falsifies (F : CNF V) (z : V → Bool) (C : Clause V) : Prop := C ∈ F ∧ ¬C.Holds z

/-- A strategy in the pebble game on a CNF is a liar. -/
def liarOfStrategy {F : CNF V} {w : ℕ} {H : PartialAssignment V → Prop} (h : F.Strategy w H) : Liar (Falsifies F) w where
  Allows T z := H (T.toList.map fun u => (u, z u))
  start _ := by simpa using h.empty
  forget allowed subset agrees := h.forget _ _ allowed fun l hl => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    exact List.mem_map.2 ⟨u, mem_toList.2 (subset (mem_toList.1 hu)), by rw [agrees u (mem_toList.1 hu)]⟩
  answer {T z} T' allowed subset small := by
    -- Ask about the new nodes one at a time.
    rw [← union_eq_left.2 subset] at small ⊢
    clear subset
    induction T' using Finset.induction_on with
    | empty => exact ⟨z, self_mem_cube T z, by rwa [empty_union]⟩
    | insert u S _ ih =>
      rw [insert_union] at small ⊢
      obtain ⟨z', agrees, allowed'⟩ := ih ((card_le_card (subset_insert _ _)).trans small)
      by_cases old : u ∈ S ∪ T
      · exact ⟨z', agrees, by rwa [insert_eq_of_mem old]⟩
      rw [card_insert_of_notMem old] at small
      obtain ⟨b, answered⟩ := h.extend _ allowed' (by rw [List.length_map, length_toList]; omega) u
      have same {u'} (hu' : u' ∈ S ∪ T) : update z' u b u' = z' u' := update_of_ne (ne_of_mem_of_not_mem hu' old) ..
      refine ⟨update z' u b, fun u' hu' => (same (mem_union_right _ hu')).trans (agrees u' hu'),
        h.forget _ _ answered fun l hl => ?_⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hl
      obtain rfl | hu' := mem_insert.1 (mem_toList.1 hu')
      · simp
      · exact .tail _ (List.mem_map.2 ⟨u', mem_toList.2 hu', by rw [same hu']⟩)
  not_caught {T z} C allowed _ := by
    by_cases clause : C ∈ F
    swap
    · exact ⟨z, self_mem_cube T z, fun falsified => clause falsified.1⟩
    -- Some literal of the clause is not refuted by the answers. Make it true.
    obtain ⟨l, hl, unrefuted⟩ := not_forall₂.1 (h.safe _ allowed C clause)
    refine ⟨update z l.1 l.2, fun u hu => ?_, fun falsified => falsified.2 ⟨l, hl, by simp⟩⟩
    obtain rfl | ne := eq_or_ne u l.1
    · have : z l.1 ≠ !l.2 := fun eq => unrefuted (List.mem_map.2 ⟨l.1, mem_toList.2 hu, by rw [eq]⟩)
      rw [update_self, eq_comm]
      simpa using this
    · exact update_of_ne ne ..

variable [Fintype V] {J : ℕ}

/-- Random tables of bits that have the true entries `a` at the positions `j`. -/
def encodeBits (j : V → Fin J) (a : V → Bool) : Law (V → Fin J → Bool) := .pi fun u => tableWith (j u, a u)

omit [DecidableEq V] in
theorem encodeBits_apply {j : V → Fin J} {a : V → Bool} {x} (hx : x ∈ (encodeBits j a).support) (u : V) :
    x u (j u) = a u := by
  obtain ⟨decoys, eq⟩ := mem_support_law.1 (Law.mem_support_pi.1 hx u)
  exact eq ▸ update_self ..

variable [Nonempty (Fin J)] {r k : ℕ}

/-- Tables of `2 ^ O(r)` bits leak at most a fraction `1 / r` of their true entries. -/
theorem approximable_encodeBits (hk : Fintype.card V ≤ r * (k + 1)) (long : 2 ^ (50 * r + 5) ≤ J) :
    Approximable (.pi fun _ : V => unif (Fin J)) encodeBits k := by
  have hT := tolerance_pos (Fintype.card_pos (α := Bool)) two_pos 4 r
  have density (a : Bool) : DensityAtMost (2 : ℕ) ((unif (Fin J)).map (·, a)) (unif (Fin J × Bool)) := fun y => by
    refine ((unif (Fin J)).pr_mono fun _ h => congrArg Prod.fst h).trans_eq ?_
    rw [pr_unif_eq, mass_unif, Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  replace long : 4 * Fintype.card Bool ^ 3 * tolerance (Fintype.card Bool) 2 4 r ^ 2 ≤ J := by
    refine le_trans (le_of_eq ?_) long
    rw [Fintype.card_bool, tolerance, show 8 * 2 * 2 = 2 ^ 5 from rfl, ← pow_mul, ← pow_mul]
    ring
  refine approximable_of_tolerance (y := fun (j : V → Fin J) a u => (j u, a u)) (C := fun y => .pi fun u => tableWith (y u))
    (μ := .pi fun _ => unif (Fin J × Bool)) (K := 2) (N := 4) one_le_two four_ne_zero hk ?density ?removal
    (sqrt_two_pow_mem _) ?junta
  case density => exact fun a => .pi_map fun u => density (a u)
  case removal => simpa using hasRemoval_tableWith (fun _ : V => Fin J) fun _ => Bool
  case junta =>
    refine fun f hf => averaging (τ := fun (j : V → Fin J) u a => tableWith (j u, a)) (ν := fun _ => unif _) (fun _ => 0)
      (fun u w ne _ j r => ?_) (fun j u => ?_) (by norm_num) ⟨by positivity, Nat.cast_inv_le_one _⟩
      (fun _ => long_enough hT long) hf k
    · simp only [update_of_ne ne.symm]
    · simpa using hides_tableWith (Nat.cast_nonneg 2) density

/-- Tables of bits hide the liar's answers from a rectangle-dag, whose leaves point to falsified clauses. -/
def bitsHiding {v : ℕ} {F : CNF (Fin v)} (D : RectangleDag (FalsifiedClause F J)) (hk : v ≤ r * (k + 1))
    (long : 2 ^ (50 * r + 5) ≤ J) : Hiding (ι := {g // D.children g = ∅}) (Falsifies F) k
      (fun (i : Fin v → Fin J) (X : Fin v → Fin J → Bool) => {l | (fun u => ⟨X u, i u⟩) ∈ D.rows l})
      (fun (j : Fin v → Fin J) (Y : Fin v → Fin J → Bool) => {l | (fun u => ⟨Y u, j u⟩) ∉ D.columns l}) where
  lawκ := .pi fun _ => unif (Fin J)
  lawρ := .pi fun _ => unif (Fin J)
  encodePos := encodeBits
  encodeNeg _ := encodeBits
  approximablePos := approximable_encodeBits (by rwa [Fintype.card_fin]) long
  approximableNeg _ := approximable_encodeBits (by rwa [Fintype.card_fin]) long
  conflict i j a X hX l row := (D.leaf l l.2).imp fun C solves b Y hY column => by
    simpa only [Falsifies, FalsifiedClause, gadget, encodeBits_apply hX, encodeBits_apply hY, Pi.add_def, Bool.add_eq_xor]
      using solves _ row _ (not_not.1 column)

/-- **Proposition 5.3.** -/
theorem lifting_theorem : LiftingTheorem := by
  refine ⟨255, fun η pos le_one => ?_⟩
  -- We may hold `η v` answers, so a fraction `1 / r ≤ η / 4` may leak.
  obtain ⟨r, lower, upper⟩ : ∃ r : ℕ, 4 ≤ r * η ∧ r * η ≤ 5 := by
    refine ⟨⌈4 / η⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), ?_⟩
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos four_pos pos).le) pos
    rw [add_one_mul, div_mul_cancel₀ _ pos.ne'] at this
    linarith
  have r_pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lower)
  refine ⟨2 ^ (50 * r + 5), Nat.two_pow_pos _, ?_, 3, fun v hv F wide D => ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ pos).2 (by push_cast; linarith))
  have : Nonempty (Fin (2 ^ (50 * r + 5))) := ⟨0, Nat.two_pow_pos _⟩
  have narrow : 4 * (v / r) ≤ ⌊η * v⌋₊ := Nat.le_floor <| by
    have : (r * (v / r : ℕ) : ℝ) ≤ v := by exact_mod_cast Nat.mul_div_le v r
    push_cast
    linarith [mul_le_mul_of_nonneg_left this pos.le, mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (v / r))]
  obtain ⟨H, strategy⟩ := (Resolution.consistent_of_not_narrow wide).mono narrow
  simpa using (bitsHiding D (Nat.lt_mul_div_succ v r_pos).le le_rfl).size_gt (liarOfStrategy strategy) (by simpa)
    (fun _ _ => D.circuit_accepts _) fun _ _ => D.circuit_rejects _

end MonotoneMatching
