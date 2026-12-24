import VrfRefine.Rotatable.Statement.Games
import VrfRefine.Rotatable.Proof.Places
import VrfRefine.Rotatable.Proof.Model
import VrfRefine.Rotatable.Proof.Games.Boxes
/-! # Enough challenges have a short opening -/
noncomputable section
namespace VrfRefine.Rotatable.Play
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Common
open Rust (bytes unbytes)
open Finset

/-! The 22 nodes from 22 to 43 each lie ten levels above 1,024 leaves. If the blocks of the hidden leaves have at most 17 nodes at
or above them, then at most 17 + 11·9 inner nodes lie on the paths, and the opening has ten seeds fewer. -/
def leafOf (c : G.Chal) (i : Fin 11) : ℕ := leafNode i (index (Gadget.part c i))
theorem copath_le (c : G.Chal) (top : Finset ℕ) (ht : #top ≤ 17) (h : ∀ i k, leafOf c i / 2 ^ (10 + k) ∈ insert 0 top) :
    (copath c).length ≤ 106 := by
  have rg (i) : 22528 ≤ leafOf c i ∧ leafOf c i < 45056 := nodeAt_range ⟨i, _⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p < 22528 ∧ 0 < p ∧ OnPath c p :=
    ⟨(range 22528).filter fun p => 0 < p ∧ OnPath c p, fun _ => by rw [mem_filter, mem_range]⟩
  obtain ⟨C, cC, hC⟩ : ∃ C : Finset ℕ, #C = (copath c).length ∧ ∀ q, q ∈ C ↔ 2 ≤ q ∧ q < 45056 ∧ OnPath c (q / 2) ∧ ¬ OnPath c q :=
    ⟨(copath c).toFinset, List.toFinset_card_of_nodup (by unfold copath; exact (List.nodup_range' ..).filter _),
      fun q => by rw [List.mem_toFinset, mem_copath]⟩
  obtain ⟨Lv, cL, hL⟩ : ∃ L : Finset ℕ, #L = 11 ∧ ∀ q, q ∈ L ↔ ∃ i, leafOf c i = q :=
    ⟨univ.image (leafOf c), (card_image_of_injective _ fun i j e => congrArg Sigma.fst
      (nodeAt_injective (a₁ := ⟨i, Gadget.part c i⟩) (a₂ := ⟨j, Gadget.part c j⟩) e)).trans (by simp), by simp⟩
  have cP : #P ≤ 116 := by
    refine (card_le_card (t := top ∪ (univ ×ˢ range 9).image fun x : Fin 11 × ℕ => leafOf c x.1 / 2 ^ (x.2 + 1)) fun p m => ?_).trans
      ((card_union_le ..).trans ((add_le_add ht card_image_le).trans (by simp)))
    obtain ⟨lt, p0, i, k, e⟩ := (hP p).1 m
    replace e : leafOf c i / 2 ^ k = p := e
    by_cases k10 : 10 ≤ k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le k10
      exact mem_union_left _ ((mem_insert.1 (e ▸ h i k)).resolve_left p0.ne')
    · obtain _ | k := k
      · have := rg i; omega
      exact mem_union_right _ (mem_image.2 ⟨(i, k), by simp; omega, e⟩)
  have one : 1 ∈ P := (hP 1).2 ⟨by omega, one_pos, onPath_one c⟩
  have sub : C ∪ (P.erase 1 ∪ Lv) ⊆ (P ×ˢ range 2).image fun x => 2 * x.1 + x.2 := fun q m => by
    have : 2 ≤ q ∧ q < 45056 ∧ OnPath c (q / 2) := by
      simp only [mem_union, mem_erase, hP, hC, hL] at m
      rcases m with m | m | ⟨i, rfl⟩
      · exact ⟨m.1, m.2.1, m.2.2.1⟩
      · exact ⟨by omega, by omega, onPath_half c m.2.2.2⟩
      · exact ⟨by have := rg i; omega, (rg i).2, i, 1, rfl⟩
    exact mem_image.2 ⟨(q / 2, q % 2), mem_product.2 ⟨(hP _).2 ⟨by omega, by omega, this.2.2⟩, mem_range.2 (by omega)⟩, Nat.div_add_mod q 2⟩
  have d₁ : Disjoint (P.erase 1) Lv := disjoint_left.2 fun q a b => by
    obtain ⟨i, rfl⟩ := (hL q).1 b
    have := ((hP _).1 (mem_of_mem_erase a)).1; have := rg i; omega
  have d₂ : Disjoint C (P.erase 1 ∪ Lv) := disjoint_left.2 fun q a b => ((hC q).1 a).2.2.2 (by
    rcases mem_union.1 b with b | b
    · exact ((hP _).1 (mem_of_mem_erase b)).2.2
    · obtain ⟨i, rfl⟩ := (hL q).1 b; exact ⟨i, 0, Nat.div_one _⟩)
  have := (card_le_card sub).trans card_image_le
  rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, card_erase_of_mem one, cL, card_product, card_range, cC] at this
  have := card_pos.2 ⟨1, one⟩
  omega

/-- The challenge that hides leaf j i in group i. -/
def chal (j : Fin 11 → ℕ) : G.Chal := bits spotNo (Nat.ofDigits (2 ^ 11) (List.ofFn j))
theorem index_chal {j : Fin 11 → ℕ} (h : ∀ i, j i < 2048) (i) : index (Gadget.part (chal j) i) = j i := by
  rw [chal, index_part]
  refine eq_of_bit fun k => ?_
  rw [show 2048 = 2 ^ 11 from rfl, bit_mod, bit_div, bit_ofDigits (by omega) _ (List.forall_mem_ofFn_iff.2 h)]
  split
  · next b => rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b, add_zero, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · exact (bit_of_lt (k := 11) (h i) (by omega)).symm
theorem many : 2 ^ 121 * 267 / 2 ^ 23 + 1 ≤ Nat.card {c : G.Chal // c ≠ 0 ∧ (copath c).length ≤ 106} := by
  obtain ⟨S, cS, mem⟩ := boxes
  have lt (j : S) (i) : j.1 i < 2048 := let ⟨_, a, m⟩ := mem j j.2; (block a (m i)).2.2
  have good (j : S) : chal j ≠ 0 ∧ (copath (chal j)).length ≤ 106 := by
    obtain ⟨t, ht, m⟩ := mem j j.2
    have e := index_chal (lt j)
    refine ⟨fun z => ?_, copath_le _ ((above t).filter (· ≠ 0)).toFinset ((List.toFinset_card_le _).trans (small t ht).2.2) fun i k => ?_⟩
    · obtain ⟨i, l, hi⟩ := (small t ht).2.1
      have := block ht (m ⟨i, l⟩)
      have : j.1 ⟨i, l⟩ = 0 := by rw [← e, z, part_chal]; simp [index, numb]
      dsimp only at *; omega
    · have b := block ht (m i); have := (small t ht).1 i i.2
      rw [leafOf, e, pow_add, ← Nat.div_div_eq_div_mul, mem_insert, List.mem_toFinset, above, List.mem_filter, List.mem_eraseDups,
        show 2 ^ 10 = 1024 from rfl, leafNode]
      generalize (22528 + 11 * j.1 i + i) / 1024 = x at *
      by_cases k6 : k < 6
      · exact (Classical.em _).imp id fun p => ⟨List.mem_flatMap.2 ⟨i, List.mem_range.2 i.2, List.mem_flatMap.2 ⟨x, List.mem_range'_1.2 (by omega),
          List.mem_map.2 ⟨k, List.mem_range.2 k6, rfl⟩⟩⟩, decide_eq_true p⟩
      · exact .inl (Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : x < 2 ^ 6) (Nat.pow_le_pow_right two_pos (by omega))))
  refine cS.trans ((Nat.card_eq_finsetCard S).ge.trans (Nat.card_le_card_of_injective
    (fun j : S => (⟨chal j, good j⟩ : {c : G.Chal // c ≠ 0 ∧ (copath c).length ≤ 106})) fun a b e => Subtype.ext (funext fun i => ?_)))
  rw [← index_chal (lt a) i, ← index_chal (lt b) i, show chal a = chal b from congrArg Subtype.val e]
theorem figure : Figure := by
  have hi : (Nat.card {c : G.Chal // c ≠ 0 ∧ (copath c).length ≤ 106} : ℝ) ≤ 2 ^ 121 := by
    exact_mod_cast (Finite.card_subtype_le _).trans_eq (Crt.exact_sets (11, 121) (by decide)).2.2.1
  have lo : (2 ^ 98 * 267 : ℝ) ≤ Nat.card {c : G.Chal // c ≠ 0 ∧ (copath c).length ≤ 106} := by
    exact_mod_cast le_trans (by norm_num) many
  have p₀ : 267 / 2 ^ 32 ≤ passes := by rw [passes]; linarith
  have p₁ : passes ≤ 1 := by rw [passes]; linarith
  have l2 := Real.log_two_lt_d9
  calc 2 ^ 256 * (1 - passes) ^ 2 ^ 32 ≤ 2 ^ 256 * Real.exp (-passes) ^ 2 ^ 32 := by
        gcongr; exact Real.one_sub_le_exp_neg _
    _ = 2 ^ 256 * Real.exp ((2 ^ 32 : ℕ) * -passes) := by rw [Real.exp_nat_mul]
    _ ≤ 2 ^ 256 * Real.exp (-((384 : ℕ) * Real.log 2)) := by gcongr; push_cast; nlinarith
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, show 384 = 256 + 128 from rfl, pow_add]; field_simp
end VrfRefine.Rotatable.Play
