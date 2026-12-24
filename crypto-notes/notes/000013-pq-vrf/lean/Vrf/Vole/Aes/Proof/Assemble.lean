import Vrf.Vole.Aes.Proof.Bridge
import Vrf.Vole.Aes.Proof.Perm
import Vrf.Vole.Aes.Proof.Chance
import Vrf.Vole.Count.Proof.Points
/-! # The count for all trees of a proof -/
noncomputable section
namespace Vrf.Vole.Aes
open Classical Common Finset Function Equiv Cipher
open scoped BigOperators

theorem mass_unif {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : Core.mass (unif Ω) {ω | E ω} = pr E := by
  rw [Core.mass, PMF.toOuterMeasure_uniformOfFintype_apply, pr_eq_card, ENNReal.toReal_div, Fintype.card_ofFinset]
  simp
theorem card_blk : Fintype.card Blk = 2 ^ 128 := by simp

variable {G : Gadget} {Com : Type} (cut : Blk × Blk → Com)
/-- The tables of tree i. -/
def tabOf (i : Fin G.τ) (E : Slot G → Perm Blk) : Tab Blk Com where
  G t u := if h : 0 < t ∧ t - 1 < G.n i then E ⟨i, .inl ⟨t - 1, h.2⟩⟩ u else 0
  C u := cut (E ⟨i, .inr 0⟩ u + E ⟨i, .inr 1⟩ u, E ⟨i, .inr 0⟩ u + E ⟨i, .inr 2⟩ u)
theorem tabOf_congr (i : Fin G.τ) {E E' : Slot G → Perm Blk} (h : ∀ s, E ⟨i, s⟩ = E' ⟨i, s⟩) : tabOf cut i E = tabOf cut i E' := by
  simp only [tabOf, h]
variable [Fintype Com] [Inhabited Com]
theorem rand (hc : Level cut) (i : Fin G.τ) :
    Rand (tabOf cut i) (G.n i + 1) (aes (Fintype.card Com)).p (aes (Fintype.card Com)).q 1024 := by
  have sp : Spread (fun π : Perm Blk => π) (aes (Fintype.card Com)).p 1024 := by
    have := spread_perm (A := Blk) (k := 1024) (by rw [card_blk]; norm_num)
    rw [card_blk] at this; convert this using 1; simp only [aes, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun S f => ?_, fun t h0 h1 => ?_, ?_⟩
  · rw [expect_mix (fun k : Slot G => k.2.elim (fun t => S (some (t.val + 1))) fun _ => S none) fun ω => f (tabOf cut i ω)]
    refine expect_congr rfl fun ω _ => expect_congr rfl fun ω' _ => congrArg f ?_
    simp only [tabOf, Tab.mix, mx, Sum.elim_inl, Sum.elim_inr, Tab.mk.injEq]
    refine ⟨funext fun t => ?_, by by_cases h : S none <;> simp only [h, if_true, if_false]⟩
    by_cases h : 0 < t ∧ t - 1 < G.n i
    · simp only [h, and_self, dif_pos, show t - 1 + 1 = t by omega]; split_ifs <;> rfl
    · simp only [h, dif_neg, not_false_iff, ite_self]
  · have h : 0 < t ∧ t - 1 < G.n i := by omega
    simp only [tabOf, h, and_self, dif_pos]
    exact (spread_eval sp (⟨i, .inl ⟨t - 1, h.2⟩⟩ : Slot G)).mono (by norm_num)
  · have Y : (0 : ℝ) < Fintype.card Com := Nat.cast_pos.2 Fintype.card_pos
    have := spread_cut sp (K := Slot G) (by norm_num [aes]) (i₀ := ⟨i, .inr 0⟩) (i₁ := ⟨i, .inr 1⟩) (i₂ := ⟨i, .inr 2⟩)
      (by simp) (by simp) (by simp) cut (n := 2 ^ 256 / Fintype.card Com) fun y => by
        rw [le_div_iff₀ Y]; exact_mod_cast (hc y).le
    have e : (aes (Fintype.card Com)).q = 2 ^ 256 / Fintype.card Com * (aes (Fintype.card Com)).p ^ 2 := by
      simp only [aes]; field_simp
    rw [e]; exact this

variable {Tail Pad : Type} [Fintype Tail] [Fintype Pad] {dm ln : ℕ} {R : Rel G.K (Fin 128 ⊕ Tail) Pad} {M : ℕ} {x l : Fin G.τ → ℕ}
  {W : ℝ} (t0 : 0 < G.τ) (hl : ∀ i, 2 ≤ l i ∧ l i ≤ G.n i ∧ G.n i < 128 ∧ M ≤ x i ∧ x i ≤ 512)
  (hW : ∀ k, ((6 * M * 2 ^ (G.n k + 1) * ∏ i ∈ univ.erase k, usual M (x i) (l i) (G.n i + 1) : ℕ) : ℝ) ≤ W)
include t0 hW in
/-- If all trees are wide and at most one is not ordinary, the points are few. -/
theorem few_of {E : Slot G → Perm Blk} (hw : ∀ i, (form (G.n i + 1) (hl i).2.2.1).Wide (tabOf cut i E) M)
    (ho : ∀ i j, j < i → (form (G.n i + 1) (hl i).2.2.1).Ordinary (tabOf cut i E) M (x i) (l i) ∨
      (form (G.n j + 1) (hl j).2.2.1).Ordinary (tabOf cut j E) M (x j) (l j)) : Few G Tail Pad dm ln R cut E W := by
  rintro Z V O g σ ⟨⟨T, hT, hn⟩, hc⟩ F
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, i ≠ k → (form (G.n i + 1) (hl i).2.2.1).Ordinary (tabOf cut i E) M (x i) (l i) := by
    by_contra! n
    obtain ⟨i, -, hi⟩ := n ⟨0, t0⟩
    obtain ⟨j, ne, hj⟩ := n i
    rcases ne.lt_or_gt with c | c
    · exact (ho i j c).elim hi hj
    · exact (ho j i c).elim hj hi
  have b (i) := openings_le (w := tabOf cut i E) (hD := (hl i).2.2.1) (T := fun n p s => val g (T σ i n p s))
    (fun t ht p s => by rw [hn i ⟨t, ht⟩ p s]; simp [tabOf, ht]) (com := Count.com O g σ i) (hc i) (F.1 i)
  refine le_trans (Nat.cast_le.2 ((Count.pointSet_le g O hT σ F).trans ?_)) (hW k)
  rw [← mul_prod_erase _ _ (mem_univ k)]
  refine Nat.mul_le_mul ((b k).elim fun Γ h => h.trans (Form.opens_le_wide (hw k) ?_)) (prod_le_prod' fun i hi =>
    (b i).elim fun Γ h => h.trans (Form.opens_le_usual (hk i (ne_of_mem_erase hi)) (hl i).1 (hl i).2.2.2.1 ?_))
  · have := hl k; simp only [form]; omega
  · have := hl i; simp only [form]; omega
include t0 hl hW in
theorem pr_not_few (hM : M < 1024) (hc : Level cut) :
    pr (fun E => ¬ Few G Tail Pad dm ln R cut E W) ≤ err G (Fintype.card Com) M x l := by
  have p0 : 0 ≤ (aes (Fintype.card Com)).p := by norm_num [aes]
  have q0 : 0 ≤ (aes (Fintype.card Com)).q := by simp only [aes]; positivity
  have e : Rates.mk (Fintype.card Blk) (Fintype.card Com) (aes (Fintype.card Com)).p (aes (Fintype.card Com)).q =
      aes (Fintype.card Com) := by rw [card_blk]; simp only [aes, Nat.cast_pow, Nat.cast_ofNat]
  have w (i) := pr_not_wide (F := form (G.n i + 1) (hl i).2.2.1) (M := M) p0 q0 (rand cut hc i) (by omega)
  have o (i) := pr_not_ordinary (F := form (G.n i + 1) (hl i).2.2.1) (M := M) (x := x i) (l := l i) p0 q0 (rand cut hc i)
    (by omega) (by omega) (by have := hl i; omega)
  rw [e] at w o
  refine (pr_or (B := fun E => ∃ i, ¬ (form (G.n i + 1) (hl i).2.2.1).Wide (tabOf cut i E) M)
    (B' := fun E => ∃ i j, j < i ∧ ¬ (form (G.n i + 1) (hl i).2.2.1).Ordinary (tabOf cut i E) M (x i) (l i) ∧
      ¬ (form (G.n j + 1) (hl j).2.2.1).Ordinary (tabOf cut j E) M (x j) (l j)) fun E n => ?_).trans (add_le_add ?_ ?_)
  · by_contra! c
    exact n (few_of cut t0 hl hW c.1 fun i j h => or_iff_not_imp_left.2 (c.2 i j h))
  · exact (pr_union univ _ fun E ⟨i, h⟩ => ⟨i, mem_univ i, h⟩).trans (sum_le_sum fun i _ => w i)
  · refine (pr_union univ _ fun E ⟨i, h⟩ => ⟨i, mem_univ i, h⟩).trans (sum_le_sum fun i _ => ?_)
    refine (pr_union {j | j < i} _ fun E ⟨j, h, h'⟩ => ⟨j, by simpa using h, h'⟩).trans (sum_le_sum fun j hj => ?_)
    have ne : i ≠ j := (mem_filter.1 hj).2.ne'
    rw [pr_indep (fun k : Slot G => k.1 = j) (fun ω ω' => by rw [tabOf_congr cut i (E' := ω) fun s => by simp [mx, ne]])
      fun ω ω' => by rw [tabOf_congr cut j (E' := ω') fun s => by simp [mx]]]
    exact mul_le_mul (o i) (o j) pr_nonneg (pr_nonneg.trans (o i))
/-- Keys at distinct points of a permutation give independent ciphers. -/
theorem pr_derived {Salt : Type} [Fintype Salt] (e : Slot G ↪ Blk) (σ : Salt) (B : (Slot G → Perm Blk) → Prop) :
    pr (fun ω : (Blk → Perm Blk) × (Salt → Perm Blk) => B fun k => ω.1 (ω.2 σ (e k))) = pr B := by
  rw [pr, ← univ_product_univ, expect_product, expect_comm]
  exact (expect_congr rfl fun ω _ => pr_comp (e.trans (ω σ).toEmbedding) B).trans (expect_const univ_nonempty _)
theorem count : Count := by
  intro G Y M x l W t0 hM hl hW Tail Pad Com _ _ _ _ dm ln R cut hc hY
  subst hY
  have := pr_not_few cut (R := R) (dm := dm) (ln := ln) t0 hl hW hM hc
  refine ⟨by rw [risk, mass_unif]; exact this, fun Salt _ e σ => ?_⟩
  rw [riskDerived, mass_unif, pr_derived e σ fun E => ¬ Few G Tail Pad dm ln R cut E W]; exact this
end Vrf.Vole.Aes
