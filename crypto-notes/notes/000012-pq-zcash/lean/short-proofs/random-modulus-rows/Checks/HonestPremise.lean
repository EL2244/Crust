import Statements
open Polynomial Finset Module ClaimLayer
open scoped Classical
namespace InstanceSpotChecks
set_option maxRecDepth 100000
lemma Pr_one {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (h : ∀ a, E a) : Pr E = 1 := by
  unfold Pr; rw [filter_true_of_mem fun a _ => h a, card_univ]; exact div_self (by simp)
lemma off_ex {α : Type} [Fintype α] [Nonempty α] {ε δ : ℝ} (h : ε + δ < 1) {P Q : α → Prop} (H : Off ε P)
    (H' : Pr (fun a => ¬ Q a) ≤ δ) : ∃ a, P a ∧ Q a := by
  by_contra hn
  have e : Pr (fun a => ¬ P a ∨ ¬ Q a) = 1 := Pr_one fun a => not_and_or.1 fun h => hn ⟨a, h⟩
  have := ClaimLayer.Pr_or_le (fun a => ¬ P a) fun a => ¬ Q a
  have := ClaimLayer.off_iff.1 H
  linarith
lemma off_ex1 {α : Type} [Fintype α] [Nonempty α] {ε : ℝ} (h : ε < 1) {P : α → Prop} (H : Off ε P) : ∃ a, P a :=
  let ⟨a, h, _⟩ := off_ex (δ := 0) (Q := fun _ => True) (by simpa) H (ClaimLayer.Pr_false fun _ h => h trivial).le; ⟨a, h⟩

section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype V'] [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
/-- The premise inside Knows is met by the honest prover: Knows is false for As above the number of points. -/
theorem bites (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
    (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t) [Nonempty Ω]
    [Nonempty (Theta F K)] (hD : ∀ i, ∃ r, r ∉ n.D i) (hμ : 1 ≤ μ) (f : W → B[X])
    (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (hw : n.Wit (y.pp f)) (h0 : n.c0 (y.pp f) = 0)
    {As p e : ℕ} {ε : ℕ → ℝ} (hε : ∀ i, ε i < 1 / 2) (hq : (Fintype.card B / Fintype.card K : ℝ) ≤ 1 / 2)
    (H : Knows x y n τ 𝓘 iM pt draw As p e ε) : As ≤ Fintype.card (St × Pt) := by
  have h1 : ∀ i, ε i < 1 := fun i => (hε i).trans (by norm_num)
  have N0 : Nonempty {r // r ∉ n.D 0} := ⟨⟨_, (hD 0).choose_spec⟩⟩
  have N1 : Nonempty {r // r ∉ n.D 1} := ⟨⟨_, (hD 1).choose_spec⟩⟩
  have N2 : Nonempty {r // r ∉ n.D 2} := ⟨⟨_, (hD 2).choose_spec⟩⟩
  have a : Pr (fun o : Coin1 K V s => ¬ NoRoot B o.1) ≤ Fintype.card B / Fintype.card K := by
    rw [← ClaimLayer.Pr_equiv (Equiv.prodComm _ _)]
    exact ClaimLayer.Pr_prod_le' (by positivity) fun _ => plain_root (B := B) (K := K) (s := s)
  obtain ⟨o, H, ho⟩ := off_ex (by linarith [hε 1]) (H fun a i => (f i).eval a) (a.trans hq)
  obtain ⟨η, C⟩ := complete x y n τ 𝓘 iM hμ f hf hw h0 o
  obtain ⟨w, H⟩ := H η
  obtain ⟨l, H⟩ := off_ex1 (h1 2) H
  obtain ⟨P₁, C⟩ := C l
  obtain ⟨r₁, H⟩ := off_ex1 (h1 3) (H P₁)
  obtain ⟨P₂, C⟩ := C r₁
  obtain ⟨r₂, H⟩ := off_ex1 (h1 4) (H P₂)
  obtain ⟨P₃, C⟩ := C r₂
  obtain ⟨r₃, H⟩ := off_ex1 (h1 5) (H P₃)
  obtain ⟨v, v₀, C⟩ := C r₃
  obtain ⟨Y, H⟩ := H v v₀
  obtain ⟨c, H⟩ := off_ex1 (h1 6) H
  obtain ⟨z, C1, C2⟩ := C c
  have := (H z univ ((h1 7).trans_eq (Pr_one fun ω => ⟨C1, fun a _ => ⟨mem_univ _, C2 _ (ho _)⟩⟩).symm)).2.1
  exact this.trans ((card_filter_le _ _).trans (by rw [card_map, card_univ]))

/-- The protocol's R' meets hM of mask_hiding on masks of weight 0 outside 𝓘. -/
theorem mask_R (y : Layout F B J μ k₀) (𝓘 : Finset W) (iM i : W) (γ : W → J → K) (θ : Theta F K) (a : 𝓘 → B)
    (h : ∀ j, γ i j = 0) (hi : i ∉ 𝓘) : y.R' 𝓘 iM γ θ.1 a i = if i = iM then y.m θ.1 else 0 := by
  have r : rep F θ.1 (0 : K) = 0 := by
    unfold rep
    split_ifs with e
    · have hs := e.choose_spec
      by_contra hn
      have := minpoly.degree_le_of_ne_zero F θ.1 hn hs.2
      have hi : IsIntegral F θ.1 := .of_finite F _
      rw [degree_eq_natDegree (minpoly.ne_zero hi), θ.2] at this
      exact absurd hs.1 (not_lt.2 this)
    · rfl
  unfold Layout.R'
  simp only [h, r, Layout.lift, zero_comp, Polynomial.map_zero, mul_zero, sum_const_zero, dif_neg hi, zero_add]
  split_ifs <;> simp
/-- m has no root in B. -/
theorem m_root (y : Layout F B J μ k₀) (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K) (θ : Theta F K) (a : B) :
    (y.m θ.1).eval a ≠ 0 := fun h => by
  have := (theta_mult (K := K) y hμ).fac θ _ (irreducible_X_sub_C a) (dvd_iff_isRoot.2 h)
  rw [natDegree_X_sub_C] at this
  have := Nat.le_of_dvd one_pos this
  omega
/-- hκ: τ a coordinate, κ*_0 = 1. -/
example (κ : Basis L B K) (l₀ l : L) : κ.coord l₀ (κ l * 1) = if l = l₀ then 1 else 0 := by
  simp [Finsupp.single_apply]
end

lemma coord_ne {B K L : Type} [Field B] [Field K] [Algebra B K] (κ : Basis L B K) (l : L) : κ.coord l ≠ 0 :=
  fun h => by simpa using LinearMap.congr_fun h (κ l)
abbrev B16 := GaloisField 2 16
abbrev K128 := FiniteField.Extension B16 2 8
noncomputable instance : Fintype B16 := Fintype.ofFinite _
noncomputable instance : Fintype K128 := Fintype.ofFinite _
lemma cB : Fintype.card B16 = 2 ^ 16 := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 16 (by norm_num)
lemma cK : Fintype.card K128 = 2 ^ 128 := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, GaloisField.card 2 16 (by norm_num), ← pow_mul]
noncomputable def x0 (s : ℕ) : First B16 K128 (Option (Fin 256) × Fin 8) (Fin 8) (Fin 256) Unit s 256 where
  num := Function.Embedding.refl _
  κ := finBasisOfFinrankEq _ _ (FiniteField.finrank_extension B16 2 8)
  mon a := Finsupp.single () (a + 1)
  monos := ⟨fun a b h => Fin.ext (by simpa using Finsupp.single_injective () h), by simp, fun a => by
    rw [Finsupp.sum_single_index rfl]; omega⟩
  Xb j := X ^ (j : ℕ)
  Xb_deg j := degree_X_pow _
lemma near_id {α : Type} [Fintype α] : Near (id : α → α) (1 + 1 / 2 ^ 19) := fun a => by
  refine (ClaimLayer.Pr_le_of_card (n := 1) ?_).trans ?_
  · exact card_le_one.2 fun b hb c hc => by simp at hb hc; rw [hb, hc]
  · gcongr; norm_num
lemma near_id_inst {α : Type} {i i' : Fintype α} : @Near α α i i' id (1 + 1 / 2 ^ 19) := by
  obtain rfl := Subsingleton.elim i i'
  exact near_id
/-- All hypotheses of modulus_row_knowledge_b16 hold together at the first parameter row, 64 strata of 1,024, for any Inner. -/
theorem inst {I V' : Type} [Fintype I] [Fintype V'] :
    ∃ (y : Layout (ZMod 2) B16 (Fin 16 × Fin 4) 4 1624) (τ : K128 →ₗ[B16] B16) (pt : Fin 64 × Fin 1024 ↪ B16),
    Nonempty (Coin7 (Fin 64) (Fin 1024) 40) ∧ Nonempty (Theta (ZMod 2) K128) ∧
    ∀ (n : Inner (ZMod 2) K128 (Option (Fin 256) × Fin 8) (Fin 16 × Fin 4) I V' 8) 𝓘,
      Knows (x0 640) y n τ 𝓘 (none, 0) pt (id : Coin7 (Fin 64) (Fin 1024) 40 → _) 9493 15 34
        (Row.errs ⟨4, 1624, 256, 40, 9493, 2393, 640, 262144, 119500, 116000, 111500, 65536, 19⟩ n.dg fun i => #(n.D i)) := by
  obtain ⟨y, -⟩ := layout_exists (k₀ := 1624) (finBasisOfFinrankEq (ZMod 2) B16 (GaloisField.finrank 2 (by norm_num)))
    (X ^ 4 + X : (ZMod 2)[X]) (by monicity!) (by compute_degree!) (by norm_num : 1 ≤ 4)
  have hc : Fintype.card (Fin 64 × Fin 1024) = 2 ^ 16 := by simp
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 64))) (n := 40) (by simp)
  refine ⟨y, (x0 640).κ.coord 0, (Fintype.equivOfCardEq (hc.trans cB.symm)).toEmbedding, ⟨⟨T, hT⟩, 0⟩, ?_, fun n 𝓘 => ?_⟩
  · have := theta_card (F := ZMod 2) (K := K128) (a := 6) (LayerProofs.rank_of_card (by rw [cK]; simp))
    rw [cK, ZMod.card] at this
    exact Fintype.card_pos_iff.1 (by omega)
  · exact modulus_row_knowledge_b16 ⟨4, 1624, 256, 40, 9493, 2393, 640, 262144, 119500, 116000, 111500, 65536, 19⟩
      (rows_hold _ (by simp [rowsMain])) (ZMod.card 2) cB cK (x0 640) y n
      (coord_ne _ _) 𝓘 _ _ hc id near_id_inst
#print axioms bites
#print axioms inst
#print axioms mask_R
#print axioms m_root
end InstanceSpotChecks
