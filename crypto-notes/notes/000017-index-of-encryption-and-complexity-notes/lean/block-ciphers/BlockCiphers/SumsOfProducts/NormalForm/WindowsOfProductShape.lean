import BlockCiphers.SumsOfProducts.BilinearMasks.VectorsSharedByPlayers
import Foundations.Math.Span
import Foundations.Math.TwoPow

/-! In a `Family`, a word of symbols names a window: the span of the pure tensors whose factors lie in the named
spaces at all but at most `z` positions. `Bounded.finrank_window` bounds its dimension. Families are built from
blocks of letters, by joins, and by restriction to teams of positions. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset Module

/-- A family of product-shaped windows on `l` places. -/
structure Family (X : Type) (l W : ℕ) where
  /-- the type of frames -/
  Fr : Type
  /-- the type of symbols -/
  Sy : Type
  [fintypeFr : Fintype Fr]
  [fintypeSy : Fintype Sy]
  [nonemptySy : Nonempty Sy]
  /-- the coordinate that a letter has at a given place -/
  π : Fr → Fin l → X → Fin W
  /-- the space in which rest factors lie -/
  R : Fr → Submodule F2 (X → F2)
  /-- the space of factors that a symbol names at a given place -/
  U : Fr → Fin l → Sy → Submodule F2 (Fin W → F2)
  /-- the upper bound on how many places are exceptional -/
  z : ℕ

attribute [instance] Family.fintypeFr Family.fintypeSy Family.nonemptySy

namespace Family

variable {X : Type} {l l' W : ℕ}

/-- The pure tensor in the frame `φ` whose factors are the `f i` and whose rest factor is `r`. -/
def tensor (𝓕 : Family X l W) (φ : 𝓕.Fr) (f : Fin l → Fin W → F2) (r : X → F2) : X → F2 :=
  fun x => (∏ i, f i (𝓕.π φ i x)) * r x

/-- The window indexed by the word `j`. -/
def window (𝓕 : Family X l W) (j : Fin l → 𝓕.Sy) : Submodule F2 (X → F2) :=
  Submodule.span F2 {g | ∃ (φ : 𝓕.Fr) (Z : Finset (Fin l)) (f : Fin l → Fin W → F2) (r : X → F2),
    #Z ≤ 𝓕.z ∧ (∀ i ∉ Z, f i ∈ 𝓕.U φ i (j i)) ∧ r ∈ 𝓕.R φ ∧ g = 𝓕.tensor φ f r}

theorem tensor_mem_window (𝓕 : Family X l W) {j : Fin l → 𝓕.Sy} {φ : 𝓕.Fr} {Z : Finset (Fin l)}
    {f : Fin l → Fin W → F2} {r : X → F2} (hZ : #Z ≤ 𝓕.z) (hf : ∀ i ∉ Z, f i ∈ 𝓕.U φ i (j i)) (hr : r ∈ 𝓕.R φ) :
    𝓕.tensor φ f r ∈ 𝓕.window j := Submodule.subset_span ⟨φ, Z, f, r, hZ, hf, hr, rfl⟩

/-- In the frame `φ`, the tensor product of the spaces `A i`, one per place, with the rest space. -/
def box (𝓕 : Family X l W) (φ : 𝓕.Fr) (A : Fin l → Submodule F2 (Fin W → F2)) : Submodule F2 (X → F2) :=
  (∏ i, (A i).map (LinearMap.funLeft F2 F2 (𝓕.π φ i))) * 𝓕.R φ

theorem tensor_mem_box (𝓕 : Family X l W) {φ : 𝓕.Fr} {A : Fin l → Submodule F2 (Fin W → F2)}
    {f : Fin l → Fin W → F2} {r : X → F2} (hf : ∀ i, f i ∈ A i) (hr : r ∈ 𝓕.R φ) : 𝓕.tensor φ f r ∈ 𝓕.box φ A := by
  have h : 𝓕.tensor φ f r = (∏ i, LinearMap.funLeft F2 F2 (𝓕.π φ i) (f i)) * r := by
    ext x
    simp [tensor, LinearMap.funLeft_apply]
  rw [h]
  exact Submodule.mul_mem_mul (prod_mem_prod_submodule _ fun i _ => Submodule.mem_map_of_mem (hf i)) hr

theorem spanLE_box (𝓕 : Family X l W) (φ : 𝓕.Fr) [Module.Finite F2 (𝓕.R φ)] {A : Fin l → Submodule F2 (Fin W → F2)}
    {d : Fin l → ℕ} (h : ∀ i, SpanLE (d i) (A i)) : SpanLE ((∏ i, d i) * finrank F2 (𝓕.R φ)) (𝓕.box φ A) :=
  (SpanLE.prod _ fun i _ => (h i).map _).mul (.of_finrank_le le_rfl)

/-- The family has at most `S` frames and at most `n` symbols, its factor spaces have dimension at most `D`,
and its rest spaces have dimension at most `M / W ^ l`. -/
structure Bounded (𝓕 : Family X l W) (S n D M : ℕ) : Prop where
  card_fr : Fintype.card 𝓕.Fr ≤ S
  card_sy : Fintype.card 𝓕.Sy ≤ n
  finrank_U : ∀ φ i a, finrank F2 (𝓕.U φ i a) ≤ D
  finite_R : ∀ φ, Module.Finite F2 (𝓕.R φ)
  finrank_R : ∀ φ, finrank F2 (𝓕.R φ) * W ^ l ≤ M

theorem Bounded.mono {𝓕 : Family X l W} {S S' n n' D D' M : ℕ} (h : 𝓕.Bounded S n D M) (hS : S ≤ S') (hn : n ≤ n')
    (hD : D ≤ D') : 𝓕.Bounded S' n' D' M :=
  ⟨h.card_fr.trans hS, h.card_sy.trans hn, fun φ i a => (h.finrank_U φ i a).trans hD, h.finite_R, h.finrank_R⟩

/-- A bound on the number of windows. -/
theorem Bounded.card_words {𝓕 : Family X l W} {S Λ D M : ℕ} (h : 𝓕.Bounded S (W ^ Λ) D M) :
    Fintype.card (Fin l → 𝓕.Sy) ≤ W ^ (l * Λ) := card_fun_le_pow h.card_sy l

/-- Each window is a sum of tensor products, indexed by a frame and an exceptional set. -/
theorem Bounded.spanLE_window {𝓕 : Family X l W} {S n D M : ℕ} (h : 𝓕.Bounded S n D M) (hD : 1 ≤ D) (hW : 1 ≤ W)
    (j : Fin l → 𝓕.Sy) : SpanLE (S * 2 ^ l * (W ^ 𝓕.z * D ^ l * (M / W ^ l))) (𝓕.window j) := by
  have hbox (c : 𝓕.Fr × {Z : Finset (Fin l) // #Z ≤ 𝓕.z}) : SpanLE (W ^ 𝓕.z * D ^ l * (M / W ^ l))
      (𝓕.box c.1 fun i => if i ∈ c.2.1 then ⊤ else 𝓕.U c.1 i (j i)) := by
    obtain ⟨φ, Z, hZ⟩ := c
    have := h.finite_R φ
    refine (𝓕.spanLE_box φ (d := fun i => (if i ∈ Z then W else 1) * D) fun i => ?_).mono ?_ le_rfl
    · split_ifs
      · exact .of_finrank_le (by simpa using Nat.le_mul_of_pos_right W hD)
      · exact .of_finrank_le (by simpa using h.finrank_U φ i (j i))
    · have hR := (Nat.le_div_iff_mul_le (Nat.pow_pos hW)).2 (h.finrank_R φ)
      simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, card_univ, Fintype.card_fin]
      gcongr
  refine (SpanLE.iSup hbox).mono (Nat.mul_le_mul_right _ ?_) (Submodule.span_le.2 ?_)
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul h.card_fr ((Fintype.card_subtype_le _).trans_eq (by simp))
  · rintro _ ⟨φ, Z, f, r, hZ, hf, hr, rfl⟩
    refine Submodule.mem_iSup_of_mem (φ, ⟨Z, hZ⟩) (𝓕.tensor_mem_box (fun i => ?_) hr)
    split_ifs with hi
    · trivial
    · exact hf i hi

theorem Bounded.finrank_window {𝓕 : Family X l W} {S n D M : ℕ} (h : 𝓕.Bounded S n D M) (hD : 1 ≤ D) (hW : 1 ≤ W)
    (j : Fin l → 𝓕.Sy) : finrank F2 (𝓕.window j) * W ^ l ≤ S * 2 ^ l * W ^ 𝓕.z * D ^ l * M :=
  calc finrank F2 (𝓕.window j) * W ^ l ≤ S * 2 ^ l * (W ^ 𝓕.z * D ^ l * (M / W ^ l)) * W ^ l :=
        Nat.mul_le_mul_right _ (h.spanLE_window hD hW j).finrank_le
    _ = S * 2 ^ l * W ^ 𝓕.z * D ^ l * (M / W ^ l * W ^ l) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- Blocks of letters, specified by an injection of the letters into pairs of a word and a block number. -/
@[reducible] def blocks [Nonempty (Fin W)] {n : ℕ} (e : X ↪ (Fin l → Fin W) × Fin n) : Family X l W where
  Fr := Unit
  Sy := Fin W
  π _ i x := (e x).1 i
  R _ := LinearMap.range (LinearMap.funLeft F2 F2 fun x => (e x).2)
  U _ _ a := Submodule.span F2 {Pi.single a 1}
  z := 0

theorem bounded_blocks [Nonempty (Fin W)] {N : ℕ} (h : W ^ l ≤ N) (e : X ↪ (Fin l → Fin W) × Fin (N / W ^ l + 1)) :
    (blocks e).Bounded 1 W 1 (2 * N) := by
  refine ⟨(Fintype.card_unit_le le_rfl), (Fintype.card_fin W).le, fun _ _ _ => (SpanLE.span_singleton _).finrank_le,
    fun _ => inferInstance, fun _ => ?_⟩
  refine (Nat.mul_le_mul_right _ (LinearMap.finrank_range_le _)).trans ?_
  rw [finrank_fin_fun, add_mul, one_mul, two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) h

theorem single_mem_window_blocks [Nonempty (Fin W)] [DecidableEq X] {n : ℕ} (e : X ↪ (Fin l → Fin W) × Fin n)
    (x : X) : Pi.single x 1 ∈ (blocks e).window (e x).1 := by
  convert (blocks e).tensor_mem_window (φ := ()) (Z := ∅) (f := fun i => Pi.single ((e x).1 i) 1) le_rfl
    (fun _ _ => Submodule.mem_span_singleton_self _) ⟨Pi.single (e x).2 1, rfl⟩
  ext y
  have hxy : y = x ↔ (e y).2 = (e x).2 ∧ ∀ i, (e y).1 i = (e x).1 i := by
    rw [← e.injective.eq_iff, Prod.ext_iff, funext_iff, and_comm]
  simp [tensor, LinearMap.funLeft_apply, Pi.single_apply, prod_boole, ← ite_and, hxy]

theorem le_card_blocks (N : ℕ) (hW : 1 ≤ W) : N ≤ Fintype.card ((Fin l → Fin W) × Fin (N / W ^ l + 1)) := by
  simpa using (Nat.lt_mul_div_succ _ (Nat.pow_pos hW)).le

/-- The join of several families. -/
def join {H : ℕ} (𝓕 : Fin H → Family X l W) (z : ℕ) : Family X l W where
  Fr := Σ i, (𝓕 i).Fr
  Sy := ∀ i, (𝓕 i).Sy
  π φ := (𝓕 φ.1).π φ.2
  R φ := (𝓕 φ.1).R φ.2
  U φ p a := (𝓕 φ.1).U φ.2 p (a φ.1)
  z := z

theorem window_le_join {H z : ℕ} (𝓕 : Fin H → Family X l W) (hz : ∀ i, (𝓕 i).z ≤ z) (j : Fin l → ∀ i, (𝓕 i).Sy)
    (i : Fin H) : (𝓕 i).window (fun p => j p i) ≤ (join 𝓕 z).window j := by
  refine Submodule.span_mono ?_
  rintro _ ⟨φ, Z, f, r, hZ, hf, hr, rfl⟩
  exact ⟨⟨i, φ⟩, Z, f, r, hZ.trans (hz i), hf, hr, rfl⟩

theorem Bounded.join {H z S n D M : ℕ} {𝓕 : Fin H → Family X l W} (h : ∀ i, (𝓕 i).Bounded S n D M) :
    (join 𝓕 z).Bounded (H * S) (n ^ H) D M where
  card_fr := Fintype.card_sigma.trans_le ((sum_le_card_nsmul _ _ S fun i _ => (h i).card_fr).trans_eq (by simp))
  card_sy := Fintype.card_pi.trans_le ((prod_le_pow_card _ _ n fun i _ => (h i).card_sy).trans_eq (by simp))
  finrank_U φ p a := (h φ.1).finrank_U φ.2 p (a φ.1)
  finite_R φ := (h φ.1).finite_R φ.2
  finrank_R φ := (h φ.1).finrank_R φ.2

/-- The family on the places belonging to the teams `I k`; the remaining places are absorbed into the rest. -/
def team {K : ℕ} (𝓕 : Family X l W) (I : Fin K → (Fin l' ↪ Fin l)) (z : ℕ) : Family X l' W where
  Fr := 𝓕.Fr × Fin K
  Sy := 𝓕.Sy
  π φ p := 𝓕.π φ.1 (I φ.2 p)
  R φ := Submodule.span F2 {g | ∃ (f : Fin l → Fin W → F2) (r : X → F2),
    (∀ p, f (I φ.2 p) = 1) ∧ r ∈ 𝓕.R φ.1 ∧ g = 𝓕.tensor φ.1 f r}
  U φ p a := 𝓕.U φ.1 (I φ.2 p) a
  z := z

/-- The rest space of a team, which has absorbed the places outside the team. -/
theorem spanLE_team_R {K z : ℕ} (𝓕 : Family X l W) (I : Fin K → (Fin l' ↪ Fin l)) (φ : 𝓕.Fr) (k : Fin K)
    [Module.Finite F2 (𝓕.R φ)] : SpanLE (W ^ (l - l') * finrank F2 (𝓕.R φ)) ((𝓕.team I z).R (φ, k)) := by
  refine (𝓕.spanLE_box φ (A := fun i => if i ∈ (univ.map (I k))ᶜ then ⊤ else Submodule.span F2 {1})
    (d := fun i => if i ∈ (univ.map (I k))ᶜ then W else 1) fun i => ?_).mono ?_ (Submodule.span_le.2 ?_)
  · split_ifs
    · exact .of_finrank_le (by simp)
    · exact .span_singleton _
  · rw [prod_ite_mem, univ_inter, prod_const, card_compl]
    simp
  · rintro _ ⟨f, r, hf, hr, rfl⟩
    refine 𝓕.tensor_mem_box (fun i => ?_) hr
    split_ifs with hi
    · trivial
    · obtain ⟨p, -, rfl⟩ := mem_map.1 (notMem_compl.1 hi)
      exact (hf p).symm ▸ Submodule.mem_span_singleton_self _

theorem Bounded.team {K z S n D M : ℕ} {𝓕 : Family X l W} (h : 𝓕.Bounded S n D M) (I : Fin K → (Fin l' ↪ Fin l)) :
    (𝓕.team I z).Bounded (S * K) n D M where
  card_fr := (Fintype.card_prod 𝓕.Fr (Fin K)).trans_le (Nat.mul_le_mul h.card_fr (Fintype.card_fin K).le)
  card_sy := h.card_sy
  finrank_U φ p a := h.finrank_U φ.1 (I φ.2 p) a
  finite_R φ := have := h.finite_R φ.1; (𝓕.spanLE_team_R I φ.1 φ.2).finite
  finrank_R φ := by
    have := h.finite_R φ.1
    have hl : l' ≤ l := by simpa using Fintype.card_le_of_embedding (I φ.2)
    refine (Nat.mul_le_mul_right _ (𝓕.spanLE_team_R I φ.1 φ.2).finrank_le).trans ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hl, mul_comm]
    exact h.finrank_R φ.1

/-- A pure tensor, rewritten in the frame of a team. -/
theorem tensor_eq_tensor_team {K z : ℕ} (𝓕 : Family X l W) (I : Fin K → (Fin l' ↪ Fin l)) (φ : 𝓕.Fr) (k : Fin K)
    (f : Fin l → Fin W → F2) (r : X → F2) : 𝓕.tensor φ f r = (𝓕.team I z).tensor (φ, k) (fun p => f (I k p))
      (𝓕.tensor φ (fun i => if i ∈ (univ.map (I k))ᶜ then f i else 1) r) := by
  ext x
  simp only [tensor, team, ite_apply, Pi.one_apply, prod_ite_mem, univ_inter, ← mul_assoc]
  rw [← prod_mul_prod_compl (univ.map (I k)), prod_map]

theorem window_le_shared_team {K z g : ℕ} (𝓕 : Family X l W) (I : Fin K → (Fin l' ↪ Fin l))
    (hI : ∀ Z : Finset (Fin l), #Z ≤ 𝓕.z → #{k | z < #{p | I k p ∈ Z}} ≤ g) (j : Fin l → 𝓕.Sy) :
    𝓕.window j ≤ Shared g fun k => 𝓕.window j ⊓ (𝓕.team I z).window fun p => j (I k p) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨φ, Z, f, r, hZ, hf, hr, rfl⟩
  refine mem_shared (le_trans ?_ (hI Z hZ))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun k hk => ?_
  by_contra hk'
  refine hk ⟨𝓕.tensor_mem_window hZ hf hr, ?_⟩
  rw [𝓕.tensor_eq_tensor_team (z := z) I φ k]
  exact tensor_mem_window _ (Z := {p | I k p ∈ Z}) (by simpa [team] using hk') (fun p hp => hf _ (by simpa using hp))
    (Submodule.subset_span ⟨_, r, fun p => by simp, hr, rfl⟩)

end Family

end Pke.NormalForm
