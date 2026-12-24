import ProjectedQuotients.ModuleBasics
import Support.EndBound
import Support.LevelLemmas
/-! A fixed list, and the bound `sp1` of `general_sample_names`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_nonneg)

lemma union_le {Ω β : Type} [Fintype Ω] (L : Finset β) (ev : β → Ω → Prop) {c : β → ℝ}
    (h : ∀ b ∈ L, Pr (ev b) ≤ c b) {p : Ω → Prop} (hp : ∀ o, p o → ∃ b ∈ L, ev b o) : Pr p ≤ ∑ b ∈ L, c b := by
  have := PolyMultLevels.Pr_count L ev (Bad := p) one_pos fun o ho => by
    obtain ⟨b, h1, h2⟩ := hp o ho
    exact card_pos.2 ⟨b, mem_filter.2 ⟨h1, h2⟩⟩
  exact this.trans (by simpa using sum_le_sum h)

lemma union_le' {Ω β : Type} [Fintype Ω] (L : Finset β) (ev : β → Ω → Prop) {c N : ℝ} (hc : 0 ≤ c)
    (hN : (#L : ℝ) ≤ N) (h : ∀ b ∈ L, Pr (ev b) ≤ c) {p : Ω → Prop} (hp : ∀ o, p o → ∃ b ∈ L, ev b o) :
    Pr p ≤ N * c :=
  (union_le L ev (c := fun _ => c) h hp).trans (by rw [sum_const, nsmul_eq_mul]; gcongr)

lemma Pr_le_Ex {Ω : Type} [Fintype Ω] {p : Ω → Prop} {f : Ω → ℝ} (h0 : ∀ o, 0 ≤ f o) (h : ∀ o, p o → 1 ≤ f o) :
    Pr p ≤ Ex f := by
  rw [PolyMultLevels.Pr_eq_sum, Ex]
  gcongr with o
  split_ifs with e
  exacts [h o e, h0 o]

variable {B : Type} [Field B] [Fintype B]
lemma Q_gt : (1 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.one_lt_card

section
variable {V V' : Type} [AddCommGroup V] [Module B V] [AddCommGroup V'] [Module B V']

lemma lines (E : Submodule B V) [FiniteDimensional B E] : ∃ L : Finset V,
    (#L : ℝ) ≤ Fintype.card B ^ finrank B E / (Fintype.card B - 1) ∧
    ∀ a ∈ E, a ≠ 0 → ∃ c : B, c ≠ 0 ∧ c • a ∈ L := by
  have : Finite E := Module.finite_of_finite B
  have : Fintype (Projectivization B E) := Fintype.ofFinite _
  refine ⟨univ.image fun p : Projectivization B E => (p.rep : V), ?_, fun a ha h0 => ?_⟩
  · have h := Projectivization.card' B E
    rw [Module.natCard_eq_pow_finrank (K := B), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have q := Q_gt (B := B)
    rw [le_div_iff₀ (by linarith)]
    have h' : (Fintype.card B : ℝ) ^ finrank B E =
        Fintype.card (Projectivization B E) * (Fintype.card B - 1) + 1 := by
      have := congrArg (Nat.cast : ℕ → ℝ) h
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_pow, Nat.cast_one] at this
    have h2 : (#(univ.image fun p : Projectivization B E => (p.rep : V)) : ℝ) ≤
        Fintype.card (Projectivization B E) := by exact_mod_cast card_image_le
    nlinarith
  · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep B (⟨a, ha⟩ : E) (by simpa using h0)
    exact ⟨c, c.ne_zero, mem_image.2 ⟨_, mem_univ _, (congrArg Subtype.val hc).symm⟩⟩

/-- a fixed list meets the image of every subspace of codimension at most `ν` -/
lemma meet (f : V →ₗ[B] V') (𝒲 : Submodule B V) [FiniteDimensional B 𝒲] (ν : ℕ) : ∃ L : Finset V',
    (#L : ℝ) ≤ Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ 𝒦 ≤ 𝒲, finrank B 𝒲 ≤ finrank B 𝒦 + ν → (∃ a ∈ 𝒦, f a ≠ 0) → ∃ a ∈ 𝒦, f a ≠ 0 ∧ f a ∈ L := by
  have q := Q_gt (B := B)
  suffices ∃ E ≤ 𝒲.map f, finrank B E ≤ ν + 1 ∧
      ∀ 𝒦 ≤ 𝒲, finrank B 𝒲 ≤ finrank B 𝒦 + ν → (∃ a ∈ 𝒦, f a ≠ 0) → ∃ a ∈ 𝒦, f a ≠ 0 ∧ f a ∈ E by
    obtain ⟨E, h1, h2, h3⟩ := this
    have := Submodule.finiteDimensional_of_le h1
    obtain ⟨L, l1, l2⟩ := lines E
    refine ⟨L, l1.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ q.le h2) (by linarith)),
      fun 𝒦 k1 k2 k3 => ?_⟩
    obtain ⟨a, a1, a2, a3⟩ := h3 𝒦 k1 k2 k3
    obtain ⟨c, c1, c2⟩ := l2 _ a3 a2
    exact ⟨c • a, 𝒦.smul_mem _ a1, by simp [c1, a2], by simpa using c2⟩
  by_cases h : finrank B (𝒲.map f) ≤ ν + 1
  · exact ⟨_, le_rfl, h, fun 𝒦 k1 _ ⟨a, a1, a2⟩ => ⟨a, a1, a2, ⟨a, k1 a1, rfl⟩⟩⟩
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (not_le.1 h).le
  have hg' := hg.map' (𝒲.map f).subtype (Submodule.ker_subtype _)
  have e1 := finrank_span_eq_card hg'
  have le : Submodule.span B (Set.range ((𝒲.map f).subtype ∘ g)) ≤ 𝒲.map f :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (g i).2)
  rw [Fintype.card_fin] at e1
  refine ⟨_, le, e1.le, fun 𝒦 k1 k2 _ => ?_⟩
  generalize Submodule.span B (Set.range ((𝒲.map f).subtype ∘ g)) = E at *
  have := Submodule.finiteDimensional_of_le k1
  have := Submodule.finiteDimensional_of_le le
  have r1 := SampledLists.rank_null f 𝒲
  have r2 := SampledLists.rank_null f 𝒦
  have r3 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f) k1)
  have r4 := Submodule.finrank_sup_add_finrank_inf_eq (𝒦.map f) E
  have r5 := Submodule.finrank_mono (sup_le (Submodule.map_mono (f := f) k1) le)
  have : 𝒦.map f ⊓ E ≠ ⊥ := fun z => by rw [z, finrank_bot] at r4; omega
  obtain ⟨_, ⟨⟨a, a1, rfl⟩, a2⟩, a3⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨a, a1, a3, a2⟩
end

variable {W ι : Type} [Fintype W] [Fintype ι] {d : ℕ} {x : ι → B} {U : ι → W → B} {T : Finset ι} {j : ℕ}

lemma VS_eq (hc : #T = d + j) : VS d x U T = Lev d x U T j := by rw [VS, hc, Nat.add_sub_cancel_left]
lemma Lev_fin (hT : Tr x T) (hc : d + j ≤ #T) : FiniteDimensional B (Lev d x U T j) :=
  Lev_eq (d := d) (x := x) (U := U) T j ▸ (SampledLists.Vs_top hT hc).1

lemma Z_bvec (hT : Tr x T) {a b : Vec B W} (ha : a ∈ Lev d x U T j) (hb : b ∈ Lev d x U T j) (i : W) :
    Z x T * bvec x T a b i = a.1 * b.2 i - b.1 * a.2 i := by
  rw [Lev_eq] at ha hb
  rw [bvec_eq, Z_eq, ← SampledLists.cross_beta hT hb ha i]
  simp [PinProtocolCounts.cross, mul_comm]

lemma bvec_deg (hc : #T = d + j) {a b : Vec B W} (ha : a ∈ Lev d x U T j) (hb : b ∈ Lev d x U T j) (i : W) :
    (bvec x T a b i).natDegree ≤ j - 2 := by
  rw [Lev_eq] at ha hb
  exact bvec_eq (x := x) T a b ▸ SampledLists.beta_deg hc hb ha i

lemma bvec_ne (hT : Tr x T) {a b : Vec B W} (ha : a ∈ Lev d x U T j) (hb : b ∈ Lev d x U T j)
    (h : PinProtocolCounts.cross a b ≠ 0) : bvec x T a b ≠ 0 := fun z => h (funext fun i => by
  have := Z_bvec hT ha hb i
  rw [z] at this
  simp only [PinProtocolCounts.cross, Pi.zero_apply, mul_zero] at *
  linear_combination this)

lemma bvec_defect {R : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R]
    (ψ : W → R) (v : R) (hT : Tr x T) {a b : Vec B W} (ha : a ∈ Lev d x U T j) (hb : b ∈ Lev d x U T j) :
    Z x T • ∑ i, bvec x T a b i • ψ i = a.1 • defect ψ v b - b.1 • defect ψ v a := by
  simp only [smul_sum, ← mul_smul, Z_bvec hT ha hb, defect_apply, smul_sub, sub_smul, sum_sub_distrib,
    mul_comm b.1 a.1]
  abel

/-- the fixed list -/
theorem fixed_list (hT : Tr x T) (hc : #T = d + j) {𝒲 : Submodule B (Vec B W)} (hW : 𝒲 ≤ Lev d x U T j)
    {a : Vec B W} (ha : a ∈ 𝒲) (h0 : a ≠ 0) (ν : ℕ) : ∃ L : Finset (W → B[X]),
    (#L : ℝ) ≤ Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) ∧
    ∀ 𝒦 ≤ 𝒲, Rank2 𝒦 → finrank B 𝒲 ≤ finrank B 𝒦 + ν → ∃ b ∈ 𝒦, PinProtocolCounts.cross a b ≠ 0 ∧ bvec x T a b ∈ L := by
  have := Lev_fin (U := U) hT hc.ge
  have := Submodule.finiteDimensional_of_le hW
  obtain ⟨L, l1, l2⟩ := meet (SampledLists.crL a) 𝒲 ν
  refine ⟨L.image fun c i => (-c i) /ₘ Z x T, le_trans (by exact_mod_cast card_image_le) l1,
    fun 𝒦 k1 k2 k3 => ?_⟩
  obtain ⟨b, b1, b2, b3⟩ := l2 𝒦 k1 k3 (SampledLists.ex_cross ((rank2_iff hT hc.ge (k1.trans hW)).1 k2)
    fun z => h0 (Lev_det hT hc.ge (hW ha) z))
  refine ⟨b, b1, b2, mem_image.2 ⟨_, b3, funext fun i => ?_⟩⟩
  simp [SampledLists.crL, PinProtocolCounts.cross, bvec, mul_comm]

variable {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
  [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}

lemma one_list (hg : ∀ o, Gap B (R o) 2) (hT : Tr x T) (hc : #T = d + j) {𝒲 : Submodule B (Vec B W)}
    (hW : 𝒲 ≤ Lev d x U T j) {a : Vec B W} (ha : a ∈ 𝒲) (h0 : a ≠ 0) (ν m : ℕ) {p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ b : W → B[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ j - 2) →
      Pr (fun o => ord B (∑ i, b i • ψ o i) ≤ m) ≤ p) :
    Pr (fun o => ∃ v : R o, ∃ 𝒦 ≤ 𝒲, Rank2 𝒦 ∧ finrank B 𝒲 ≤ finrank B 𝒦 + ν ∧
      ∀ b ∈ 𝒦, ord B (a.1 • defect (ψ o) v b - b.1 • defect (ψ o) v a) ≤ m) ≤
      Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) * p := by
  obtain ⟨L, l1, l2⟩ := fixed_list hT hc hW ha h0 ν
  refine union_le' L (fun b o => (b ≠ 0 ∧ ∀ i, (b i).natDegree ≤ j - 2) ∧ ord B (∑ i, b i • ψ o i) ≤ m)
    p0 l1 (fun b _ => ?_) ?_
  · by_cases h : b ≠ 0 ∧ ∀ i, (b i).natDegree ≤ j - 2
    · exact (Pr_mono fun _ e => e.2).trans (hp b h.1 h.2)
    · rw [Pr_false fun _ e => h e.1]; exact p0
  · rintro o ⟨v, 𝒦, k1, k2, k3, k4⟩
    obtain ⟨b, b1, b2, b3⟩ := l2 𝒦 k1 k2 k3
    refine ⟨_, b3, ⟨bvec_ne hT (hW ha) (hW (k1 b1)) b2, bvec_deg hc (hW ha) (hW (k1 b1))⟩, ?_⟩
    rw [← inv_smul ((hg o).Z x T) (∑ i, _), bvec_defect (ψ o) v hT (hW ha) (hW (k1 b1))]
    exact (ord_map_le _ _).trans (k4 b b1)

lemma mem_kerOn {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M]
    {ψ : W → M} {v : M} {𝒲 : Submodule B (Vec B W)} {φ : Vec B W} :
    φ ∈ kerOn ψ v 𝒲 ↔ φ ∈ 𝒲 ∧ defect ψ v φ = 0 := Iff.rfl

lemma two_lists (hg : ∀ o, Gap B (R o) 2) (hT : Tr x T) (hc : #T = d + j) {𝒲 𝒲' : Submodule B (Vec B W)}
    (hW : 𝒲 ≤ Lev d x U T j) (hW' : 𝒲' ≤ 𝒲) (ν ν' : ℕ) {p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ b : W → B[X], b ≠ 0 → (∀ i, (b i).natDegree ≤ j - 2) →
      Pr (fun o => ord B (∑ i, b i • ψ o i) ≤ 0) ≤ p) :
    Pr (fun o => ∃ v : R o, Rank2 (kerOn (ψ o) v 𝒲) ∧ finrank B 𝒲 ≤ finrank B (kerOn (ψ o) v 𝒲) + ν ∧
      kerOn (ψ o) v 𝒲' ≠ ⊥ ∧ finrank B 𝒲' ≤ finrank B (kerOn (ψ o) v 𝒲') + ν') ≤
      Fintype.card B ^ (ν' + 1) / (Fintype.card B - 1) *
        (Fintype.card B ^ (ν + 1) / (Fintype.card B - 1) * p) := by
  have q := Q_gt (B := B)
  have q' : (0 : ℝ) < Fintype.card B - 1 := by linarith
  have := Lev_fin (U := U) hT hc.ge
  have := Submodule.finiteDimensional_of_le (hW'.trans hW)
  obtain ⟨L, l1, l2⟩ := meet LinearMap.id 𝒲' ν'
  refine union_le' L (fun a o => (a ∈ 𝒲 ∧ a ≠ 0) ∧ ∃ v : R o, ∃ 𝒦 ≤ 𝒲, Rank2 𝒦 ∧
      finrank B 𝒲 ≤ finrank B 𝒦 + ν ∧
      ∀ b ∈ 𝒦, ord B (a.1 • defect (ψ o) v b - b.1 • defect (ψ o) v a) ≤ 0)
    (by positivity) l1 (fun a _ => ?_) ?_
  · by_cases h : a ∈ 𝒲 ∧ a ≠ 0
    · exact (Pr_mono fun _ e => e.2).trans (one_list hg hT hc hW h.1 h.2 ν 0 p0 hp)
    · rw [Pr_false fun _ e => h e.1]; positivity
  · rintro o ⟨v, k1, k2, k3, k4⟩
    obtain ⟨a, a1, a2, a3⟩ := l2 _ inf_le_left k4 (Submodule.exists_mem_ne_zero_of_ne_bot k3)
    refine ⟨a, a3, ⟨hW' a1.1, a2⟩, v, _, inf_le_left, k1, k2, fun b hb => ?_⟩
    rw [(mem_kerOn.1 a1).2, (mem_kerOn.1 hb).2, Nat.le_zero, ord_eq_zero]; simp

lemma Rank2.ne_bot {𝒦 : Submodule B (Vec B W)} (h : Rank2 𝒦) : 𝒦 ≠ ⊥ := by
  rintro rfl
  obtain ⟨a, ha, b, -, e⟩ := h
  exact e.ne_zero 0 (by simpa using ha)

lemma Col.pr_zero {db : ℕ} {ω col : ℝ} (h : Col B ψ db ω col) (h0 : 0 ≤ ω) (b : W → B[X]) (hb : b ≠ 0)
    (hd : ∀ i, (b i).natDegree ≤ db) : Pr (fun o => ord B (∑ i, b i • ψ o i) ≤ 0) ≤ col :=
  (Pr_le_Ex (fun _ => by positivity) fun o e => by rw [Nat.le_zero.1 e, pow_zero]).trans (h.2 b hb hd)

/-- `sp1` is a bound `Sp` -/
theorem sp_one (hg : ∀ o, Gap B (R o) 2) {col : ℝ} (h : Col B ψ (j - 2) 0 col) (ν : ℕ) :
    Sp d x U ψ j ν (sp1 (Fintype.card B) ν col) := by
  refine ⟨mul_nonneg (sq_nonneg _) h.1, fun T hT hc => ?_⟩
  refine (Pr_mono ?_).trans ((two_lists (U := U) hg hT hc (VS_eq hc).le le_rfl ν ν h.1 (h.pr_zero le_rfl)).trans
    (le_of_eq (by rw [sp1]; ring)))
  exact fun o ⟨v, k1, k2⟩ => ⟨v, k2, k1, k2.ne_bot, k1⟩
end ProjQuotientTest
