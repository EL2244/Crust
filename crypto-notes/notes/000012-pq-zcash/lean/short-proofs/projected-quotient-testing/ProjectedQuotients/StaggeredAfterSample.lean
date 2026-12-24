import ProjectedQuotients.StaggeredItemPairs
/-! `staggered_test`: after the sample and `v`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false Pr_or_le Pr_count rep rep_spec)
open PinProtocolCounts (cross)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  (d : ℕ) (x : ι → B) (U : ι → W → B) (ξ : K) (ψ : W → K) (v : K) (As r ρ₁ ν₀ ρ₂ : ℕ) (low : Finset (ℕ × ℕ))
  (P₀ P₁ : Submodule B[X] (Vec B W)) (φ₀ : Vec B W)

local notation "ψ₀" => fun i => AEval.of B K ξ (ψ i)
local notation "v₀" => AEval.of B K ξ v
local notation "QQ" => (Fintype.card B : ℝ)

lemma Pr_or {Ω : Type} [Fintype Ω] {E F : Ω → Prop} {a b : ℝ} (h : Pr E ≤ a) (h' : Pr F ≤ b) :
    Pr (fun o => E o ∨ F o) ≤ a + b := (Pr_or_le _ _).trans (add_le_add h h')
lemma Ex_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) : Ex (fun o => f o + g o) = Ex f + Ex g := by
  simp only [Ex, sum_add_distrib, add_div]
lemma le_mx {α : Type} {s : Finset α} (f : α → ℝ) {a : α} (h : a ∈ s) : f a ≤ mx s f :=
  (le_fold_max _).2 (.inr ⟨a, h, le_rfl⟩)
lemma mx_nonneg {α : Type} (s : Finset α) (f : α → ℝ) : 0 ≤ mx s f := (le_fold_max _).2 (.inl le_rfl)

def Pass (T : Finset ι) (γ₀ : K) : Prop := ∃ g₁ ∈ degreeLT B d, ∀ p ∈ T, Agrees1 x U ξ ψ v γ₀ g₁ p
noncomputable def cnt (Ts : Finset (Finset ι)) (γ₀ : K) : ℝ := #{T ∈ Ts | Pass d x U ξ ψ v T γ₀}
noncomputable def I1 : Finset (Finset ι) :=
  {T ∈ powersetCard (d + (r + 1)) univ | Tr x T ∧ r + 1 ≤ cost d x U ∅ ψ₀ v₀ T}
noncomputable def I2 (ν : ℕ) : Finset (Finset ι) :=
  {T ∈ powersetCard (d + (ν + 2)) univ | Tr x T ∧ cost d x U ∅ ψ₀ v₀ T = ν ∧ Rank2 (NS d x U ∅ ψ₀ v₀ T)}
noncomputable def I2' (ν : ℕ) : Finset (Finset ι) :=
  {T ∈ powersetCard (d + (ν + 2)) univ | Tr x T ∧ cost d x U ∅ ψ₀ v₀ T = ν ∧ Rank2 (NS d x U ∅ ψ₀ v₀ T) ∧
    SampledLists.satX (Submodule.span B[X] (NS d x U ∅ ψ₀ v₀ T : Set (Vec B W))) ≠ P₀}
noncomputable def I3 (ν : ℕ) : Finset (Finset ι) :=
  {S | cost d x U ∅ ψ₀ v₀ S = ν ∧ ∃ φ ≠ φ₀, IsFrac φ ∧ Wh d x U ∅ ψ₀ v₀ As φ S}
noncomputable def I3' : Finset (Finset ι) :=
  {S ∈ powersetCard As univ | Tr x S ∧ ρ₂ ≤ cost d x U ∅ ψ₀ v₀ S ∧ ρ₂ ≤ r}
noncomputable def HH : Finset (Vec B W) :=
  {φ ∈ cands d x U As r | (nrm d φ, miss x U As φ) ∉ low ∧ defect ψ₀ v₀ φ = 0 ∧ φ ∉ P₁}
variable {ξ} in
noncomputable def I4 (hξ : IsGenerator B ξ) (φ : Vec B W) (γ₀ : K) : Finset (Finset ι) :=
  {T ∈ powersetCard (miss x U As φ) univ | EvItem d x U ψ₀ v₀ φ T (gam1 hξ W γ₀)}

variable {ξ} in
/-- `∑ p' · share` over the other passing items -/
noncomputable def mass (hξ : IsGenerator B ξ) (γ₀ : K) : ℝ :=
  1 / (QQ ^ (r + 1) * (As - (r + 1)).choose d) * cnt d x U ξ ψ v (I1 d x U ξ ψ v r) γ₀ +
  (∑ ν ∈ costs d As r with ν < ρ₁, 1 / (QQ ^ ν * (As - ν - 2).choose d) * cnt d x U ξ ψ v (I2 d x U ξ ψ v ν) γ₀ +
  (∑ ν ∈ costs d As r with ρ₁ ≤ ν, 1 / (QQ ^ ν * (As - ν - 2).choose d) * cnt d x U ξ ψ v (I2' d x U ξ ψ v P₀ ν) γ₀ +
  (∑ ν ∈ Ico ν₀ ρ₂, 1 / (QQ ^ (As - d) * (1 : ℕ)) * cnt d x U ξ ψ v (I3 d x U ξ ψ v As φ₀ ν) γ₀ +
  (1 / (QQ ^ (As - d) * (1 : ℕ)) * cnt d x U ξ ψ v (I3' d x U ξ ψ v As r ρ₂) γ₀ +
  ∑ φ ∈ HH d x U ξ ψ v As r low P₁, 1 / QQ ^ (nrm d φ + miss x U As φ) * #(I4 d x U ψ v As hξ φ γ₀)))))

/-- an item of `Pl` passes -/
def BPass (Pl : Submodule B[X] (Vec B W)) (ν : ℕ) (γ₀ : K) : Prop := (∃ a ∈ Pl, a.1 ≠ 0) ∧
  ∃ T, ν ≤ #T ∧ Pr (JJ d x U ξ ψ v Pl T) ≤ 1 / QQ ^ ν ∧ JJ d x U ξ ψ v Pl T γ₀
def BH (γ₀ : K) : Prop := ∃ u ∈ range (r + 1), ∃ T ∈ powersetCard u (univ : Finset ι),
  (∃ i, (i, u) ∈ types r \ low ∧ Pr (JJ d x U ξ ψ v P₁ T) ≤ 1 / QQ ^ (i + u)) ∧ JJ d x U ξ ψ v P₁ T γ₀

variable {d x U ξ ψ v As r ρ₁ ν₀ ρ₂ low P₀ P₁ φ₀} {n : ℕ} (hξ : IsGenerator B ξ)
lemma card_pow (hn : Fintype.card ι ≤ n) (m : ℕ) (p : Finset ι → Prop) {_ : DecidablePred p} :
    (#{T ∈ powersetCard m univ | p T} : ℝ) ≤ n.choose m := by
  exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))

lemma Pr_BH (hn : Fintype.card ι ≤ n) (hr : r ≤ n) : Pr (BH d x U ξ ψ v r low P₁) ≤
    ∑ u ∈ range (r + 1), mx {t ∈ types r \ low | t.2 = u} (ws (Fintype.card B) n 1) := by
  refine union_le _ _ (fun u hu => ?_) fun _ h => h
  have c0 : (0 : ℝ) < n.choose u := by exact_mod_cast Nat.choose_pos (by have := mem_range.1 hu; omega)
  have m0 := mx_nonneg {t ∈ types r \ low | t.2 = u} (ws (Fintype.card B) n 1)
  refine (union_le' _ _ (N := n.choose u) (div_nonneg m0 c0.le)
    (by exact_mod_cast (card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn)) (fun T _ => ?_)
    fun _ h => h).trans (le_of_eq (mul_div_cancel₀ _ c0.ne'))
  by_cases h : ∃ i, (i, u) ∈ types r \ low ∧ Pr (JJ d x U ξ ψ v P₁ T) ≤ 1 / QQ ^ (i + u)
  · obtain ⟨i, a, b⟩ := h
    refine (Pr_mono fun _ h => h.2).trans (b.trans ((le_div_iff₀ c0).2 (le_trans (le_of_eq ?_)
      (le_mx _ (mem_filter.2 ⟨a, rfl⟩)))))
    simp [ws, div_eq_inv_mul]
  · rw [Pr_false fun _ a => h a.1]; exact div_nonneg m0 c0.le

include hξ
lemma Pr_BPass (hn : Fintype.card ι ≤ n) (Pl : Submodule B[X] (Vec B W)) (ν : ℕ) :
    Pr (BPass d x U ξ ψ v Pl ν) ≤ ws (Fintype.card B) n 1 (0, ν) := by
  by_cases h : ∃ a ∈ Pl, a.1 ≠ 0
  · exact (Pr_mono fun _ h => h.2).trans (unionStaggered hξ hn h ν)
  · rw [Pr_false fun _ a => h a.1]; unfold ws; positivity

lemma Ex_cnt (he : 2 ≤ finrank B K) {Ts : Finset (Finset ι)} {ν : ℕ}
    (h : ∀ T ∈ Ts, Tr x T ∧ d ≤ #T ∧ ν ≤ cost d x U ∅ ψ₀ v₀ T) {a : ℝ} (ha : 0 ≤ a) :
    a * Ex (cnt d x U ξ ψ v Ts) ≤ a / QQ ^ ν * #Ts := by
  refine (mul_le_mul_of_nonneg_left ((Ex_card Ts _).trans_le (sum_le_card_nsmul _ _ _ fun T hT =>
    Pr_pass1 hξ he (h T hT).1 (h T hT).2.1 (h T hT).2.2)) ha).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

lemma Ex_mass (hn : Fintype.card ι ≤ n) (he : 2 ≤ finrank B K) (hA : d ≤ As) {es C : ℝ}
    (hS0 : ∑ ν ∈ costs d As r with ν < ρ₁, 1 / (QQ ^ (2 * ν) * (As - ν - 2).choose d) *
      #(spSet d x U ψ₀ (ν + 2) ν) ≤ es)
    (hP0 : ∑ ν ∈ costs d As r with ρ₁ ≤ ν, 1 / (QQ ^ (2 * ν) * (As - ν - 2).choose d) *
      #(I2' d x U ξ ψ v P₀ ν) ≤ es)
    (hB : ∑ ν ∈ Ico ν₀ ρ₂, 1 / QQ ^ (ν + (As - d)) * #(I3 d x U ξ ψ v As φ₀ ν) ≤ es)
    (hH : ∑ φ ∈ HH d x U ξ ψ v As r low P₁, ws (Fintype.card B) n 2 (nrm d φ, miss x U As φ) ≤ es + C) :
    Ex (mass d x U ψ v As r ρ₁ ν₀ ρ₂ low P₀ P₁ φ₀ hξ) ≤ bb n d As (r + 1) / QQ ^ (2 * (r + 1)) + (es + (es + (es +
      ((if ρ₂ ≤ r then n.choose As / QQ ^ (ρ₂ + (As - d)) else 0) + (es + C))))) := by
  have hg := (gap_field hξ).mono he
  unfold mass
  simp only [Ex_add, Ex_sum, Ex_mul]
  refine add_le_add ?_ (add_le_add (le_trans (sum_le_sum fun ν _ => ?_) hS0) (add_le_add (le_trans (sum_le_sum
    fun ν _ => ?_) hP0) (add_le_add (le_trans (sum_le_sum fun ν _ => ?_) hB) (add_le_add ?_
      (le_trans (sum_le_sum fun φ hφ => ?_) hH)))))
  · refine (Ex_cnt hξ he (fun T h => let ⟨a, b⟩ := mem_filter.1 h
      ⟨b.1, by have := (mem_powersetCard.1 a).2; omega, b.2⟩) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (card_pow hn _ _) (by positivity)).trans (le_of_eq ?_))
    rw [bb]; ring
  · refine (Ex_cnt hξ he (fun T h => let ⟨a, b⟩ := mem_filter.1 h
      ⟨b.1, by have := (mem_powersetCard.1 a).2; omega, b.2.1.ge⟩) (by positivity)).trans
      (mul_le_mul (le_of_eq (by ring)) (Nat.cast_le.2 (card_le_card fun T h => ?_)) (by positivity) (by positivity))
    obtain ⟨a, b1, b2, b3⟩ := mem_filter.1 h
    have c := (mem_powersetCard.1 a).2
    have e : NS d x U ∅ ψ₀ v₀ T = kerOn ψ₀ v₀ (VS d x U T) := by simp [NS]
    have := cost_add (d := d) (U := U) (O := ∅) (ψ := ψ₀) (v := v₀) hg b1 (by omega)
    exact mem_filter.2 ⟨mem_filter.2 ⟨a, b1⟩, v₀, by rw [VS_rank b1 (by omega), ← e]; omega, e ▸ b3⟩
  · exact (Ex_cnt hξ he (fun T h => let ⟨a, b⟩ := mem_filter.1 h
      ⟨b.1, by have := (mem_powersetCard.1 a).2; omega, b.2.1.ge⟩) (by positivity)).trans (le_of_eq (by rw [I2']; ring))
  · exact (Ex_cnt hξ he (fun T h => let ⟨a, _, _, _, b⟩ := (mem_filter.1 h).2
      ⟨b.1, b.2.1 ▸ hA, a.ge⟩) (by positivity)).trans (le_of_eq (by rw [I3]; push_cast; ring))
  · refine (Ex_cnt hξ he (fun T h => let ⟨a, b⟩ := mem_filter.1 h
      ⟨b.1, (mem_powersetCard.1 a).2 ▸ hA, b.2.1⟩) (by positivity)).trans ?_
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (card_pow hn _ _) (by positivity)).trans (le_of_eq (by push_cast; ring))
    · rw [filter_false_of_mem fun _ _ a => h a.2.2]; simp
  · refine (mul_le_mul_of_nonneg_left ((Ex_card _ fun T γ₀ => EvItem d x U ψ₀ v₀ φ T (gam1 hξ W γ₀)).trans_le
      ((sum_le_card_nsmul _ _ (1 / QQ ^ (nrm d φ + miss x U As φ)) fun T hT => ?_).trans
        ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_powersetCard _ _).trans_le
          (Nat.choose_le_choose _ hn))) (by positivity))))) (by positivity)).trans (le_of_eq ?_)
    · rw [Pr_gam1 hξ he]
      exact Pr_EvItem hg (mem_cands.1 (mem_filter.1 hφ).1).1 T (by have := (mem_powersetCard.1 hT).2; omega)
    · rw [ws]; ring

omit hξ in
lemma Pr_cnt {M : Type} [AddCommGroup M] [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] [Finite M]
    (ψ₂ : W → M) (v₂ : M) (Ts : Finset (Finset ι)) (ν : ℕ) {c : ℕ} (hc : 0 < c) (γ₀ : K) :
    Pr (fun γ : M × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B => ∃ G ⊆ Ts, c ≤ #G ∧ ∀ T ∈ G, Pass d x U ξ ψ v T γ₀ ∧
      ν ≤ cost d x U ∅ ψ₂ v₂ T ∧ ∀ a ∈ IS d x U ∅ ψ₂ v₂ T, γ a = 0) ≤ 1 / (QQ ^ ν * c) * cnt d x U ξ ψ v Ts γ₀ := by
  refine (Pr_count {T ∈ Ts | Pass d x U ξ ψ v T γ₀} (fun T γ => ν ≤ cost d x U ∅ ψ₂ v₂ T ∧
    ∀ a ∈ IS d x U ∅ ψ₂ v₂ T, γ a = 0) hc fun γ ⟨G, a, b, e⟩ => b.trans (card_le_card fun T h =>
      by simp only [mem_filter]; exact ⟨⟨a h, (e T h).1⟩, (e T h).2⟩)).trans
    ((div_le_div_of_nonneg_right (sum_le_card_nsmul _ _ (1 / QQ ^ ν) fun T _ => ?_) (by positivity)).trans
      (le_of_eq (by rw [nsmul_eq_mul, cnt]; ring)))
  by_cases h : ν ≤ cost d x U ∅ ψ₂ v₂ T
  · exact (Pr_mono fun _ h => h.2).trans (by simpa using Pr_kills_le (s := 1) h)
  · rw [Pr_false fun _ a => h a.1]; positivity

variable (he : 2 ≤ finrank B K) {γ₀ : K} {g₁ : B[X]} (hg₁ : g₁ ∈ degreeLT B d) {φ φ' : Vec B W} {S : Finset ι}
include he hg₁
lemma alive_Lam (hA : d ≤ As) (h : Wh d x U ∅ ψ₀ v₀ As φ S) (a : ∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p) :
    φ ∈ Lam1 B ξ ψ v γ₀ g₁ := by
  obtain ⟨χ, c1, c2⟩ := (Submodule.ne_bot_iff _).1 h.2.2.1
  obtain ⟨f, rfl⟩ := h.2.2.2 χ c1
  exact Lam_sat le_rfl ⟨f, by rintro rfl; simp at c2, NS_Lam hξ he h.1 (h.2.1 ▸ hA) hg₁ a c1⟩

omit hg₁ in
lemma norm_le_deg (hA : d ≤ As) (h0 : γ₀ ≠ 0) (hφ : IsFrac φ) (h : Wh d x U ∅ ψ₀ v₀ As φ S) {lam : ℕ}
    {Pl : Submodule B[X] (Vec B W)} (hP : SampledLists.IsPl d lam Pl) (m : φ ∈ Pl) (le : Pl ≤ Lam1 B ξ ψ v γ₀ g₁) :
    nrm d φ ≤ lam := by
  have hg := (gap_field hξ).mono he
  obtain ⟨E, -, e1, e2, e3⟩ := h.shrink hg hφ hA (empty_subset _)
  obtain ⟨c1, c2⟩ := whole_cost hg e2.1 e1 hφ e2.2.2.1 e2.2.2.2
  refine SampledLists.norm_le_plane_degree (v := U) (m := #E - d) hP m (isFrac_iff.1 hφ) e2.1 (fun p hp => PinProtocolCounts.mem_Ag.2 (by_contra fun c =>
    notMem_empty p (e3 ▸ mem_filter.2 ⟨hp, c⟩))) (by omega) (by rw [← nrm_eq]; omega) fun a ha hv => ?_
  obtain ⟨f, rfl⟩ := e2.2.2.2 a (mem_NS.2 ⟨by rw [VS, Lev_eq]; exact hv, Lam1_kill hξ h0 (le ha), by simp⟩)
  funext i
  simp [cross]; ring

omit hg₁ in
lemma Pr_JJ (hA : d ≤ As) (hφ : IsFrac φ) (h : Wh d x U ∅ ψ₀ v₀ As φ S) {T : Finset ι}
    (hT : T ⊆ {p ∈ S | ¬ Fits x U φ p}) (m : φ ∈ P₁) : Pr (JJ d x U ξ ψ v P₁ T) ≤ 1 / QQ ^ (nrm d φ + #T) := by
  have hg := (gap_field hξ).mono he
  obtain ⟨E, -, e1, e2, rfl⟩ := h.shrink hg hφ hA hT
  refine (Pr_mono fun γ ⟨g, a, b, c⟩ => ⟨g, a, fun p hp => ?_⟩).trans (Pr_pass1 hξ he e2.1 e1
    (le_of_add_le_left (whole_cost hg e2.1 e1 hφ e2.2.2.1 e2.2.2.2).1))
  by_cases f : Fits x U φ p
  · exact Lam_agrees hξ he hφ (b m) f
  · exact c p (mem_filter.2 ⟨hp, f⟩)
end ProjQuotientTest
