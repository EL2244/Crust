-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.ExchangeableParts
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable {tok : Finset ℕ}
namespace CountingWeights
open Scheme

variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} (s : Fin pa.S) (c : Fin pa.np)

def Camo (st : State X (Om X Y M R0 R pa)) (ω : (Om X Y M R0 R pa)) : Fam X :=
  sc.ClA st s (fun j => j.1 = c ∧ (ω.pool s j).2.1 ≠ 1) ω
variable (tok)
def HF (n : Fin pa.S) (c' : Fin pa.np) (B : Fam X) (ω : (Om X Y M R0 R pa)) : Fam X :=
  sc.ClA (sc.St pa tok n) n (fun j => j.1 ≠ c') ω ∪ Camo sc s c (sc.St pa tok n) ω ∪ B
def hw (n : Fin pa.S) (ω : (Om X Y M R0 R pa)) (B : Fam X) (c' : Fin pa.np) : View X Y M R0 R pa :=
  sc.view (sc.St pa tok n) n (HF tok sc s c n c' B ω) ω
def hl (n : Fin pa.S) (ω : (Om X Y M R0 R pa)) (B : Fam X) (c' : Fin pa.np) : Finset X → Finset X → ℝ :=
  sc.lk (sc.St pa tok n) n (hw tok sc s c n ω B c')
def hy (n : Fin pa.S) (ω : (Om X Y M R0 R pa)) (B : Fam X) (c' : Fin pa.np) : X → Finset X → Finset X → ℝ :=
  sc.lky (sc.St pa tok n) n (hw tok sc s c n ω B c')
def u3 (pa : Par) (a : ℝ) : ℝ := a / (4 * pa.S * pa.np * pa.k ^ 4)
def u1 (pa : Par) : ℝ := pa.dl / (pa.S * pa.np * pa.k)
def u2 (pa : Par) : ℝ := 1 / (pa.S * (pa.k * pa.mp + 1) ^ 2)
def odd (pa : Par) (l : Fin pa.np → Finset X → Finset X → ℝ) (B : Fam X) (Z : Finset X) : ℝ :=
  if Z ∈ B then 1 / pa.S
  else if Z ∈ ((B ×ˢ B).filter fun p => ∃ c', pa.dl ≤ l c' p.1 p.2).image (fun p => p.1 ∪ p.2) then u1 pa
  else if Z ∈ (B ×ˢ B).image (fun p => p.1 ∪ p.2) then u2 pa else 0
def oddT (pa : Par) (a : ℝ) (l : Fin pa.np → X → Finset X → Finset X → ℝ) (U0 : Finset X) (B : Fam X)
    (Z : Finset X) : ℝ :=
  if Z ∈ B then 1 / pa.S
  else if Z ∈ U0.image (fun x => ({x} : Finset X)) then u3 pa a
  else if Z ∈ ((U0 ×ˢ B ×ˢ B).filter fun p => ∃ c', 1 / (4 * pa.k ^ 2) ≤ l c' p.1 p.2.1 p.2.2).image
    (fun p => insert p.1 (p.2.1 ∪ p.2.2)) then u3 pa a
  else if Z ∈ (U0 ×ˢ B ×ˢ B).image (fun p => insert p.1 (p.2.1 ∪ p.2.2)) then u3 pa a * u2 pa else 0
def odds (a : ℝ) (n : ℕ) (ω : (Om X Y M R0 R pa)) (B : Fam X) : Finset X → ℝ :=
  if h : n < pa.S then
    if n ∈ tok then oddT pa a (hy tok sc s c ⟨n, h⟩ ω B) (sc.U0 ω) B
    else odd pa (hl tok sc s c ⟨n, h⟩ ω B) B
  else fun _ => 0
def Ref (B B' : Fam X) : Prop := ∀ U ∈ B, ∃ U' ∈ B', U ⊆ U'
def cd (a : ℝ) (ω : (Om X Y M R0 R pa)) : ℕ → Fam X → ℝ
  | 0, B' => ind (B' = ∅)
  | n + 1, B' => ∑ B, cd a ω n B * (ind (Ref B B') * tog (odds tok sc s c a n ω B) B B')

variable {sc tok}
lemma odd_nonneg (h : sc.Hyp pa) (l) (B : Fam X) (Z) : 0 ≤ odd pa l B Z := by
  have := h.dl
  unfold odd u1 u2; split_ifs <;> positivity
lemma oddT_nonneg {a : ℝ} (ha : 0 < a) (l) (U0 : Finset X) (B : Fam X) (Z) :
    0 ≤ oddT pa a l U0 B Z := by
  unfold oddT u3 u2; split_ifs <;> positivity
lemma odds_nonneg (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (n ω B Z) : 0 ≤ odds tok sc s c a n ω B Z := by
  unfold odds; split_ifs
  · exact oddT_nonneg ha _ _ _ _
  · exact odd_nonneg h _ _ _
  · exact le_rfl
lemma cd_nonneg (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ω) : ∀ n B, 0 ≤ cd tok sc s c a ω n B
  | 0, _ => ind_nonneg _
  | n + 1, _ => sum_nonneg fun B _ => mul_nonneg (cd_nonneg h ha ω n B)
      (mul_nonneg (ind_nonneg _) (tog_nonneg (odds_nonneg (tok := tok) s c h ha n ω B) _ _))
lemma cd_sum (h : sc.Hyp pa) {a : ℝ} (ha : 0 < a) (ω) : ∀ n, ∑ B, cd tok sc s c a ω n B ≤ 1
  | 0 => by simp [cd, ind]
  | n + 1 => by
      simp only [cd]
      rw [sum_comm]
      refine le_trans (sum_le_sum fun B _ => ?_) (cd_sum h ha ω n)
      rw [← mul_sum]
      refine mul_le_of_le_one_right (cd_nonneg s c h ha ω n B) ?_
      rw [← tog_sum (odds_nonneg (tok := tok) s c h ha n ω B) B]
      exact sum_le_sum fun B' _ => mul_le_of_le_one_left
        (tog_nonneg (odds_nonneg (tok := tok) s c h ha n ω B) _ _) (ind_le_one _)

lemma mem_ClA {st : State X (Om X Y M R0 R pa)} {n : Fin pa.S} {A : pa.PJ → Prop} {ω : (Om X Y M R0 R pa)} {U} :
    U ∈ sc.ClA st n A ω ↔ ∃ j, A j ∧ U ∈ sc.leak st ω (ω.pool n j) := by
  simp [ClA]

lemma isTest_iff (ω : (Om X Y M R0 R pa)) (j : pa.PJ) :
    ω.IsTest s c (.inr (s, .inl j)) ↔ j.1 = c ∧ (ω.pool s j).2.1 = 1 := by
  constructor
  · rintro ⟨i, h1, h2⟩
    have : j = (c, i) := by simpa using h1
    exact ⟨by rw [this], h2⟩
  · rintro ⟨rfl, h⟩; exact ⟨j.2, rfl, h⟩
lemma early_not_test (ω : (Om X Y M R0 R pa)) {a} (ha : pa.early s a) : ¬ ω.IsTest s c a := by
  rintro ⟨i, rfl, -⟩; exact lt_irrefl _ ha

lemma leak_camo (st st' : State X (Om X Y M R0 R pa)) {ω ω' : (Om X Y M R0 R pa)} {z : Cell X M R pa.k} (hz : z.2.1 ≠ 1)
    (hW : sc.W ω' z.1 = sc.W ω z.1) (hg : sc.good ω' z.1 ↔ sc.good ω z.1) :
    sc.leak st' ω' z = sc.leak st ω z := by
  simp only [leak, if_neg hz, hW, hg]

lemma Lam_O (st : State X (Om X Y M R0 R pa)) (ω : (Om X Y M R0 R pa)) {τ : Fam X} {U} (h : U = ∅ ∨ U ∈ τ) : st.Lam ω U ⊆ st.O ω τ :=
  subset_biUnion_of_mem (st.Lam ω) (mem_insert.2 h)

lemma hl_meas (h : sc.Hyp pa) {τ B : Fam X} {ω ω' : (Om X Y M R0 R pa)} (H : sc.Same0 (sc.St pa tok s) s c τ ω ω')
    (n : Fin pa.S) (hn : (n : ℕ) < s) (hB : Ref B τ) : hw tok sc s c n ω' B = hw tok sc s c n ω B := by
  have is := sc.inv h tok s s.2.le
  have i_n := sc.inv h tok n n.2.le
  have hO : ∀ x ∈ (sc.St pa tok s).O ω (sc.ClN (sc.St pa tok s) s c ω ∪ τ), ω'.f x = ω.f x :=
    fun x hx => H.val x (mem_union_right _ hx)
  have hC := is.CC_hist H.r0 (fun a ha => H.cell a (early_not_test s c ω ha)) fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact H.val x (mem_union_left _ (sc.dom_mono ω (fun a ha => early_not_test s c ω ha) hx))
    · exact hO x (Lam_O _ ω (Or.inl rfl) hx)
  have hC1 := sc.CC_le h (n := n + 1) hn s.2.le hC
  rw [St_succ] at hC1
  obtain ⟨hCn, hlk⟩ := i_n.next_CC (congrArg Prod.fst hC1) (congrArg Prod.snd hC1)
  obtain ⟨-, -, -, -, hd⟩ := sc.dom_congr (fun a => ¬ ω.IsTest s c a) H.r0
    (fun a ha => by rw [H.cell a ha]) fun x hx => H.val x (mem_union_left _ hx)
  obtain ⟨-, -, hd⟩ := hd fun i => early_not_test s c ω trivial
  have hcam : Camo sc s c (sc.St pa tok n) ω' = Camo sc s c (sc.St pa tok n) ω := by
    ext U
    simp only [Camo, mem_ClA]
    refine exists_congr fun j => ?_
    rw [Om.pool_eq ω', H.ty, ← Om.pool_eq ω]
    refine and_congr_right fun hj => ?_
    have hj := hj.2
    have nt : ¬ ω.IsTest s c (.inr (s, .inl j)) := fun e => hj ((isTest_iff s c ω j).1 e).2
    rw [H.cell _ nt, ← Om.pool_eq, leak_camo (sc.St pa tok n) _ hj (hd _ nt).1 (hd _ nt).2]
  funext c'
  have hHF : HF tok sc s c n c' B ω' = HF tok sc s c n c' B ω := by
    simp only [HF, hcam, ClA, hlk]
  unfold hw
  rw [hHF, i_n.view_eq _ hCn fun x hx => hO x ?_]
  obtain ⟨U, hU, hx⟩ := mem_biUnion.1 hx
  have hx' := sc.Lam_le hn.le ω U hx
  simp only [HF, mem_insert, mem_union] at hU
  rcases hU with rfl | (hU | hU) | hU
  · exact Lam_O _ ω (Or.inl rfl) hx'
  · obtain ⟨j, -, hj⟩ := mem_biUnion.1 hU
    refine Lam_O _ ω (Or.inl rfl) (sc.Lam_le (n := n + 1) hn ω ∅ ?_)
    rw [St_succ]
    exact mem_union_left _ (mem_union_right _ (i_n.Lam_PC hj hx))
  · obtain ⟨j, ⟨-, hj1⟩, hj⟩ := mem_ClA.1 hU
    refine Lam_O _ ω (Or.inr (mem_union_left _ (mem_ClA.2 ⟨j, ?_, ?_⟩))) hx'
    · exact fun e => hj1 ((isTest_iff s c ω j).1 e).2
    · rwa [leak_camo (sc.St pa tok n) _ hj1 rfl Iff.rfl]
  · obtain ⟨U', h1, h2⟩ := hB U hU
    exact Lam_O _ ω (Or.inr (mem_union_right _ h1)) (is.mono ω _ _ h2 hx')

lemma cd_meas (h : sc.Hyp pa) (a : ℝ) {τ : Fam X} {ω ω' : (Om X Y M R0 R pa)} (H : sc.Same0 (sc.St pa tok s) s c τ ω ω') :
    ∀ n ≤ (s : ℕ), ∀ B, Ref B τ → cd tok sc s c a ω' n B = cd tok sc s c a ω n B
  | 0, _, B, _ => rfl
  | n + 1, hn, B', hB => by
      have := ((sc.dom_congr (fun a => ¬ ω.IsTest s c a) H.r0
        (fun a ha => by rw [H.cell a ha]) fun x hx => H.val x (mem_union_left _ hx)).2.2.2.2
        fun i => early_not_test s c ω trivial).2.1
      simp only [cd]
      refine sum_congr rfl fun B _ => ?_
      by_cases hr : Ref B B'
      · have hr' : Ref B τ := fun U hU => by
          obtain ⟨U1, a1, a2⟩ := hr U hU
          obtain ⟨U2, a3, a4⟩ := hB U1 a1
          exact ⟨U2, a3, a2.trans a4⟩
        have hS : n < pa.S := by have := s.2; omega
        rw [cd_meas h a H n (by omega) B hr']
        have e := hl_meas s c h H ⟨n, hS⟩ hn hr'
        have e1 : hl tok sc s c ⟨n, hS⟩ ω' B = hl tok sc s c ⟨n, hS⟩ ω B := by
          funext c'; simp only [hl, e]
        have e2 : hy tok sc s c ⟨n, hS⟩ ω' B = hy tok sc s c ⟨n, hS⟩ ω B := by
          funext c'; simp only [hy, e]
        simp only [odds, dif_pos hS, e1, e2, this]
      · simp [ind_neg hr]
end CountingWeights
end PlainSigFloors
