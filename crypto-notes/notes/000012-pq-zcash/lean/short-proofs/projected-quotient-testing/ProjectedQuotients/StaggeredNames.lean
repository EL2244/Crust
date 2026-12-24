import ProjectedQuotients.StaggeredAfterSample
import ProjectedQuotients.UpsilonBound
import ProjectedQuotients.SplitSetPlanePairs
/-! `staggered_test`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator Pr_mono Pr_false Pr_or_le Pr_count rep rep_spec)
open PinProtocolCounts (cross)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n : ℕ} {x : ι → B} {U : ι → W → B} {ξ : K} {ψ : W → K} {v : K} {As r ρ₁ ν₀ ρ₂ r₀ c' e' : ℕ}
  {low : Finset (ℕ × ℕ)} {P₀ P₁ : Submodule B[X] (Vec B W)} {φ₀ : Vec B W} {ε' ε'' : ℝ}

local notation "ψ₀" => fun i => AEval.of B K ξ (ψ i)
local notation "v₀" => AEval.of B K ξ v
local notation "QQ" => (Fintype.card B : ℝ)

/-- the conclusion of `ups` -/
def UpsOK (d : ℕ) (x : ι → B) (U : ι → W → B) (n As r : ℕ) (low : Finset (ℕ × ℕ)) (ε' : ℝ) {e : ℕ}
    (z : W → degreeLT B e) : Prop :=
  ∀ L ⊆ cands d x U As r, (∀ φ ∈ L, (nrm d φ, miss x U As φ) ∈ low) →
    (∀ φ ∈ L, ∀ φ' ∈ L, φ ≠ φ' → ∃ lam Pl, SampledLists.IsPl d lam Pl ∧ φ ∈ Pl ∧ φ' ∈ Pl ∧ nrm d φ ≤ lam ∧
      nrm d φ' ≤ lam ∧ Meets d Pl z) →
    ∃ φs : Option (Vec B W), (∀ φ ∈ φs, φ ∈ L) ∧
      ∑ φ ∈ L with φ ∉ φs, ws (Fintype.card B) n 1 (nrm d φ, miss x U As φ) ≤ 2 * ε'

noncomputable def zz (hξ : IsGenerator B ξ) (ψ : W → K) (γ₀ : K) (i : W) : degreeLT B (finrank B K) :=
  ⟨rep B ξ (γ₀ * ψ i), mem_degreeLT.2 (rep_spec hξ _).1⟩

theorem after_g1 (hξ : IsGenerator B ξ) (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As)
    (he : max r 1 < finrank B K) (hc' : 2 ≤ c') (hν : ν₀ ≤ As - d - e')
    (hP₁ : ∀ φ ∈ P₁, ∀ φ' ∈ P₁, cross φ φ' ≠ 0 → P₁ ≤ SampledLists.satX (Submodule.span B[X] {φ, φ'}))
    {γ₀ : K} (h0 : γ₀ ≠ 0) (hU : UpsOK d x U n As r low ε' (zz hξ ψ γ₀)) (b0 : ¬ BPass d x U ξ ψ v P₀ ρ₁ γ₀)
    (b1 : ¬ BPass d x U ξ ψ v (Submodule.span B[X] {φ₀}) ν₀ γ₀) (b2 : ¬ BH d x U ξ ψ v r low P₁ γ₀)
    (b3 : mass d x U ψ v As r ρ₁ ν₀ ρ₂ low P₀ P₁ φ₀ hξ γ₀ ≤ ε') (g₁ : degreeLT B d) :
    ∃ φs : Option (Vec B W), (∀ φ ∈ φs, Cand d x U As r φ) ∧
    ∀ (R' : Type) [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'],
      Gap B R' c' → finrank B R' ≤ e' → ∀ (ψ' : W → R') (v' : R'),
      Pr (fun γ₂ : (AEval B K ξ × R') × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B =>
        ¬ ∀ (g₂ : Fin 1 → degreeLT B d) (S : Finset ι), Tr x S → #S = As →
          (∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p ∧
            Agrees d x U ∅ (fun i => (AEval.of B K _ (ψ i), ψ' i)) (AEval.of B K _ v, v') γ₂ g₂ p) →
          ∃ φ ∈ φs, (nrm d φ ≤ r₀ ∧ nrm d φ + #{p ∈ S | ¬ Fits x U φ p} ≤ r) ∧ defect ψ' v' φ = 0 ∧
            NS d x U ∅ (fun i => (AEval.of B K ξ (ψ i), ψ' i)) (AEval.of B K _ v, v') S ≠ ⊥ ∧
            ∀ χ ∈ NS d x U ∅ (fun i => (AEval.of B K ξ (ψ i), ψ' i)) (AEval.of B K _ v, v') S,
              ∃ f : B[X], χ = f • φ) ≤ epsStaggeredB (Fintype.card B) n r ε' low r₀ c' := by
  have he2 : 2 ≤ finrank B K := by omega
  have hd : d ≤ As := by omega
  have hg := gap_field hξ
  have hg2 := hg.mono he2
  let Al : Vec B W → Prop := fun φ => ∃ S, Wh d x U ∅ ψ₀ v₀ As φ S ∧ ∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p
  have lam : ∀ φ, Al φ → φ ∈ Lam1 B ξ ψ v γ₀ g₁ := fun φ ⟨S, a, b⟩ => alive_Lam hξ he2 g₁.2 hd a b
  have two : ∀ φ φ', Al φ → Al φ' → SampledLists.satX (Submodule.span B[X] {φ, φ'}) ≤ Lam1 B ξ ψ v γ₀ g₁ :=
    fun φ φ' a b => Lam_sat (SampledLists.pair_le (lam φ a) (lam φ' b))
  have cr : ∀ φ ∈ cands d x U As r, ∀ φ' ∈ cands d x U As r, φ ≠ φ' → cross φ φ' ≠ 0 := fun φ a φ' b ne e =>
    ne (PinProtocolCounts.red_eq (isFrac_iff.1 (mem_cands.1 a).1) (isFrac_iff.1 (mem_cands.1 b).1) e)
  have ty : ∀ φ ∈ cands d x U As r, (nrm d φ, miss x U As φ) ∈ types r := fun φ h => by
    have := (mem_cands.1 h).2
    simp only [types, mem_filter, mem_product, mem_range]; omega
  have sub : ∀ φ S, Tr x S → #S = As → ∃ T ⊆ {p ∈ S | ¬ Fits x U φ p}, #T = miss x U As φ :=
    fun φ S a b => exists_subset_card_eq (b ▸ miss_le a φ)
  obtain ⟨φs, a1, a2⟩ := hU {φ ∈ cands d x U As r | (nrm d φ, miss x U As φ) ∈ low ∧ Al φ} (filter_subset _ _)
    (fun φ h => (mem_filter.1 h).2.1) fun φ h φ' h' ne => by
      obtain ⟨c, -, al⟩ := mem_filter.1 h
      obtain ⟨c', -, al'⟩ := mem_filter.1 h'
      obtain ⟨lm, Pl, p1, p2, p3, p4⟩ := SampledLists.pl_ex (κ := d) (mem_cands.1 c).1.1.ne_zero (cr φ c φ' c' ne)
      have le : Pl ≤ Lam1 B ξ ψ v γ₀ g₁ := fun a ha => two φ φ' al al' (p4 a ha)
      refine ⟨lm, Pl, p1, p2, p3, norm_le_deg hξ he2 hd h0 (mem_cands.1 c).1 al.choose_spec.1 p1 p2 le,
        norm_le_deg hξ he2 hd h0 (mem_cands.1 c').1 al'.choose_spec.1 p1 p3 le, _, mem_degreeLT.2
          (PolyMultLevels.deg_add_lt ?_ (PolyMultLevels.deg_lt_mono (rep_spec hξ _).1 (by omega))), le⟩
      rw [mul_comm]; exact PolyMultLevels.deg_mul_lt (min_deg hξ).le (mem_degreeLT.1 g₁.2) le_rfl
  have a3 : #{φ ∈ cands d x U As r | (nrm d φ, miss x U As φ) ∉ low ∧ φ ∈ P₁ ∧ Al φ} ≤ 1 :=
    card_le_one.2 fun φ h φ' h' => by_contra fun ne => by
      obtain ⟨c, l, m, S, w, ag⟩ := mem_filter.1 h
      obtain ⟨c', -, m', al'⟩ := mem_filter.1 h'
      obtain ⟨T, t1, t2⟩ := sub φ S w.1 w.2.1
      exact b2 ⟨_, mem_range.2 (by have := (mem_cands.1 c).2; omega), T, mem_powersetCard.2 ⟨subset_univ _, t2⟩,
        ⟨nrm d φ, mem_sdiff.2 ⟨ty φ c, l⟩, t2 ▸ Pr_JJ hξ he2 hd (mem_cands.1 c).1 w t1 m⟩, g₁, g₁.2,
        (hP₁ φ m φ' m' (cr φ c φ' c' ne)).trans (two φ φ' ⟨S, w, ag⟩ al'), fun p hp => ag p (filter_subset _ _ (t1 hp))⟩
  refine ⟨φs, fun φ h => mem_cands.1 (mem_filter.1 (a1 φ h)).1, fun R' _ _ _ _ _ hR hR' ψ' v' => ?_⟩
  have hR2 := hR.mono hc'
  have hM := hg2.prod hR2
  set ψ₂ : W → AEval B K ξ × R' := fun i => (AEval.of B K ξ (ψ i), ψ' i)
  set v₂ : AEval B K ξ × R' := (AEval.of B K ξ v, v')
  have ch : ∀ ν ∈ costs d As r, 0 < (As - ν - 2).choose d := fun ν h =>
    Nat.choose_pos (by have := (mem_filter.1 h).2; omega)
  have k1 := Pr_cnt (d := d) (x := x) (U := U) (ξ := ξ) (ψ := ψ) (v := v) ψ₂ v₂ (I1 d x U ξ ψ v r) (r + 1)
    (Nat.choose_pos (show d ≤ As - (r + 1) by omega)) γ₀
  have k2 := union_le {ν ∈ costs d As r | ν < ρ₁} _ (fun ν h => Pr_cnt (d := d) (x := x) (U := U) (ξ := ξ) (ψ := ψ)
    (v := v) ψ₂ v₂ (I2 d x U ξ ψ v ν) ν (ch ν (mem_filter.1 h).1) γ₀) fun _ h => h
  have k2' := union_le {ν ∈ costs d As r | ρ₁ ≤ ν} _ (fun ν h => Pr_cnt (d := d) (x := x) (U := U) (ξ := ξ) (ψ := ψ)
    (v := v) ψ₂ v₂ (I2' d x U ξ ψ v P₀ ν) ν (ch ν (mem_filter.1 h).1) γ₀) fun _ h => h
  have k3 := union_le (Ico ν₀ ρ₂) _ (fun ν h => Pr_cnt (d := d) (x := x) (U := U) (ξ := ξ) (ψ := ψ)
    (v := v) ψ₂ v₂ (I3 d x U ξ ψ v As φ₀ ν) (As - d) one_pos γ₀) fun _ h => h
  have k3' := Pr_cnt (d := d) (x := x) (U := U) (ξ := ξ) (ψ := ψ) (v := v) ψ₂ v₂ (I3' d x U ξ ψ v As r ρ₂) (As - d)
    one_pos γ₀
  have k4 := union_le (HH d x U ξ ψ v As r low P₁) (fun φ γ => ∃ T ∈ I4 d x U ψ v As hξ φ γ₀, EvItem d x U ψ₂ v₂ φ T γ)
    (fun φ h => (union_le' _ _ (by positivity) le_rfl (fun T hT => Pr_EvItem (ν := nrm d φ + miss x U As φ) hM
      (mem_cands.1 (mem_filter.1 h).1).1 T (by have := (mem_powersetCard.1 (mem_filter.1 hT).1).2; omega))
      fun _ h => h).trans_eq (mul_comm _ _)) fun _ h => h
  have k5 := (union_le _ _ (fun φ h => Pr_EGap (x := x) (U := U) (ψ := ψ₂) (v := v₂) hM hn
    (mem_cands.1 (mem_filter.1 (mem_filter.1 h).1).1).1 (miss x U As φ)) fun _ h => h).trans a2
  have k6 := union_le' {φ ∈ cands d x U As r | (nrm d φ, miss x U As φ) ∉ low ∧ φ ∈ P₁ ∧ Al φ} _ (N := 1)
    (mx_nonneg _ _) (by exact_mod_cast a3) (fun φ h => (Pr_EGap (x := x) (U := U) (ψ := ψ₂) (v := v₂) hM hn
      (mem_cands.1 (mem_filter.1 h).1).1 (miss x U As φ)).trans (le_mx (ws (Fintype.card B) n 1)
        (mem_sdiff.2 ⟨ty φ (mem_filter.1 h).1, (mem_filter.1 h).2.1⟩))) fun _ h => h
  have k7 : Pr (fun γ => ∃ φ ∈ φs, ¬ (nrm d φ ≤ r₀ ∧ defect ψ' v' φ = 0) ∧ EvItem d x U ψ₂ v₂ φ ∅ γ) ≤
      1 / QQ ^ min (r₀ + 1) c' := by
    by_cases h : ∃ φ ∈ φs, ¬ (nrm d φ ≤ r₀ ∧ defect ψ' v' φ = 0)
    swap
    · rw [Pr_false fun γ ⟨φ, b1, b2, _⟩ => h ⟨φ, b1, b2⟩]; positivity
    obtain ⟨φ, rfl, b2⟩ := h
    refine (Pr_mono ?_).trans (Pr_EvItem (d := d) (x := x) (U := U) (ψ := ψ₂) (v := v₂) hM
      (mem_cands.1 (mem_filter.1 (a1 φ rfl)).1).1 ∅ ?_)
    · rintro γ ⟨φ', ⟨⟩, -, b⟩; exact b
    by_cases e : defect ψ' v' φ = 0
    · have : ¬ nrm d φ ≤ r₀ := fun h => b2 ⟨h, e⟩
      omega
    · have h5 := ord_map_le (LinearMap.snd B[X] (AEval B K ξ) R') (defect ψ₂ v₂ φ)
      have := (hR.le_ord e).trans (by rw [defect_pair] at h5 ⊢; exact h5 :
        ord B (defect ψ' v' φ) ≤ ord B (defect ψ₂ v₂ φ))
      omega
  refine (Pr_mono fun γ => not_imp_comm.1 fun hγ g₂ S s1 s2 s3 => ?_).trans ((Pr_or (Pr_or (Pr_or
    ((Pr_or k1 (Pr_or k2 (Pr_or k2' (Pr_or k3 (Pr_or k3' k4))))).trans b3) k5) k6) k7).trans
    (le_of_eq (by rw [epsStaggeredB]; ring)))
  simp only [not_or] at hγ
  obtain ⟨⟨⟨⟨n1, n2, n2', n3, n3', n4⟩, n5⟩, n6⟩, n7⟩ := hγ
  subst s2
  have kl := (agrees_iff hM s1 hd γ).1 ⟨g₂, fun p hp => (s3 p hp).2⟩
  have ps : ∀ T ⊆ S, Pass d x U ξ ψ v T γ₀ := fun T h => ⟨g₁, g₁.2, fun p hp => (s3 p (h hp)).1⟩
  have all : ∀ T ⊆ S, d ≤ #T → ∀ ν ≤ cost d x U ∅ ψ₀ v₀ T, Pass d x U ξ ψ v T γ₀ ∧ ν ≤ cost d x U ∅ ψ₂ v₂ T ∧
      ∀ a ∈ IS d x U ∅ ψ₂ v₂ T, γ a = 0 := fun T h hT ν c => ⟨ps T h,
    c.trans (cost_pair hg2 hR2 (PinProtocolCounts.Tr.mono s1 h) hT).1, fun a ha => kl a (IS_mono hM s1 h hT ha)⟩
  have j9 : ∀ Pl ≤ Lam1 B ξ ψ v γ₀ g₁, (∃ a ∈ Pl, a.1 ≠ 0) → ∀ T ⊆ S, d ≤ #T → ∀ ν ≤ cost d x U ∅ ψ₀ v₀ T,
      BPass d x U ξ ψ v Pl ν γ₀ := fun Pl le ne T h hT ν c => ⟨ne, T, by
      have := cost_add (U := U) (O := ∅) (ψ := ψ₀) (v := v₀) hg2 (PinProtocolCounts.Tr.mono s1 h) hT; omega,
    (Pr_mono fun _ ⟨g, a, _, b⟩ => ⟨g, a, b⟩).trans (Pr_pass1 hξ he2 (PinProtocolCounts.Tr.mono s1 h) hT c),
    g₁, g₁.2, le, fun p hp => (s3 p (h hp)).1⟩
  rcases kinds0 (U := U) (ψ := ψ₀) (v := v₀) hg2 hA s1 rfl with h | ⟨h, h'⟩ | ⟨h, φ, c, w⟩
  · refine (n1 ⟨_, fun T hT => ?_, cost_count hg2 s1 h (by omega), fun T hT => ?_⟩).elim <;>
      obtain ⟨a, b, c⟩ := mem_filter.1 hT <;> obtain ⟨a, a'⟩ := mem_powersetCard.1 a
    · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, a'⟩, PinProtocolCounts.Tr.mono s1 a, c⟩
    · exact all T a b _ c
  · have hc := (mem_filter.1 h).2
    have cn := split_count hg2 s1 rfl h' le_rfl hc
    rw [← Nat.choose_symm (by omega), show #S - cost d x U ∅ ψ₀ v₀ S - 2 -
      (#S - d - (cost d x U ∅ ψ₀ v₀ S + 2)) = d by omega] at cn
    by_cases l : cost d x U ∅ ψ₀ v₀ S < ρ₁
    · refine (n2 ⟨_, mem_filter.2 ⟨h, l⟩, _, fun T hT => ?_, cn, fun T hT => ?_⟩).elim <;>
        obtain ⟨a, b, c⟩ := mem_filter.1 hT <;> obtain ⟨a, a'⟩ := mem_powersetCard.1 a
      · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, a'⟩, PinProtocolCounts.Tr.mono s1 a, c⟩
      · exact all T a b _ c.1.ge
    · refine (n2' ⟨_, mem_filter.2 ⟨h, not_lt.1 l⟩, _, fun T hT => ?_, cn, fun T hT => ?_⟩).elim <;>
        obtain ⟨a, b, c⟩ := mem_filter.1 hT <;> obtain ⟨a, a'⟩ := mem_powersetCard.1 a
      · refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, a'⟩, PinProtocolCounts.Tr.mono s1 a, c.1, c.2, fun e => b0 ?_⟩
        obtain ⟨y, y1, y2⟩ := (Submodule.ne_bot_iff _).1 c.2.ne_bot
        exact e ▸ j9 _ (Lam_sat (Submodule.span_le.2 fun _ => NS_Lam hξ he2 (PinProtocolCounts.Tr.mono s1 a) b g₁.2
          fun p hp => (s3 p (a hp)).1)) ⟨y, SampledLists.le_satX (Submodule.subset_span y1), fun e =>
            y2 (Lev_det (PinProtocolCounts.Tr.mono s1 a) (by omega) (NS_le y1) e)⟩ T a b _ (by omega)
      · exact all T a b _ c.1.ge
  have fr := (mem_cands.1 c).1
  have al : Al φ := ⟨S, w, fun p hp => (s3 p hp).1⟩
  by_cases hN : NS d x U ∅ ψ₂ v₂ S = ⊥
  · have c1 := cost_add (U := U) (O := ∅) (ψ := ψ₂) (v := v₂) hM s1 hd
    have c2 : cost d x U ∅ ψ₂ v₂ S ≤ cost d x U ∅ ψ₀ v₀ S + finrank B R' := (cost_pair hg2 hR2 s1 hd).2
    rw [hN, finrank_bot] at c1
    have one : ∀ T ∈ ({S} : Finset _), Pass d x U ξ ψ v T γ₀ ∧ #S - d ≤ cost d x U ∅ ψ₂ v₂ T ∧
        ∀ a ∈ IS d x U ∅ ψ₂ v₂ T, γ a = 0 := fun T hT => by
      obtain rfl := mem_singleton.1 hT
      exact ⟨ps T Subset.rfl, by omega, kl⟩
    by_cases l : ρ₂ ≤ cost d x U ∅ ψ₀ v₀ S
    · exact (n3' ⟨{S}, singleton_subset_iff.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, rfl⟩, s1, l,
        l.trans h⟩), le_rfl, one⟩).elim
    by_cases e : φ = φ₀
    · exact (b1 (e ▸ j9 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (lam φ al))
        ⟨φ, Submodule.mem_span_singleton_self _, fr.1.ne_zero⟩ S Subset.rfl hd _ (by omega))).elim
    · exact (n3 ⟨_, mem_Ico.2 ⟨by omega, not_le.1 l⟩, {S}, singleton_subset_iff.2 (mem_filter.2
        ⟨mem_univ _, rfl, φ, e, fr, w⟩), le_rfl, one⟩).elim
  have w2 : Wh d x U ∅ ψ₂ v₂ #S φ S := ⟨s1, rfl, hN, fun χ hχ => w.2.2.2 χ ((NS_pair.le hχ).1)⟩
  obtain ⟨T, t1, t2⟩ := sub φ S s1 rfl
  have t3 := mem_powersetCard.2 ⟨subset_univ T, t2⟩
  have ev := w2.evWhole hM fr hd t1 kl
  by_cases l : (nrm d φ, miss x U #S φ) ∈ low
  · have m : φ ∈ φs := by_contra fun m => n5 ⟨φ, mem_filter.2 ⟨mem_filter.2 ⟨c, l, al⟩, m⟩, T, t3, ev⟩
    obtain ⟨f4, f5⟩ := not_not.1 fun h => n7 ⟨φ, m, h, w2.evWhole hM fr hd (empty_subset _) kl⟩
    exact ⟨φ, m, ⟨f4, (le_of_add_le_left (whole_cost hg2 s1 hd fr w.2.2.1 w.2.2.2).1).trans h⟩, f5, w2.2.2⟩
  by_cases m : φ ∈ P₁
  · exact (n6 ⟨φ, mem_filter.2 ⟨c, l, m, al⟩, T, t3, ev⟩).elim
  · exact (n4 ⟨φ, mem_filter.2 ⟨c, l, Lam1_kill hξ h0 (lam φ al), m⟩, T, mem_filter.2 ⟨t3, w.evWhole hg2 fr hd t1
      ((kills1_iff hξ he2 s1 hd).1 (ps S Subset.rfl))⟩, ev⟩).elim

lemma zz_bij (hξ : IsGenerator B ξ) {γ₀ : K} (h0 : γ₀ ≠ 0) : Function.Bijective fun ψ : W → K => zz hξ ψ γ₀ :=
  ⟨fun a b e => funext fun i => mul_left_cancel₀ h0 (by
      rw [← (rep_spec hξ (γ₀ * a i)).2, ← (rep_spec hξ (γ₀ * b i)).2]
      exact congrArg (fun y : degreeLT B _ => aeval ξ y.1) (congrFun e i)),
    fun z => ⟨fun i => γ₀⁻¹ * aeval ξ (z i).1, funext fun i => Subtype.ext (by
      simp only [zz, mul_inv_cancel_left₀ h0]
      exact PolyMultLevels.rep_unique hξ (mem_degreeLT.1 (z i).2))⟩⟩

variable {𝒜 : Finset K}
lemma bad_ups (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (E : (W → degreeLT B (finrank B K)) → Prop) (h2 : 0 < ε'') :
    Pr (fun o : 𝒜 × (W → K) => ε'' ≤ Pr fun γ₀ => γ₀ ≠ 0 ∧ E (zz (h𝒜 _ o.1.2) o.2 γ₀)) ≤ Pr E / ε'' := by
  refine (markov (fun _ => PolyMultLevels.Pr_nonneg _) h2).trans (div_le_div_of_nonneg_right ?_ h2.le)
  refine (PolyMultLevels.Pr_prod fun y : (𝒜 × (W → K)) × K => y.2 ≠ 0 ∧ E (zz (h𝒜 _ y.1.1.2) y.1.2 y.2)).symm.trans_le ?_
  rw [← PolyMultLevels.Pr_equiv (Equiv.prodComm _ _)]
  refine PolyMultLevels.Pr_prod_le' (PolyMultLevels.Pr_nonneg _) fun γ₀ => PolyMultLevels.Pr_prod_le' (PolyMultLevels.Pr_nonneg _) fun a => ?_
  by_cases h0 : γ₀ = 0
  · exact (Pr_false fun _ h => h.1 h0).trans_le (PolyMultLevels.Pr_nonneg _)
  · exact (Pr_mono fun _ h => h.2).trans_eq (PolyMultLevels.Pr_equiv (Equiv.ofBijective _ (zz_bij (h𝒜 _ a.2) h0)) E)

lemma bad_low (hn : Fintype.card ι ≤ n) (he : max r 1 < finrank B K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) {es : ℝ}
    (hes : 0 < es) : Pr (fun o : 𝒜 × (W → K) => es ≤ ∑ ν ∈ costs d As r with ν < ρ₁,
      1 / (QQ ^ (2 * ν) * (As - ν - 2).choose d) * #(spSet d x U (fun i => AEval.of B K o.1.1 (o.2 i)) (ν + 2) ν)) ≤
      term1 (Fintype.card B) n d As r (finrank B K) ρ₁ es := by
  refine (markov (fun o => sum_nonneg fun _ _ => by positivity) hes).trans ?_
  simp only [Ex_sum, Ex_mul, sum_div, term1, mul_sum]
  refine sum_le_sum fun ν hν => ?_
  have sp := sp_one (d := d) (x := x) (U := U) (j := ν + 2) (fun o : 𝒜 × (W → K) => (gap_field (h𝒜 _ o.1.2)).mono
    (show 2 ≤ finrank B K by omega)) (col_long (ψ := fun y : W → K => y) (by positivity) le_rfl delta_unif
      fun f hf hd => (Pr_false fun ξ e => by
        have := gen_root (h𝒜 _ ξ.2) hf e
        have := mem_range.1 (mem_filter.1 (mem_filter.1 hν).1).1
        omega).le) ν
  have : Ex (fun o : 𝒜 × (W → K) => (#(spSet d x U (fun i => AEval.of B K o.1.1 (o.2 i)) (ν + 2) ν) : ℝ)) ≤
      n.choose (d + (ν + 2)) * sp1 (Fintype.card B) ν (0 + 1 / Fintype.card K) := by
    refine le_trans (le_of_eq ?_) ((Ex_card {T ∈ powersetCard (d + (ν + 2)) univ | Tr x T} _).trans_le
      ((sum_le_card_nsmul _ _ _ fun T hT => sp.2 T (mem_filter.1 hT).2
        (mem_powersetCard.1 (mem_filter.1 hT).1).2).trans ?_))
    · rfl
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_pow hn _ _) sp.1
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hes.le).trans (le_of_eq ?_)
  have hQ := Q_gt (B := B)
  rw [sp1, bb, Nat.sub_sub, Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  generalize ((As - (ν + 2)).choose d : ℝ) = c
  generalize QQ - 1 = y
  field_simp
  ring

theorem staggered_test {cls : Finset Cls} (hn : Fintype.card ι ≤ n) (hr : r ≤ n) (hA : d + 1 + r ≤ As)
    (he : max r 1 < finrank B K) (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (hc' : 2 ≤ c') (h2 : ρ₂ ≤ r + 1)
    (hν : ν₀ ≤ As - d - e') (hs : Sorted d As r low cls) (e1 : 0 < ε') (e2 : 0 < ε'') :
    NamesStaggered d x U 𝒜 As r r₀ c' e' (epsStaggered (Fintype.card B) n d As r (finrank B K) ε' ε'' low cls #𝒜 ρ₁ ν₀ ρ₂)
      (epsStaggeredA (Fintype.card B) n d As r (finrank B K) ε' ε'' low ρ₁ ν₀ ρ₂)
      (epsStaggeredB (Fintype.card B) n r ε' low r₀ c') := by
  have es := mul_pos e1 e2
  refine (Pr_mono fun o => not_imp_comm.1 fun ho v => ?_).trans (Pr_or (Pr_or (Pr_or (Pr_or
    (bad_low (x := x) (U := U) hn he h𝒜 es) (planes (x := x) (U := U) hn he h𝒜 ρ₁ es))
    (highs (x := x) (U := U) hn hA he h𝒜 low es)) (fulls (x := x) (U := U) hn hA he h𝒜 ν₀ h2 es))
    ((bad_ups h𝒜 (fun z => ¬ UpsOK d x U n As r low ε' z) e2).trans
      (div_le_div_of_nonneg_right (ups hn hs _ e1) e2.le)))
  rw [not_or, not_or, not_or, not_or, not_not, not_not, not_not, not_le, not_le] at ho
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := ho
  obtain ⟨P₀, p0⟩ := o2 v
  obtain ⟨P₁, p1, p2⟩ := o3 v
  obtain ⟨φ₀, p3⟩ := o4 v
  have hξ := h𝒜 _ o.1.2
  have k0 : Pr (fun γ₀ : K => γ₀ = 0) ≤ 1 / QQ ^ finrank B K := (PolyMultLevels.Pr_le_of_card (n := 1) (card_le_one.2
    fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)).trans_eq
      (by rw [Module.card_eq_pow_finrank (K := B) (V := K)]; simp)
  have k5 := (markov (fun γ₀ => by unfold mass cnt; positivity) e1).trans (div_le_div_of_nonneg_right
    (Ex_mass hξ hn (by omega) (by omega) o1.le p0 p3 p2) e1.le)
  refine (Pr_mono fun γ₀ => not_imp_comm.1 fun h => ?_).trans ((Pr_or (Pr_or (Pr_or (Pr_or (Pr_or k0
    (Pr_BPass (d := d) (x := x) (U := U) (ψ := o.2) (v := v) hξ hn P₀ ρ₁))
    (Pr_BPass (d := d) (x := x) (U := U) (ψ := o.2) (v := v) hξ hn (Submodule.span B[X] {φ₀}) ν₀))
    (Pr_BH (d := d) (x := x) (U := U) (ξ := o.1.1) (ψ := o.2) (v := v) (low := low) (P₁ := P₁) hn hr)) o5.le)
    k5).trans (le_of_eq ?_))
  · simp only [not_or] at h
    obtain ⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩ := h
    exact after_g1 hξ hn hA he hc' hν p1 n0 (by_contra fun c => n4 ⟨n0, c⟩) n1 n2 n3 (not_le.1 n5).le
  · rw [epsStaggeredA]
    generalize (if ρ₂ ≤ r then (n.choose As : ℝ) / QQ ^ (ρ₂ + (As - d)) else 0) = y
    generalize bb n d As (r + 1) / QQ ^ (2 * (r + 1)) = y'
    generalize 1 / QQ ^ finrank B K = y''
    field_simp
    ring
end ProjQuotientTest
