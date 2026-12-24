import PolyMultipliers.NameBound
import PolyMultipliers.GeneralTestBound
/-! The mean number of live responses. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K W M Ch : Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Fintype M] [Fintype Ch]
  {Dom : Finset B} {s N As k r t ν : ℕ} {U : W → M → Dom → B} {z : Ch → Fin s → W → K[X]}

lemma markov_sets {p : ℝ} (hA : N + ν ≤ As) (Ev : Finset Dom → Ch → Prop) {Bad : Ch → Prop}
    (hEv : ∀ T, #T = N + ν → Pr (Ev T) ≤ p) (hBad : ∀ χ, Bad χ → ∃ S : Finset Dom, As ≤ #S ∧
      ∃ Ts : Finset (Finset Dom), (#S - ν).choose N ≤ #Ts ∧ ∀ T ∈ Ts, #T = N + ν ∧ Ev T χ) :
    Pr Bad ≤ p * bin #Dom As N ν := by
  refine (Pr_count (powersetCard (N + ν) univ) Ev (c := (As - ν).choose N)
    (Nat.choose_pos (by omega)) fun χ h => ?_).trans ?_
  · obtain ⟨S, h1, Ts, h2, h3⟩ := hBad χ h
    exact (Nat.choose_le_choose _ (by omega)).trans (h2.trans (card_le_card fun T hT =>
      mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (h3 T hT).1⟩, (h3 T hT).2⟩))
  · rw [bin, ← mul_div_assoc]
    gcongr
    refine (sum_le_card_nsmul _ _ _ fun T hT => hEv T (mem_powersetCard.1 hT).2).trans ?_
    simp [mul_comm]

/-- The first step of the count, for any family of `ρ`-tuples of words and any event that passes to subsets -/
theorem step_tuples {E Λ M' : Type} [Field E] [Algebra B E] {ρ : ℕ}
    (u : Λ → Fin ρ → M' → Dom → E) (Ev : Finset Dom → Ch → Prop)
    (anti : ∀ χ S T, T ⊆ S → Ev S χ → Ev T χ) {p : ℝ} (hp : 0 ≤ p) (hA : N + ρ ≤ As)
    (h : ∀ T l, #T = N + ρ → (∀ c : Fin ρ → E, ∑ t, c t • u l t ∈ RS N T → c = 0) → Pr (Ev T) ≤ p) :
    Pr (fun χ => ∃ S, As ≤ #S ∧ Ev S χ ∧ ∃ l, ∀ c : Fin ρ → E, ∑ t, c t • u l t ∈ RS N S → c = 0) ≤
      p * bin #Dom As N ρ := by
  refine markov_sets hA
    (fun T χ => Ev T χ ∧ ∃ l, ∀ c : Fin ρ → E, ∑ t, c t • u l t ∈ RS N T → c = 0) (fun T hT => ?_) ?_
  · by_cases hl : ∃ l, ∀ c : Fin ρ → E, ∑ t, c t • u l t ∈ RS N T → c = 0
    · obtain ⟨l, hl⟩ := hl
      exact (Pr_mono fun χ hχ => hχ.1).trans (h T l hT hl)
    · rwa [Pr_false fun χ hχ => hl hχ.2]
  · rintro χ ⟨S, h1, h2, l, hl⟩
    refine ⟨S, h1, _, many (Fintype.linearCombination E (u l)) (by simp)
      (hA.trans h1), fun T hT => ?_⟩
    obtain ⟨t1, t2⟩ := mem_filter.1 hT
    exact ⟨(mem_powersetCard.1 t1).2, anti _ _ _ (mem_powersetCard.1 t1).1 h2, l,
      fun c hc => hl c (t2.le hc)⟩

lemma Ex_count {ι τ : Type} (Ts : Finset τ) (Ev : τ → Ch → Prop) {p : ℝ} (h : ∀ T ∈ Ts, Pr (Ev T) ≤ p)
    (G : Ch → Set ι) (rel : Ch → ι → τ → Prop) {c : ℕ} (hc : 0 < c)
    (h1 : ∀ χ, ∀ g ∈ G χ, ∃ A : Finset τ, c ≤ #A ∧ ∀ T ∈ A, T ∈ Ts ∧ Ev T χ ∧ rel χ g T)
    (h2 : ∀ χ, ∀ T ∈ Ts, ∀ g g', rel χ g T → rel χ g' T → g = g') :
    Ex (fun χ => ((G χ).ncard : ℝ)) ≤ p * (#Ts / c) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have key : ∀ χ, ((G χ).ncard : ℝ) * c ≤ ∑ T ∈ Ts, if Ev T χ then 1 else 0 := fun χ => by
    rw [sum_boole]
    rcases (G χ).finite_or_infinite with hf | hf
    · rw [Set.ncard_eq_toFinset_card _ hf]
      have := card_mul_le_card_mul (s := hf.toFinset) (t := {T ∈ Ts | Ev T χ}) (rel χ) (m := c) (n := 1)
        (fun g hg => by
          obtain ⟨A, a, b⟩ := h1 χ g (hf.mem_toFinset.1 hg)
          exact a.trans (card_le_card fun T hT => (mem_bipartiteAbove _).2
            ⟨mem_filter.2 ⟨(b T hT).1, (b T hT).2.1⟩, (b T hT).2.2⟩))
        fun T hT => card_le_one.2 fun g hg g' hg' => h2 χ T (mem_filter.1 hT).1 g g'
          ((mem_bipartiteBelow _).1 hg).2 ((mem_bipartiteBelow _).1 hg').2
      exact_mod_cast this.trans_eq (mul_one _)
    · simp [hf.ncard]
  rw [mul_div_assoc', le_div_iff₀ hc', mul_comm p, ← nsmul_eq_mul]
  refine le_trans ?_ (sum_le_card_nsmul _ _ _ h)
  simp only [Pr_eq_sum, Ex, ← sum_div]
  rw [sum_comm, div_mul_eq_mul_div, sum_mul]
  gcongr with χ
  exact key χ

/-- divide out the roots of the denominator in `S` -/
lemma strip {E : Type} [Field E] [Algebra B E] {V : M → Dom → E} : ∀ (ν : ℕ) (S : Finset Dom) D P,
    Frac k ν S V D P → ∃ d T D₀ P₀, T ⊆ S ∧ d + #(S \ T) = ν ∧ Frac k d T V D₀ P₀ ∧
      ∀ x ∈ T, ev D₀ x ≠ 0 := by
  intro ν
  induction ν using Nat.strong_induction_on with | _ ν ih =>
  intro S D P h
  by_cases h0 : ∀ x ∈ S, ev D x ≠ 0
  · exact ⟨ν, S, D, P, Subset.rfl, by simp, h, h0⟩
  push Not at h0
  obtain ⟨x, hx, h0⟩ := h0
  obtain ⟨D', rfl⟩ := dvd_iff_isRoot.2 h0
  choose P' hP using fun c => dvd_iff_isRoot.2
    (show ev (P c) x = 0 by rw [← h.eq c x hx, h0, zero_mul])
  have hX := X_sub_C_ne_zero (algebraMap B E x)
  have hD := right_ne_zero_of_mul h.ne
  have hd := h.degD
  rw [natDegree_mul hX hD, natDegree_X_sub_C] at hd
  obtain ⟨d, T, D₀, P₀, a, b, c⟩ := ih (ν - 1) (by omega) (S.erase x) D' P' ⟨hD, by omega, fun c => by
    have := (deg_lt_iff _ _).1 (h.degP c)
    refine (deg_lt_iff _ _).2 (or_iff_not_imp_left.2 fun h1 => ?_)
    rw [hP c, natDegree_mul hX h1, natDegree_X_sub_C] at this
    have := this.resolve_left (mul_ne_zero hX h1)
    omega, fun c y hy => by
    have := h.eq c y (mem_of_mem_erase hy)
    rw [hP c, ev_mul, ev_mul, mul_assoc] at this
    refine mul_left_cancel₀ ?_ this
    simpa [ev_X, sub_eq_zero] using ne_of_mem_erase hy⟩
  refine ⟨d, T, D₀, P₀, a.trans (erase_subset _ _), ?_, c⟩
  have hm : x ∈ S \ T := mem_sdiff.2 ⟨hx, fun h => notMem_erase x S (a h)⟩
  rw [erase_sdiff_comm, card_erase_of_mem hm] at b
  have := card_pos.2 ⟨_, hm⟩
  omega

lemma fracList_le {R : Type} (U : R → Dom → B) {d a : ℕ} (h : k + 2 * d ≤ a) [Fintype R] :
    (fracList k d a U).encard ≤ pack Dom a (k + 2 * d) := by
  choose! S D P hS using fun φ (h : φ ∈ fracList k d a U) => h
  exact encard_le_pack S h (fun φ hφ => (hS φ hφ).1) fun φ hφ φ' hφ' hc => (hS φ hφ).2.2.trans
    ((funext (((hS φ hφ).2.1.subset inter_subset_left).fracs_eq
      ((hS φ' hφ').2.1.subset inter_subset_right) hc)).trans (hS φ' hφ').2.2.symm)

/-- `T` lies in some `S(g)` -/
def Answers (N : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X])
    (T : Finset Dom) : Prop := ∃ g : Resp K M s N, T ⊆ agree U₀ U z fun a c => g a c

lemma shift_zero : Shift (0 : Fin s → M → Dom → K) U t 0 := ⟨1, 0, by simp⟩

variable {Cl : Finset Dom → Prop} {U₀ : Fin s → M → Dom → K} {δ : ℕ}
lemma count_first {p : ℝ} (hp : 0 ≤ p) (hA : N + ν ≤ As) (hCl : ∀ S, Cl S → As ≤ #S)
    (h2 : ∀ S, Cl S → (#S - ν).choose N ≤
      #{T ∈ powersetCard (N + ν) S | Pr (fun χ => Answers N U₀ U (z χ) T) ≤ p}) :
    Ex (fun χ => ({g : Resp K M s N | Cl (agree U₀ U (z χ) fun a c => g a c)}.ncard : ℝ))
      ≤ p * bin #Dom As N ν := by
  let Rig := fun T => Pr (fun χ => Answers N U₀ U (z χ) T) ≤ p
  refine (Ex_count (powersetCard (N + ν) univ) (fun T χ => Rig T ∧ Answers N U₀ U (z χ) T)
    (p := p) (fun T _ => ?_) _ (fun χ g T => T ⊆ agree U₀ U (z χ) fun a c => g a c)
    (Nat.choose_pos (show N ≤ As - ν by omega)) (fun χ g hg => ⟨_, (Nat.choose_le_choose _
      (Nat.sub_le_sub_right (hCl _ hg) _)).trans (h2 _ hg), fun T hT => ?_⟩)
    fun χ T hT g g' => resp_eq (by rw [(mem_powersetCard.1 hT).2]; omega)).trans_eq (by simp [bin])
  · by_cases h : Rig T
    · exact (Pr_mono fun _ h => h.2).trans h
    · exact (Pr_false fun _ h' => h h'.1).trans_le hp
  · obtain ⟨a, b⟩ := mem_filter.1 hT
    have c := (mem_powersetCard.1 a).1
    exact ⟨powersetCard_mono (subset_univ _) a, ⟨b, g, c⟩, c⟩

lemma link_iff {S T : Finset Dom} {d : ℕ} {D : B[X]} {P : W × M → B[X]} {m : K[X]}
    {Mo z : Fin s → W → K[X]} (a : T ⊆ S) (c : Frac k d T (fun i : W × M => U i.1 i.2) D P)
    (e : ∀ x ∈ T, ev D x ≠ 0) (m1 : m.natDegree ≤ δ) (m2 : ∀ x : Dom, ev m x ≠ 0)
    (m3 : ∀ a i, (Mo a i).natDegree ≤ δ + t)
    (m4 : ∀ a c x, ev m x * U₀ a c x = ∑ i, ev (Mo a i) x * algebraMap B K (U i c x))
    (hz : ∀ a i, (z a i).natDegree ≤ t) (hT : k + t + δ + d ≤ #T) (g : Resp K M s (k + t)) :
    (S ⊆ agree U₀ U z fun a c => g a c) ↔ (∀ a c, rat (m * (g a c).1) =
      ∑ i, rat (Mo a i + m * z a i) * subst (rat (P (i, c)) / rat D) (rat X)) ∧
      S \ T ⊆ agree U₀ U z fun a c => g a c := by
  have hv : ∀ a' c', ∀ x ∈ T, ev (D.map (algebraMap B K) * (m * (g a' c').1) -
      ∑ i, (Mo a' i + m * z a' i) * (P (i, c')).map (algebraMap B K)) x =
      algebraMap B K (ev D x) * (ev m x * (ev (g a' c').1 x - (U₀ a' c' x +
        ∑ i, ev (z a' i) x * algebraMap B K (U i c' x)))) := fun _ c' x hx => by
    simp only [ev_sub, ev_mul, ev_sum, ev_add, ev_map, ← c.eq _ x hx, map_mul, mul_sub, mul_add, m4,
      mul_sum, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  simp only [subst_X_div, rat_eq_iff (map_ne_zero (f := algebraMap B K) c.ne)]
  refine ⟨fun hS => ⟨fun a' c' => sub_eq_zero.1 (eq_zero_of_ev (S := T) (deg_sub_lt ?_
    (deg_sum_lt _ fun i _ => ?_)) fun x hx => ?_), sdiff_subset.trans hS⟩, fun hS x hx => ?_⟩
  · exact deg_mul_lt (natDegree_map_le.trans c.degD)
      (deg_mul_lt m1 (mem_degreeLT.1 (g a' c').2) le_rfl) (by omega)
  · exact deg_mul_lt (natDegree_add_le_of_degree_le (m3 _ _) (natDegree_mul_le_of_le m1 (hz _ _)))
      (by rw [degree_map]; exact c.degP _) (by omega)
  · rw [hv _ _ x hx, mem_agree.1 (hS (a hx))]; simp
  by_cases hT : x ∈ T
  swap
  · exact hS.2 (mem_sdiff.2 ⟨hx, hT⟩)
  refine mem_agree.2 fun a' c' => ?_
  have := hv a' c' x hT
  rw [hS.1, sub_self, ev_zero, eq_comm, mul_eq_zero, map_eq_zero, mul_eq_zero, sub_eq_zero] at this
  exact (this.resolve_left (e x hT)).resolve_left (m2 x)

lemma count_second {p : ℝ} (hp : 0 ≤ p) (hA : k + t + δ + ν ≤ As) (hν : k + 2 * ν ≤ As)
    (hU : Shift U₀ U t δ)
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ t) (hCl : ∀ S, Cl S → As ≤ #S ∧ CommonDenom k ν U S)
    (h : ∀ S, Cl S → Pr (fun χ => Answers (k + t) U₀ U (z χ) S) ≤ p) :
    Ex (fun χ => ({g : Resp K M s (k + t) |
      Cl (agree U₀ U (z χ) fun a c => g a c)}.ncard : ℝ)) ≤ p * count₂ Dom As k ν := by
  have hl : ∀ x : ℕ × ℕ, ∃ Ls : Finset (W × M → RatFunc B), x ∈ antidiagonal ν →
      #Ls ≤ pack Dom (As - x.2) (k + 2 * x.1) ∧
        fracList k x.1 (As - x.2) (fun i : W × M => U i.1 i.2) ⊆ Ls := fun x => by
    refine by_cases (fun hx => ?_) fun hx : x ∉ antidiagonal ν => ⟨∅, fun h => (hx h).elim⟩
    have := fracList_le (k := k) (fun i : W × M => U i.1 i.2) (d := x.1) (a := As - x.2) (by
      have := mem_antidiagonal.1 hx; omega)
    have hf := Set.finite_of_encard_le_coe this
    rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at this
    exact ⟨_, fun _ => ⟨this, by simp⟩⟩
  choose Ls hL using hl
  obtain ⟨m, Mo, m0, m1, m2, m3, m4⟩ := hU
  let Link : Ch → Resp K M s (k + t) → (W × M → RatFunc B) × Finset Dom → Prop := fun χ g T =>
    (∀ a c, rat (m * (g a c).1) = ∑ i, rat (Mo a i + m * z χ a i) * subst (T.1 (i, c)) (rat X)) ∧
      T.2 ⊆ agree U₀ U (z χ) fun a c => g a c
  let Rep : (W × M → RatFunc B) × Finset Dom → Finset Dom → Prop := fun T S => Cl S ∧
    ∀ χ (g : Resp K M s (k + t)), (S ⊆ agree U₀ U (z χ) fun a c => g a c) ↔ Link χ g T
  refine (Ex_count ((antidiagonal ν).biUnion fun x => Ls x ×ˢ powersetCard x.2 univ)
    (fun T χ => (∃ S, Rep T S) ∧ ∃ g, Link χ g T) (p := p) (fun T _ => ?_) _ Link one_pos
    (fun χ g hg => ?_) fun χ T _ g g' a b => ?_).trans ?_
  rotate_left 2
  · funext i c
    have : m * (g i c).1 = m * (g' i c).1 := rat_inj ((a.1 i c).trans (b.1 i c).symm)
    exact Subtype.ext (mul_left_cancel₀ m0 this)
  rotate_left
  · by_cases hS : ∃ S, Rep T S
    · obtain ⟨S, a, b⟩ := hS
      exact (Pr_mono fun χ h => h.2.imp fun g => (b χ g).2).trans (h S a)
    · exact (Pr_false fun _ h' => hS h'.1).trans_le hp
  · obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := W) (M := M) k ν
    obtain ⟨d, T, D, P, a, b, c, e⟩ := strip _ _ _ _ (A.spec _ _ (hCl _ hg).2)
    have h1 := (hCl _ hg).1
    have hr : Rep (fun i => rat (P i) / rat D, (agree U₀ U (z χ) fun a c => g a c) \ T)
        (agree U₀ U (z χ) fun a c => g a c) := by
      refine ⟨hg, fun χ' g' => ?_⟩
      exact link_iff a c e m1 m2 m3 m4 (hz χ') (by
        have := card_sdiff_add_card_eq_card a; omega) g'
    have hx := HasAntidiagonal.mem_antidiagonal (a := (d, #((agree U₀ U (z χ) fun a c => g a c) \ T))).2 b
    have h2 := card_sdiff_add_card_eq_card a
    refine ⟨{_}, le_rfl, fun _ hT => mem_singleton.1 hT ▸ ⟨mem_biUnion.2 ⟨_, hx, mem_product.2
      ⟨(hL _ hx).2 ⟨T, D, P, by dsimp only; omega, c, rfl⟩, mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩⟩,
      ⟨⟨_, hr⟩, g, (hr.2 χ g).1 Subset.rfl⟩, (hr.2 χ g).1 Subset.rfl⟩⟩
  · rw [Nat.cast_one, div_one]
    gcongr
    refine card_biUnion_le.trans (sum_le_sum fun x hx => ?_)
    rw [card_product, card_powersetCard, card_univ, Fintype.card_coe, mul_comm]
    exact Nat.mul_le_mul_left _ (hL x hx).1

lemma Answers.mono {z : Fin s → W → K[X]} {S T : Finset Dom}
    (h : Answers N U₀ U z S) (hT : T ⊆ S) : Answers N U₀ U z T := h.imp fun _ => hT.trans

/-- both counts, from many small sets that are rarely consistent -/
lemma counts_of {p : ℕ → ℝ} {ε : ℝ} (hp : ∀ ν ≤ r, 0 ≤ p ν) (hA : k + t + δ + r ≤ As)
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ t) (hU : Shift U₀ U t δ)
    (h : Pr (fun χ => ¬ ForAllResponses (k + t) As U₀ U (z χ) fun S => CommonDenom k r U S ∧
      ∀ ν ≤ r, IsLeast {d | CommonDenom k d U S} ν → (#S - ν).choose (k + t) ≤ #{T ∈ powersetCard
        (k + t + ν) S | Pr (fun χ => Answers (k + t) U₀ U (z χ) T) ≤ p ν}) ≤ ε) :
    Counts U₀ U z (k + t) As k r ε fun ν => p ν * minCount Dom As (k + t) k ν := by
  refine ⟨_, h, fun χ hχ g hg S hS hA => (not_not.1 hχ g hg S hS hA).1,
    fun ν hν => ?_⟩
  let Cl : Finset Dom → Prop := fun S => (As ≤ #S ∧ CommonDenom k ν U S) ∧ (#S - ν).choose (k + t) ≤
    #{T ∈ powersetCard (k + t + ν) S | Pr (fun χ => Answers (k + t) U₀ U (z χ) T) ≤ p ν}
  have h1 := count_first (Cl := Cl) (hp ν hν) (by omega) (fun _ h => h.1.1) fun _ h => h.2
  refine le_trans (b := Ex fun χ => ({g : Resp K M s (k + t) |
    Cl (agree U₀ U (z χ) fun a c => g a c)}.ncard : ℝ)) ?_ ?_
  · simp only [Ex]
    gcongr with χ
    split_ifs with hχ
    swap
    · positivity
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun g hg => ?_) ((Set.finite_of_encard_le_coe
      (live_le (U₀ := U₀) (U := U) (z := z χ) (As := As) (by omega))).subset fun g hg => hg.1.1))
    exact ⟨⟨hg.1, hg.2.1⟩, (hχ _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl hg.1).2 ν hν hg.2⟩
  simp only [minCount]
  split_ifs with h2
  swap
  · exact h1
  rw [mul_min_of_nonneg _ _ (hp ν hν)]
  refine le_min h1 (count_second (hp ν hν) (by omega) h2 hU hz (fun _ h => h.1) fun S hS => ?_)
  obtain ⟨T, hT⟩ := card_pos.1 ((Nat.choose_pos (by have := hS.1.1; omega)).trans_le hS.2)
  obtain ⟨a, b⟩ := mem_filter.1 hT
  exact (Pr_mono fun χ h => h.mono (mem_powersetCard.1 a).1).trans b

theorem low_types {z : Fin s → W → K[X]} (hz : ∀ a i, (z a i).natDegree ≤ t) (hA : k + t + ν ≤ As)
    (hν : k + 2 * ν ≤ As) : {g ∈ live (k + t) As 0 U z |
      CommonDenom k ν U (agree 0 U z fun a c => g a c)}.encard ≤ pack Dom As (k + 2 * ν) := by
  obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := W) (M := M) k ν
  have key : ∀ g ∈ {g ∈ live (k + t) As 0 U z | CommonDenom k ν U (agree 0 U z fun a c => g a c)},
      ∀ a c, rat (g a c).1 = ∑ i, rat (z a i) *
        subst (A.fracs U (agree 0 U z fun a c => g a c) (i, c)) (rat X) := fun g hg a c => by
    have h := A.spec _ _ hg.2
    have h1 : As ≤ _ := hg.1
    simp only [Solver.fracs, subst_X_div, rat_eq_iff (map_ne_zero (f := algebraMap B K) h.ne)]
    refine sub_eq_zero.1 (eq_zero_of_ev (S := agree 0 U z fun a c => g a c) (deg_sub_lt
      (deg_mul_lt (natDegree_map_le.trans h.degD) (mem_degreeLT.1 (g a c).2) (by omega))
      (deg_sum_lt _ fun i _ => deg_mul_lt (hz _ _) (by rw [degree_map]; exact h.degP _) (by omega)))
      fun x hx => ?_)
    simp [ev_sum, ev_map, ← h.eq _ x hx, mem_agree.1 hx a c, mul_sum, mul_left_comm]
  refine le_trans (Set.encard_le_encard_of_injOn (f := fun g => A.fracs U (agree 0 U z fun a c => g a c))
    (fun g hg => ?_) fun g hg g' hg' e => ?_) (fracList_le (fun i : W × M => U i.1 i.2) hν)
  · exact ⟨_, _, _, hg.1, A.spec _ _ hg.2, rfl⟩
  funext a c
  exact Subtype.ext (rat_inj (by rw [key g hg, key g' hg', show A.fracs U _ = _ from e]))

lemma Counts.high {ε : ℝ} {mean : ℕ → ℝ} (h : Counts U₀ U z N As k r ε mean) (ν₁ : ℕ) {L₁ : ℕ}
    (hL₁ : 0 < L₁) : Pr (fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom k r U) ∧
      ∑ ν ∈ Icc ν₁ r, (ofType N As k ν U₀ U (z χ)).ncard < L₁)) ≤ ε + (∑ ν ∈ Icc ν₁ r, mean ν) / L₁ := by
  obtain ⟨bad, b1, b2, b3⟩ := h
  refine le_trans ?_ ((Pr_or_le bad fun χ => ¬ bad χ ∧
    L₁ ≤ ∑ ν ∈ Icc ν₁ r, (ofType N As k ν U₀ U (z χ)).ncard).trans (add_le_add b1 ?_))
  · apply Pr_mono
    exact fun χ hn => or_iff_not_imp_left.2 fun hg => ⟨hg, not_lt.1 fun hc => hn ⟨b2 χ hg, hc⟩⟩
  · rw [le_div_iff₀ (by positivity), Pr_eq_sum, div_mul_eq_mul_div, sum_mul]
    refine le_trans ?_ (sum_le_sum fun ν hν => b3 ν (mem_Icc.1 hν).2)
    simp only [Ex, ← sum_div]
    rw [sum_comm]
    gcongr with χ
    split_ifs with h h'
    · exact (h.1 h').elim
    · rw [one_mul]; exact_mod_cast h.2
    · simp
    · rw [zero_mul]; positivity

theorem fewLive_of_counts {ε : ℝ} {mean : ℕ → ℝ} {ν₁ L₀ L₁ : ℕ} (hz : ∀ χ a i, (z χ a i).natDegree ≤ t)
    (hA : k + t + r ≤ As) (h : ∀ U : W → M → Dom → B, Counts 0 U z (k + t) As k r ε mean) (hL₁ : 0 < L₁)
    (hL₀ : ∀ ν₀, ν₀ + 1 = ν₁ → ν₀ ≤ r ∧ k + 2 * ν₀ ≤ As ∧ pack Dom As (k + 2 * ν₀) ≤ L₀) :
    FewLive (M := M) (Dom := Dom) {0} z (k + t) As k r (L₀ + L₁ - 1)
      (ε + (∑ ν ∈ Icc ν₁ r, mean ν) / L₁) := by
  rintro _ rfl U
  refine le_trans ?_ ((h U).high ν₁ hL₁)
  · apply Pr_mono
    refine fun χ hn ⟨hg, hc⟩ => hn ⟨hg, ?_⟩
    have hf := Set.finite_of_encard_le_coe
      (live_le (U₀ := 0) (U := U) (z := z χ) (N := k + t) (As := As) (by omega))
    have h0 : {g ∈ live (k + t) As 0 U (z χ) | ∃ ν < ν₁,
        CommonDenom k ν U (agree 0 U (z χ) fun a c => g a c)}.encard ≤ L₀ := by
      rcases ν₁ with _ | ν₀
      · simp
      obtain ⟨c1, c2, c3⟩ := hL₀ ν₀ rfl
      refine le_trans (Set.encard_le_encard ?_)
        ((low_types (U := U) (hz χ) (by omega) c2).trans (by exact_mod_cast c3))
      exact fun g ⟨a, ν, hν, D, hD⟩ => ⟨a, D, fun i => (hD i).imp fun _ h => h.mono (by omega)⟩
    have h1 : (⋃ ν ∈ Icc ν₁ r, ofType (k + t) As k ν 0 U (z χ)).encard ≤ (L₁ - 1 : ℕ) := by
      rw [← (hf.subset (Set.iUnion₂_subset fun _ _ g hg => hg.1)).cast_ncard_eq, Nat.cast_le]
      exact (Finset.set_ncard_biUnion_le _ _).trans (by omega)
    rw [Nat.add_sub_assoc hL₁, Nat.cast_add]
    refine (Set.encard_le_encard fun g hl => ?_).trans ((Set.encard_union_le _ _).trans
      (add_le_add h0 h1))
    have hr := hg _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl hl
    have ex : ∃ ν, CommonDenom k ν U (agree 0 U (z χ) fun a c => g a c) := ⟨r, hr⟩
    exact or_iff_not_imp_left.2 fun hn => Set.mem_biUnion (mem_Icc.2 ⟨not_lt.1 fun h =>
      hn ⟨hl, _, h, Nat.find_spec ex⟩, Nat.find_min' ex hr⟩)
      ⟨hl, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩

lemma Answers.consZ (E : Type) [Field E] [Algebra K E] [Algebra B E] [IsScalarTower B K E]
    {z : Fin s → W → K[X]} {T : Finset Dom} (h : Answers N U₀ U z T) :
    ConsZ E N U₀ U z T := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨S, -, a, b⟩ := bad_consZ E (As := 0) (Concl := (· ≠ T)) fun h =>
    h _ (fun a c => mem_degreeLT.1 (g a c).2) T hg (Nat.zero_le _) rfl
  exact not_not.1 b ▸ a

theorem counts_spread {Γ : Type} {e ς : ℕ} (hk : 1 ≤ k) (he : 1 ≤ e) (hς : 1 ≤ ς)
    {Xb : Fin e → K[X]} (hX : IsBasis Xb) {cls : Fin e → Γ} (hz : ∀ χ a i, (z χ a i).degree < e)
    {p : ℕ → ℝ} (hp : ∀ ν ≤ r + 1, SpreadBound B z Xb cls ς ν (p ν)) (hr : r ≤ 2 * e - 2)
    (hA : k + e + δ + r ≤ As) (hb : Nested Xb cls ∨ k + 3 * r ≤ As) (hU : Shift U₀ U (e - 1) δ)
    (short : e ≤ r → U₀ = 0 ∧ Nested Xb cls ∧
      2 ≤ ς ∧ (Fintype.card M + 1 ≤ ς ∨ ∀ j j', cls j = cls j')) :
    Counts U₀ U z (k + e - 1) As k r (epsLong #Dom As k e r p)
      fun ν => p ν * minCount Dom As (k + e - 1) k ν := by
  obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  rw [epsLong, show κ + 1 + (t + 1) - 1 = κ + 1 + t from rfl]
  refine counts_of (fun ν hν => (hp ν (by omega)).1) (by omega)
    (fun χ a i => natDegree_le_pred (hz χ a i)) hU ?_
  let E := AlgebraicClosure K
  have s1 := (step_tuples (As := As) (fun (f : {f // Quota (ν := r + 1) cls ς f}) t => word E Xb U (f.1 t))
    (fun T χ => ConsZ E (κ + 1 + t) U₀ U (z χ) T) (fun _ _ _ hT h a => RS_anti hT (h a))
    (hp _ le_rfl).1 (by omega) fun _ f _ hf =>
      cons_bound hX hz (hp _ le_rfl) ⟨f.1, f.2, hf⟩).trans_eq (mul_comm _ _)
  let Typ : ℕ → Finset Dom → Prop := fun ω S =>
    Full (Quota (ν := t + 1 + ω) cls ς) (word E Xb U) (κ + 1 + t) S ∧
      Span κ (ω + 1) (t + 1) S (lift E U) = Rel κ (t + 1) S (lift E U) ∧
      finrank E (Pd (ω + 1) : Submodule E (W → E[X])) ≤
        finrank E (Rel κ (ω + 1) S (lift E U)) + (2 * ω + 1)
  have hc : ∀ χ S, ConsZ E (κ + 1 + t) 0 U (z χ) S ↔
      ∀ a, (fun i => (z χ a i).map (algebraMap K E)) ∈ Rel κ (t + 1) S (lift E U) := fun χ S =>
    forall_congr' fun a => by
      simp only [Pi.zero_apply, map_zero]
      rw [show (fun (_ : M) (_ : Dom) => (0 : E)) = 0 from rfl, zero_add,
        show κ + 1 + t = κ + (t + 1) by omega]
      exact (and_iff_right (mem_Pd.2 fun i => by rw [degree_map]; exact hz χ a i)).symm
  refine le_trans ?_ ((Pr_or_le _ _).trans (add_le_add s1 ((Pr_exists _
    fun ω χ => ∃ S, As ≤ #S ∧ ConsZ E (κ + 1 + t) U₀ U (z χ) S ∧ Typ ω S).trans
      (sum_le_sum fun ω hω => ?_))))
  · apply Pr_mono
    intro χ h
    obtain ⟨S, a1, a2, a3⟩ := bad_consZ E h
    refine or_iff_not_imp_left.2 fun hf => by_contra fun hty => a3 ?_
    have reg : ∀ ν ≤ r, ¬ Full (Quota (ν := ν + 1) cls ς) (word E Xb U) (κ + 1 + t) S →
        CommonDenom (κ + 1) ν U S := fun ν hν hc => by
      by_cases hνt : ν ≤ t
      · have hf : ¬ Full (Slots (ρ := ν + 1) fun j j' => cls j = cls j') (word E Xb U) (κ + 1 + t) S :=
          fun ⟨f, ⟨g, hg, hR⟩, b⟩ => hc ⟨f, Slots.quota ⟨fun t => (g t, ⟨0, hς⟩),
            fun _ _ e => hg (congrArg Prod.fst e), hR⟩, b⟩
        exact hb.elim (fun h => stepCommon_nested hX hνt h (fun _ _ => id) (by omega) hf) fun h =>
          stepCommon_large (by omega) (stepEach (R := fun j j' => cls j = cls j') hX hνt (fun _ => rfl)
            (by omega) hf)
      obtain ⟨-, hN, h2, h3⟩ := short (by omega)
      rcases step_short hX hN h2 h3 (by omega) (by omega) hc with h | ⟨ω, a, b⟩
      · exact h.1
      · exact (hty ⟨ω, mem_range.2 (by omega), S, a1, a2, b⟩).elim
    refine ⟨reg r le_rfl fun ⟨f, a, b⟩ => hf ⟨S, a1, a2, ⟨f, a⟩, b⟩, fun ν hν hl => ?_⟩
    obtain ⟨f, a, b⟩ : Full (Quota (ν := ν) cls ς) (word E Xb U) (κ + 1 + t) S := by
      rcases ν with _ | ν
      · exact ⟨Fin.elim0, fun _ => by simp, fun c _ => Subsingleton.elim _ _⟩
      · exact by_contra fun hc => absurd (hl.2 (reg ν (by omega) hc)) (by omega)
    refine (many (Fintype.linearCombination _ fun t => word E Xb U (f t)) (by simp)
      (by omega)).trans (card_le_card fun T hT => ?_)
    obtain ⟨t1, t2⟩ := mem_filter.1 hT
    exact mem_filter.2 ⟨t1, (Pr_mono fun _ h => h.consZ E).trans
      (cons_bound hX hz (hp ν (by omega)) ⟨f, a, fun c hc => b c (t2.le hc)⟩)⟩
  have := mem_range.1 hω
  obtain ⟨rfl, -⟩ := short (by omega)
  have hpω := hp (t + 1 + ω) (by omega)
  rw [show κ + 1 + ω = κ + (ω + 1) by omega, mul_comm]
  refine markov_sets (by omega) (fun T χ => ∃ S, ConsZ E (κ + 1 + t) 0 U (z χ) S ∧ Typ ω S ∧
    Rel κ (ω + 1) T (lift E U) = Rel κ (ω + 1) S (lift E U)) (fun T _ => ?_) ?_
  · by_cases hT : ∃ S, Typ ω S ∧ Rel κ (ω + 1) T (lift E U) = Rel κ (ω + 1) S (lift E U)
    · obtain ⟨S₀, b1, b2⟩ := hT
      refine (Pr_mono fun χ ⟨S, c1, c2, c3⟩ => ?_).trans (cons_bound (U₀ := 0) hX hz hpω b1.1)
      rw [hc] at c1 ⊢
      rwa [← b1.2.1, Span, ← b2, c3, ← Span, c2.2.1]
    · rw [Pr_false fun χ ⟨S, _, h⟩ => hT ⟨S, h⟩]; exact hpω.1
  · rintro χ ⟨S, b1, b2, b3⟩
    have hm : ∀ T, ((RS (κ + (ω + 1)) T).comap (dot (lift E U) ∘ₗ (Pd (ω + 1)).subtype)).map
        (Pd (ω + 1)).subtype = Rel κ (ω + 1) T (lift E U) := fun T => by
      rw [Submodule.comap_comp, Submodule.map_comap_subtype]; rfl
    refine ⟨S, b1, _, many (dot (lift E U) ∘ₗ (Pd (ω + 1)).subtype)
      (by rw [← Submodule.finrank_map_subtype_eq, hm]; exact b3.2.2) (by omega), fun T hT => ?_⟩
    obtain ⟨t1, t2⟩ := mem_filter.1 hT
    exact ⟨(mem_powersetCard.1 t1).2, S, b2, b3, by rw [← hm, t2, hm]⟩
end PolyMultLevels
