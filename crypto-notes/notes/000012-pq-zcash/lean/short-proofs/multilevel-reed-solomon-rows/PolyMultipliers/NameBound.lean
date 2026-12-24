import PolyMultipliers.LevelDefinitions
import PolyMultipliers.CompilerFacts
/-! The bound on 𝒥 and results that use it. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K W M : Type} [Field B] [Field K] [Algebra B K] [Fintype W] [Fintype M] {Dom : Finset B}
  {s N As k r a κ : ℕ}

lemma encard_le_of_finsets {ι : Type} {A : Set ι} {n : ℕ} (h : ∀ G : Finset ι, ↑G ⊆ A → #G ≤ n) :
    A.encard ≤ n := by
  by_contra hc
  obtain ⟨T, hT, e⟩ := Set.exists_subset_encard_eq (k := (n + 1 : ℕ))
    (Order.add_one_le_of_lt (not_le.1 hc))
  have hf := Set.finite_of_encard_eq_coe e
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_inj] at e
  have := h hf.toFinset (by simpa using hT)
  omega

lemma encard_le_pack {ι : Type} {A : Set ι} (S : ι → Finset Dom) (hκ : κ ≤ a) (h1 : ∀ i ∈ A, a ≤ #(S i))
    (h2 : ∀ i ∈ A, ∀ i' ∈ A, κ ≤ #(S i ∩ S i') → i = i') : A.encard ≤ pack Dom a κ := by
  refine encard_le_of_finsets fun G hG => ?_
  rw [← card_image_of_injOn (f := S) fun i hi i' hi' e => h2 i (hG hi) i' (hG hi') (by
    rw [← e, inter_self]; exact hκ.trans (h1 i (hG hi)))]
  refine le_sup (f := card) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
  · simpa using fun i hi => h1 i (hG hi)
  · simp only [mem_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hne
    exact not_le.1 fun h => hne (by rw [h2 i (hG hi) i' (hG hi') h])

theorem pack_le {j : ℕ} (hj : j < κ) (hκ : κ ≤ a)
    (hd : (0 : ℝ) < (a - j) ^ 2 - (#Dom - j) * (κ - 1 - j)) :
    (pack Dom a κ : ℝ) ≤ (#Dom).choose j / a.choose j *
      ((#Dom - j) * (a - κ + 1) / ((a - j) ^ 2 - (#Dom - j) * (κ - 1 - j))) := by
  obtain ⟨𝓕, h𝓕, e⟩ := exists_mem_eq_sup ({𝓕 : Finset (Finset Dom) | (∀ T ∈ 𝓕, a ≤ #T) ∧
    ∀ T ∈ 𝓕, ∀ T' ∈ 𝓕, T ≠ T' → #(T ∩ T') < κ} : Finset _) ⟨∅, by simp⟩ card
  obtain ⟨-, h1, h2⟩ := mem_filter.1 h𝓕
  choose! S hS hc using fun T hT => exists_subset_card_eq (h1 T hT)
  have ha : (0 : ℝ) < a.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  rw [pack, e, div_mul_eq_mul_div, le_div_iff₀ ha]
  calc (#𝓕 * a.choose j : ℝ)
      ≤ (∑ T ∈ 𝓕, #((powersetCard j univ).bipartiteAbove (fun T J => J ⊆ S T) T) : ℕ) := by
        rw [← Nat.cast_mul, Nat.cast_le]
        refine card_nsmul_le_sum _ _ _ fun T hT => ?_
        rw [← hc T hT, ← card_powersetCard]
        exact card_le_card fun J hJ => (mem_bipartiteAbove _).2
          ⟨powersetCard_mono (subset_univ _) hJ, (mem_powersetCard.1 hJ).1⟩
    _ ≤ _ := by
        rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Nat.cast_sum]
        refine (sum_le_card_nsmul _ _ _ fun J hJ => ?_).trans_eq (by
          rw [card_powersetCard, card_univ, Fintype.card_coe, nsmul_eq_mul])
        have hJ := (mem_powersetCard.1 hJ).2
        have hn : j ≤ #Dom := hJ ▸ (card_le_univ J).trans_eq (Fintype.card_coe _)
        rw [le_div_iff₀ hd]
        rcases (𝓕.bipartiteBelow (fun T J => J ⊆ S T) J).eq_empty_or_nonempty with h0 | h0
        · have : (j : ℝ) ≤ #Dom := by exact_mod_cast hn
          have : (κ : ℝ) ≤ a := by exact_mod_cast hκ
          rw [h0, card_empty, Nat.cast_zero, zero_mul]
          exact mul_nonneg (by linarith) (by linarith)
        have m := fun T => (mem_bipartiteBelow (s := 𝓕) (a := T) (b := J) fun T J => J ⊆ S T).1
        have := johnson (univ \ J) _ (fun T => S T \ J) (a := a - j) (j := κ - 1 - j) h0
          (fun _ => sdiff_subset_sdiff (subset_univ _) Subset.rfl)
          (fun T hT => by rw [card_sdiff_of_subset (m T hT).2, hc T (m T hT).1, hJ])
          fun T hT T' hT' hne => by
            have := (card_le_card (inter_subset_inter (hS T (m T hT).1) (hS T' (m T' hT').1))).trans_lt
              (h2 T (m T hT).1 T' (m T' hT').1 hne)
            rw [show S T \ J ∩ (S T' \ J) = (S T ∩ S T') \ J by ext; simp; tauto,
              card_sdiff_of_subset (subset_inter (m T hT).2 (m T' hT').2)]
            omega
        rw [card_univ_sdiff, Fintype.card_coe, hJ, Nat.cast_sub (by omega), Nat.cast_sub hn,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        have := (Int.cast_le (R := ℝ)).2 this
        push_cast at this
        linarith

variable {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B} {z : Fin s → W → K[X]}

lemma mem_agree {g : Fin s → M → K[X]} {x : Dom} : x ∈ agree U₀ U z g ↔
    ∀ a c, ev (g a c) x = U₀ a c x + ∑ i, ev (z a i) x * algebraMap B K (U i c x) := by
  simp [agree]

lemma resp_eq {g g' : Resp K M s N} {T : Finset Dom} (hT : N ≤ #T)
    (h : T ⊆ agree U₀ U z fun a c => g a c) (h' : T ⊆ agree U₀ U z fun a c => g' a c) : g = g' := by
  funext a c
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_ev (S := T) (deg_lt_mono (deg_sub_lt
    (mem_degreeLT.1 (g a c).2) (mem_degreeLT.1 (g' a c).2)) hT) fun x hx => ?_))
  rw [ev_sub, mem_agree.1 (h hx) a c, mem_agree.1 (h' hx) a c, sub_self]

theorem live_le (hN : N ≤ As) : (live N As U₀ U z).encard ≤ pack Dom As N :=
  encard_le_pack (fun g => agree U₀ U z fun a c => g a c) hN (fun _ h => h)
    fun _ _ _ _ h => resp_eq h inter_subset_left inter_subset_right

instance : Module.Finite K (degreeLT K N) := Module.Finite.of_basis (degreeLT.basis K N)

lemma few_in_flat (hN : N ≤ As) (hA : As ≤ #Dom) (δ : ℕ) : ∀ (Vs : Submodule K (Resp K M s N))
    (G : Finset (Resp K M s N)), finrank K Vs ≤ δ → ↑G ⊆ live N As U₀ U z →
      (∀ g ∈ G, ∀ g' ∈ G, g - g' ∈ Vs) → (#G : ℝ) ≤ ((#Dom - N + 1) / (As - N + 1)) ^ δ := by
  have hN' : (N : ℝ) ≤ As := by exact_mod_cast hN
  have hA' : (As : ℝ) ≤ #Dom := by exact_mod_cast hA
  have h1 : (1 : ℝ) ≤ (#Dom - N + 1) / (As - N + 1) := (one_le_div (by linarith)).2 (by linarith)
  have bot : ∀ G : Finset (Resp K M s N), (∀ g ∈ G, ∀ g' ∈ G, g - g' ∈ (⊥ : Submodule K _)) →
      (#G : ℝ) ≤ 1 := fun G h => by
    exact_mod_cast card_le_one.2 fun g hg g' hg' => sub_eq_zero.1 (h g hg g' hg')
  induction δ with
  | zero => exact fun Vs G h _ hG => bot G (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h) ▸ hG)
  | succ δ ih =>
    intro Vs G h hl hG
    by_cases hb : Vs = ⊥
    · exact (bot G (hb ▸ hG)).trans (one_le_pow₀ h1)
    let van : Dom → Submodule K (Resp K M s N) := fun x =>
      { carrier := {g | ∀ a c, ev (g a c).1 x = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb a c => by simp [ha a c, hb a c]
        smul_mem' := fun _ _ ha a c => by simp [ha a c] }
    let Z : Finset Dom := {x | Vs ≤ van x}
    have hZ : #Z < N := not_le.1 fun hc => hb ((Submodule.eq_bot_iff _).2 fun g hg =>
      funext fun a => funext fun c => Subtype.ext (eq_zero_of_ev (S := Z)
        (deg_lt_mono (mem_degreeLT.1 (g a c).2) hc) fun x hx => (mem_filter.1 hx).2 hg a c))
    have hZ' : (#Z : ℝ) + 1 ≤ N := by exact_mod_cast hZ
    have key : (#G * (As - #Z) : ℝ) ≤ (#Dom - #Z) * ((#Dom - N + 1) / (As - N + 1)) ^ δ :=
      calc (#G * (As - #Z) : ℝ) ≤ (∑ g ∈ G, #((univ \ Z).bipartiteAbove
            (fun (g : Resp K M s N) x => x ∈ agree U₀ U z fun a c => g a c) g) : ℕ) := by
            rw [← Nat.cast_sub (by omega), ← Nat.cast_mul, Nat.cast_le]
            refine card_nsmul_le_sum _ _ _ fun g hg => (Nat.sub_le_sub_right (hl hg) _).trans
              ((le_card_sdiff _ _).trans (card_le_card fun x hx => (mem_bipartiteAbove _).2 ?_))
            exact ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩, (mem_sdiff.1 hx).1⟩
        _ ≤ _ := by
            rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Nat.cast_sum]
            refine (sum_le_card_nsmul _ _ _ fun x hx => ih (Vs ⊓ van x) _ ?_
              (fun g hg => hl ((mem_bipartiteBelow _).1 hg).1) fun g hg g' hg' => ?_).trans_eq ?_
            · have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 fun h' : Vs ≤ van x =>
                (mem_sdiff.1 hx).2 (mem_filter.2 ⟨mem_univ _, h'⟩))
              omega
            · obtain ⟨a1, a2⟩ := (mem_bipartiteBelow _).1 hg
              obtain ⟨b1, b2⟩ := (mem_bipartiteBelow _).1 hg'
              exact ⟨hG g a1 g' b1, fun a c => by
                simp [mem_agree.1 a2 a c, mem_agree.1 b2 a c]⟩
            · rw [card_univ_sdiff, Fintype.card_coe, nsmul_eq_mul, Nat.cast_sub (by omega)]
    rw [← le_div_iff₀ (by linarith), mul_div_right_comm] at key
    rw [pow_succ']
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem flat_count (hN : N ≤ As) {d : ℕ} {G : Set (Resp K M s N)} (hG : G ⊆ live N As U₀ U z)
    (hd : finrank K (vectorSpan K G) < d) :
    G.encard ≤ ⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊ := by
  refine encard_le_of_finsets fun G' h => ?_
  rcases G'.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simp
  exact Nat.le_floor (few_in_flat hN ((hG (h hg)).trans ((card_le_univ _).trans_eq
    (Fintype.card_coe _))) _ (vectorSpan K G) _ (Nat.le_sub_one_of_lt hd) (h.trans hG)
    fun g hg g' hg' => vsub_mem_vectorSpan K (h hg) (h hg'))

theorem names_flat {V Uu Y : Type} [AddCommGroup V] [Module K V] [Fintype Uu] {name : Uu → V → Y}
    {d L : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε) (h : KeepsRank K name d ε) {A : Set V}
    (hA : A.encard ≤ L) :
    Pr (fun u => ∃ y, d ≤ finrank K (vectorSpan K {g ∈ A | name u g = y})) ≤ L.choose (d + 1) * ε := by
  have hf := Set.finite_of_encard_le_coe hA
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at hA
  refine le_trans ?_ ((Pr_union (powersetCard (d + 1) hf.toFinset) (fun T u =>
    (∃ g₀ ∈ T, ∃ g : Fin d → V, (∀ a, g a ∈ T) ∧ LinearIndependent K fun a => g a - g₀) ∧
      ∀ g ∈ T, ∀ g' ∈ T, name u g = name u g') (ε := ε) fun T _ => ?_).trans ?_)
  · apply Pr_mono
    rintro u ⟨y, hy⟩
    rcases Set.eq_empty_or_nonempty {g ∈ A | name u g = y} with h0 | ⟨g₀, h0⟩
    · rw [h0, vectorSpan_empty, finrank_bot] at hy; omega
    rw [vectorSpan_eq_span_vsub_set_right K h0] at hy
    have := Module.Finite.span_of_finite K ((hf.subset (Set.sep_subset A fun g => name u g = y)).image
      (· -ᵥ g₀))
    obtain ⟨f, h1, -, h2⟩ := Submodule.exists_fun_fin_finrank_span_eq K
      ((· -ᵥ g₀) '' {g ∈ A | name u g = y})
    choose g hg e using fun a => h1 (Fin.castLE hy a)
    have li : LinearIndependent K fun a => g a - g₀ := by
      simp only [← vsub_eq_sub, e]
      exact h2.comp _ (Fin.castLE_injective hy)
    have hm : ∀ x ∈ insert g₀ (univ.image g), x ∈ A ∧ name u x = y := by
      simpa using ⟨h0, hg⟩
    refine ⟨insert g₀ (univ.image g), mem_powersetCard.2 ⟨fun x hx => hf.mem_toFinset.2 (hm x hx).1, ?_⟩,
      ⟨g₀, mem_insert_self _ _, g, by simp, li⟩, fun x hx x' hx' => (hm x hx).2.trans (hm x' hx').2.symm⟩
    rw [card_insert_of_notMem (by simpa [sub_eq_zero] using li.ne_zero), card_image_of_injective _
      fun a b hab => li.injective (by simp [hab]), card_fin]
  · by_cases hT : ∃ g₀ ∈ T, ∃ g : Fin d → V, (∀ a, g a ∈ T) ∧ LinearIndependent K fun a => g a - g₀
    · obtain ⟨g₀, h0, g, h1, h2⟩ := hT
      exact (Pr_mono fun u hu a => hu.2 _ (h1 a) _ h0).trans (h g₀ g h2)
    · exact (Pr_false fun u hu => hT hu.1).trans_le hε
  · rw [card_powersetCard]
    gcongr

theorem names_separate {V Uu Y : Type} [AddCommGroup V] [Module K V] [Fintype Uu] {name : Uu → V → Y}
    {L : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : KeepsRank K name 1 ε) {A : Set V} (hA : A.encard ≤ L) :
    Pr (fun u => ¬ Set.InjOn (name u) A) ≤ L.choose 2 * ε := by
  refine le_trans ?_ (names_flat one_pos hε h hA)
  apply Pr_mono
  refine fun u hu => by_contra fun hc => hu fun g hg g' hg' e => ?_
  have := finiteDimensional_vectorSpan_of_finite K ((Set.finite_of_encard_le_coe hA).subset
    (Set.sep_subset A fun x => name u x = name u g'))
  have h0 := Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 fun h => hc ⟨name u g', h⟩))
  have := vsub_mem_vectorSpan K (s := {x ∈ A | name u x = name u g'}) ⟨hg, e⟩ ⟨hg', rfl⟩
  rwa [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this

variable {L' Ch Uu Ξ Y Y' St O Msg Wit Q : Type} [Field L'] [Algebra B L'] [Fintype Ch] [Fintype Uu]
  [Fintype Ξ] [Fintype Q] {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]}

theorem fewLive_pack {ε : ℝ} {L : ℕ} (hN : N ≤ As) (hL : pack Dom As N ≤ L)
    (h : FirstRound Off z N As (CommonDenom k r) ε) : FewLive Off z N As k r L ε := fun U₀ hU U =>
  (Pr_mono fun _ hn hg => hn ⟨hg, (live_le hN).trans (by exact_mod_cast hL)⟩).trans (h U₀ hU U)

theorem level_sound {L d Θ : ℕ} {ε εh εp : ℝ≥0} {name : Uu → Resp K M s N → Y}
    {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O} {fin : O → Msg → Final (W × M) L'}
    {Rd : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop} (A : Solver k r Dom W M)
    (hN : N ≤ As) (hd : 0 < d) (h1 : FewLive Off z N As k r L ε) (hh : KeepsRank K name d εh)
    (hp : KeepsRank K name' 1 εp) (hΘ : As - 1 ≤ Θ) (hπ : ∀ st, SoundForFractions k r Θ Rd (Rel st)
      ((π st).bind fun o => .send Msg fun m => .done (fin o m))) :
    (level Off (ε + L.choose (d + 1) * εh) z name
      (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * εp) name' π).RBR fun p =>
      ∀ f, p.Valid fin Θ f → ∃ w ∈ Rd (A.fracs p.U (p.state fin f).S), Rel p.st w := by
  rintro ⟨⟨U₀, hU⟩, U⟩
  refine ⟨fun c => ¬ (ForAllResponses N As U₀ U (z c.1) (CommonDenom k r U) ∧ ∀ y,
    finrank K (vectorSpan K {g ∈ live N As U₀ U (z c.1) | name c.2 g = y}) < d), ?_, fun c hc y => ?_⟩
  · refine (Pr_prod_le (Bad := fun χ => ¬ (ForAllResponses N As U₀ U (z χ) (CommonDenom k r U) ∧
      (live N As U₀ U (z χ)).encard ≤ L)) (q := L.choose (d + 1) * εh) zero_le_one (by positivity)
      (fun _ _ => Pr_le_one _) fun χ hχ => le_trans ?_
        (names_flat hd εh.2 hh (not_not.1 hχ).2)).trans ?_
    · apply Pr_mono
      exact fun u hu => by_contra fun h => hu ⟨(not_not.1 hχ).1, fun y => not_le.1 fun e => h ⟨y, e⟩⟩
    · push_cast
      linarith [h1 U₀ hU U]
  obtain ⟨h2, h3⟩ := not_not.1 hc
  refine ⟨_, (names_separate εp.2 hp (flat_count hN (Set.sep_subset _ _) (h3 y))).trans_eq (by simp),
    fun ξ hξ y' st => (Proto.rbr_bind _ _).2 ?_⟩
  have hl : ∀ o (f : Resp K M s N × Msg), Stage.Valid ⟨st, U₀, U, z c.1,
      fun g => name c.2 g = y ∧ name' ξ g = y', o⟩ fin Θ f → f.1 ∈ live N As U₀ U (z c.1) :=
    fun o f ⟨_, T, a, b⟩ => le_trans (by omega) (card_le_card fun x hx => (b.2 x hx).1)
  by_cases hg : ∃ g ∈ live N As U₀ U (z c.1), (name c.2 g = y ∧ name' ξ g = y') ∧
    ¬ ∃ w ∈ Rd (A.fracs U (agree U₀ U (z c.1) fun a c => g a c)), Rel st w
  swap
  · refine Proto.rbr_of_forall (fun o => ?_) _
    exact fun f hf => by_contra fun hw => hg ⟨f.1, hl o f hf, hf.1, hw⟩
  obtain ⟨g, g1, g2, g3⟩ := hg
  have hF := A.spec _ _ (h2 _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl g1)
  refine ((Proto.rbr_bind _ _).1 (hπ st _ hF.isFr g3)).mono fun o ho => ?_
  rintro ⟨g', m⟩ hf
  obtain rfl : g' = g := not_not.1 hξ ⟨hl o _ hf, hf.1.1⟩ ⟨g1, g2.1⟩ (hf.1.2.trans g2.2.symm)
  obtain ⟨T, t1, t2⟩ := State.few_of_fracs (p := ⟨st, U, _, fin o m⟩) hF (ho m)
  obtain ⟨-, T', a, b⟩ := hf
  have := card_le_card (coe_subset.1 (t2 _ b))
  omega

theorem invalid_points {Θ : ℕ} {εq : ℝ} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    {p : Stage St K W M O Dom s N} {fin : O → Msg → Final (W × M) L'} {f : Resp K M s N × Msg}
    (h : ¬ p.Valid fin Θ f) : Pr (fun q => p.named f.1 ∧ (p.state fin f).accepts (pts q)) ≤ εq := by
  by_cases h0 : p.named f.1 ∧ (p.state fin f).fin.ok
  · refine le_trans ?_ (hq {x | (p.state fin f).accepts {x}} (not_lt.1 fun hc => h ⟨h0.1, _, hc, h0.2,
      fun x hx => (mem_filter.1 hx).2.2 x rfl⟩))
    apply Pr_mono
    exact fun q hq x hx => mem_filter.2 ⟨mem_univ _, h0.2, fun _ e => e ▸ hq.2.2 x hx⟩
  · exact (Pr_false fun q hq => h0 ⟨hq.1, hq.2.1⟩).trans_le ((Pr_nonneg _).trans (hq ∅ (by simp)))

lemma second_eq {F R : Type} [Field F] [Fintype R] (π : Proto O) (Adm : O → Set F[X]) (H : ℕ)
    (εζ : ℝ≥0) (Z : Finset F) (k₂ : ℕ) (Φ : O → F → B[X] → F) (Mu : O → F → R → B[X]) :
    second π Adm H εζ Z k₂ Φ Mu = (upToZeta π H εζ Z).bind fun o => .send (degreeLT B k₂) fun g₂ =>
      .done ⟨o.2.1.1 ∈ Adm o.1 ∧ Φ o.1 o.2.2 g₂ = o.2.1.1.eval o.2.2.1, {linEq g₂ (Mu o.1 o.2.2)}⟩ := by
  rw [upToZeta, Proto.bind_assoc]; rfl
end PolyMultLevels
