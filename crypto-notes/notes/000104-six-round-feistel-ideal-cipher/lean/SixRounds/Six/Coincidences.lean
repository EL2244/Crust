import SixRounds.Six.Coincidences.Layout

/-!
# Coincidences are rare

We prove that the calculus `AtMost` is sound. Along a derivation we keep one call for each point that has been read, and the set
of sums of four components that are already known not to vanish by accident. Each further sum adds `1 / N`, and is counted only
once. So if at most `M` points are read, all coincidences together have probability at most `(2M + 3)⁴ / N`.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

open Classical

variable {K W : Type} [AddCommGroup W]

namespace Coincidences

/-- The word 0, and the inputs and outputs of the calls. -/
def parts (C : Finset (Point K (Expr K W))) : Finset (Expr K W) :=
  insert (.word 0) (C.image (·.input) ∪ C.image fun c => .call c.1 c.2.1 c.input)

/-- The sums of four of these. -/
def sums (C : Finset (Point K (Expr K W))) : Finset (Expr K W) :=
  (parts C ×ˢ parts C ×ˢ parts C ×ˢ parts C).image fun (a, b, c, d) => (a.add b).add (c.add d)

/-- The expression is hidden, and yet it is zero. -/
def Accident (F : Point K W → W) (R : List (Expr K W)) (e : Expr K W) : Prop := IsHidden F R e ∧ e.val F = 0

/-- A stage of a derivation: throughout `G`, the calls `C` have been read, the expressions `R` revealed, and the sums `s` are no
accidents. -/
structure Stage (S : (Point K W → W) → Finset (Point K W)) (M : ℕ) (G : (Point K W → W) → Prop)
    (C : Finset (Point K (Expr K W))) (R : List (Expr K W)) (s : Finset (Expr K W)) : Prop where
  layout : Layout G C R
  within : ∀ F, G F → ∀ c ∈ C, site F c ∈ S F
  few : C.card ≤ M + 1
  subset : s ⊆ sums C
  clear : ∀ F, G F → ∀ e ∈ s, ¬Accident F R e

variable {S : (Point K W → W) → Finset (Point K W)} {M : ℕ} {G : (Point K W → W) → Prop}
  {C C' : Finset (Point K (Expr K W))} {R : List (Expr K W)} {s t : Finset (Expr K W)} {a b c d e : Expr K W} {v : ℝ}

theorem mem_parts : e ∈ parts C ↔ e = .word 0 ∨ ∃ c ∈ C, e = c.input ∨ e = .call c.1 c.2.1 c.input := by
  simp only [parts, Finset.mem_insert, Finset.mem_union, Finset.mem_image, and_or_left, exists_or, eq_comm]

theorem mem_sums : e ∈ sums C ↔
    ∃ a b c d, (a ∈ parts C ∧ b ∈ parts C ∧ c ∈ parts C ∧ d ∈ parts C) ∧ (a.add b).add (c.add d) = e := by
  simp only [sums, Finset.mem_image, Prod.exists, Finset.mem_product]

theorem sums_mono (h : C ⊆ C') : sums C ⊆ sums C' := by
  unfold sums parts
  gcongr

theorem card_sums_le (C : Finset (Point K (Expr K W))) : (sums C).card ≤ (2 * C.card + 1) ^ 4 := by
  have : (parts C).card ≤ 2 * C.card + 1 := (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
    (Finset.card_union_le ..).trans <| (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (two_mul _).ge
  refine Finset.card_image_le.trans (le_trans (le_of_eq ?_) (Nat.pow_le_pow_left this 4))
  simp only [Finset.card_product]; ring

theorem over_call {c : Point K (Expr K W)} (hc : c ∈ C) : Over G C R (.call c.1 c.2.1 c.input) :=
  ⟨c, hc, fun _ _ => ⟨rfl, not_isHidden.2 fun _ _ => ZModModule.add_self _⟩⟩

theorem Layout.over_sums (h : Layout G C R) (he : e ∈ sums C) : Over G C R e := by
  have built {e} (he : e ∈ parts C) : Over G C R e := by
    obtain rfl | ⟨c, hc, rfl | rfl⟩ := mem_parts.1 he
    exacts [trivial, h.inputs c hc, over_call hc]
  obtain ⟨a, b, c, d, ⟨ha, hb, hc, hd⟩, rfl⟩ := mem_sums.1 he
  exact ⟨⟨built ha, built hb⟩, built hc, built hd⟩

variable [Module F2 W]

/-- If no sum over `C` is an accident, then there is no coincidence among calls that repeat those of `C`. -/
theorem noCoincidence_of_sums {F : Point K W → W} {calls : Set (Point K (Expr K W))} (hF : G F)
    (built : ∀ p ∈ calls, Over G C R (.call p.1 p.2.1 p.input)) (clear : ∀ e ∈ sums C, ¬Accident F R e) :
    NoCoincidence F R calls := by
  intro δ keeps
  have same : ∀ a ∈ components calls, ∃ a' ∈ parts C, a'.val F = a.val F ∧ a'.change F δ = a.change F δ := by
    rintro a (rfl | ⟨p, hp, ha⟩)
    · exact ⟨_, mem_parts.2 (.inl rfl), rfl, rfl⟩
    obtain ⟨c, hc, h⟩ := built p hp
    obtain ⟨point, known⟩ := h F hF
    obtain rfl | rfl := ha
    · exact ⟨_, mem_parts.2 (.inr ⟨c, hc, .inl rfl⟩), congrArg (·.2.2) point, (xor_eq_zero.1 (not_isHidden.1 known δ keeps)).symm⟩
    · exact ⟨_, mem_parts.2 (.inr ⟨c, hc, .inr rfl⟩), congrArg F point, congrArg δ point⟩
  intro a ha b hb c hc d hd eq
  obtain ⟨a', ha, va, ca⟩ := same a ha
  obtain ⟨b', hb, vb, cb⟩ := same b hb
  obtain ⟨c', hc, vc, cc⟩ := same c hc
  obtain ⟨d', hd, vd, cd⟩ := same d hd
  rw [← va, ← vb, ← vc, ← vd] at eq
  rw [← ca, ← cb, ← cc, ← cd]
  have known := fun h => clear _ (mem_sums.2 ⟨a', b', c', d', ⟨ha, hb, hc, hd⟩, rfl⟩) ⟨h, xor_eq_zero.2 eq⟩
  exact xor_eq_zero.1 (not_isHidden.1 known δ keeps)

variable [Finite K] [Finite W]

/-- The claim at a stage: given the revealed words, `G` has probability at most `v`, plus `1 / N` for each sum still to come. -/
def Claim (M : ℕ) (G : (Point K W → W) → Prop) (R : List (Expr K W)) (s : Finset (Expr K W)) (v : ℝ) : Prop :=
  (randomOracle (Point K W) W).pr G ≤ (1 / Nat.card W) ^ R.length * (v + ((2 * M + 3) ^ 4 - s.card) / Nat.card W)

/-- We may assume that the sums `t` are no accidents. -/
theorem Stage.exclude (h : Stage S M G C R s) (built : ∀ e ∈ t, Over G C R e)
    (rest : Claim M (fun F => G F ∧ ∀ e ∈ t ∪ s, ¬Accident F R e) R (t ∪ s) v) : Claim M G R s v := by
  have rare := (randomOracle (Point K W) W).pr_exists_mem_le_card_mul (t \ s) (E := fun e F => G F ∧ Accident F R e)
    (p := (1 / Nat.card W) ^ (R.length + 1)) fun e he => (h.layout.reveal (built e (Finset.mem_sdiff.1 he).1) 0 fun _ => id).pr_le
  refine (Law.pr_le_add _ fun F hF => ?_).trans ((add_le_add rest rare).trans (le_of_eq ?_))
  · have := h.clear F hF
    simp only [Finset.mem_union, Finset.mem_sdiff]
    grind
  · rw [← Finset.card_sdiff_add_card, pow_succ _ R.length]; push_cast; ring

/-- We may assume that one more call has been read: either it is known to repeat an earlier call, or it reads a new point. -/
theorem Stage.read_call (h : Stage S M G C R s) (small : ∀ F, (S F).card ≤ M) {i : Fin 6} {k : K} (ha : Over G C R a)
    (reads : ∀ F, G F → (i, k, a.val F) ∈ S F)
    (rest : ∀ G' C' s', (∀ F, G' F → G F) → C ⊆ C' → Stage S M G' C' R s' → Over G' C' R (.call i k a) → Claim M G' R s' v)
    {F₁ : Point K W → W} (h₁ : G F₁) : Claim M G R s v := by
  by_cases old : ∃ F₀ c, G F₀ ∧ c ∈ C ∧ site F₀ c = (i, k, a.val F₀) ∧ ¬IsHidden F₀ R (a.add c.input)
  · obtain ⟨F₀, c, h₀, hc, same, known⟩ := old
    have built : Over G C R (a.add c.input) := ⟨ha, h.layout.inputs c hc⟩
    refine rest G C s (fun _ => id) subset_rfl h ⟨c, hc, fun F hF => ⟨?_, mt (h.layout.isHidden built h₀ hF) known⟩⟩
    simp only [site, Prod.mk.injEq] at same ⊢
    exact ⟨same.1, same.2.1, (xor_eq_zero.1 ((h.layout.val_eq built h₀ hF known).trans (xor_eq_zero.2 same.2.2.symm))).symm⟩
  let differences := C.image fun c => (a.add c.input).add (.add (.word 0) (.word 0))
  have sub := Finset.subset_insert (i, k, a) C
  refine h.exclude (t := differences) (Finset.forall_mem_image.2 fun c hc => ⟨⟨ha, h.layout.inputs c hc⟩, trivial, trivial⟩)
    (rest _ (insert (i, k, a) C) _ (fun _ => And.left) sub ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun _ => And.right⟩
      (over_call (Finset.mem_insert_self (i, k, a) C)))
  · rintro F ⟨hF, clear⟩ c hc c' hc' same
    have new (c) (hc : c ∈ C) : site F c ≠ (i, k, a.val F) := fun same => old ⟨F, c, hF, hc, same, fun hidden =>
      clear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
        ⟨by simpa [IsHidden] using hidden, by simpa [xor_eq_zero, site] using (congrArg (·.2.2) same).symm⟩⟩
    obtain rfl | hc := Finset.mem_insert.1 hc <;> obtain rfl | hc' := Finset.mem_insert.1 hc'
    exacts [rfl, absurd same.symm (new _ hc'), absurd same (new _ hc), h.layout.distinct F hF hc hc' same]
  · exact (Finset.forall_mem_insert ..).2
      ⟨ha.mono (fun _ => And.left) sub, fun c hc => (h.layout.inputs c hc).mono (fun _ => And.left) sub⟩
  · exact fun e he => ((h.layout.mono fun _ => And.left).revealed e he).imp_left (·.mono (fun _ => id) sub)
  · exact fun F hF => h.layout.hidden F hF.1
  · exact fun F hF => (Finset.forall_mem_insert ..).2 ⟨reads F hF.1, h.within F hF.1⟩
  · exact (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
      (Finset.card_le_card_of_injOn _ (h.within F₁ h₁) (h.layout.distinct F₁ h₁)).trans (small F₁)
  · refine Finset.union_subset (Finset.image_subset_iff.2 fun c hc => ?_) (h.subset.trans (sums_mono sub))
    exact mem_sums.2 ⟨_, _, _, _, ⟨mem_parts.2 (.inr ⟨_, Finset.mem_insert_self .., .inl rfl⟩),
      mem_parts.2 (.inr ⟨c, sub hc, .inl rfl⟩), mem_parts.2 (.inl rfl), mem_parts.2 (.inl rfl)⟩, rfl⟩

/-- The claim holds when `G` is impossible or `v` is at least 1. -/
theorem Stage.claim (h : Stage S M G C R s) (nonneg : 0 ≤ v) (one : ∀ F, G F → 1 ≤ v) : Claim M G R s v := by
  have few : (s.card : ℝ) ≤ (2 * M + 3) ^ 4 := by
    have := h.few
    exact_mod_cast (Finset.card_le_card h.subset).trans ((card_sums_le C).trans (Nat.pow_le_pow_left (by omega) 4))
  have slack : (0 : ℝ) ≤ ((2 * M + 3) ^ 4 - s.card) / Nat.card W := div_nonneg (sub_nonneg.2 few) (Nat.cast_nonneg _)
  by_cases ex : ∃ F, G F
  · exact h.layout.pr_le.trans (le_mul_of_one_le_right (by positivity) (by linarith [one _ ex.choose_spec]))
  · exact (Law.pr_eq_zero _ (not_exists.1 ex)).trans_le (mul_nonneg (by positivity) (add_nonneg nonneg slack))

/-- We may assume that all the calls of an expression have been read. -/
theorem Stage.read (h : Stage S M G C R s) (small : ∀ F, (S F).card ≤ M) (nonneg : 0 ≤ v)
    (reads : ∀ F, G F → e.ReadsIn F (S F))
    (rest : ∀ G' C' s', (∀ F, G' F → G F) → C ⊆ C' → Stage S M G' C' R s' → Over G' C' R e → Claim M G' R s' v) :
    Claim M G R s v := by
  induction e generalizing G C s with
  | word => exact rest G C s (fun _ => id) subset_rfl h trivial
  | add a b ha hb =>
    refine ha h (fun F hF => (reads F hF).1) fun G₁ C₁ s₁ g₁ c₁ h₁ a₁ => ?_
    refine hb h₁ (fun F hF => (reads F (g₁ F hF)).2) fun G₂ C₂ s₂ g₂ c₂ h₂ b₂ => ?_
    exact rest G₂ C₂ s₂ (fun F hF => g₁ F (g₂ F hF)) (c₁.trans c₂) h₂ ⟨a₁.mono g₂ c₂, b₂⟩
  | call i k a ha =>
    refine ha h (fun F hF => (reads F hF).1) fun G₁ C₁ s₁ g₁ c₁ h₁ a₁ => ?_
    by_cases ex : ∃ F, G₁ F
    · exact h₁.read_call small a₁ (fun F hF => (reads F (g₁ F hF)).2)
        (fun G₂ C₂ s₂ g₂ c₂ => rest G₂ C₂ s₂ (fun F hF => g₁ F (g₂ F hF)) (c₁.trans c₂)) ex.choose_spec
    · exact h₁.claim nonneg fun F hF => absurd ⟨F, hF⟩ ex

end Coincidences

open Coincidences

variable [Finite W] {R : List (Expr K W)} {X : (Point K W → W) → Prop} {v : ℝ}

private theorem bound_nonneg {S : (Point K W → W) → Set (Point K W)} (h : AtMost S R X v) : 0 ≤ v := by
  induction h with
  | trivial nonneg => exact nonneg
  | mono _ _ hv ih => exact ih.trans hv
  | generic _ _ _ _ ih => exact ih
  | reveal _ _ _ _ _ ih => exact Law.ex_nonneg _ _ ih

variable [Module F2 W] [Finite K] {S : (Point K W → W) → Finset (Point K W)} {M : ℕ}

/-- The induction on the derivation. -/
theorem AtMost.claim (small : ∀ F, (S F).card ≤ M) (h : AtMost (fun F => S F) R X v) :
    ∀ G C s, Stage S M G C R s → (∀ F, G F → X F) → Claim M G R s v := by
  induction h with
  | trivial nonneg one => exact fun G C s st sub => st.claim nonneg fun F hF => one F (sub F hF)
  | mono _ hX hv ih => exact fun G C s st sub => (ih G C s st fun F hF => hX F (sub F hF)).trans (by gcongr)
  | @generic R X v calls finite reads h ih =>
    intro G C s st sub
    -- The sum of all the calls.
    obtain ⟨e, he, built⟩ : ∃ e : Expr K W, (∀ F, X F → e.ReadsIn F (S F)) ∧
        ∀ G C, Over G C R e → ∀ p ∈ calls, Over G C R (.call p.1 p.2.1 p.input) := by
      clear h ih
      induction calls, finite using Set.Finite.induction_on with
      | empty => exact ⟨.word 0, by simp⟩
      | @insert p calls _ _ ih =>
        obtain ⟨e, he, built⟩ := ih fun F hF p hp => reads F hF p (.inr hp)
        exact ⟨.add (.call p.1 p.2.1 p.input) e, fun F hF => ⟨reads F hF p (.inl rfl), he F hF⟩,
          fun G C h => Set.forall_mem_insert.2 ⟨h.1, built G C h.2⟩⟩
    refine st.read small (bound_nonneg h) (fun F hF => he F (sub F hF)) fun G' C' s' g' _ st' e' => ?_
    refine st'.exclude (t := sums C') (fun _ => st'.layout.over_sums) (ih _ C' _ ?_ fun F hF => ⟨sub F (g' F hF.1), ?_⟩)
    · exact ⟨st'.layout.mono fun _ => And.left, fun F hF => st'.within F hF.1, st'.few,
        Finset.union_subset subset_rfl st'.subset, fun _ => And.right⟩
    · exact noCoincidence_of_sums hF.1 (built G' C' e') fun e he => hF.2 e (Finset.mem_union_left _ he)
  | @reveal R X e v reads hidden h ih =>
    intro G C s st sub
    have := Fintype.ofFinite W
    refine st.read small (Law.ex_nonneg _ _ fun w => bound_nonneg (h w)) (fun F hF => reads F (sub F hF))
      fun G' C' s' g' _ st' e' => ?_
    have each (w : W) := ih w (fun F => e.val F = w ∧ G' F) C' s'
      ⟨st'.layout.reveal e' w fun F hF => ⟨hF.2, hidden F (sub F (g' F hF.2)), hF.1⟩, fun F hF => st'.within F hF.2, st'.few,
        st'.subset, fun F hF r hr acc => st'.clear F hF.2 r hr ⟨acc.1.mono (by simp), acc.2⟩⟩
      fun F hF => ⟨sub F (g' F hF.2), hF.1⟩
    refine (Law.pr_eq_sum_fiber _ G' (e.val ·)).trans_le ((Finset.sum_le_sum fun w _ => each w).trans (le_of_eq ?_))
    have N : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
    rw [sum_eq_card_mul_ex_unif, Law.ex_const_mul, Law.ex_add, Law.ex_const, ← Nat.card_eq_fintype_card,
      List.length_cons, pow_succ]
    field_simp

/-- **The calculus is sound.** If the observer reads at most `M` points, then coincidences add at most `(2M + 3)⁴ / N` to the
bound. Compare Lemma 16.7. -/
theorem AtMost.sound (small : ∀ F, (S F).card ≤ M) (h : AtMost (fun F => S F) [] X v) :
    (randomOracle (Point K W) W).pr X ≤ v + (2 * M + 3) ^ 4 / Nat.card W := by
  simpa [Claim] using h.claim small X ∅ ∅ ⟨⟨by simp, by simp, by simp, fun _ _ => True.intro⟩, by simp, by simp, by simp, by simp⟩
    fun _ => id

end SixRounds.Six
