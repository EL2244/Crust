import BuiltShapes
import PolyMultipliers.MergedLevelChecks
/-! Knowledge soundness for the model of the full level (bit seeds, Cantor basis, scalar,
packed and merged checks, earlier and later rounds). -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets
variable {K F Pos O O₁ O₂ St Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K]
  [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)

/-- the extractor for the last level on (U₀, U, z, g), then that of the scheme in clear -/
noncomputable def out (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) (As : ℕ)
    (ext : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit) (p : Λ.View O) : Option Wit :=
  (extract Λ.σ A pr As (fun i _ => p.U i) (agree (s := 1) (fun _ (_ : Unit) => p.U₀) (fun i _ => p.U i)
    (fun _ => Λ.z p.ans) fun _ _ => p.g)).bind fun f => ext fun j => f ((j.1, ()), j.2)

/-- Level.concreteLevel with that extractor -/
noncomputable def concreteLevel' (past : Proto St) (π : St → Proto O) (cl : St → O → Claim F Λ.w Λ.l)
    (ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit) (Off : Set (Dom → K))
    (ε₁ εζ εq : ℝ≥0) (later : St → Λ.View O → Proto Prop)
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) (As : ℕ) :
    Proto (Outcome St Wit) :=
  past.bind fun a => (Λ.proto Off ε₁ εζ εq (π a)).bind fun p => (later a p).bind fun acc =>
    .done ⟨a, p.clear (cl a p.o) ∧ acc, out Λ A pr As (ext a) p⟩

variable (h3 : finrank K F = 3) {past : Proto St} {π₁ π₁' : St → Proto O₁} {π₂ π₂' : St → O₁ → Proto O₂}
  {y : St → O₁ → Fin Λ.w → F} {θ : St → O₂ → Fin Λ.l → F} {err : St → O₁ × O₂ → F[X] → F}
  {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit} {Rel : St → Wit → Prop}
  (hc : (Λ.inClear past (fun a => seq (π₁ a) (π₂ a)) (fun a o => ⟨y a o.1, θ a o.2, err a o⟩) ext).Knowledge Rel)
  {later : St → Λ.View (O₁ × O₂) → Proto Prop}
  (hl : ∀ a p, p.Short → ¬ p.merged ⟨y a p.o.1, θ a p.o.2, err a p.o⟩ → (later a p).RBR Not) (Off : Set (Dom → K))
  (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) {n₁ As c : ℕ}
  (e : Fin Λ.w × Unit ≃ (Fin n₁ → Bool) × Fin 3) (v : Basis (Fin 3) K F)
  (rows : ∀ a, Folds (As - 1) (fun o (i : Fin Λ.w × Unit) => y a o i.1) (π₁ a) (π₁' a) n₁
    fun i => .C (v (e i).2) * eqP F (e i).1)
  (cols : ∀ a o, Folds c (fun o u => ∏ j, bif u j then θ a o j else 1 + θ a o j) (π₂ a o) (π₂' a o) Λ.l (eqP F))
include h3 hc hl rows cols

theorem familyLast_sharp {Θ r' j Lζ : ℕ} {ε₁ εζ εq : ℝ≥0} {μ : ℕ} (hμ : μ = 2 ^ Λ.l)
    (h : 0 < Λ.H ∧ 0 < Λ.w ∧ 1 ≤ Λ.r ∧ μ * Λ.H + 3 * Λ.r ≤ As ∧ Λ.H + Λ.r ≤ Lζ ∧ As = Θ + 2 + r' ∧
      μ * Λ.H + 4 * μ + r' ≤ Θ + 1 ∧ j ≤ r' ∧ As - 1 ≤ c ∧ μ * Λ.H + 3 * μ - 1 + Λ.r ≤ Θ + 1 ∧
      μ * Λ.H + 3 * μ - 1 + 5 * μ - 1 ≤ Θ + 1 ∧ μ * Λ.H + 3 * μ - 1 + 2 * μ + r' ≤ Θ + 1 + j ∧
      ((Θ + 1) * r' * 3 + (Λ.H + 27) + 3).choose 3 ≤ Lζ ∧ ((Θ + 1) * (r' - j) + 4) *
        ((Θ + 1) * (r' - j) + 2).choose 2 * (As - 1).choose j ≤ (c - (As - 1)) * r'.choose j)
    (h₁ : (Λ.w / 2 ^ Λ.b) ^ (Λ.r + 1) * bin #Dom As (2 ^ Λ.l * Λ.H + Λ.r) (Λ.r + 1) ≤ ε₁)
    (hζ : Lζ / (Fintype.card K ^ 3 - Fintype.card K ^ 2 : ℝ) ≤ εζ)
    (hq : (Θ / Λ.t) ^ Λ.t / ∏ q, (#(Λ.str q) : ℝ) + Λ.t / Fintype.card K ^ 3 ≤ εq) :
    (concreteLevel' Λ past (fun a => seq (π₁' a) (π₂' a)) (fun a o => ⟨y a o.1, θ a o.2, err a o⟩) ext Off
      ε₁ εζ εq later A pr As).Knowledge Rel := by
  subst hμ
  obtain ⟨hH, hw, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ := h
  have hF : Fintype.card F = Fintype.card K ^ 3 := h3 ▸ Module.card_eq_pow_finrank
  have hZ := Λ.generator h3
  have hZ' : (Fintype.card K ^ 3 - Fintype.card K ^ 2 : ℝ) ≤ #({ζ | ζ ∉ Λ.plane} : Finset F) := by
    have a := card_filter_add_card_filter_not (s := univ) (· ∈ Λ.plane)
    have b := Nat.pow_le_pow_right (Fintype.card_pos (α := K))
      (Nat.lt_succ_iff.1 ((Submodule.finrank_lt Λ.proper).trans_eq h3))
    rw [← Module.card_eq_pow_finrank, Fintype.card_subtype] at b
    rw [card_univ, hF] at a
    rw [sub_le_iff_le_add']
    exact_mod_cast a.ge.trans (Nat.add_le_add_right b _)
  have h1 : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun ans (_ : Fin 1) => Λ.z ans) _ As
      (CommonDenom (2 ^ Λ.l * Λ.H) Λ.r) ε₁ := fun U₀ _ U => by
    have := seeded_bits (U₀ := U₀) (U := U) (As := As) hw (Nat.mul_pos Λ.σ.pos hH) Λ.bit_indep
      (pos := fun q => Λ.pos (q.1.2, q.2)) (fun a b e => by
        have := Prod.mk.inj (Λ.pos_inj e)
        exact Prod.ext (Prod.ext (Subsingleton.elim _ _) this.1) this.2) cantor_deg (by omega)
    simp only [one_mul, Algebra.algebraMap_self, Polynomial.map_id] at this
    refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) (this.trans h₁)
    exact (q g hg S hS hA).1
  refine (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 hc).mono fun a ha =>
    (Proto.rbr_bind _ _).2 fun U => ?_)
  obtain ⟨γ, g1, g2⟩ : ∃ γ : O₂ → F, (∀ o, γ o ≠ 0) ∧ ∀ o, (∀ j, θ a o j ≠ 1) → γ o = ∏ j, (1 + θ a o j) :=
    ⟨fun o => if ∀ j, θ a o j ≠ 1 then ∏ j, (1 + θ a o j) else 1, fun o => by
      dsimp only
      split_ifs with h
      exacts [prod_ne_zero_iff.2 fun j _ e => h j (CharTwo.add_eq_zero.1 e).symm, one_ne_zero],
      fun o h => if_pos h⟩
  obtain ⟨bad, c1, c2⟩ := (Proto.rbr_bind _ _).1 (assemble (St := Unit) Λ.σ A pr hH h1
    (π₁ := fun _ => π₁ a) (π₂ := fun _ => π₂ a) (y₁ := fun o i => y a o i.1)
    (y₂ := fun o u => ∏ j, bif u j then θ a o j else 1 + θ a o j)
    (Adm := fun o => {h | err a o h = 0}) (Rel := fun _ f => ∃ w ∈ ext a fun j => f ((j.1, ()), j.2), Rel a w)
    (fun _ f hf => ((Proto.rbr_bind _ _).1 (ha fun j => f ((j.1, ()), j.2))).mono fun o ho =>
      fun h => hf (ho (by
        simp only [PolyMultLevels.fold, Fintype.sum_prod_type, Fintype.sum_unique, Set.mem_setOf_eq] at h ⊢
        exact h)))
    (fun _ => .start ((eqP_indep v.linearIndependent).comp e e.injective) (rows a))
    (fun _ o => .start eqP_indep' (cols a o))
    (lastRound_strata' Λ.disjoint Θ) a7 a8 a9 (form_dual Λ.σ (fun _ o => .start eqP_indep' (cols a o)) a8 h3 hZ b6
      (tower_dual Λ.σ_eq Λ.basis_eq) (by omega) b1 b7 a9 b4 b5 γ g1) (by have := Λ.σ.pos; omega))
    (⟨fun _ _ => U.1, trivial⟩, fun i _ => U.2 i)
  refine ⟨bad, c1, fun ans hχ g => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (c2 ans hχ (fun _ _ => g) ()))).mono fun o ho h => ?_)⟩
  obtain ⟨bz, d1, d2⟩ := ho h
  refine ⟨bz, d1.trans (le_trans ?_ hζ), fun ζ hz g₂ => ?_⟩
  · simp only [NNReal.coe_div, NNReal.coe_natCast]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sub_pos.2 (pow_lt_pow_right₀ ?_ (by norm_num))) hZ'
    exact_mod_cast Fintype.one_lt_card
  obtain ⟨bq, e1, e2⟩ := d2 ζ hz g₂
  by_cases w : ∃ w ∈ (extract Λ.σ A pr As (fun i _ => U.2 i) (agree (s := 1) (fun _ (_ : Unit) => U.1.1)
      (fun i _ => U.2 i) (fun _ => Λ.z ans) fun _ _ => g)).bind fun f => ext a fun j => f ((j.1, ()), j.2),
      Rel a w
  · refine Proto.rbr_coin_of_forall fun x => (Proto.rbr_bind _ _).2 ?_
    exact Proto.rbr_of_forall (fun _ _ => w) _
  refine ⟨_, ((Pr_prod_le (E := fun x : (∀ q, Λ.str q) × F =>
    Level.View.clear ⟨U.1, U.2, ans, g, o, h, ζ, g₂, x.1, x.2⟩ ⟨y a o.1, θ a o.2, err a o⟩ ∧
    Level.View.merged ⟨U.1, U.2, ans, g, o, h, ζ, g₂, x.1, x.2⟩ ⟨y a o.1, θ a o.2, err a o⟩)
    (Bad := bq) (q := Λ.t / Fintype.card K ^ 3) zero_le_one (by positivity)
      (fun _ _ => Pr_le_one _) fun x hx => ?_).trans (add_le_add ((mul_one _).trans_le (e1.trans_eq
        (by simp))) le_rfl)).trans hq, fun x hx => (Proto.rbr_bind _ _).2 ?_⟩
  swap
  · rcases not_and_or.1 hx with hc | hc
    · exact Proto.rbr_of_forall (fun _ q => (hc q.1).elim) _
    · exact (hl a _ ⟨mem_degreeLT.1 g.2, mem_degreeLT.1 g₂.2⟩ hc).mono fun _ hn q => (hn q.2).elim
  refine (Λ.merge_bound ⟨U.1, U.2, ans, g, o, h, ζ, g₂, x, 0⟩ _ (hZ ζ ζ.2)
    fun ⟨f1, f2, f3⟩ => w ?_).trans_eq (by rw [hF, Nat.cast_pow])
  obtain ⟨f, k1, k2⟩ := e2 x hx ⟨⟨f2, by simp only [Λ.top, g2 _ f1.1]; exact f1.2⟩, by
    rintro _ ⟨q, rfl⟩
    refine ⟨by simpa [agree] using (f3 q).1, fun E hE => ?_⟩
    rw [Set.mem_singleton_iff.1 hE, atPoint_linEq]
    simp only [g2 _ f1.1, ← div_eq_inv_mul]
    exact (f3 q).2⟩
  exact k2.imp fun w b => ⟨Option.mem_bind_iff.2 ⟨f, k1, b.1⟩, b.2⟩

omit h3 hc hl rows cols in
lemma seed_num {w n k r b : ℕ} (h : 0 < (As - (r + 1)).choose (k + r) ∧ w ^ (r + 1) * n.choose (k + r + (r + 1)) *
    2 ^ b ≤ (2 ^ 64) ^ (r + 1) * (As - (r + 1)).choose (k + r)) :
    (w / 2 ^ 64 : ℝ) ^ (r + 1) * bin n As (k + r) (r + 1) ≤ (1 / 2 ^ b : ℝ≥0) := by
  have := h.1
  push_cast
  rw [bin, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h.2

/-- Shape with 34816 points: 2^-137, 2^-148, 2^-118; a row round
pays 325 and a column round 2^52 more values a degree; 18 grinding bits. -/
theorem sharp_setSmall (hK : Fintype.card K = 2 ^ 64) (hn : #Dom = 34816) (hm : ∀ q, #(Λ.str q) = 2048)
    (e' : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t, As, c) = (64, 24, 3, 25, 37, 17, 326, 2 ^ 52)) :
    (concreteLevel' Λ past (fun a => seq (π₁' a) (π₂' a)) (fun a o => ⟨y a o.1, θ a o.2, err a o⟩) ext Off
      (1 / 2 ^ 137) (1 / 2 ^ 148) (1 / 2 ^ 118) later A pr As).Knowledge Rel := by
  simp only [Prod.mk.injEq] at e'
  refine familyLast_sharp Λ h3 hc hl Off A pr e v rows cols (Θ := 279) (r' := 45) (j := 4) (Lζ := 2 ^ 44 - 1)
    (μ := 8) (by simp [e']) ?_ ?_ ?_ ?_
  · simp only [e', Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · simp only [e', hn]
    exact seed_num (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
  · rw [hK]; norm_num
  · simp only [hm, prod_const, card_univ, Fintype.card_fin, e', hK]; norm_num

/-- Shape with 131072 points: 2^-137, 2^-141, 2^-122; a row round pays 766 and a column round 2^51 more values a degree; 14 grinding bits. -/
theorem sharp_setLarge (hK : Fintype.card K = 2 ^ 64) (hn : #Dom = 131072) (hm : ∀ q, #(Λ.str q) = 8192)
    (e' : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t, As, c) = (64, 48, 4, 28, 92, 16, 767, 2 ^ 51)) :
    (concreteLevel' Λ past (fun a => seq (π₁' a) (π₂' a)) (fun a o => ⟨y a o.1, θ a o.2, err a o⟩) ext Off
      (1 / 2 ^ 137) (1 / 2 ^ 141) (1 / 2 ^ 122) later A pr As).Knowledge Rel := by
  simp only [Prod.mk.injEq] at e'
  refine familyLast_sharp Λ h3 hc hl Off A pr e v rows cols (Θ := 645) (r' := 120) (j := 1) (Lζ := 2 ^ 51 - 1)
    (μ := 16) (by simp [e']) ?_ ?_ ?_ ?_
  · simp only [e', Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · simp only [e', hn]
    exact seed_num (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
  · rw [hK]; norm_num
  · simp only [hm, prod_const, card_univ, Fintype.card_fin, e', hK]; norm_num
#print axioms sharp_setSmall
#print axioms sharp_setLarge
end ShortAgreementSets
