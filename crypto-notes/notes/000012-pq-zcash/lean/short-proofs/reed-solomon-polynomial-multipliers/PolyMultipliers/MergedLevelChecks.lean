import PolyMultipliers.ClosedInstances
/-! Merged checks that read the whole record, and the last level of a folding scheme. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
section
variable {B K L W M Ch Q St Wit O Γ : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] [Fintype Γ] {Dom : Finset B} {s N k r As Θ : ℕ}
  {pts : Q → Set Dom}

lemma merged_tail {p : State St W M L Dom} {G : State St W M L Dom → Prop} {εq ε' : ℝ} {ε : ℝ≥0}
    (hε : εq + ε' ≤ ε) (h0 : 0 ≤ ε') (h : (Proto.done p).RBR fun p => G p ∨ #p.S < As ∨ ¬ p.fin.ok ∨
      ∃ E ∈ p.fin.eqs, wt k r E ≤ Θ ∧ #{x ∈ p.S | atPoint E x (fun i => p.U i.1 i.2 x) = 0} ≤ wt k r E)
    (hq : LastRound pts (max (As - 1) Θ) εq) {merged : Q → Γ → Prop}
    (hm : ∀ q, ¬ p.accepts (pts q) → Pr (merged q) ≤ ε') {next : Q × Γ → Proto O} {good : O → Prop}
    (hl : ∀ c, G p ∨ ¬ merged c.1 c.2 → (next c).RBR good) :
    (Proto.coin ε (Q × Γ) next).RBR good := by
  rcases h with h | h
  · exact Proto.rbr_coin_of_forall fun c => hl c (.inl h)
  obtain ⟨T, t1, t2⟩ : p.Few (max (As - 1) Θ) := h.elim (fun h => State.few_of_small (by omega))
    fun h => State.few_of (h.imp_right fun ⟨E, hE, a, b⟩ => ⟨E, hE, by omega⟩)
  refine ⟨fun c => merged c.1 c.2, (Pr_prod_le (E := fun c : Q × Γ => merged c.1 c.2)
    (Bad := fun q => p.accepts (pts q)) zero_le_one h0 (fun _ _ => Pr_le_one _) hm).trans ?_,
    fun c hc => hl c (.inr hc)⟩
  rw [mul_one]
  exact (add_le_add ((Pr_mono fun q => t2 _).trans (hq T t1)) le_rfl).trans hε

theorem merged_all {Off : Set (Fin s → M → Dom → K)} {ε₁ εq ε' : ℝ≥0} {z : Ch → Fin s → W → K[X]}
    {π : Ch → (Fin s → M → K[X]) → St → Proto O} {fin : O → Final (W × M) L}
    {ω : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop} (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁) (hπ : ∀ χ g st,
      SoundForFractions k r Θ ω (Rel st) ((π χ g st).bind fun o => .done (fin o)))
    (hq : LastRound pts (max (As - 1) Θ) εq) {merged : Run K W M Ch St O Dom s → Q → Γ → Prop}
    (hm : ∀ p q, ¬ (p.state z fin).accepts (pts q) → Pr (merged p q) ≤ ε')
    {later : Run K W M Ch St O Dom s → Q × Γ → Proto Prop}
    (hl : ∀ p c, ¬ merged p c.1 c.2 → (later p c).RBR Not) :
    ((commitAll Off ε₁ N π).bind fun p => .coin (εq + ε') (Q × Γ) fun c => (later p c).bind fun acc =>
      .done ⟨p.st, acc, ω (A.fracs p.U (p.state z fin).S)⟩).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 fun U => ?_
  obtain ⟨bad, b1, b2⟩ := commit_state (Rel := fun st : _ × St => Rel st.2) A h1
    (fun χ st => hπ χ st.1 st.2) U
  refine ⟨bad, b1, fun χ hχ g st => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (b2 χ hχ g (fun a c => g a c, st)))).mono fun o ho => ?_)⟩
  rw [Proto.RBR] at ho
  refine merged_tail le_rfl ε'.2 ho hq (hm ⟨U.1, U.2, χ, fun a c => g a c, st, o⟩) fun c hc => (Proto.rbr_bind _ _).2 (hc.elim (fun h => Proto.rbr_of_forall (fun _ => ?_) _)
      fun h => (hl _ c h).mono fun _ hn => ?_)
  exacts [fun _ => h, fun ha => (hn ha).elim]
end

variable {K F Pos O St Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K]
  [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)

lemma Realises.scale {I R : Type} [Fintype I] [Fintype R] {μ d : ℕ} {σ : Split K K I μ} {ζ : F}
    {y : R × I → F} {Φ : K[X] → F} {Mu : R → K[X]} (h : Realises σ ζ y d Φ Mu) (c : F) :
    Realises σ ζ (fun j => c * y j) d (fun p => c * Φ p) Mu :=
  ⟨fun p q => by rw [h.add, mul_add], fun p q => by rw [h.semi, mul_left_comm], h.deg,
    fun i u => by rw [h.weight]⟩

lemma Pr_powers {t : ℕ} {a : F} {e : Fin t → F} (h : ¬ (a = 0 ∧ ∀ q, e q = 0)) :
    Pr (fun γ : F => a + ∑ q : Fin t, γ ^ ((q : ℕ) + 1) * e q = 0) ≤ t / Fintype.card F := by
  obtain ⟨bad, h1, h2⟩ := roots_bad (fun e0 => h ((Fin.forall_fin_succ
    (P := fun i => (Fin.cons a e : Fin (t + 1) → F) i = 0)).1 fun i => by
      simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) e0)) (curve_deg (Fin.cons a e))
  refine Pr_le_of_card ((card_le_card fun γ hγ => h2 γ ?_).trans h1)
  simpa only [Fin.sum_univ_succ, eval_finsetSum, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, mul_comm (e _)]
    using (mem_filter.1 hγ).2

omit [CharP F 2] in
theorem sumcheck_rbr {d n : ℕ} : ∀ {P : (Fin n → F) → F} {c : F},
    (∀ i x, ∃ q : F[X], q.natDegree ≤ d ∧ ∀ a, P (Function.update x i a) = q.eval a) →
    ∑ b : Fin n → Bool, P (fun i => bif b i then 1 else 0) ≠ c →
    (sumcheck d n).RBR fun o => ¬ o.2 c (P o.1) := by
  induction n with
  | zero => exact fun _ h e => h (by simpa [Subsingleton.elim _ ![]] using e.symm)
  | succ n ih =>
    intro P c hP h m
    choose q hq hq' using fun b : Fin n → Bool => hP 0 (Fin.cons 0 fun i => bif b i then 1 else 0)
    simp only [Fin.update_cons_zero] at hq'
    by_cases hc : m.1.eval 0 + m.1.eval 1 = c
    swap
    · exact Proto.rbr_coin_of_forall fun a => (Proto.rbr_bind _ _).2
        (Proto.rbr_of_forall (fun _ e => hc e.1) _)
    obtain ⟨bad, b1, b2⟩ := roots_bad (p := ∑ b, q b - m.1) (n := d) (fun e => h (by
      rw [← hc, ← sub_eq_zero.1 e, eval_finsetSum, eval_finsetSum,
        ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1 <;> refine sum_congr rfl fun b _ => (congrArg P (funext ?_)).trans (hq' b _) <;>
        exact Fin.cases rfl fun _ => rfl)) ((natDegree_sub_le_of_le
      (natDegree_sum_le_of_forall_le _ _ fun b _ => hq b)
      (natDegree_le_of_degree_le (mem_degreeLE.1 m.2))).trans_eq (max_self _))
    refine ⟨(· ∈ bad), by exact_mod_cast Pr_le_of_card (by simpa using b1), fun a ha =>
      (Proto.rbr_bind _ _).2 ((ih (P := fun x => P (Fin.cons a x)) (fun i x => ?_) fun e =>
        ha (b2 a ?_)).mono fun o ho e => ho e.2)⟩
    · simpa only [Fin.cons_update] using hP i.succ (Fin.cons a x)
    · rw [eval_sub, eval_finsetSum, ← e, sub_eq_zero]
      exact sum_congr rfl fun b _ => (hq' b a).symm

lemma Level.point (c : Claim F Λ.w Λ.l) (hc : ∀ j, c.θ j ≠ 1) {ζ : F} (hζ : IsGenerator K ζ)
    (u : Fin Λ.w → K) (x : Dom) : ∑ i : Fin Λ.w × Unit, ev (Λ.σ.multiplier
      (fun v => ∏ j, bif v j then 1 else 1 + tower K j)
      (fun j => c.weight (j.1.1, j.2) / ∏ j, (1 + c.θ j)) ζ i) x * u i.1 =
    (rep K ζ ((∑ i, c.y i * algebraMap K F (u i)) *
      ∏ j, ((1 + c.θ j)⁻¹ + algebraMap K F (ev (tower K j) x)))).eval (ev Λ.σ.sg x) := by
  have h0 : ∀ j, 1 + c.θ j ≠ 0 := fun j e => hc j (CharTwo.add_eq_zero.1 e).symm
  have := rep_unique hζ (q := ∑ i, ∑ v : Fin Λ.l → Bool, C (ev (∏ j, bif v j then 1 else 1 + tower K j) x
      * u i) * rep K ζ (c.weight (i, v) / ∏ j, (1 + c.θ j))) (deg_sum_lt _ fun i _ =>
    deg_sum_lt _ fun v _ => deg_mul_lt (natDegree_C _).le (rep_spec hζ _).1 le_rfl)
  rw [show (∑ i, c.y i * algebraMap K F (u i)) * ∏ j, ((1 + c.θ j)⁻¹ +
    algebraMap K F (ev (tower K j) x)) = _ from ?_, this]
  · simp only [Fintype.sum_prod_type, Fintype.sum_unique, Split.multiplier, ev_sum, ev_mul, sum_mul,
      eval_finsetSum, eval_mul, eval_C, ← comp_eq_aeval]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by rw [ev, ev, ev, eval_comp]; ring
  · rw [prod_congr rfl fun j _ => show _ = (1 + (1 + c.θ j) * algebraMap K F (ev (tower K j) x)) /
      (1 + c.θ j) by have := h0 j; field_simp, prod_div_distrib, ← tower_weights, sum_mul]
    simp only [map_sum, map_mul, aeval_C, (rep_spec hζ _).2, Claim.weight, ev_prod, map_prod, sum_div,
      mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
    rw [prod_congr rfl fun j _ => show algebraMap K F (ev (bif v j then 1 else 1 + tower K j) x) =
      bif v j then 1 else 1 + algebraMap K F (ev (tower K j) x) by cases v j <;> simp]
    ring

lemma Level.generator (h3 : finrank K F = 3) : ∀ ζ ∈ ({ζ | ζ ∉ Λ.plane} : Finset F), IsGenerator K ζ :=
  fun ζ h => generator_of_prime (h3 ▸ Nat.prime_three) fun ⟨a, e⟩ => (mem_filter.1 h).2 (by
    rw [← e, Algebra.algebraMap_eq_smul_one]; exact Λ.plane.smul_mem _ Λ.one_mem)

lemma Level.top (p : K[X]) : Λ.σ.lam LinearMap.id p = Λ.σ.cmp p fun _ => true := by
  have := Λ.σ.lamOf_asm (LinearMap.id.comp ((lcoeff K (2 ^ Λ.l - 1)).restrictScalars K))
    (∏ j : Fin Λ.l, bif true then 1 else 1 + tower K j) (Λ.σ.cmp p)
  simp only [← Λ.σ.lam_eq, (tower_dual Λ.σ_eq Λ.basis_eq).2 fun _ => true] at this
  simpa [Λ.σ.asm_cmp] using this

lemma Level.merge_bound (p : Λ.View O) (c : Claim F Λ.w Λ.l) (hζ : IsGenerator K p.ζ)
    (h : ¬ (p.clear c ∧ c.err p.h = 0 ∧ ∀ q, ev p.g (p.x q).1 = p.U₀ (p.x q) +
      ∑ i, ev (Λ.z p.ans i) (p.x q).1 * p.U i (p.x q) ∧ ev p.g₂ (p.x q).1 = ∑ i : Fin Λ.w × Unit,
        ev (Λ.σ.multiplier (fun v => ∏ j, bif v j then 1 else 1 + tower K j) (fun j =>
          c.weight (j.1.1, j.2) / ∏ j, (1 + c.θ j)) p.ζ i) (p.x q).1 * p.U i.1 (p.x q))) :
    Pr (fun γ => View.clear {p with γ := γ} c ∧ View.merged {p with γ := γ} c) ≤
      Λ.t / Fintype.card F := by
  show Pr (fun γ : F => p.clear c ∧
    c.err p.h + ∑ q : Fin Λ.t, γ ^ ((q : ℕ) + 1) * p.packed c (p.x q) = 0) ≤ _
  by_cases hc : p.clear c
  swap
  · exact (Pr_false fun γ q => hc q.1).trans_le (by positivity)
  refine (Pr_mono fun γ q => q.2).trans (Pr_powers fun e => h ⟨hc, e.1, fun q => ?_⟩)
  have key : ∀ e₁ e₂ : K, algebraMap K F e₁ + Λ.v * algebraMap K F e₂ = 0 → e₁ = 0 ∧ e₂ = 0 :=
    fun e₁ e₂ h => by
      have : e₂ = 0 := by_contra fun h2 => Λ.v_out ⟨-e₁ / e₂, by
        rw [map_div₀, map_neg, div_eq_iff (by simpa using h2)]; linear_combination -h⟩
      simpa [this] using h
  rw [Λ.point c hc.1 hζ fun i => p.U i (p.x q)]
  exact (key _ _ (e.2 q)).imp sub_eq_zero.1 sub_eq_zero.1

theorem Level.knowledge (h3 : finrank K F = 3) (hw : 1 ≤ Λ.w) (hH : 0 < Λ.H) {As : ℕ}
    (hA : max (2 ^ Λ.l * Λ.H + 3 * Λ.r) (2 ^ Λ.l * Λ.H + 1) ≤ As) {ε₁ εζ εq : ℝ≥0}
    (h₁ : (Λ.w / 2 ^ Λ.b) ^ (Λ.r + 1) * bin #Dom As (2 ^ Λ.l * Λ.H + Λ.r) (Λ.r + 1) ≤ ε₁)
    (hζ : (Λ.H + Λ.r - 1 : ℕ) / (Fintype.card K ^ 3 - Fintype.card K ^ 2 : ℝ) ≤ εζ)
    (hq : ((max As (2 ^ Λ.l * Λ.H + (3 * 2 ^ Λ.l - 1) + Λ.r) - 1 : ℕ) / Λ.t) ^ Λ.t /
      ∏ q, (#(Λ.str q) : ℝ) + Λ.t / Fintype.card K ^ 3 ≤ εq)
    {past : Proto St} {π : St → Proto O} {cl : St → O → Claim F Λ.w Λ.l}
    {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit} {Rel : St → Wit → Prop}
    (hc : (Λ.inClear past π cl ext).Knowledge Rel) {later : St → Λ.View O → Proto Prop}
    (hl : ∀ a p, p.Short → ¬ p.merged (cl a p.o) → (later a p).RBR Not) (Off : Set (Dom → K))
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H) :
    (Λ.concreteLevel past π cl ext Off ε₁ εζ εq later A pr).Knowledge Rel := by
  have hd := tower_dual Λ.σ_eq Λ.basis_eq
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
    have := seeded_bits (U₀ := U₀) (U := U) hw (Nat.mul_pos Λ.σ.pos hH) Λ.bit_indep
      (pos := fun q => Λ.pos (q.1.2, q.2)) (fun a b e => by
        have := Prod.mk.inj (Λ.pos_inj e)
        exact Prod.ext (Prod.ext (Subsingleton.elim _ _) this.1) this.2) cantor_deg hA
    simp only [one_mul, Algebra.algebraMap_self, Polynomial.map_id] at this
    refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) (this.trans h₁)
    exact (q g hg S hS hA).1
  refine (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 hc).mono fun a ha =>
    (Proto.rbr_bind _ _).2 fun U => ?_)
  have s1 : S1 (fun f : Table K ((Fin Λ.w × Unit) × (Fin Λ.l → Bool)) Λ.H =>
      ∃ w ∈ ext a fun j => f ((j.1, ()), j.2), Rel a w) (π a)
      (fun o j => (∏ j, (1 + (cl a o).θ j)) * ((cl a o).weight (j.1.1, j.2) / ∏ j, (1 + (cl a o).θ j)))
      fun o => {h | (∀ j, (cl a o).θ j ≠ 1) ∧ (cl a o).err h = 0} := fun f hf =>
    ((Proto.rbr_bind _ _).1 (ha fun j => f ((j.1, ()), j.2))).mono fun o ho ⟨h, h'⟩ => hf (ho (by
      simp only [mul_div_cancel₀ _ (prod_ne_zero_iff.2 fun j _ e =>
        h j (CharTwo.add_eq_zero.1 e).symm), fold, Fintype.sum_prod_type, Fintype.sum_unique] at h' ⊢
      exact h'))
  obtain ⟨bad, b1, b2⟩ := commit_state (St := Unit) (L := K) A h1 (fun _ _ => second_projected Λ.σ hH
    (Φ := fun o ζ p => (∏ j, (1 + (cl a o).θ j)) * aeval ζ (Λ.σ.lam LinearMap.id p))
    (d := 3 * 2 ^ Λ.l - 1) (fun o ζ h => h3 ▸ (realises_dual Λ.σ (hZ ζ h) hd _).scale _) le_rfl pr s1)
    (⟨fun _ _ => U.1, trivial⟩, fun i _ => U.2 i)
  refine ⟨bad, b1, fun ans hχ g => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    ((Proto.rbr_bind _ _).1 (b2 ans hχ (fun _ _ => g) ()))).mono fun o ho h => ?_)⟩
  obtain ⟨bz, c1, c2⟩ := ho h
  refine ⟨bz, c1.trans (le_trans ?_ hζ), fun ζ hz g₂ => ?_⟩
  · rw [finrank_self, one_mul]
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sub_pos.2 (pow_lt_pow_right₀ ?_ (by norm_num))) hZ'
    exact_mod_cast Fintype.one_lt_card
  have h5 := c2 ζ hz g₂
  rw [Proto.RBR] at h5
  refine merged_tail hq (by positivity) h5 (fun T hT => lastRound_strata _ Λ.disjoint _ T (by omega))
    (merged := fun x γ => Level.View.clear ⟨U.1, U.2, ans, g, o, h, ζ, g₂, x, γ⟩ (cl a o) ∧
      Level.View.merged ⟨U.1, U.2, ans, g, o, h, ζ, g₂, x, γ⟩ (cl a o)) (fun x hx => ?_) fun c hc =>
    (Proto.rbr_bind _ _).2 ?_
  · refine (Λ.merge_bound ⟨U.1, U.2, ans, g, o, h, ζ, g₂, x, 0⟩ (cl a o) (hZ ζ ζ.2)
      fun ⟨e1, e2, e3⟩ => hx ⟨⟨⟨e1.1, e2⟩, ?_⟩, ?_⟩).trans_eq (by rw [hF, Nat.cast_pow])
    · simp only [Λ.top]; exact e1.2
    rintro _ ⟨q, rfl⟩
    refine ⟨by simpa [agree] using (e3 q).1, fun E hE => ?_⟩
    rw [Set.mem_singleton_iff.1 hE, atPoint_linEq]
    exact (e3 q).2
  · rcases hc with ⟨_, ⟨⟩, hc⟩ | hc
    · exact Proto.rbr_of_forall (fun _ _ => hc) _
    · rcases not_and_or.1 hc with hc | hc
      · exact Proto.rbr_of_forall (fun _ q => (hc q.1).elim) _
      · exact (hl a _ ⟨mem_degreeLT.1 g.2, mem_degreeLT.1 g₂.2⟩ hc).mono fun _ hn q => (hn q.2).elim

theorem Level.complete (h3 : finrank K F = 3) {Off : Set (Dom → K)} (h0 : 0 ∈ Off) (ε₁ εζ εq : ℝ≥0)
    {π : Proto O} {cl : O → Claim F Λ.w Λ.l} (f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H)
    (hπ : π.Complete fun o => (cl o).err (fold (cl o).weight fun j => (f j : K[X])) = 0) :
    (Λ.proto Off ε₁ εζ εq π).Complete fun p =>
      p.Short ∧ ((∀ j, (cl p.o).θ j ≠ 1) → p.clear (cl p.o) ∧ p.merged (cl p.o)) := by
  have hf : ∀ i, (Λ.σ.asm fun u => f (i, u)).degree < (2 ^ Λ.l * Λ.H : ℕ) := fun i =>
    Λ.σ.asm_deg fun _ => mem_degreeLT.1 (f _).2
  have hg : ∀ ans, (∑ i, Λ.z ans i * Λ.σ.asm fun u => f (i, u)).degree < (2 ^ Λ.l * Λ.H + Λ.r : ℕ) :=
    fun ans => deg_sum_lt _ fun i _ => deg_mul_lt (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_eq_of_degree_eq_some (cantor_deg _)).trans_le j.is_le))
      (hf i) le_rfl
  refine ⟨(⟨0, h0⟩, fun i => ev (Λ.σ.asm fun u => f (i, u))), fun ans => ⟨⟨_, mem_degreeLT.2 (hg ans)⟩,
    (Proto.complete_bind _ _).2 (hπ.mono fun o ho => ⟨⟨fold (cl o).weight fun j => (f j : K[X]),
      mem_degreeLT.2 (deg_sum_lt _ fun j _ => deg_mul_lt (natDegree_C _).le (by
        rw [degree_map]; exact mem_degreeLT.1 (f j).2) le_rfl)⟩, fun ζ => ?_⟩)⟩⟩
  have hζ := Λ.generator h3 ζ ζ.2
  obtain ⟨-, a, b, -⟩ := second_complete ((realises_dual Λ.σ hζ (tower_dual Λ.σ_eq Λ.basis_eq)
    fun j : (Fin Λ.w × Unit) × _ => (cl o).weight (j.1.1, j.2) / ∏ j, (1 + (cl o).θ j)).scale
    (∏ j, (1 + (cl o).θ j))) (fun i => hf i.1) (∅ : Finset Dom)
  rw [h3] at a
  refine ⟨⟨_, mem_degreeLT.2 a⟩, fun c => ⟨⟨hg ans, a⟩, fun hθ => ⟨⟨hθ, ?_⟩, ?_⟩⟩⟩
  · simp only [mul_div_cancel₀ _ (prod_ne_zero_iff.2 fun j _ e =>
      hθ j (CharTwo.add_eq_zero.1 e).symm), Λ.top, Λ.σ.cmp_asm] at b
    refine b.trans ?_
    simp only [fold, Fintype.sum_prod_type, Fintype.sum_unique]
  · simp only [View.merged, View.packed, View.target, ← Λ.point (cl o) hθ hζ, ev_sum, ev_mul, ho]
    simp

lemma Level.numbers {n m As a b c : ℕ} (hK : Fintype.card K = 2 ^ 64) (hn : #Dom = n)
    (hm : ∀ q, #(Λ.str q) = m) {w l H r t : ℕ} (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, w, l, H, r, t))
    (h : (w / 2 ^ 64 : ℚ) ^ (r + 1) * (ch n (2 ^ l * H + r + (r + 1)) / ch (As - (r + 1)) (2 ^ l * H + r))
        ≤ 1 / 2 ^ a ∧ (H + r - 1 : ℕ) / ((2 ^ 64) ^ 3 - (2 ^ 64) ^ 2 : ℚ) ≤ 1 / 2 ^ b ∧
      ((max As (2 ^ l * H + (3 * 2 ^ l - 1) + r) - 1 : ℕ) / t : ℚ) ^ t / m ^ t + t / (2 ^ 64) ^ 3 ≤
        1 / 2 ^ c) :
    (Λ.w / 2 ^ Λ.b) ^ (Λ.r + 1) * bin #Dom As (2 ^ Λ.l * Λ.H + Λ.r) (Λ.r + 1) ≤ (1 / 2 ^ a : ℝ≥0) ∧
    (Λ.H + Λ.r - 1 : ℕ) / (Fintype.card K ^ 3 - Fintype.card K ^ 2 : ℝ) ≤ (1 / 2 ^ b : ℝ≥0) ∧
    ((max As (2 ^ Λ.l * Λ.H + (3 * 2 ^ Λ.l - 1) + Λ.r) - 1 : ℕ) / Λ.t) ^ Λ.t /
      ∏ q, (#(Λ.str q) : ℝ) + Λ.t / Fintype.card K ^ 3 ≤ (1 / 2 ^ c : ℝ≥0) := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e, rfl, rfl, rfl, rfl, rfl⟩ := e
  simp only [← Rat.cast_le (K := ℝ), ch_eq] at h
  simp only [e, hK, hn, hm, bin, prod_const, card_fin]
  generalize 64 = v at h ⊢
  push_cast at h ⊢
  exact h

variable (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3) {past : Proto St} {π : St → Proto O}
  {cl : St → O → Claim F Λ.w Λ.l}
  {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
  {Rel : St → Wit → Prop} (hc : (Λ.inClear past π cl ext).Knowledge Rel)
  {later : St → Λ.View O → Proto Prop}
  (hl : ∀ a p, p.Short → ¬ p.merged (cl a p.o) → (later a p).RBR Not)
  (Off : Set (Dom → K)) (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)
include hK h3 hc hl
theorem Level.setSmall (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 24, 3, 25, 37, 17)) (hn : #Dom = 34816)
    (hm : ∀ q, #(Λ.str q) = 2048) : (Λ.concreteLevel past π cl ext Off (1 / 2 ^ 134) (1 / 2 ^ 186)
      (1 / 2 ^ 114) later A pr).Knowledge Rel := by
  obtain ⟨a, b, c⟩ := Λ.numbers (As := 325) (a := 134) (b := 186) (c := 114) hK hn hm e (by decide +kernel)
  simp only [Prod.mk.injEq] at e
  exact Λ.knowledge h3 (by omega) (by omega) (by simp [e]) a b c hc hl Off A pr

theorem Level.setLarge (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 48, 4, 28, 92, 16)) (hn : #Dom = 131072)
    (hm : ∀ q, #(Λ.str q) = 8192) : (Λ.concreteLevel past π cl ext Off (1 / 2 ^ 169) (1 / 2 ^ 185)
      (1 / 2 ^ 118) later A pr).Knowledge Rel := by
  obtain ⟨a, b, c⟩ := Λ.numbers (As := 781) (a := 169) (b := 185) (c := 118) hK hn hm e (by decide +kernel)
  simp only [Prod.mk.injEq] at e
  exact Λ.knowledge h3 (by omega) (by omega) (by simp [e]) a b c hc hl Off A pr

omit hc hl in
/-- levels of every shape with b = 64 exist, when t * m ≤ 2 ^ 64 -/
theorem Level.exists (w l H r t m : ℕ) (h : t * m ≤ 2 ^ 64) : ∃ (Dom : Finset K)
    (Λ : Level K F (Fin (r + 1) × Bool × Fin 64) Dom), (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) =
      (64, w, l, H, r, t) ∧ #Dom = t * m ∧ ∀ q, #(Λ.str q) = m := by
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset K)) (h.trans hK.ge)
  have ε : Dom ≃ Fin t × Fin m := Fintype.equivOfCardEq (by simp [hD])
  obtain ⟨σ, s1, s2⟩ := tower_split (B := K) l
  have hb : finrank (ZMod 2) K = 64 := Nat.pow_right_injective le_rfl (by
    simpa [hK] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := K)).symm)
  have hp : Submodule.span K {(1 : F)} ≠ ⊤ := fun e => by
    have := finrank_span_singleton (K := K) (one_ne_zero (α := F))
    rw [e, finrank_top] at this; omega
  obtain ⟨v, hv⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 hp)
  refine ⟨Dom, ⟨64, w, l, H, r, t, _, (Module.finBasisOfFinrankEq _ _ hb).linearIndependent, id,
    fun _ _ => id, σ, s1, s2, _, Submodule.mem_span_singleton_self _, hp, v, fun ⟨a, e⟩ => hv
      (Submodule.mem_span_singleton.2 ⟨a, by rw [← e, Algebra.algebraMap_eq_smul_one]⟩),
    fun q => {x | (ε x).1 = q}, fun q q' h => disjoint_filter.2 fun x _ a b => h (a.symm.trans b)⟩,
    rfl, hD, fun q => ?_⟩
  rw [← card_map ε.toEmbedding, show Finset.map ε.toEmbedding _ = {q} ×ˢ univ by
    ext x; simp [eq_comm, Prod.ext_iff]]
  simp
end PolyMultLevels
