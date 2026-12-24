import TweakableRounds.Patterns.Definitions

/-!
# The probability of the collision in one round

The condition of a pattern in round `i` is unlikely whatever happens in the other rounds, because it has a source of randomness
to itself: a state from which a run restarts, the key of layer `i`, or a forward entry of S-box `i`. The functions `f` are fixed
here. All that matters about them is that they do not depend on the layers.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting

variable {τ : Setting} {layers : Law τ.Layers} {i : ℕ} {ℓ ℓ' : τ.ι}

/-- An event `F` that one coordinate makes unlikely stays unlikely given an event `E` that ignores this coordinate. -/
theorem pr_independent_and_le {α κ : Type} [DecidableEq κ] [Nonempty α] {s : Finset κ} {μ : κ → Law α} {k : κ} (hk : k ∈ s)
    {E F : (κ → α) → Prop} {bound : ℝ} (ignores : ∀ x a, E (update x k a) → E x)
    (unlikely : ∀ x, ((μ k).pr fun a => F (update x k a)) ≤ bound) :
    ((independent s μ).pr fun x => E x ∧ F x) ≤ bound * (independent s μ).pr E := calc
  _ = (independent s μ).ex fun x => (μ k).pr fun a => E (update x k a) ∧ F (update x k a) :=
    (pr_independent_update hk _).trans (Law.ex_comm _ _ _)
  _ ≤ bound * (independent s μ).pr E := by
    rw [Law.pr, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun x => ?_
    split_ifs with hE
    · exact (Law.pr_mono _ fun _ h => h.2).trans ((unlikely x).trans_eq (mul_one _).symm)
    · exact (Law.pr_eq_zero _ fun a h => hE (ignores x a h.1)).trans_le (mul_zero _).ge

namespace Setting

/-- The bound λ(ℓ, ℓ') on the probability that `ℓ` collides with `ℓ'` in a given round. -/
def pairBound (τ : Setting) (ℓ ℓ' : τ.ι) : ℝ := if ℓ = ℓ' then (τ.w * τ.p + τ.w ^ 2) * τ.δ else τ.w ^ 2 * τ.δ

theorem share_nonneg (τ : Setting) : 0 ≤ τ.w ^ 2 * τ.δ := mul_nonneg (sq_nonneg _) τ.δ_pos.le

theorem pairBound_nonneg (ℓ ℓ' : τ.ι) : 0 ≤ τ.pairBound ℓ ℓ' := by
  rw [pairBound]
  split_ifs
  exacts [mul_nonneg (by positivity) τ.δ_pos.le, τ.share_nonneg]

theorem sum_pairBound (ℓ : τ.ι) : ∑ ℓ', τ.pairBound ℓ ℓ' = τ.ε := by
  have split (ℓ') : τ.pairBound ℓ ℓ' = (if ℓ = ℓ' then τ.w * τ.p * τ.δ else 0) + τ.w ^ 2 * τ.δ := by
    rw [pairBound]
    split_ifs <;> ring
  simp only [split, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, ε, q]
  ring

/-! ## A uniform state -/

theorem div_N_le (τ : Setting) {a b : ℝ} (nonneg : 0 ≤ a) (le : a ≤ b) : a / τ.N ≤ b * τ.δ := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul le τ.one_div_N_le (one_div_pos.2 τ.N_pos).le (nonneg.trans le)

theorem pr_unif_not_fresh_asked_le (τ : Setting) (i : ℕ) :
    ((unif τ.State).pr fun v => ¬Fresh (τ.asked i) v) ≤ (τ.w * τ.p + τ.w ^ 2) * τ.δ := by
  have w : (0 : ℝ) ≤ τ.w := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (τ.card_asked_le i)) w
  exact (pr_unif_not_fresh_le _).trans (τ.div_N_le (mul_nonneg w (add_nonneg (Nat.cast_nonneg _) w)) (by linarith))

theorem pr_unif_mem_le {K : Finset τ.X} (hK : #K ≤ τ.w) : (unif τ.X).pr (· ∈ K) ≤ τ.w * τ.δ :=
  (pr_unif_mem K).trans_le (τ.div_N_le (Nat.cast_nonneg _) (Nat.cast_le.2 hK))

theorem pr_unif_share_le (u : τ.State) : (unif τ.State).pr (Hits (blocks u)) ≤ τ.w ^ 2 * τ.δ := by
  rw [sq, mul_assoc]
  exact (pr_unif_hits_le _).trans
    (mul_le_mul_of_nonneg_left ((pr_unif_mem _).ge.trans (pr_unif_mem_le (card_blocks_le u))) (Nat.cast_nonneg _))

theorem pr_unif_bridge_le {K K' : Finset τ.X} (hK : #K ≤ τ.w) (hK' : #K' ≤ τ.w) :
    ((unif τ.State).pr fun v => ∃ a a', a ≠ a' ∧ v a ∈ K ∧ v a' ∈ K') ≤ (τ.w ^ 2 * τ.δ) ^ 2 := by
  have both (a a' : Fin τ.w) : ((unif τ.State).pr fun v => a ≠ a' ∧ v a ∈ K ∧ v a' ∈ K') ≤ (τ.w * τ.δ) ^ 2 := by
    by_cases e : a = a'
    · exact (Law.pr_eq_zero _ fun _ h => h.1 e).trans_le (sq_nonneg _)
    have product := Law.pr_pi_forall_mem (fun _ : Fin τ.w => unif τ.X) {a, a'} fun k b => b ∈ if a = k then K else K'
    simp only [prod_pair e, forall_mem_insert, mem_singleton, forall_eq, ite_true, ite_eq_right e] at product
    simp only [unif_fun, ne_eq, e, not_false_eq_true, true_and, Law.iid, product, sq]
    exact mul_le_mul (pr_unif_mem_le hK) (pr_unif_mem_le hK') (Law.pr_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) τ.δ_pos.le)
  refine (Law.pr_exists_le_card_mul_const _ fun a => Law.pr_exists_le_card_mul_const _ (both a)).trans_eq ?_
  rw [Fintype.card_fin]
  ring

/-! ## A forward entry -/

/-- An S-box has a given entry that the attacker has not asked for with probability at most 1/(N - p). -/
theorem pr_entry_le (τ : Setting) (i : ℕ) (a b : τ.X) :
    ((extension (τ.asked i) (τ.Q i)).pr fun π => π a = b ∧ b ∉ τ.asked i) ≤ 16 / 15 * τ.δ := by
  rcases (Law.pr_nonneg (extension (τ.asked i) (τ.Q i)) fun π => π a = b ∧ b ∉ τ.asked i).eq_or_lt with zero | pos
  · linarith [τ.δ_pos]
  obtain ⟨σ, hσ, rfl, new⟩ := Law.pr_pos_iff.1 pos
  have few : (#(τ.asked i) : ℝ) ≤ 1 / 16 * τ.N := by
    refine le_trans ?_ ((div_le_iff₀ τ.N_pos).1 (τ.load_le.trans τ.ε_le))
    exact_mod_cast ((τ.card_asked_le i).trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_left _ τ.one_le_w)
  have one : #({σ a} \ τ.asked i) = 1 := by rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 new), card_singleton]
  calc _ ≤ (extension (τ.asked i) σ).pr (AgreeOn {σ a} σ) := by
        rw [(mem_support_extension.1 hσ).extension_eq]
        exact Law.pr_mono _ fun π h => by simp [AgreeOn, symm_apply_eq, h.1]
    _ = 1 / (τ.N - #(τ.asked i)) := by rw [pr_extension_agreeOn, one, Nat.descFactorial_one, Nat.cast_sub (card_le_univ _), N]
    _ ≤ 16 / 15 / τ.N := by rw [div_le_div_iff₀ (by linarith [τ.N_pos]) τ.N_pos]; linarith
    _ ≤ 16 / 15 * τ.δ := τ.div_N_le (by norm_num) le_rfl

/-- The event `E`, about the layers and the restart states, is determined by the paper's ℱᵢ. It ignores the layers
`i - 1` and `i`, and the restart states of the rounds up to `i`. -/
def Ignores (τ : Setting) (i : ℕ) (E : τ.Layers × (τ.ι × ℕ → τ.State) → Prop) : Prop :=
  ∀ T T' ω ω', (∀ k, k + 1 < i ∨ i < k → T' k = T k) → (∀ ℓ k, i < k → ω' (ℓ, k) = ω (ℓ, k)) → E (T, ω) → E (T', ω')

end Setting

namespace Pattern

variable {P : Pattern τ} {T T' : τ.Layers} {f : ℕ → τ.X → τ.X} {ω ω' : τ.ι × ℕ → τ.State}
  {E : τ.Layers × (τ.ι × ℕ → τ.State) → Prop}

/-- Type 2f. The outputs of the forward entries of `d` in round `c` are drawn after `d` has reached that round. -/
theorem pr_hits_forwardEntries_le (valid : P.Valid) (T : τ.Layers) (v : τ.State) :
    (τ.sboxes.pr fun S => P.d ∈ τ.active T S (P.c - 1) ∧ Hits (P.forwardEntries T S) v) ≤
      16 / 15 * (τ.w ^ 2 * τ.δ) * τ.sboxes.pr fun S => P.d ∈ τ.active T S (P.c - 1) := by
  obtain ⟨i, hc⟩ : ∃ i, P.c = i + 1 := ⟨P.c - 1, by have := valid.one_le_c; omega⟩
  simp only [forwardEntries, hc, Nat.add_sub_cancel]
  rw [sboxes, fill]
  refine pr_independent_and_le (k := i + 1) (mem_Icc.2 ⟨i.succ_pos, hc ▸ valid.c_le⟩) (fun S π reaches => ?_) fun S => ?_
  · rwa [active_congr (T := T) (S := S) (fun _ _ => rfl) fun k hk => update_of_ne (by omega) ..] at reaches
  have state (π) : τ.output T (update S (i + 1) π) P.d i = τ.output T S P.d i :=
    output_congr (fun _ _ => rfl) (fun k hk => update_of_ne (by omega) ..) _
  refine (Law.pr_mono _ fun π hits => ?_).trans ((Law.pr_exists_le_card_mul_const _ fun a : Fin τ.w × Fin τ.w =>
    τ.pr_entry_le (i + 1) (T i (τ.t P.d) (τ.output T S P.d i) a.2) (v a.1)).trans_eq (by simp; ring))
  simpa [Hits, output_succ, state] using hits

/-! ## The backward runs -/

theorem assignment_congr (hT : ∀ k, i ≤ k → T' k = T k) (hω : ∀ k, i ≤ k → ω' (ℓ, k) = ω (ℓ, k)) :
    P.assignment T' f ω' ℓ i = P.assignment T f ω ℓ i := by
  induction n : τ.r - i using Nat.strong_induction_on generalizing i with
  | _ _ ih =>
    rw [assignment, assignment.eq_1 P T, hT i le_rfl, hω i le_rfl]
    by_cases lt : i < τ.r
    · rw [ih (τ.r - (i + 1)) (by omega) (fun k hk => hT k (by omega)) (fun k hk => hω k (by omega)) rfl]
    · simp only [ite_eq_right lt]

/-- If `ℓ` restarts in round `i`, then its state there is uniform, whatever the other states of the round are. -/
theorem pr_le_of_restarts (hi : i ∈ Icc 1 τ.r) (restarts : P.Restarts ℓ i) (ignores : τ.Ignores i E)
    (F : τ.Layers → (τ.ι → τ.State) → Prop) {bound : ℝ} (unlikely : ∀ T v, ((unif _).pr fun u => F T (update v ℓ u)) ≤ bound) :
    ((layers.prod τ.restarts).pr fun z => E z ∧ F z.1 (P.assignment z.1 f z.2 · i)) ≤ bound * (layers.prod τ.restarts).pr E := by
  rw [Law.pr_prod, Law.pr_prod, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun T => ?_
  rw [Setting.restarts]
  refine pr_independent_and_le (k := (ℓ, i)) (mem_product.2 ⟨mem_univ ℓ, hi⟩)
    (fun ω u => ignores _ _ _ _ (fun _ _ => rfl) fun ℓ' k hk => (update_of_ne (by simp [hk.ne']) ..).symm) fun ω => ?_
  have states (u) : (P.assignment T f (update ω (ℓ, i) u) · i) = update (P.assignment T f ω · i) ℓ u := funext fun ℓ' => by
    by_cases e : ℓ' = ℓ
    · rw [e, update_self, assignment, ite_eq_left restarts, update_self]
    · rw [update_of_ne e]
      exact assignment_congr (fun _ _ => rfl) fun k _ => update_of_ne (by simp [e]) ..
  simpa only [states] using unlikely T _

/-- The queries that do not restart in round `i` get their states from one universal layer, on inputs independent of it. -/
theorem pr_le_of_not_restarts (admits : τ.Admits layers) (hi : i ∈ Icc 1 τ.r) (hℓ : ¬P.Restarts ℓ i) (hℓ' : ¬P.Restarts ℓ' i)
    (ignores : τ.Ignores i E) (F : τ.State → τ.State → Prop) {bound : ℝ}
    (unlikely : ∀ u u' (layer : Law (Layer τ.Tw τ.X τ.w)), Universal τ.δ layer →
      (layer.pr fun L => F (L (τ.t ℓ) u) (L (τ.t ℓ') u')) ≤ bound) :
    ((layers.prod τ.restarts).pr fun z => E z ∧ F (P.assignment z.1 f z.2 ℓ i) (P.assignment z.1 f z.2 ℓ' i)) ≤
      bound * (layers.prod τ.restarts).pr E := by
  rw [Law.pr_prod', Law.pr_prod', ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ω => ?_
  let input (T : τ.Layers) (ℓ : τ.ι) := if i < τ.r then τ.lookup f (i + 1) ∘ P.assignment T f ω ℓ (i + 1) else τ.y ℓ
  have state {ℓ} (h : ¬P.Restarts ℓ i) (T) : P.assignment T f ω ℓ i = (T i (τ.t ℓ)).symm (input T ℓ) := by
    rw [assignment, ite_eq_right h]
  simp only [state hℓ, state hℓ']
  refine (admits.backward i hi).pr_and_le (fun T L => F (L (τ.t ℓ) (input T ℓ)) (L (τ.t ℓ') (input T ℓ')))
    (fun T T' e hE => ?_) fun _ _ => unlikely _ _
  have others (k) (hk : k + 1 < i ∨ i < k) : T' k = T k := congrFun e ⟨k, hk⟩
  have same (ℓ) : input T' ℓ = input T ℓ := by
    simp only [input, assignment_congr (i := i + 1) (ω := ω) (fun k hk => others k (.inr hk)) fun _ _ => rfl]
  exact ⟨ignores _ _ _ _ others (fun _ _ _ => rfl) hE, by simp only [same, imp_self]⟩

/-- Equation (8.3). -/
theorem pr_collide_le (admits : τ.Admits layers) (hi : i ∈ Icc 1 τ.r) (ignores : τ.Ignores i E) (ℓ ℓ' : τ.ι) :
    ((layers.prod τ.restarts).pr fun z => E z ∧ τ.Collide (P.assignment z.1 f z.2) i ℓ ℓ') ≤
      τ.pairBound ℓ ℓ' * (layers.prod τ.restarts).pr E := by
  by_cases same : ℓ = ℓ'
  · simp only [Collide, pairBound, ite_eq_left same]
    by_cases hℓ : P.Restarts ℓ i
    · exact pr_le_of_restarts hi hℓ ignores (fun _ v => ¬Fresh (τ.asked i) (v ℓ)) fun _ _ => by
        simpa only [update_self] using τ.pr_unif_not_fresh_asked_le i
    · exact pr_le_of_not_restarts admits hi hℓ hℓ ignores (fun v _ => ¬Fresh (τ.asked i) v) fun _ _ _ universal =>
        universal.pr_not_fresh_le τ.δ_pos.le (τ.card_asked_le i) _ _
  simp only [Collide, pairBound, ite_eq_right same]
  let Meet (v v' : τ.State) := Hits (blocks v') v ∧ (τ.t ℓ, v) ≠ (τ.t ℓ', v')
  by_cases hℓ : P.Restarts ℓ i
  · refine pr_le_of_restarts hi hℓ ignores (fun _ v => Meet (v ℓ) (v ℓ')) fun _ v => ?_
    simp only [update_self, update_of_ne (Ne.symm same)]
    exact (Law.pr_mono _ fun _ h => h.1).trans (pr_unif_share_le (v ℓ'))
  by_cases hℓ' : P.Restarts ℓ' i
  · refine pr_le_of_restarts hi hℓ' ignores (fun _ v => Meet (v ℓ) (v ℓ')) fun _ v => ?_
    simp only [update_self, update_of_ne same]
    refine (Law.pr_mono _ fun u h => ?_).trans (pr_unif_share_le (v ℓ))
    obtain ⟨a, ha⟩ := h.1
    exact (mem_blocks.1 ha).imp fun _ e => mem_blocks.2 ⟨a, e.symm⟩
  refine pr_le_of_not_restarts admits hi hℓ hℓ' ignores Meet fun u u' layer universal => ?_
  by_cases e : (τ.t ℓ, u) = (τ.t ℓ', u')
  · obtain ⟨tweak, rfl⟩ := Prod.mk.inj e
    exact (Law.pr_eq_zero _ fun _ h => h.2 (by rw [tweak])).trans_le τ.share_nonneg
  · exact (Law.pr_mono _ fun _ h => h.1).trans (universal.pr_share_le e)

/-- Types 3a and 3f. The state of `e` is uniform, and two of its blocks must lie in given small sets. -/
theorem pr_bridges_le (valid : P.Valid) {forward : Bool} (type : P.type = .bridges forward) (ignores : τ.Ignores P.c E)
    (S : τ.SBoxes) : ((layers.prod τ.restarts).pr fun z => E z ∧ P.Link z.1 S (P.assignment z.1 f z.2)) ≤
      (τ.w ^ 2 * τ.δ) ^ 2 * (layers.prod τ.restarts).pr E := by
  obtain ⟨new, d_ne, uniform⟩ : P.e ∉ P.J₀ ∧ P.d ≠ P.e ∧ P.e ∈ P.Λ := by simpa only [Restriction, type] using valid.restriction
  have j_ne : P.j ≠ P.e := fun e => new (mem_J₀.2 (.inl e.symm))
  have start : P.start P.e = P.c := (start_cases uniform).resolve_right fun h => new (mem_J₀.2 (.inr ⟨_, h⟩))
  simp only [Link, type]
  refine pr_le_of_restarts (mem_Icc.2 ⟨valid.one_le_c, valid.c_le⟩) (.inr ⟨uniform, start.symm⟩) ignores
    (fun T v => ∃ a a', a ≠ a' ∧ v P.e a ∈ blocks (v P.j) ∧ v P.e a' ∈ if forward then P.forwardEntries T S else blocks (v P.d))
    fun T v => ?_
  simp only [update_self, update_of_ne d_ne, update_of_ne j_ne]
  refine pr_unif_bridge_le (card_blocks_le _) ?_
  split_ifs
  exacts [(card_le_card sdiff_subset).trans (card_blocks_le _), card_blocks_le _]

end Pattern
end TweakableRounds
