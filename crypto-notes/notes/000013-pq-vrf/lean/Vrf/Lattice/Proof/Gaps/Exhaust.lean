import Vrf.Lattice.Proof.Gaps.Main
/-! # All attempts fail, outside the exceptions -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Common.Hop Vrf.Core Vrf.Qrom Function
open scoped ENNReal
variable {P : Params} {rule : Rule} {k : SecretKey P} {T : Bytes → Option P.Stream}

/-- A game that is won only if the cell of x has the property E. -/
theorem cell_le (x : Input) (E : Cell P → Prop) (game : Hashing P Prop)
    (wins : ∀ g, mean (fixed (spread k T g) game) ind ≤ ind (E (g (.inl x)))) :
    mean (lazy (fun _ => unif P.Stream) game T) ind ≤ mean (unif (Cell P)) fun c => ind (E c) := by
  have e : (Env.random fun _ : Input ⊕ Bytes => unif (Cell P)).law (E <$> call (.inl x)) = (unif (Cell P)).map E := by
    rw [Env.law_random]; rfl
  rw [Regroup.lazy_eq (loc P k.pk) T (loc_inj _), ← mean_map (unif (Cell P)) E ind, ← e, mean_ind_true, mean_ind_true, ← Env.ofReal_pr, ← Env.ofReal_pr]
  refine ENNReal.ofReal_le_ofReal (((Math.steady_random _).le (a := 1) (c := 0) fun g => ?_).trans_eq (by rw [zero_add, one_mul]))
  rw [zero_add, one_mul, Math.pr_fixed, Math.pr_fixed, Regroup.fixed_read]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) ((wins g).trans (mean_pure _ _).ge)
theorem spent_of (new : ∀ x t d, T (hashIn P k.pk x t d) = none) {g x rnd b claim} (ok : ClaimOk P claim)
    (e : (eval (spread k T g) (untilBody (attempt rule k x rnd b claim) (List.range 4096))).1 = none) :
    Spent rule k b claim rnd (g (.inl x)) := fun a ha => by
  have hash t {d} (l : d.length ≤ room P) : spread k T g (hashIn P k.pk x t d) = g (.inl x) (place P t d) := by
    rw [spread, Regroup.whole, new, loc_hash _ _ _ l]; rfl
  have := untilBody_none e a ha
  simp only [eval_attempt] at this
  rwa [hash 1 (message_room _ _ _ _ ok.2.1), hash 3 (coins_le ..)] at this
theorem noDraw_tries (x rnd b claim) (l : List ℕ) : NoDraw (untilBody (attempt rule k x rnd b claim) l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine noDraw_bind (fun _ _ => trivial) fun v => ?_
    split_ifs
    exacts [trivial, noDraw_map _ ih]
theorem beta_lt {η₁ η₂ r : ℝ} {n : ℕ} (p₁ : 0 ≤ η₁) (p₂ : 0 ≤ η₂) (h : η₁ + η₂ ≤ 2⁻¹ ^ 40) (hr : r ≤ 1) (hn : 50 ≤ n) :
    (8193 * 2⁻¹ ^ n + .ofReal η₁ + (.ofReal (1 - r) + .ofReal η₂ + .ofReal η₁) : ℝ≥0∞) ≤ .ofReal (1 - r + 2⁻¹ ^ 30) := by
  have a : (2⁻¹ : ℝ≥0∞) ^ n ≤ .ofReal (2⁻¹ ^ 50) := by
    rw [ofReal_half_pow]; exact pow_le_pow_right_of_le_one' (by simp) hn
  have b : 0 ≤ 1 - r := sub_nonneg.2 hr
  refine (add_le_add (add_le_add (mul_le_mul_right a _) le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_ofNat 8193, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add,
    ← ENNReal.ofReal_add] <;> try positivity
  exact ENNReal.ofReal_le_ofReal (by norm_num at h ⊢; linarith)
theorem proving_le {x rnd} {E : SecretKey P → Vec P.n6 → Option Bytes → Prop} {c : ℝ} (hc : 0 ≤ c) (φ : SecretKey P → ℝ≥0∞)
    (F : SecretKey P → Cell P → Prop) (hφ : ∀ seed, overKeys seed φ ≤ .ofReal c)
    (h : ∀ seed s A s7, mean (unif (Cell P)) (fun c => ind (F (keyOf seed s A s7) c)) ≤ φ (keyOf seed s A s7))
    (hF : ∀ k T g, Keyed k T → E k (inputVec P (g (.inl x) (place P 0 []))) (eval (spread k T g) (prove rule k x rnd)).1 → F k (g (.inl x))) :
    proving P rule x rnd E ≤ c := by
  refine Env.pr_le_ofReal _ hc ?_
  simp only [keygen, LawfulMonad.bind_assoc, pure_bind]
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_le _ fun seed _ => ?_
  rw [rom, Env.law_random]
  refine (expandSeed_le seed _ φ fun k T hk ⟨s, A, s7, e⟩ => (cell_le (k := k) x (F k) _ fun g => ?_).trans (e ▸ h ..)).trans (hφ seed)
  show mean (fixed (spread k T g) (prove rule k x rnd >>= fun p =>
    pure (E k (inputVec P (spread k T g (hashIn P k.pk x 0 []))) p.1))) ind ≤ _
  rw [Hop.fixed_bind, fixed_prove, PMF.pure_bind, hk.hash g x 0 (Nat.zero_le _)]
  exact (mean_pure _ _).trans_le (ind_mono (hF k T g hk))

theorem exhausted_of {e₁ e₂ ε : ℝ} {r : ℚ} {t e f : ℕ} (h : Adds P e₁ e₂ f) (hS : Succeeds P r) (hT : Tags P t) (hp : Precision P ε)
    (hε : 40 ≤ ε) (n : 270 ≤ t ∧ r ≤ 1 ∧ (1 - r + 2⁻¹ ^ 30) ^ 4096 ≤ 1 / 2 ^ e) : Exhausted P r t e f := fun rule hr x rnd => by
  obtain ⟨η₁, η₂, hη, h₁, h₂⟩ := hp
  have p₁ : 0 ≤ η₁ := (statDist_nonneg _ _).trans h₁
  have hη' : η₁ + η₂ ≤ 2⁻¹ ^ 40 := hη.trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast hε))
  have r1 : (r : ℝ) ≤ 1 := by exact_mod_cast n.2.1
  have one (k : SecretKey P) b (w : k.S.s0.inner k.S.s0 = P.weight) (R : Regular r t k b) claim (c : claim ∈ claimOf P (dot P b k.S.k)) v :
      mean (unif (Cell P)) (fun c => ind (Spent rule k b claim rnd (update c (place P 0 []) v))) ≤ .ofReal (1 / 2 ^ e) := by
    have h₂ := h₂ rule hr _ R.1 w
    have ok := claimOf_ok h.1.sized.value.2.1 c
    refine (all_fail_le h.1.walk h₁ R.1 h₂ (beta_lt p₁ ((statDist_nonneg _ _).trans (h₂ 0 0)) hη' r1 (by omega)) R.2.2.2 ok
      (R.2.2.1 _ ok) v rnd).trans ?_
    rw [← ENNReal.ofReal_pow (add_nonneg (sub_nonneg.2 r1) (by positivity))]
    have := (Rat.cast_le (K := ℝ)).2 n.2.2
    push_cast at this
    exact ENNReal.ofReal_le_ofReal this
  refine ⟨fun k b w R claim c => Env.pr_le_ofReal _ (by positivity) ?_, ?_, ?_⟩
  · rw [rom, Env.law_random, ← mean_ind_true]
    refine (cell_le (k := k) x (Spent rule k b claim rnd) _ fun g => ?_).trans ?_
    · rw [Hop.fixed_map, fixed_eval _ (noDraw_tries ..), PMF.pure_map]
      exact (mean_pure _ _).trans_le (ind_mono (spent_of (fun _ _ _ => rfl) (claimOf_ok h.1.sized.value.2.1 c)))
    · rw [Regroup.mean_update (place P 0 [])]; exact mean_le _ fun v _ => one k b w R claim c v
  · refine proving_le (by positivity) (fun _ => .ofReal (1 / 2 ^ e)) (fun k c => let b := inputVec P (c (place P 0 []))
      Regular r t k b ∧ ∀ claim ∈ claimOf P (dot P b k.S.k), Spent rule k b claim rnd c) (fun _ => by simp only [overKeys, mean_const, le_refl])
      (fun seed s A s7 => ?_) fun k T g hk E => ⟨E.1, fun claim c => ?_⟩
    · rw [Regroup.mean_update (place P 0 [])]
      refine mean_le _ fun v _ => ?_
      simp only [update_self]
      by_cases R : Regular r t (keyOf seed s A s7) (inputVec P v)
      · obtain ⟨claim, c⟩ := Option.ne_none_iff_exists'.1 R.2.1
        refine le_trans (mean_ind_mono _ fun _ _ E => ?_) (one (keyOf seed s A s7) _ (inner_draw h.1.long.2.2.1 s) R claim (Option.mem_def.2 c) v)
        exact E.2 claim (Option.mem_def.2 c)
      · simp only [R, false_and, ind_neg not_false, mean_const, zero_le]
    · have e := E.2
      simp only [eval_prove, hk.hash g x 0 (d := []) (Nat.zero_le _), Option.mem_def.1 c, Option.elim, Option.map_eq_none_iff] at e
      exact spent_of hk.new (claimOf_ok h.1.sized.value.2.1 c) e
  · refine proving_le (by positivity) (fun k => mean (inputLaw P) fun b => ind (Bad r (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7 b))
      (fun k c => Bad r (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7 (inputVec P (c (place P 0 [])))) (fun seed => ?_) (fun seed s A s7 => ?_)
      fun k T g _ E => ?_
    · refine (bad_le h.1.long hS h.1.unclear h.1.short hT seed).trans ?_
      rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
      have : (0 : ℝ) < 2⁻¹ ^ 200 := by positivity
      exact ENNReal.ofReal_le_ofReal (((add_assoc ..).trans_le (add_le_add le_rfl
        ((le_add_of_nonneg_right this.le).trans (small_le h.1.rank)))).trans h.2)
    · rw [Regroup.mean_update (place P 0 []), inputLaw, mean_map]
      simp only [update_self, mean_const, le_refl]
    · by_contra n
      simp only [Bad, not_or, not_not, not_exists, not_and, not_lt] at n
      exact E ⟨n.1.1, n.1.2, n.2.1, n.2.2⟩
end Vrf.Lattice.Gaps
