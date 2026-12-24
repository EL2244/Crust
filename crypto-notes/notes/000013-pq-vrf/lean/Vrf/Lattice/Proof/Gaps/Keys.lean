import Vrf.Lattice.Proof.Gaps.Group
/-! # The mean over keys -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {P : Params} {rule : Rule}

theorem up_ne {Z S : Type} {T : Z → S} {a b : Z} {v : S} (h : a ≠ b) : update T b v a = T a := update_of_ne h ..
theorem up_self {Z S : Type} {T : Z → S} {a : Z} {v : S} : update T a v a = v := update_self ..
theorem ne {t t' : Fin 256} {d d' : Bytes} (h : t ≠ t') : xofIn P t d ≠ xofIn P t' d' := fun e => h (xofIn_inj.1 e).1
/-- The mean of φ over the keys of a seed. -/
def overKeys (seed : Seed) (φ : SecretKey P → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif P.Stream) fun s => mean (sharedLaw P) fun A => mean (unif P.Stream) fun s7 => φ (keyOf seed s A s7)
theorem expandSeed_le (seed : Seed) (rest : SecretKey P → Hashing P Prop) (φ : SecretKey P → ℝ≥0∞)
    (h : ∀ k T, Keyed k T → (∃ s A s7, k = keyOf seed s A s7) → mean (lazy (fun _ => unif P.Stream) (rest k) T) ind ≤ φ k) :
    mean (lazy (fun _ => unif P.Stream) (expandSeed P seed >>= rest) fun _ => none) ind ≤ overKeys seed φ := by
  let pt (i : Fin 6) := xofIn P 0 (matrixData i)
  have e : expandSeed P seed >>= rest = .ask (xofIn P 1 (List.ofFn seed)) fun s => each 6 (fun i => call (pt i)) >>= fun v =>
    .ask (xofIn P 2 (Head.make (Shared.draw P v) (Secrets.draw P s)).bytes) fun s7 => rest (keyOf seed s (Shared.draw P v) s7) := rfl
  rw [e, lazy, overKeys, mean_bind]
  refine mean_mono _ fun s _ => ?_
  rw [sharedLaw, mean_map, unif_pi (n := 6)]
  refine Regroup.lazy_each_le _ (pt := pt) (fun i j e => matrixData_injective (xofIn_inj.1 e).2) (fun i => ?_) _ _ _
    fun v T h₁ h₂ => ?_
  · exact up_ne (ne (by decide))
  have new (t d) (h0 : t ≠ 0) (h1 : t ≠ 1) : T (xofIn P t d) = none := (h₂ _ fun i => ne h0).trans (up_ne (ne h1))
  rw [lazy, new 2 _ (by decide) (by decide), mean_bind]
  refine mean_mono _ fun s7 _ => h _ _ ⟨fun x t d => ?_, fun g hg => ?_⟩ ⟨_, _, _, rfl⟩
  · exact (up_ne (ne (by decide))).trans (new 3 _ (by decide) (by decide))
  · have a : g (xofIn P 1 (List.ofFn seed)) = s :=
      hg _ _ ((up_ne (ne (by decide))).trans ((h₂ (xofIn P 1 _) fun i => ne (by decide)).trans up_self))
    have b : sharedAt g = Shared.draw P v := congrArg (Shared.draw P) (funext fun i => hg (pt i) _ ((up_ne (ne (by decide))).trans (h₁ i)))
    show keyAt g seed = _
    simp only [keyAt, a, b]
    rw [hg _ _ up_self]

/-- The excluded events have small chances. -/
theorem bad_le (hL : Streams.Long P) {r e₁ e₂ : ℝ} {t : ℕ} (hS : Succeeds P r) (hU : Unclear P e₂) (hK : ShortKeys P e₁) (hT : Tags P t)
    (seed : Seed) :
    overKeys seed (fun k => mean (inputLaw P) fun b => ind (Bad r (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7 b)) ≤
      .ofReal (2⁻¹ ^ e₁) + .ofReal (2⁻¹ ^ e₂) + .ofReal (256 * P.n0 / 2 ^ 191 + 2⁻¹ ^ 3000) +
        (.ofReal (2⁻¹ ^ 300) + .ofReal (2⁻¹ ^ 170)) := by
  have near : statDist ((unif P.Stream).map (Secrets.draw P)) (Streams.idealSecrets P) ≤ 256 * P.n0 / 2 ^ 191 + 2⁻¹ ^ 3000 := by
    have := (statDist_map _ _ Prod.fst).trans (Streams.Main.key P hL)
    rwa [Streams.both_fst, PMF.map_comp] at this
  have a := mean_le_near near (φ := fun S => mean (inputLaw P) fun b => ind (¬ S.Short P.a ∨ claimOf P (dot P b S.k) = none))
    fun _ => mean_ind_le_one ..
  have u := mean_le_of_mass hU
  have s := mean_le_of_mass hK
  simp only [mean_bind', mean_pure', mean_map] at a u
  have a' := a.trans (add_le_add ((mean_mono _ fun S _ => (mean_ind_or_le ..).trans_eq (by rw [mean_const])).trans
    ((mean_add ..).trans_le (add_le_add s u))) le_rfl)
  refine le_trans ?_ (add_le_add a' le_rfl)
  rw [← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  have b := mean_le_of_mass (hS (Secrets.draw P s))
  have c := mean_le_of_mass (hT (Secrets.draw P s)).2
  simp only [mean_bind', mean_pure', bindingLaw, mean_map] at b c
  refine le_trans (mean_mono _ fun A _ => mean_mono _ fun s7 _ => (mean_ind_or_le ..).trans (add_le_add le_rfl (mean_ind_or_le ..))) ?_
  simp only [mean_add, mean_const, keyOf]
  exact add_le_add le_rfl (add_le_add b c)

/-- What the bound needs of a parameter set. -/
structure Meets (P : Params) (e₁ e₂ : ℝ) : Prop where
  sized : P.Sized
  long : Streams.Long P
  rank : P.n0 ≤ 8
  correct : Correct
  walk : WalkEnds P
  short : ShortKeys P e₁
  unclear : Unclear P e₂
  succeeds : ∃ r, 0.1 ≤ r ∧ Succeeds P r
  precision : ∃ e, 20 ≤ e ∧ Precision P e
  tags : ∃ t, 230 ≤ t ∧ Tags P t

theorem ofReal_half_pow (n : ℕ) : ENNReal.ofReal (2⁻¹ ^ n) = 2⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem tries_le : (2 : ℝ) ^ 256 * (23 / 25) ^ 4096 ≤ 2⁻¹ ^ 200 := by
  have : 2 ^ 256 * 23 ^ 4096 * 2 ^ 200 ≤ 25 ^ 4096 := by decide +kernel
  rw [div_pow, inv_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast this
theorem beta_le {η₁ η₂ r : ℝ} {n : ℕ} (p₁ : 0 ≤ η₁) (p₂ : 0 ≤ η₂) (h : η₁ + η₂ ≤ 2⁻¹ ^ 20) (hr : 0.1 ≤ r) (hn : 30 ≤ n) :
    (8193 * 2⁻¹ ^ n + .ofReal η₁ + (.ofReal (1 - r) + .ofReal η₂ + .ofReal η₁) : ℝ≥0∞) ≤ .ofReal (23 / 25) := by
  have a : (2⁻¹ : ℝ≥0∞) ^ n ≤ .ofReal (2⁻¹ ^ 30) := by
    rw [ofReal_half_pow]; exact pow_le_pow_right_of_le_one' (by simp) hn
  have b : ENNReal.ofReal (1 - r) ≤ .ofReal 0.9 := ENNReal.ofReal_le_ofReal (by linarith)
  refine (add_le_add (add_le_add (mul_le_mul_right a _) le_rfl) (add_le_add (add_le_add b le_rfl) le_rfl)).trans ?_
  rw [← ENNReal.ofReal_ofNat 8193, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add,
    ← ENNReal.ofReal_add] <;> try positivity
  exact ENNReal.ofReal_le_ofReal (by norm_num at h ⊢; linarith)
theorem small_le {n : ℕ} (h : n ≤ 8) : (256 * n / 2 ^ 191 + 2⁻¹ ^ 3000 + (2⁻¹ ^ 300 + 2⁻¹ ^ 170) + 2⁻¹ ^ 200 : ℝ) ≤ 2⁻¹ ^ 169 := by
  have n : (n : ℝ) ≤ 8 := by exact_mod_cast h
  have a : (2⁻¹ : ℝ) ^ 3000 ≤ 2⁻¹ ^ 200 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have b : (2⁻¹ : ℝ) ^ 300 ≤ 2⁻¹ ^ 200 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  generalize (2⁻¹ : ℝ) ^ 3000 = x, (2⁻¹ : ℝ) ^ 300 = y at *
  norm_num at a b ⊢; linarith
/-- The mean share of cells that fail. -/
theorem Meets.share_le {e₁ e₂ : ℝ} (h : Meets P e₁ e₂) (hr : Precise P rule) (seed : Seed) :
    overKeys (P := P) seed (share rule) ≤ .ofReal (2⁻¹ ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169) := by
  obtain ⟨r, r0, hS⟩ := h.succeeds
  obtain ⟨e, e0, η₁, η₂, hη, h₁, h₂⟩ := h.precision
  obtain ⟨t, t0, hT⟩ := h.tags
  have p₁ : 0 ≤ η₁ := (statDist_nonneg _ _).trans h₁
  have hη' : η₁ + η₂ ≤ 2⁻¹ ^ 20 := hη.trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast e0))
  calc _ ≤ overKeys seed fun k => mean (inputLaw P) (fun b => ind (Bad r (2⁻¹ ^ ((t - 170) / 2)) k.S k.K k.K7 b)) +
        .ofReal (2⁻¹ ^ 200) := mean_mono _ fun s _ => mean_mono _ fun A _ => mean_mono _ fun s7 _ => by
        by_cases short : (keyOf seed s A s7).S.Short P.a
        swap
        · refine (mean_ind_le_one ..).trans (le_add_right (le_mean _ fun b _ => (ind_pos (.inl (.inl short))).ge))
        have h₂ := h₂ rule hr _ short (inner_draw h.long.2.2.1 s)
        have p₂ : 0 ≤ η₂ := (statDist_nonneg _ _).trans (h₂ 0 0)
        refine (Gaps.share_le h.sized h.walk h₁ (fun _ => h₂) (β := .ofReal (23 / 25)) ?_).trans (add_le_add le_rfl ?_)
        · exact beta_le p₁ p₂ hη' r0 (by omega)
        · rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal tries_le
    _ ≤ _ := by
      have := bad_le h.long hS h.unclear h.short hT seed
      simp only [overKeys, mean_add_const] at this ⊢
      refine (add_le_add this le_rfl).trans ?_
      rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;>
        try positivity
      exact ENNReal.ofReal_le_ofReal (by linarith only [small_le h.rank])
/-- A game after KeyGen that each key k loses but for φ k. -/
theorem game_le_of {c : ℝ} (hc : 0 ≤ c) {φ : SecretKey P → ℝ≥0∞} (hφ : ∀ seed, overKeys seed φ ≤ .ofReal c) (rest : SecretKey P → Hashing P Prop)
    (wins : ∀ k T, Keyed k T → mean (lazy (fun _ => unif P.Stream) (rest k) T) ind ≤ φ k) :
    (rom P).Pr (sample (unif Seed) >>= fun seed => expandSeed P seed >>= rest) ≤ c := by
  refine Env.pr_le_ofReal _ hc ?_
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_le _ fun seed _ => ?_
  rw [rom, Env.law_random]
  exact (expandSeed_le seed rest _ fun k T hk _ => wins k T hk).trans (hφ seed)
/-- A game after KeyGen that each key loses but for W times its share. -/
theorem Meets.game_le {e₁ e₂ W : ℝ} (h : Meets P e₁ e₂) (hr : Precise P rule) (hW : 0 ≤ W) (rest : SecretKey P → Hashing P Prop)
    (wins : ∀ k T, Keyed k T → mean (lazy (fun _ => unif P.Stream) (rest k) T) ind ≤ .ofReal W * share rule k) :
    (rom P).Pr (sample (unif Seed) >>= fun seed => expandSeed P seed >>= rest) ≤ W * (2⁻¹ ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169) := by
  refine game_le_of (by positivity) (fun seed => ?_) rest wins
  simp only [overKeys, mean_mul, ENNReal.ofReal_mul hW]
  exact mul_le_mul_right (h.share_le hr seed) _
end Vrf.Lattice.Gaps
