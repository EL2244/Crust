import BlockCiphers.SchemeSecurity
import ThreeXors.ExplicitGeneralTheorem

/-!
# The first two hypotheses of the general construction

The general construction of Three XORs needs pads, a shallow weak pseudorandom function, and a hard hint problem. If
there are no natural properties, then the first two exist (Lemma 18.1). The companion paper (note 000023) supplies the function, and
pseudorandom tables that are short sums of products. Three XORs turns such tables into pads.
-/

namespace RandomWiring.Scheme
open Filter Pke Pke.Keys Pke.IndependentFactors Pke.BiasedNoise.Node Pke.WeakPrfs Pke.WeakPrfs.Lin Pke.GeneralProof

/-- For any `T` disjoint groups of variables, `f` is a sum of `2 ^ Λ` products in which each group is ignored by one
factor. -/
def IsSumOfProducts {n : ℕ} (T Λ : ℕ) (f : Table (Fin n)) : Prop :=
  ∀ groups : Fin T → Finset (Fin n), Pairwise (Function.onFun Disjoint groups) →
    ∃ factor : (Fin Λ → F2) → Fin T → Table (Fin n), (∀ ι l, factor ι l ∈ Bl (groups l)) ∧ f = ∑ ι, ∏ l, factor ι l

/-- The groups may even depend on the variables in a set `R` that they avoid: decompose `f` anew for each value of
these. -/
theorem IsSumOfProducts.twoForm {n T Λ : ℕ} {f : Table (Fin n)} (sum : IsSumOfProducts T Λ f) {R G : Finset (Fin n)}
    {groups : Fin T → V n → Finset (Fin n)} (rule : IsRule R G groups) (disjoint : Disjoint R G)
    (Z : Fin 2 → V n → Finset (Fin n)) (Λ' : ℕ) : LocalGenerators.TwoForm groups Z Λ Λ' f := by
  have total (g : Fin T → Finset (Fin n)) : ∃ factor : (Fin Λ → F2) → Fin T → Table (Fin n),
      Pairwise (Function.onFun Disjoint g) → (∀ ι l, factor ι l ∈ Bl (g l)) ∧ f = ∑ ι, ∏ l, factor ι l := by
    by_cases apart : Pairwise (Function.onFun Disjoint g)
    · exact (sum g apart).imp fun _ form _ => form
    · exact ⟨0, fun apart' => absurd apart' apart⟩
  choose factor form using total
  replace form (x : V n) := form (fun l => groups l x) fun l l' ne => rule.disjoint x l l' ne
  refine ⟨fun ι l x => factor (fun l => groups l x) ι l x, 0, 0, fun ι l x x' agree => ?_, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, funext fun x => ?_⟩
  · have same : (fun l' => groups l' x) = fun l' => groups l' x' := funext fun l' => rule.reads l' x x' fun c mem =>
      agree c fun mem' => Finset.disjoint_left.1 disjoint mem (rule.subset l x mem')
    show factor _ ι l x = factor _ ι l x'
    rw [← same]
    exact (form x).1 ι l x x' agree
  · refine (congrFun (form x).2 x).trans ?_
    simp only [Pi.add_apply, Finset.sum_apply, Finset.prod_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]

/-- Pseudorandom tables that are short sums of products give pads. -/
theorem pads_of_tables {κ j z n T Λ l s : ℕ} {ε : ℝ} {tables : V l → V n × V n → F2}
    (pseudorandom : Pseudorandom s ε tables) (sums : ∀ k i, IsSumOfProducts T Λ fun x => tables k (i, x))
    (room : Generic.Room κ j z n T 0 Λ) (short : 8 * (2 ^ j * (2 ^ j * z)) ≤ n) :
    PadsI κ (2 ^ j) z n s (2 ^ (2 ^ j * z) * ε) := by
  obtain ⟨address⟩ : Nonempty (V (4 * (2 ^ j * (2 ^ j * z))) × V (4 * (2 ^ j * (2 ^ j * z))) ↪ V n) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have injective : Function.Injective fun p : (V _ × V _) × V n => (address p.1, p.2) := fun p p' same =>
    Prod.ext (address.injective (Prod.mk.inj same).1) (Prod.mk.inj same).2
  refine formsSt fitSt κ j z n 0 Λ s ε (Fin T) (by rwa [Fintype.card_fin]) fun G groups Z disjoint rule _ => ?_
  exact ⟨V l, inferInstance, inferInstance, fun k i x => tables k (address i, x),
    (pseudorandom.restrict injective).curry,
    fun k i => (sums k (address i)).twoForm rule (disjoint (show (0 : Fin 4) ≠ 1 by decide)) Z _⟩

theorem level_natCast (γ n : ℕ) : level γ n = 2 ^ n ^ γ := by
  rw [level, Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]

/-- A polylogarithmic number of groups costs less than any power of `n`. -/
theorem few_groups (a : ℕ) {q : ℕ} (q_pos : 0 < q) : ∀ᶠ n : ℕ in atTop, ∀ W, n ≤ W ^ q →
    2 ^ (256 * (((n.log2 + 1) ^ a).log2 + 2) ^ 3) ≤ W ∧ 256 * ((n.log2 + 1) ^ a + 1) ^ 3 ≤ W := by
  have first : ∀ᶠ x : ℕ in atTop, 256 * (Nat.log 2 ((x + 1) ^ a) + 2) ^ 3 * q ≤ x := by growth
  have second : ∀ᶠ x : ℕ in atTop, (256 * ((x + 1) ^ a + 1) ^ 3) ^ q ≤ 2 ^ x := by growth
  filter_upwards [tendsto_log2.eventually first, tendsto_log2.eventually second, eventually_gt_atTop 0]
    with n first second pos W large
  have root {x : ℕ} (le : x ^ q ≤ 2 ^ n.log2) : x ≤ W :=
    (Nat.pow_le_pow_iff_left q_pos.ne').1 (le.trans ((Nat.log2_self_le pos.ne').trans large))
  refine ⟨root ?_, root second⟩
  rw [← pow_mul, Nat.log2_eq_log_two (n := (n.log2 + 1) ^ a)]
  exact Nat.pow_le_pow_right two_pos first

/-- **Lemma 18.1.** If there are no natural properties, then pads and a shallow weak pseudorandom function exist at the
level `n ^ γ - n`, in every setting with `W ≥ n ^ (1 / q)` and at every scale `z ≥ n ^ (c / (c + 1))` with `U z = n`. -/
theorem pads_and_function (none : ¬NaturalProperties.ExistAgainstNC1) {γ c₀ : ℕ} (one_lt : 1 < γ)
    (large : Generic.Large Sig.ka c₀) :
    ∃ c, 2 ≤ c ∧ ∀ q, 0 < q → ∀ᶠ n : ℕ in atTop, ∀ W j z L, Generic.Setting c₀ W j → W < 2 ^ j → U j * z = n →
      n ≤ W ^ q → n ^ c ≤ z ^ (c + 1) → L + n ≤ n ^ γ →
      PadsI Sig.ka (2 ^ j) z n (2 ^ L) (lv L) ∧ HasWeakPrf n (W * z) W L := by
  have one_lt' : (1 : ℝ) < γ := by exact_mod_cast one_lt
  obtain ⟨w₀, ⟨α₀, α₀_lt, few₀⟩, tables⟩ := BlockCiphers.SchemeSecurity.pseudorandom_tables none one_lt'
  obtain ⟨w, α, i, α_lt, few, w₀_le, function⟩ :=
    BlockCiphers.SchemeSecurity.shallow_weak_function tables few₀ α₀_lt one_lt'
  obtain ⟨a, tables⟩ := tables.mono w₀_le
  obtain ⟨c, c_gt⟩ := exists_nat_gt (1 / (1 - α))
  have exponent : α * (c + 2 + 1 : ℕ) < (c + 2 : ℕ) := by
    have := (div_lt_iff₀ (sub_pos.2 α_lt)).1 c_gt
    push_cast
    linarith
  refine ⟨c + 2, by omega, fun q q_pos => ?_⟩
  filter_upwards [tables, function, few.eventually_pow_le exponent, few_groups a q_pos, eventually_gt_atTop 0,
    show ∀ᶠ n : ℕ in atTop, (Nat.log 2 n ^ i) ^ q ≤ n by growth]
    with n tables function few groups n_pos shallow W j z L setting W_lt n_eq W_large z_large L_le
  rw [level_natCast] at tables function
  have w_le : w n ≤ z := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero _)).1 (few.trans z_large)
  have z_pos : 0 < z := Nat.pos_of_mul_pos_left (n_eq ▸ n_pos)
  constructor
  · obtain ⟨l, S, tables, pseudorandom, form⟩ := tables
    obtain ⟨fits, wide⟩ := ThreeXors.settings_have_room _ _ _ _ large setting
    obtain ⟨overhead, players⟩ := groups W W_large
    have short : 24 * (2 ^ j * (2 ^ j * z)) ≤ n :=
      le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right z wide).trans n_eq.le)
    have shorter : 2 ^ j * z ≤ 2 ^ j * (2 ^ j * z) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
    have products : W + z ≤ 2 ^ j * z :=
      calc W + z ≤ W * z + z := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ z_pos) z
        _ ≤ _ := (Nat.succ_mul W z).ge.trans (Nat.mul_le_mul_right z W_lt)
    have room : Generic.Room Sig.ka j z n ((n.log2 + 1) ^ a) 0 z :=
      ⟨large.1, fits, z_pos, n_eq.le, Nat.pow_pos (Nat.succ_pos _), by omega, by omega⟩
    have sums (k : V l) (i : V n) : IsSumOfProducts ((n.log2 + 1) ^ a) z fun x => tables k (i, x) := by
      intro groups disjoint
      obtain ⟨factor, blind, -, sum⟩ := form i (Fin ((n.log2 + 1) ^ a))
        (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (clog_le_log2_succ n) a) groups disjoint z w_le
      exact ⟨fun ι v => factor ι v k, fun ι v => blind ι v k, sum k⟩
    refine (pads_of_tables pseudorandom sums room (by omega)).mono (Nat.pow_le_pow_right two_pos (by omega)) ?_
    have loss := lossx (x := 2 ^ j * z) (L := L) (L' := n ^ γ) (by omega)
    rwa [Nat.cast_pow 2 (2 ^ j * z), Nat.cast_two] at loss
  · have weak : HasWeakPrf n (w n) (n.log2 ^ i) (n ^ γ) := function
    rw [← Nat.log2_eq_log_two] at shallow
    exact ((weak.mono (by omega)).wide (w_le.trans (Nat.le_mul_of_pos_left z setting.1))).deep
      ((Nat.pow_le_pow_iff_left q_pos.ne').1 (shallow.trans W_large))

end RandomWiring.Scheme
