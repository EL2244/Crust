import BlockCiphers.SchemeSecurity.PadsAndRows.PadsRowsAndGenerator
import BlockCiphers.SchemeSecurity.Encryption.CompressionInExponentialTime
import BlockCiphers.SchemeSecurity.Encryption.EncryptionFromDrawnTables
import BlockCiphers.SchemeSecurity.WeakPseudorandomFunction.ShallowFunctionByRecursion
import BlockCiphers.SchemeSecurity.HintProblem.ShallowLabelsByGarbling
import ThreeXors.Compression.NoiseSystem.SecureSystemFromPads
import ThreeXors.GeneralTheorem.Parameters.LossesAndPadding
import ThreeXors.GeneralTheorem.Parameters.PaddedCircuits
import ThreeXors.IndependentFactors.Rows.RowsArePseudorandom
import ThreeXors.IndependentFactors.ShallowCircuit.EncryptingUnderLabelPairs
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings
import ThreeXors.ThinTables.RunningTime.DecidingRichLabels

/-! Pseudorandom tables with forehead forms, which need no efficient sampler, and a hard hint problem supply the
ingredients of encryption. The tables give pads (`exists_pads'`). Together with a shallow weak pseudorandom function
and the hint problem, they give pseudorandom rows and the quadratic generator at a cut (`exists_plan_laws'`). -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Filter Finset Notions Pke.Keys Unif Time

variable {m : ℕ → ℕ} {β β' γ : ℝ}

/-- The windows of a law at a cut are large, because they contain short terms. -/
private theorem exists_uStep_of_cutLaw {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {Nd Src Ty Cmp : α → Type} {C : α → Codes}
    [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (Src a)] [∀ a, Coded (Ty a)]
    [∀ a, Coded (Cmp a)] [∀ a, Fintype (Ty a)] [∀ a, Fintype (Cmp a)] {σ : ∀ a, System (Nd a) (C a) (Fin (n a))}
    {L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)} {so : ∀ a, Src a} {name : ∀ a, (C a).Area → (C a).Chunk}
    (h : UCutWindows e L) (hn : PTime e n) (points : PBound e fun a => 2 ^ n a) (hso : PTime e so)
    (hname : PTime e name) : ∃ (N c : α → ℕ) (G : ∀ a, V (N a) → V (N a) × F2), UStep e G c ∧ ∀ a ka i d,
      (Fintype.card (Ty a) * 2 + 1) * Fintype.card (Cmp a) ≤ 2 ^ i → i < d → (L a).size ≤ ka → (σ a).Meets ka d →
      ∀ s ε, (L a).Holds s ε → Pseudorandom s ε (G a) := by
  obtain ⟨N, c, G, step, safe⟩ := exists_uStep_of_quadratic (q := fun a => (L a).law (so a) (name a) ∅) hn points h.ty
    ((h.ty.prod (.const _)).option.prod h.cmp) PTime.var.fst
    ((h.pull _ ptree_ext).win_of hso.weaken hname.weaken .empty .var)
  refine ⟨N, c, G, step, fun a ka i d few lt short meets s ε holds =>
    safe a i d (by simpa using few) lt (fun γ => ?_) s ε (holds _ _ _)⟩
  obtain ⟨t, ht, sub⟩ := (L a).short (so a) (name a) ∅ γ
  exact (meets .all t (ht.card_le.trans short) ht.noClash).trans (card_le_card sub)

/-- Generators on `n` coordinates, given a plan that has sufficiently many regions. -/
private theorem drawnSteps_of_plan (P : Keys.Plan) [NeZero P.k] (same : P.m = P.k) (ha : 0 < P.a) (hka : 42 ≤ P.ka)
    (hk : P.ka * 5 < P.k) (cells : Sig.c₀ (2 * P.ka + 1) < P.k) (long : Sig.frameLen (2 * P.ka + 1) 24 ≤ P.k)
    {lam : ℕ → ℕ} (laws : ∀ᶠ n in atTop, ∀ {C : Codes} (label : Fin n → C.Label) (col : P.Cols n) {Src : Type}
      (Φ : Quad.Frame (P.shape n).Node (P.Index n) (Fin (2 ^ P.u n)) (Fin (2 ^ (8 * P.u n))) C (2 * P.ka + 1))
      (Sr : Sources C (2 * P.ka + 1) Src), Φ.len ≤ P.k → Fintype.card C.Chunk ≤ 2 ^ P.u n →
      (Sr.cutLaw Φ (lam n) (P.levels label col) rfl).Holds (level β n) (1 / level β n)) : DrawnSteps id β := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨j, hj⟩ := exists_nat_ge β
  have hu := P.lowExp_u
  have index := ptime_level
  have bd := ptime_two_pow.pbound
  have chunk := P.ptime_u index
  have chunks := P.ptime_two_pow_u (Nat.zero_lt_of_lt hk)
  have halves : PTime (budget id) fun n => 2 ^ (P.u n / 2) :=
    .powNat (.const 2) (by ptime) (chunks.pbound.of_le fun _ => pow (Nat.div_le_self ..))
  have shape := P.uShape index bd
  obtain ⟨w, label, col, hw, hσ, rare⟩ :=
    P.exists_drawn index bd (uCodes_sig (b := 2 * P.ka + 1) (k := P.k) halves) (index.powConst j)
  obtain ⟨n₀, large⟩ := eventually_atTop.1 <| P.eventually_fits_wide.and <| (eventually_ge_atTop 2).and
    (show ∀ᶠ n : ℕ in atTop, 2 * P.k + 2 ≤ P.u n by growth)
  choose fits two wide using large
  have few (n h) : P.k ≤ 2 ^ (P.u n / 2) := le_trans (by have := wide n h; omega) Nat.lt_two_pow_self.le
  have codes (n h) : (Sig.codes (2 * P.ka + 1) P.k (P.u n / 2)).Small P.m 1 (P.u n) :=
    Sig.small_codes same.ge (same ▸ cells) (Nat.div_le_self ..) ((Nat.mul_le_mul_right _ (cells.le.trans
      (few n h))).trans ((pow_add ..).ge.trans (pow (by omega))))
  -- the test
  let σ (x : Σ n, V (w n)) := P.system (label x.1 x.2) (col x.1 x.2)
  let Q (x : Σ n, V (w n)) := n₀ ≤ x.1 ∧ (σ x).Meets P.ka (10 * (P.K x.1 * P.u x.1))
  have down : PTree (sub (ext (budget id) fun n => V (w n)) Q) fun x => budget id x.1.1 := ptree_ext.pull _ ptree_sub
  have (x : {x // Q x}) := P.nonempty_index ha (two _ x.2.1)
  have third (x : {x // Q x}) {i i' : ℕ} (h : 3 * i ≤ i') : 2 ^ (i * P.u x.1.1) ≤ 2 ^ (i' * (P.u x.1.1 / 2)) :=
    pow (le_trans (Nat.mul_le_mul_left i (by have := wide _ x.2.1; omega))
      ((mul_assoc i 3 _).ge.trans (Nat.mul_le_mul_right _ (mul_comm i 3 ▸ h))))
  obtain ⟨Φ, hΦ, frame⟩ := exists_uframe_sig (b := 2 * P.ka + 1) (k := P.k) (m := 24) (by omega)
    ((chunk.divNat (.const 2)).pull _ down) (halves.pull _ down) (shape.nodes.pull _ down)
    ((P.listed_index index bd).pull _ down) (.fin (chunks.pull _ down)) (.fin ((chunks.two_pow_mul 8).pull _ down))
    (fun x => (fits _ x.2.1).card_node.trans (by simpa using third x (i := 1) le_rfl))
    (fun x => (fits _ x.2.1).card_index.trans (by simpa using third x (i := 1) (by omega)))
    (fun x => by simpa using third x (i := 1) (by omega)) (fun x => by simpa using third x (i := 8) le_rfl) long
    fun x => few _ x.2.1
  have len (x) : (Φ x).len ≤ P.k := (frame x).2.2.2.trans_le long
  obtain ⟨N, c, G, step, safe⟩ := exists_uStep_of_cutLaw
    ((uSources_sig (halves.pull _ down) (.const false) (.const false)).cutWindows hΦ (hσ.pull _ ptree_sub)
      (uLevels_shapeLevels (shape.pull _ down) _ _ ((P.ptime_floor index bd).pull _ down)) (fun x => lam x.1.1)
      fun _ => rfl) (index.pull _ down) (bd.pull _ down) (.const (β := Sig.Ow _) none)
    (.lam (f := fun x _ => (Φ x).tag true) (.const (Fin P.k)) (hΦ.tag.app _ _ (.const true)).weaken)
  refine ⟨w, Q, N, c, G, hw, .and (by ptime) (hσ.meets _ (have := P.ptime_K index; by ptime)), step, ?_⟩
  filter_upwards [laws, eventually_ge_atTop n₀] with n laws h
  refine (Law.pr_mono _ fun y bad meets => bad ⟨⟨h, meets⟩, ?_⟩).trans
    ((rare n 1 (fits n h) hk (codes n h)).trans (level_le_two_pow hj (two_pos.trans_le (two n h))).2)
  have high : P.k * P.u n ≤ P.K n * P.u n := Nat.mul_le_mul_right _ (P.k_le n)
  have pos : P.u n ≤ P.k * P.u n := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hk)
  have := wide n h
  refine safe ⟨⟨n, y⟩, h, meets⟩ _ (P.u n + P.k * P.u n) (10 * (P.K n * P.u n)) ?_ (by omega) hka meets _ _
    (laws _ _ _ _ (len _) (codes n h).chunk)
  have types := Quad.card_ty_le (2 * P.ka + 1)
  have big := long.trans (few n h)
  have := Nat.lt_two_pow_self (n := 2 * P.ka + 1)
  rw [Fintype.card_fun, Fintype.card_fin (Φ _).len, pow_add]
  exact Nat.mul_le_mul (le_trans (by unfold Sig.frameLen at big; omega) (pow (Nat.div_le_self _ 2)))
    ((pow_le_pow_mul (codes n h).chunk _).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (len _)))))

/-- Drawn generators exist at each exponent less than `γ`, given a subexponentially secure PRF in NC¹ and
hardness of the hints at the exponent `γ`. -/
theorem drawnSteps_of_inNC1 (keys : KeyStatement) (labels : LabelStatement) {F : Notions.Family} (shallow : InNC1 F)
    (secure : SubexponentiallySecure F) (hints : HintsHard γ) (one : 1 < γ) (lt : β < γ) : DrawnSteps id β := by
  obtain ⟨e, a, laws⟩ := exists_plan_laws keys labels shallow secure hints one lt
  obtain ⟨ka, hka⟩ : ∃ ka, 42 ≤ ka := ⟨_, le_rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, ka * 5 + Sig.c₀ (2 * ka + 1) + Sig.frameLen (2 * ka + 1) 24 < k := ⟨_, Nat.lt_succ_self _⟩
  have : NeZero k := ⟨(Nat.zero_lt_of_lt hk).ne'⟩
  exact drawnSteps_of_plan ⟨ka, k, k, a + 1, 0⟩ rfl a.succ_pos hka (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) ((laws _ a.le_succ (Nat.zero_lt_of_lt hk)).mono fun _ h _ label col => (h label col).2)

/-- At a smaller exponent one can use the generators for `m = n ^ (1 - o(1))` coordinates. -/
theorem DrawnSteps.comp (h : DrawnSteps id β) (hm : LowExp m 1) (pos : 0 < β) (lt : β' < β) : DrawnSteps m β' := by
  obtain ⟨w, Q, N, c, G, hw, hQ, step, good⟩ := h
  have code : PTree (budget m) fun n => budget id (m n) :=
    PTree.node (ptime_budgetOn.log2.congr fun _ => Nat.log2_two_pow.symm) ptime_budgetOn
  have drawn := code.ext_map fun n => V (w n)
  have up := upExp_floor_rpow (le_max_right β' 0)
  have low := (lowExp_floor_rpow pos.le).comp hm pos one_pos
  refine ⟨fun n => w (m n), fun x => Q ⟨m x.1, x.2⟩, _, _, fun x => G ⟨_, x.2⟩, hw.pull m code, hQ.pull _ drawn,
    step.pull _ (drawn.pull _ ptree_sub), ?_⟩
  filter_upwards [(hm.tendsto one_pos).eventually good, up.eventually_le low (by simpa using ⟨lt, pos⟩),
    eventually_gt_atTop 0] with n good room pos
  have le : level β' n ≤ level β (m n) :=
    (level_mono pos (le_max_left β' 0)).trans (Nat.pow_le_pow_right two_pos room)
  have less : (1 : ℝ) / level β (m n) ≤ 1 / level β' n :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 (level_pos ..)) (Nat.cast_le.2 le)
  exact (Law.pr_mono _ fun y => mt fun ⟨pass, safe⟩ => ⟨pass, safe.mono le less⟩).trans (good.trans less)

end Pke.IndependentFactors
end
end

section
noncomputable section

namespace Pke.BiasedNoise

open Filter Notions Pke.Keys Pke.Obf

theorem ccaAt_mono {μ : ℕ → ℕ} {E : StringEncryption μ} {n S S' : ℕ} (h : E.CCAAt n S) (pos : 0 < S')
    (le : S' ≤ S) : E.CCAAt n S' :=
  have loss : (1 : ℚ) / S ≤ 1 / S' := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le)
  ⟨h.1.trans loss, fun σ M A ⟨s, hs, hM⟩ ⟨s', hs', hA⟩ =>
    (h.2 σ M A ⟨s, hs.trans le, hM⟩ ⟨s', hs'.trans le, hA⟩).trans loss⟩

end Pke.BiasedNoise
end
end

section
noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Filter Notions Pke.Keys Unif

/-- At parameter `t` the scheme is the system for `n = log t`, its lengths being expressions in `t`. -/
theorem CcaInTime.encryptionAtLevel {β β' : ℝ} (h : CcaInTime β) (one : 1 < β) (lt : β' < β) :
    Notions.EncryptionAtLevel Notions.PolyTime β' := by
  obtain ⟨ω, k, r, c, E, time, good⟩ := h
  obtain ⟨β₁, above, below⟩ := exists_between (max_lt lt one)
  have time := time.pull (Nat.log 2) ptree_budget_log
  obtain ⟨P, long⟩ := (((time.secret.addNat time.key_len).addNat time.coins).addNat time.text).exists_lenExpr_ge
  obtain ⟨E', time', pad⟩ := time.exists_pad (ptime_lenExpr P) long
  obtain ⟨E'', efficient, cca⟩ := time'.exists_stringEncryption
  obtain ⟨C, short⟩ := ((PBound.const 4).mul (ptime_lenExpr P).pbound).add (.const 4)
  refine ⟨E'', efficient, ?_⟩
  filter_upwards [tendsto_log2.eventually (good.and ((eventually_pow_mul_le_level one below 1 (3 * C)).and
    (eventually_gt_atTop 0))), eventually_two_pow_logb_le_level (one_pos.trans ((le_max_right ..).trans_lt above))
      ((le_max_left ..).trans_lt above)] with t ⟨⟨correct, secure⟩, loss, pos⟩ le
  rw [Nat.log2_eq_log_two] at correct secure loss pos le
  have short : 4 * P.eval t + 4 ≤ 2 ^ (3 * C * Nat.log 2 t) := by
    refine (short t).trans ((pow_le_pow_mul (k := Nat.log 2 t + 2) ?_ C).trans (Nat.pow_le_pow_right two_pos ?_))
    · exact size_enc_nat t ▸ two_mul_succ_le_two_pow_log t
    · nlinarith
  have worse := one_div_level_le pos below.le
  refine BiasedNoise.ccaAt_mono (cca t _ (((pad t).1 _ correct).trans worse) fun σ _ A₁ A₂ h₁ h₂ =>
    ((pad t).2 _ _ _ secure (le_trans ?_ loss) σ A₁ A₂ h₁ h₂).trans worse) (by positivity) le
  rw [pow_one]
  exact Nat.mul_le_mul_left _ short

end Pke.IndependentFactors
end
end

section
noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Finite (Nd a)]

/-- Every small set of literals without a clash holds under one of the drawn assignments, for all coins
except a fraction `2 ^ -J`. -/
theorem exists_drawn_labels (hC : UCodes e C) (nodes : Unif.Listed e Nd) (M m k : ℕ) {u J : α → ℕ} (hu : PTime e u)
    (hJ : PTime e J) : ∃ (b : ℕ) (r : α → ℕ) (ids : ∀ a, V (r a) → Fin (b * u a) → (C a).Label), PTime e r ∧
      PTime (ext e fun a => V (r a)) (fun q => ids q.1 q.2) ∧
      ∀ a, 0 < u a → Fintype.card (C a).Area ≤ m → Fintype.card (C a).Cell < m →
        Fintype.card (Lit (Nd a) (C a)) + 1 ≤ 2 ^ (k * u a) → Rare (J a) fun y =>
          ¬∀ t : Finset (Lit (Nd a) (C a)), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ids a y i) := by
  obtain ⟨b, rare⟩ := exists_rare_labels M m k
  have labels {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
      {ω : ∀ a, Fin (b * u (φ a)) → (C (φ a)).Coins} (hω : PTime e' ω) : PTime e' fun a i => (ω a i).label :=
    .lam hω.listed (((hC.pull φ hφ).pull _ ptree_ext).label hω.unlam)
  obtain ⟨r, pick, hr, hpick, good⟩ := (Drawable.pi (δ := fun a (_ : Fin (b * u a)) => (C a).Coins) (by ptime)
    (hC.pull _ ptree_ext).drawable_coins).exists_pick
    (P := fun a ω => ∀ t : Finset (Lit (Nd a) (C a)), NoClash t → #t ≤ M → ∃ i, ∀ l ∈ t, l.Holds (ω i).label)
    (pdec_rich ((hC.lit nodes).pull _ ptree_ext) (labels _ ptree_ext .var) M) hJ
  exact ⟨b, r, fun a y i => (pick a y i).label, hr, labels _ ptree_ext hpick, fun a pos area cell lits =>
    good a (rare _ _ _ pos area cell lits)⟩

end Pke.IndependentFactors.Time
end
end

section
noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Split
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors

theorem drop {a b : ℝ} (one : 1 < b) (lt : a < b) (c : ℕ) :
    ∀ᶠ n in atTop, ∀ X ≤ 2 ^ (c * n), 3 * level a n + 1 + X ≤ level b n ∧
      (X : ℝ) * (1 / level b n) ≤ 1 / level a n := by
  filter_upwards [eventually_pow_mul_le_level one lt 1 (c + 2), eventually_gt_atTop 0] with n room pos X hX
  rw [pow_one] at room
  have S_pos := level_pos a n
  have : 4 * 2 ^ (c * n) ≤ 2 ^ ((c + 2) * n) :=
    (pow_add 2 2 _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have big := (Nat.mul_le_mul_left (level a n + 1) this).trans room
  have := Nat.two_pow_pos (c * n)
  generalize 2 ^ (c * n) = M at *
  refine ⟨by nlinarith, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (level_pos ..)) (Nat.cast_pos.2 S_pos), one_mul]
  have : X * level a n ≤ level b n := by nlinarith
  exact_mod_cast this

end Pke.Split
end
end

section
noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Wiring

variable {α : ℝ} {w : ℕ → ℕ}

/-- Existence of carried tables. -/
theorem exists_carries' (hw : UpExp w α) (hα : α < 1) : ∃ K : ℕ, ∀ u : ℕ → ℕ, LowExp u 1 → ∀ᶠ n in atTop,
    ∀ {R V Car : Type} [Bits R] [Fintype V] [Fintype Car] {l π : ℕ} (f : Pke.V l → Pke.V π → F2)
      (φ : R × (V → F2) → V → Pke.V l) (pair : Car → V × V) (s s' : ℕ) (ε : ℝ), len R ≤ 2 ^ n →
      Fintype.card V ≤ 2 ^ n → Fintype.card Car ≤ 2 ^ n → l ≤ 2 ^ w n → π ≤ 2 ^ w n →
      HasProgs φ (8 * 2 ^ w n + 29) → HasProg (fun p : Pke.V l × Pke.V π => f p.1 p.2) (2 ^ w n) →
      Helped (Pke.V (4 * n + 3)) f s ε → s' + 2 ^ (K * n) ≤ s →
      CarriesAll φ (Fin n) Car pair (2 ^ u n * Fintype.card Car) (2 ^ (K * n)) s' ((2 ^ n : ℕ) * ε) := by
  obtain ⟨k, carry⟩ := carry_helped
  refine ⟨2 * k, fun u hu => ?_⟩
  have hw' : UpExp (fun n => 22 * (w n + 6)) (max α 0) :=
    (((hw.mono (le_max_left ..)).add_const (le_max_right ..) 6)).const_mul 22
  have lt : max α 0 < 1 := max_lt hα one_pos
  filter_upwards [hw'.eventually_le hu lt, hw'.eventually_le LowExp.id lt]
    with n le le' R V Car _ _ _ l π f φ pair s s' ε hR hV hCar hl hπ hφ prog prf hs win
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have one := Nat.two_pow_pos (w n)
  have small : 2 ^ (w n + 6) ≤ 2 ^ n := pow (by omega)
  have big : 8 ≤ 2 ^ n := pow (i := 3) (by omega)
  have size : (2 ^ (2 * n)) ^ k = 2 ^ (2 * k * n) := by
    rw [← pow_mul]
    congr 1
    ring
  obtain ⟨wr, item, gates, h⟩ := carry (y := 2 ^ (w n + 6)) (Z := 2 ^ (2 * n)) (e := n) (s' := s') win pair hφ prog prf hCar
    (by simp; omega) (by rw [pow_add]; omega)
    (by rw [Fintype.card_fin, two_mul, pow_add 2 n n]; have := Nat.mul_le_mul_right (2 ^ n) big; omega) (size ▸ hs)
  refine ⟨wr, item, gates.trans ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ ?_)), h.mono size.le le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hV) prf.nonneg)⟩
  refine le_trans ?_ (pow le)
  have two : 2 ≤ 2 ^ (w n + 6) := pow (i := 1) (by omega)
  rw [mul_comm 22, pow_mul]
  generalize 2 ^ (w n + 6) = Y at two ⊢
  monomial_bound two

end Pke.WeakPrfs
end
end

section
noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Split
open Filter Finset Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Pass Pke.IndependentFactors.Time Unif

/-- The combined depth of the two circuits. -/
def depth (i n : ℕ) : ℕ := (n.log2 ^ i + 11) + (n.log2 ^ i + 11)

theorem saves' {u : ℕ → ℕ} (hu : ∀ᶠ n in atTop, 0 < u n) (c i : ℕ) {k : ℕ} (hk : 0 < k) :
    Saves (fun n => c * u n * (depth i n + 1)) fun n => k * (Nat.log 2 n + 1) ^ (i + 1 + 1) * u n := fun m => by
  filter_upwards [hu, tendsto_log_two.eventually_ge_atTop (m * (c * 25 + 1))] with n hu large
  rw [depth, Nat.log2_eq_log_two]
  generalize Nat.log 2 n = L at *
  generalize u n = w at *
  have h1 : L ^ i ≤ (L + 1) ^ (i + 1) := (Nat.pow_le_pow_left L.le_succ i).trans (Nat.pow_le_pow_right L.succ_pos i.le_succ)
  have h2 : L + 1 ≤ (L + 1) ^ (i + 1) := Nat.le_self_pow i.succ_ne_zero _
  rw [pow_succ _ (i + 1)]
  generalize (L + 1) ^ (i + 1) = P at *
  have h3 : L ≤ P * w := le_trans (by omega) (Nat.le_mul_of_pos_right P hu)
  calc _ ≤ m * (c * w * (25 * P) + P * w) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) h3)
    _ = m * (c * 25 + 1) * (P * w) := by ring
    _ ≤ (k * (L + 1)) * (P * w) := Nat.mul_le_mul_right _ (large.trans (L.le_succ.trans (Nat.le_mul_of_pos_left _ hk)))
    _ = _ := by ring

variable {δ α β β' γ : ℝ} {w : ℕ → ℕ} {i : ℕ}

theorem exists_computed (hα : α < 1) : ∃ (h : ℕ → ℕ) (α' : ℝ), max α 0 < α' ∧ α' < 1 ∧ UpExp h α' ∧ LowExp h α' ∧
    PTime (budget id) h := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (max_lt hα one_pos))
  have mpos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.2 m.succ_pos
  have expo : ((m : ℝ) * 1) / (m + 1 : ℕ) = 1 - 1 / ((m : ℝ) + 1) := by
    push_cast at mpos ⊢
    rw [div_eq_iff mpos.ne', sub_mul, div_mul_cancel₀ _ mpos.ne']
    ring
  have frac : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact ⟨fun n => Nat.nthRoot (m + 1) (n ^ m), 1 - 1 / ((m : ℝ) + 1), by linarith, by linarith,
    expo ▸ (UpExp.id.pow m).nthRoot m.succ_pos, expo ▸ (LowExp.id.pow m).nthRoot m.succ_pos,
    (ptime_level.powConst m).nthRoot _⟩

end Pke.Split
end
end

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

variable {δ α β β' γ y : ℝ} {w : ℕ → ℕ} {i : ℕ}

theorem exists_pads' (hT : TableAt' δ w) (hw : UpExp w α) (hα : α < 1) : ∃ (a : ℕ) (lam : ℕ → ℕ), ∀ p : Keys.Plan,
    a ≤ p.a → 0 < p.k → ∀ᶠ n in atTop, ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n),
      ∀ d ≤ (p.system label col).last, ∃ size, (p.padTree label col d (lam n)).Holds (4 * (p.k * p.u n)) size
        (level δ n) ((2 ^ p.u n : ℕ) * (1 / level δ n)) := by
  obtain ⟨a, hT⟩ := hT
  obtain ⟨lam, hT⟩ := Eventually.choice hT
  refine ⟨a, lam, fun p ha hk => ?_⟩
  filter_upwards [hT, p.eventually_fits, hw.eventually_le p.lowExp_u hα, eventually_ge_atTop 3]
    with n hT h long hn C label col d hd
  obtain ⟨S, T, hF, form⟩ := hT
  have short := h.short
  have splits : (p.system label col).SplitsAll (p.Index n) (Fin (p.shape n).h → Fin (p.g n)) (p.u n)
      (8 * (p.k * p.u n)) (fun s => 4 ^ n * (n * (s + 1) + 3)) :=
    Shape.splitsAll _ label col h.g_pos (Fintype.card_fin n) h.players_le h.cols h.wide
  have hPl : Nat.clog 2 n ^ a ≤ Fintype.card (Fin (p.shape n).h → Fin (p.g n)) :=
    (Nat.pow_le_pow_right (Nat.clog_pos one_lt_two (by omega)) ha).trans (by simpa using h.le_players)
  have hNd := h.card_node
  have hJ := h.card_index
  generalize p.u n = u at *
  generalize p.k = k at *
  have chunk : u ≤ k * u := Nat.le_mul_of_pos_left _ hk
  obtain ⟨ι⟩ : Nonempty (Fin (4 * (k * u)) ⊕ Fin (4 * (k * u)) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let addr (al be : V (4 * (k * u))) : V n := Function.extend ι (Sum.elim al be) 0
  have inj : Function.Injective fun p : (V _ × V _) × V n => (addr p.1.1 p.1.2, p.2) := fun p p' h => by
    have := Function.extend_injective ι.injective _ (congrArg Prod.fst h)
    exact Prod.ext (Prod.ext (funext fun i => congrFun this (.inl i)) (funext fun i => congrFun this (.inr i)))
      (Prod.mk.inj h).2
  have split := splits (fun al be y x => T y (addr al be, x)) S
    (by simp [← pow_add, show 4 * (k * u) + 4 * (k * u) = 8 * (k * u) by omega])
    fun al be Z hZ => form _ _ hPl Z hZ _ long
  have inner : Fintype.card ((p.system label col).Inner d) ≤ 2 ^ u := (Fintype.card_subtype_le _).trans hNd
  exact ⟨_, (split.holds hd (by simp) (by simp) (hF.restrict inj).curry).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast inner) (Indist.nonneg hF))⟩

theorem exists_plan_laws' {D : ℕ → ℕ} (hT : TableAt' δ w) (hG : DecAt δ w D) (hw : UpExp w α) (hα : α < 1)
    (hints : HardAt γ) (one : 1 < γ) (lt : β < γ) (one' : 1 < δ) (lt' : β < δ) :
    ∃ (lam : ℕ → ℕ) (a : ℕ), ∀ p : Keys.Plan, a ≤ p.a → 0 < p.k → ∀ᶠ n in atTop,
      ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n),
        PadsAndRows (p.system label col) (p.Index n) (Fin (2 ^ p.u n)) (Fin (2 ^ (8 * p.u n))) (lam n)
          (4 * (p.k * p.u n)) (level β n) (1 / level β n) ∧
        ∀ {Src : Type}
          (Φ : Quad.Frame (p.shape n).Node (p.Index n) (Fin (2 ^ p.u n)) (Fin (2 ^ (8 * p.u n))) C (2 * p.ka + 1))
          (Sr : Sources C (2 * p.ka + 1) Src), Φ.len ≤ p.k → Fintype.card C.Chunk ≤ 2 ^ p.u n →
          (Sr.cutLaw Φ (lam n) (p.levels label col) rfl).Holds (level β n) (1 / level β n) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨β₂, above, below⟩ := exists_between (show max β 1 < min γ δ from
    max_lt (lt_min lt lt') (lt_min one one'))
  obtain ⟨β₁, above, below₁⟩ := exists_between above
  obtain ⟨more, one₁⟩ := max_lt_iff.1 above
  obtain ⟨belowγ, belowδ⟩ := lt_min_iff.1 below
  have one₂ := one₁.trans below₁
  obtain ⟨y, y_gt, y_lt⟩ := exists_between (max_lt ((div_lt_one (one_pos.trans one)).2 belowγ) hα)
  obtain ⟨y_gt, y_gt'⟩ := max_lt_iff.1 y_gt
  have y_pos : 0 < y := lt_trans (div_pos (by linarith) (by linarith)) y_gt
  have labels := exists_labels'' hints one y_pos ((div_lt_iff₀' (one_pos.trans one)).1 y_gt) belowδ (y_lt.trans one')
    hw y_gt'
  obtain ⟨a, lam, pads⟩ := exists_pads' hT hw hα
  obtain ⟨K₂, carries⟩ := exists_carries' hw hα
  obtain ⟨k₁, rowLaw⟩ := rowStatement'
  obtain ⟨k₂, cutLaw⟩ := Quad.exists_law_holds
  refine ⟨lam, a + 1, fun p ha hk => ?_⟩
  have hu := p.lowExp_u
  have gates := upExp_floor_rpow y_pos.le
  set K := K₂ + 7 with hK
  filter_upwards [hG, labels, pads p (by omega) hk, carries p.u hu, p.eventually_fits,
    drop one' belowδ (K₂ + 1), drop one₂ below₁ (K * k₁), drop one₁ more (K * k₂), eventually_ge_atTop 3,
    show ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ y⌋₊ ≤ p.u n by growth]
    with n ⟨l, π, G, hl, hπ, _, prog, prf⟩ labels pads carries fits d₃ d₂ d₁ hn few
  have short := fits.short
  have chunk := fits.chunk
  have : p.u n ≤ p.k * p.u n := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, v, φ, v₀, size, progs, -, hard⟩ := labels G hl hπ le_rfl (by omega) prf prog
  replace size := size.trans (pow few)
  obtain ⟨φ, v₀, progs, reduce⟩ := exists_padded_progs (v' := 2 ^ p.u n) v₀ (le_trans (by omega) size)
    (by omega) progs
  replace hard := mt (reduce _ _) hard
  have hR : len (V r) ≤ 2 ^ n := by simpa using le_trans (by omega) (size.trans (pow (show _ ≤ n by omega)))
  have hV := (Fintype.card_fin (2 ^ p.u n)).le
  have z₂ : 2 ^ (K₂ * n) ≤ 2 ^ (K * n) := pow (Nat.mul_le_mul_right _ (by omega))
  have z₇ : 2 ^ (7 * n) ≤ 2 ^ (K * n) := pow (Nat.mul_le_mul_right _ (by omega))
  have zn : 2 ^ n ≤ 2 ^ (K * n) := le_trans (pow (by omega)) z₇
  have e₁ := d₁ ((2 ^ (K * n)) ^ k₂) (by rw [← pow_mul]; exact pow (le_of_eq (by ring)))
  have e₂ := d₂ ((2 ^ (K * n)) ^ k₁) (by rw [← pow_mul]; exact pow (le_of_eq (by ring)))
  have f₁ := d₁ 1 Nat.one_le_two_pow
  have f₂ := d₂ 1 Nat.one_le_two_pow
  have f₃ := d₃ (2 ^ n) (pow (by nlinarith))
  have h₃ := d₃ (2 ^ (K₂ * n)) (pow (by nlinarith))
  have g₃ := d₃ (2 ^ p.u n) (pow (by nlinarith))
  simp only [Nat.cast_one, one_mul] at f₁ f₂
  intro C label col
  have pad (d hd) := (pads label col d hd).choose_spec.mono le_rfl (s' := level β₂ n) (by omega) g₃.2
  have car {Car : Type} [Fintype Car] (pair : Car → Fin (2 ^ p.u n) × Fin (2 ^ p.u n))
      (h : Fintype.card Car ≤ 2 ^ (7 * p.u n)) :
      CarriesAll φ (Fin n) Car pair (Fintype.card (Fin (2 ^ (8 * p.u n)))) (2 ^ (K * n)) (level β₂ n) (1 / level β₂ n) :=
    (carries G φ pair _ (level β₂ n) _ hR (hV.trans (pow (by omega))) (h.trans (pow (by omega))) hl hπ progs prog prf
      (by omega)).mono ((Nat.mul_le_mul_left _ h).trans (by rw [← pow_add, Fintype.card_fin]; exact pow (by omega)))
      z₂ le_rfl f₃.2
  have node (d) := (p.system label col).card_padTree_node fits.card_node fits.card_index d (lam n)
  have rows (d) (hd : d ≤ (p.system label col).last) (D Sg S) (hD : Disjoint D Sg) :
      (rows (p.padTree label col d (lam n)) (Fin (2 ^ p.u n)) (Fin (2 ^ (8 * p.u n))) D Sg S).Holds
        (4 * (p.k * p.u n)) (level β₁ n) (1 / level β₁ n) := by
    have item : Fintype.card (Item (p.padTree label col d (lam n)) (Fin (2 ^ p.u n))) ≤ 2 ^ (4 * p.u n) := by
      simp only [Fintype.card_prod]
      exact (Nat.mul_le_mul (Nat.mul_le_mul hV hV) (node d)).trans_eq (by ring)
    refine (rowLaw _ φ v₀ (s' := level β₁ n) (pad d hd) (car _ (item.trans (pow (by omega)))) hard
      (le_trans ?_ z₇) (by omega) D Sg S hD).mono le_rfl (by simpa only [Nat.cast_pow] using e₂.2)
    exact count_le _ hn (by omega) (item.trans (pow (by omega))) ((node d).trans (pow (by omega)))
      (((p.system label col).card_padTree_leaf (J := p.Index n) d (lam n)).trans (fits.card_node.trans (pow (by omega))))
      (hV.trans (pow (by omega))) (by rw [Fintype.card_fin]; exact pow (by omega))
  refine ⟨⟨fun d hd => ⟨_, (pad d hd).mono le_rfl (by omega) (f₂.2.trans f₁.2)⟩,
    fun d hd D Sg S hD => (rows d hd D Sg S hD).mono (by omega) f₁.2⟩, fun Φ Sr hlen chunk so name S => ?_⟩
  have supply : Quad.Supply (p.system label col) (p.Index n) (Fin (2 ^ (8 * p.u n))) (lam n) φ v₀ (4 * (p.k * p.u n))
      (2 ^ (K * n)) (level β₁ n) (1 / level β₁ n) :=
    { inner := (p.nonempty_index (by omega) (by omega)).map fun j =>
        (⟨(p.system label col).root, Nat.mul_pos (Nat.mul_pos two_pos p.ka.succ_pos) (p.shape n).steps_pos⟩, j)
      pad := ⟨_, _, (pad _ le_rfl).mono le_rfl (by omega) f₂.2⟩
      rows := rows
      carries := (car _ (by
        simp only [Fintype.card_prod, Fintype.card_fin]
        refine ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (node _) (node _)))).trans_eq
          (show _ = 2 ^ (6 * p.u n + 1) by ring)).trans (pow (by omega)))).mono le_rfl le_rfl (by omega) f₂.2
      hard := fun h => hard (h.mono (by omega) f₂.2) }
  have words {l : ℕ} (hl : l ≤ Φ.len) : Fintype.card C.Chunk ^ l ≤ 2 ^ (p.k * p.u n) :=
    (pow_le_pow_mul chunk l).trans (pow ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (hl.trans hlen))))
  have main := cutLaw Φ (lam n) (σ := Sr.system Φ (p.system label col) so name S) ((p.levels label col).relabel _)
    (s' := level β n) rfl (supply.relabel _) ((words Φ.le_len).trans (pow (by omega))) (by simpa using zn)
    ((words le_rfl).trans ((pow (by omega)).trans zn)) (by omega)
  exact Indist.mono main le_rfl (by simpa only [Nat.cast_pow] using e₁.2)

open Finset Pke.IndependentFactors.Pass Pke.IndependentFactors.Time Unif

theorem exists_uCircuits' (hW : DecAt δ w fun n => n.log2 ^ i)
    (hw : UpExp w α) (hα : α < 1) (hints : HardAt γ) (hγ : 1 < γ) (lt : β < γ) (hδ : 1 < δ) (lt' : β < δ)
    {u : ℕ → ℕ} (hu : LowExp u 1) (chunks : PTime (budget id) fun n => 2 ^ u n) (R c : ℕ) :
    ∃ (n₀ : ℕ) (M : ℕ → ℕ) (Γ : {n // n₀ ≤ n} → Circuits R), UCircuits (sub (budget id) _) Γ ∧ ∀ n : {n // n₀ ≤ n},
      (M n + depth i n.1 + 2) ^ (c * (depth i n.1 + 1)) ≤ 2 ^ u n ∧ (Γ n).Fits (M n) (depth i n.1) ∧
      HardCircuit (Γ n) (4 ^ n.1) (level β n) (1 / level β n) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨h, α', above, below, hup, hlow, ph⟩ := exists_computed hα
  obtain ⟨more, pos'⟩ := max_lt_iff.1 above
  obtain ⟨y, y_gt, y_lt⟩ := _root_.exists_between (max_lt ((div_lt_one (one_pos.trans hγ)).2 lt) below)
  obtain ⟨y_gt, y_gt'⟩ := max_lt_iff.1 y_gt
  have y_pos := pos'.trans y_gt'
  have hup' : UpExp (fun n => h n + R) α' := hup.add_const pos'.le R
  have labels := exists_labels'' hints hγ y_pos ((div_lt_iff₀' (one_pos.trans hγ)).1 y_gt) lt' (y_lt.trans hδ) hup' y_gt'
  let d (n : ℕ) := n.log2 ^ i + 11
  let g (n : ℕ) := u n / (2 * (c * (d n + d n + 1)) + 1)
  have log : UpExp Nat.log2 0 := upExp_log_two.of_le (.of_forall fun _ => Nat.log2_eq_log_two.le)
  have hL : UpExp (fun n => n.log2 ^ i) 0 := by simpa using log.pow i
  have hd : UpExp d 0 := hL.add_const le_rfl 11
  have hg : LowExp g 1 := by
    simpa using hu.div (show UpExp (fun n => 2 * (c * (d n + d n + 1)) + 1) 0 by growth) one_pos
      (.of_forall fun _ => Nat.succ_pos _)
  have gates := upExp_floor_rpow y_pos.le
  obtain ⟨n₀, large⟩ := eventually_atTop.1 <| hW.and <| labels.and <| (eventually_ge_atTop 1).and <|
    (hw.eventually_le hlow more).and <| (gates.eventually_le LowExp.id y_lt).and <|
    ((gates.add (hup.mono y_gt'.le)).add_const y_pos.le 11 |>.eventually_le hg y_lt).and <|
    ((hup.add_const pos'.le (R + 6)).eventually_le hg below).and
    (show ∀ᶠ n : ℕ in atTop, 4 * d n + 10 ≤ 2 ^ g n by growth)
  choose hW labels one long few wires keys levels using large
  have pads (n : {n // n₀ ≤ n}) : ∃ pad : Layered (Fin (2 ^ h n)) (Fin (2 ^ h n)) (Fin (2 * 2 ^ h n + 2 ^ h n)),
      pad.inp = cyclicInput (Nat.two_pow_pos _) ∧ Helped (Fin (4 ^ n.1)) (fun k x => pad.val x k (d n)
        ⟨0, Nat.add_pos_right _ (Nat.two_pow_pos _)⟩) (level β n) (1 / level β n) := by
    obtain ⟨κ, π, f, size, size', tower, -, weak⟩ := hW n n.2
    have wide := pow (long n n.2)
    have hκ : κ ≤ 2 ^ h n := by omega
    have hπ : π ≤ 2 ^ h n := by omega
    have : Nonempty (Fin (2 ^ h n)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
    obtain ⟨W, hW, Γ, top, eq⟩ := exists_layered_of_towers (Q := Fin (2 ^ h n)) (I := Fin (2 ^ h n)) (O := Unit)
      (φ := fun p _ => f (fun i => p.2 (i.castLE hκ)) fun i => p.1 (i.castLE hπ)) fun _ =>
        tower.comp_affine (f := fun p : V (2 ^ h n) × V (2 ^ h n) =>
          (fun i : Fin κ => p.2 (i.castLE hκ), fun i : Fin π => p.1 (i.castLE hπ))) (by fun_prop)
    obtain ⟨pad, first, val⟩ := Γ.exists_padded id id
      (cyclicInput_surjective (w := 2 * 2 ^ h n + 2 ^ h n) (Nat.two_pow_pos _) (Nat.le_add_left ..))
      (by simp only [Fintype.card_fin, Fintype.card_unit] at hW ⊢; omega) (e := n.1.log2 ^ i + 2) (e' := d n)
      (by simp only [d]; omega) fun _ => some (top ())
    refine ⟨pad, first, ?_⟩
    simp only [val, Option.elim_some, id, eq]
    exact ((weak.cast (key := fun (k : V (2 ^ h n)) i => k (i.castLE hκ)) (by fun_prop)
      (law_restrict (Fin.castLE_injective hκ)) hπ).of_card_le (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun, ZMod.card]
        exact (pow_mul 2 2 n.1).ge.trans (pow (by omega)))).mono (level_mono (one n n.2) lt'.le)
      (one_div_level_le (one n n.2) lt'.le)
  choose pad pad_inp weak using pads
  have labs (n : {n // n₀ ≤ n}) : ∃ Γ : Layered (Fin (2 ^ g n)) (Fin (2 ^ g n)) (Fin (2 ^ g n * (R * 2 ^ h n + 1))),
      Γ.inp = cyclicInput (Nat.two_pow_pos _) ∧ ¬Solved (fun (p : V (2 ^ g n) × V (2 ^ g n)) j o => Γ.val p.1 p.2 (d n)
        (firstWires (Nat.mul_le_mul_left _ (R * 2 ^ h n).le_succ) j o)) ⟨0, Nat.two_pow_pos _⟩
          (level β n) (1 / level β n) := by
    obtain ⟨l, π, G, hl, hπ, tower, prog, prf⟩ := hW n n.2
    have aff {l' : ℕ} {key : V l' → V l} (hkey : IsProj key) : IsAffine fun p : V l' × V π =>
        (key p.1, fun i : Fin π => p.2 (i.castLE le_rfl)) :=
      IsProj.isAffine (.prodMk (hkey.comp IsProj.id.fst) (by fun_prop))
    replace hl := hl.trans (pow (long n n.2))
    obtain ⟨key, hkey, ukey⟩ := exists_isProj_law_eq_unif (X := V l) (Y := V ((R + 1) * 2 ^ h n))
      (by simpa using hl.trans (Nat.le_mul_of_pos_left _ R.succ_pos))
    obtain ⟨r, v, φ, v₀, size, -, towers, unsolved⟩ := labels n n.2
      (fun k x => G (key k) fun i => x (i.castLE le_rfl))
      (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
      (hπ.trans (pow ((long n n.2).trans (Nat.le_add_right ..))))
      (pow ((long n n.2).trans (Nat.le_add_right ..))) ((few n n.2).trans (show n.1 ≤ 4 * n.1 + 3 by omega))
      (prf.cast hkey ukey le_rfl) (prog.comp_affine (aff hkey))
    replace towers := towers _ _ (tower.comp_affine (aff hkey)) Nat.one_le_two_pow
    obtain ⟨cut, hcut, uniform⟩ := exists_isProj_law_eq_unif (X := Fin R × Fin (2 ^ h n) → F2)
      (Y := V ((R + 1) * 2 ^ h n)) (by simp [add_mul])
    have : Nonempty (Fin v) := ⟨v₀⟩
    have bound : 14 * 2 ^ w n + 38 ^ 2 ≤ 2 ^ (h n + 11) := by
      have := Nat.two_pow_pos (h n)
      have := pow (long n n.2)
      rw [pow_add]
      omega
    obtain ⟨W, hW, Γ, out, val⟩ := exists_layered_of_towers
      (φ := fun p (q : Fin v × Fin R × Fin (2 ^ h n)) => cut (φ p q.1) q.2) fun q =>
        HasTowers.proj (((IsProj.apply q.2).comp hcut).comp (IsProj.apply q.1)) towers (by omega) ()
    have room := pow (wires n n.2)
    have base : 2 ^ ⌊(n.1 : ℝ) ^ y⌋₊ ≤ 2 ^ g n := pow (le_trans (by omega) (wires n n.2))
    have narrow : W ≤ 2 ^ g n * (R * 2 ^ h n + 1) := by
      simp only [Fintype.card_fin, Fintype.card_prod] at hW
      rw [add_assoc, pow_add] at room
      exact hW.trans (wires_le size bound room (Nat.two_pow_pos _))
    obtain ⟨Γ', first, reduce⟩ := exists_padded_labels (e := n.1.log2 ^ i + 7 + 2) (e' := d n) Γ (fun j o => out (j, o)) v₀
      (r' := 2 ^ g n) (v' := 2 ^ g n) ⟨0, Nat.two_pow_pos _⟩ (by omega) (by omega) narrow le_rfl
      (cyclicInput_surjective (Nat.two_pow_pos _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (firstWires_injective (Nat.mul_le_mul_left _ (R * 2 ^ h n).le_succ))
    refine ⟨Γ', first, fun solved => unsolved (.of_cut hcut uniform ?_)⟩
    simpa only [val] using reduce _ _ solved
  choose lab lab_inp hard using labs
  have index := ptime_level
  have chunk : PTime (budget id) u := chunks.log2.congr fun _ => Nat.log2_two_pow.symm
  have pd : PTime (budget id) d := by simp only [d]; ptime
  have secret : PTime (budget id) fun n => 2 ^ g n := .powNat (.const 2) (by simp only [g]; ptime)
    (chunks.pbound.of_le fun _ => pow (Nat.div_le_self ..))
  have key : PTime (budget id) fun n => 2 ^ h n :=
    ptime_two_pow_of_eventually_le ph (hup.eventually_le LowExp.id below)
  refine ⟨n₀, fun n => (2 ^ g n) ^ 2 - (d n + d n + 2), _, uCircuits_padded key.restrict
    secret.restrict ((PTime.const 2).mulNat key).restrict pd.restrict lab_inp pad_inp, fun n => ?_⟩
  have wide := keys_le ((pow_add ..).ge.trans (pow (keys n n.2))) (levels n n.2)
  have size := size_le (Nat.two_pow_pos _) wide
  have two : 2 ≤ d n := by simp only [d]; omega
  refine ⟨?_, ⟨Nat.le_sub_of_add_le size, two, two, le_rfl⟩, weak n, hard n⟩
  change (_ + (d n + d n) + 2) ^ (c * (d n + d n + 1)) ≤ _
  rw [add_assoc, Nat.sub_add_cancel ((Nat.le_add_left ..).trans size), ← pow_mul, ← pow_mul, ← mul_assoc]
  exact pow ((mul_assoc ..).trans_le ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)))

theorem exists_blocksInTimeAt' (hT : TableAt' δ w) (hW : DecAt δ w fun n => n.log2 ^ i)
    (hw : UpExp w α) (hα : α < 1) (hints : HardAt γ) (one : 1 < β) (lt : β < γ) (lt' : β < δ) :
    ∃ p ℓ m, BlocksInTimeAt p ℓ β ∧ Saves p ℓ ∧ Saves m ℓ ∧ LowExp m 1 ∧ PTime (budget id) fun n => 2 ^ m n := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have hγ := one.trans lt
  have hδ := one.trans lt'
  obtain ⟨k, _, hk, cells, system⟩ := exists_uBlockSystem'
  obtain ⟨β', above, below⟩ := _root_.exists_between (lt_min lt lt')
  obtain ⟨below, below'⟩ := lt_min_iff.1 below
  obtain ⟨j, hj⟩ := exists_nat_ge β
  obtain ⟨g, a', laws⟩ := exists_plan_laws' hT hW hw hα hints hγ below hδ below'
  let P : Keys.Plan := ⟨Sig.ka, k, k, a' + 1, i + 1 + 1⟩
  have hu := P.lowExp_u
  have index := ptime_level
  have bd := ptime_two_pow.pbound
  have chunk := P.ptime_u index
  have short : ∀ᶠ n in atTop, 10 * (P.K n * P.u n) ≤ n := P.eventually_fits_wide.mono fun _ h => h.short
  have chunks := P.ptime_two_pow_u (Nat.zero_lt_of_lt hk)
  have halves : PTime (budget id) fun n => 2 ^ (P.u n / 2) :=
    .powNat (.const 2) (by ptime) (chunks.pbound.of_le fun _ => pow (Nat.div_le_self ..))
  have hC := uCodes_sig (b := Sig.ht) (k := k) halves
  have shape := P.uShape index bd
  have hJ : PTime (budget id) fun n => n ^ j + 1 := (index.powConst j).succ
  -- the coins
  obtain ⟨w₁, label, col, hw₁, hσ, rare₁⟩ := P.exists_drawn index bd hC hJ
  obtain ⟨b, w₂, ids, hw₂, hids, rare₂⟩ := exists_drawn_labels hC shape.nodes Sig.nR k 5 chunk hJ
  obtain ⟨c, small, system⟩ := system b
  obtain ⟨n₁, M, Γ, hΓ, circuits⟩ := exists_uCircuits' hW hw hα hints hγ below hδ below' hu chunks (Sig.R + 2) c
  have log : UpExp Nat.log2 0 := upExp_log_two.of_le (.of_forall fun _ => Nat.log2_eq_log_two.le)
  have up := upExp_floor_rpow (show 0 ≤ β by linarith)
  have low := lowExp_floor_rpow (show 0 ≤ β by linarith)
  have low' := lowExp_floor_rpow (show 0 ≤ β' by linarith)
  have save (c) := saves' hu.eventually_pos c i (Nat.zero_lt_of_lt hk)
  have hD : UpExp (depth i) 0 := by unfold Split.depth; growth
  have pD : PTime (budget id) (depth i) := by unfold Split.depth; ptime
  obtain ⟨n₀, large⟩ := eventually_atTop.1 <| (laws P (Nat.le_succ _) (Nat.zero_lt_of_lt hk)).and <|
    P.eventually_fits_wide.and <| (eventually_ge_atTop 2).and <| (eventually_ge_atTop n₁).and <|
    (show ∀ᶠ n : ℕ in atTop, c * (depth i n + 1) ≤ P.u n by growth).and <|
    (show ∀ᶠ n : ℕ in atTop, c * n ≤ ⌊(n : ℝ) ^ β⌋₊ by growth).and
    (show ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ β⌋₊ * 3 ≤ ⌊(n : ℝ) ^ β'⌋₊ by growth)
  choose laws fits two late planes high gap using large
  have codes (n h) := small (P.u n) ((Nat.le_mul_of_pos_right c (Nat.succ_pos _)).trans (planes n h))
  have hK (n) : P.ka * (1 + 4) < P.K n := hk.trans_le (P.k_le n)
  -- the test
  let σ (x : Σ n, V (w₁ n + w₂ n)) := P.system (label x.1 (left x.2)) (col x.1 (left x.2))
  let Q (x : Σ n, V (w₁ n + w₂ n)) := n₀ ≤ x.1 ∧ (σ x).Meets P.ka (10 * (P.K x.1 * P.u x.1)) ∧
    ∀ t : Finset (Lit (P.shape x.1).Node (Sig.codes Sig.ht k (P.u x.1 / 2))), NoClash t → #t ≤ Sig.nR →
      ∃ i, ∀ l ∈ t, l.Holds (ids x.1 (right x.2) i)
  have hσ' : USystem (ext (budget id) fun n => V (w₁ n + w₂ n)) σ := hσ⟪fun x => ⟨x.1, left x.2⟩⟫
  have hids' : PTime (ext (budget id) fun n => V (w₁ n + w₂ n)) fun x => ids x.1 (right x.2) :=
    hids⟪fun x => ⟨x.1, right x.2⟩⟫
  have down : PTree (sub (ext (budget id) fun n => V (w₁ n + w₂ n)) Q) fun x => budget id x.1.1 :=
    ptree_ext.pull _ ptree_sub
  have (x : {x // Q x}) := P.nonempty_index a'.succ_pos (two _ x.2.1)
  obtain ⟨s, z, Z, B, _, computed, good⟩ := system (l := fun x : {x // Q x} => P.K x.1.1 * P.u x.1.1)
    (p := fun x => c * P.u x.1.1 * (depth i x.1.1 + 1)) (M := fun x => M x.1.1) (lam := fun x => g x.1.1)
    (Λ := fun x => P.levels (label x.1.1 (left x.1.2)) (col x.1.1 (left x.1.2))) (fun _ => rfl) (chunks.pull _ down)
    (hσ'.pull _ ptree_sub) (uLevels_shapeLevels (shape.pull _ down) _ _ ((P.ptime_floor index bd).pull _ down))
    ((P.listed_index index bd).pull _ down) (ptime_two_pow.pull _ down).pbound
    (pD.pull _ down)
    (chunks.pull _ down) hids'.restrict (hΓ.pull (fun x : {x // Q x} => ⟨x.1.1, late _ x.2.1⟩) down)
    fun ⟨⟨n, x⟩, h, meets, rich⟩ => ⟨rfl, planes n h, (circuits ⟨n, late n h⟩).1, Nat.mul_le_mul_right _ (P.k_le n),
      (fits n h).card_node, (fits n h).card_index, le_rfl, Nat.mul_pos P.ka.succ_pos (P.shape n).steps_pos, meets,
      (fits n h).finrank_le (hK n) (codes n h) meets, rich, (circuits ⟨n, late n h⟩).2.1⟩
  refine ⟨fun n => c * P.u n * (depth i n + 1), _, P.u, ⟨fun n => w₁ n + w₂ n, Q, _, _, _, _, s, z, Z, B, _,
    save c, hw₁.addNat hw₂, ptime_two_pow_of_eventually_le (by ptime) ?_,
    .and (by ptime) (.and (hσ'.meets _ (have := P.ptime_K index; by ptime)) (pdec_rich hσ'.lit hids' _)), computed, ?_⟩,
    save c, fun m => (save 1 m).mono fun n h => le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      ((one_mul _).ge.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _)) h, hu, chunks⟩
  · filter_upwards [save c 1, short] with n h h'
    exact le_trans (by omega) (h.trans (show P.K n * P.u n ≤ n by omega))
  filter_upwards [eventually_ge_atTop n₀] with n h
  have pos : 0 < n := two_pos.trans_le (two n h)
  have rare := ((Rare.prod (X := V (w₂ n)) fun _ => rare₁ n 1 (fits n h) hk (codes n h)).comp_equiv
    (Equiv.prodComm ..)).or (Rare.prod (X := V (w₁ n)) fun _ => rare₂ n
      (lt_of_lt_of_le (by decide) (fits n h).chunk) (codes n h).area cells
      (card_lit_lt (codes n h) (fits n h).card_node (fits n h).parts (fits n h).chunk))
  refine (Law.pr_mono _ fun x bad => ?_).trans
    ((rare.comp_equiv (Fin.appendEquiv ..).symm).trans (level_le_two_pow hj pos).2)
  refine not_and_or.1 fun ⟨meets, rich⟩ => bad ⟨⟨h, meets, rich⟩, ?_⟩
  obtain ⟨point, saving, safe⟩ := good ⟨⟨n, x⟩, h, meets, rich⟩
  obtain ⟨tree, cut⟩ := laws n h (label n (left x)) (col n (left x))
  have cube : level β n ^ 3 ≤ level β' n := (pow_mul ..).ge.trans (pow (gap n h))
  have less : (1 : ℝ) / level β' n ≤ 1 / level β n ^ 3 :=
    one_div_le_one_div_of_le (by unfold level; positivity) (by exact_mod_cast cube)
  exact ⟨safe _ (pow (high n h)) ⟨fun d hd => (tree.pad d hd).imp fun _ h => h.mono le_rfl cube less,
      fun d hd D Sg S hD => (tree.rows d hd D Sg S hD).mono cube less⟩
    (fun Φ Sr hlen so name S => Indist.mono (cut Φ Sr hlen (codes n h).chunk so name S) cube less)
    ((circuits ⟨n, late n h⟩).2.2.mono cube less), point, saving.trans_eq (by simp)⟩

theorem drawnSteps' {D : ℕ → ℕ} (hT : TableAt' δ w) (hG : DecAt δ w D) (hw : UpExp w α) (hα : α < 1)
    (hints : HardAt γ) (one : 1 < γ) (lt : β < γ) (one' : 1 < δ) (lt' : β < δ) : DrawnSteps id β := by
  obtain ⟨e, a, laws⟩ := exists_plan_laws' hT hG hw hα hints one lt one' lt'
  obtain ⟨ka, hka⟩ : ∃ ka, 42 ≤ ka := ⟨_, le_rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, ka * 5 + Sig.c₀ (2 * ka + 1) + Sig.frameLen (2 * ka + 1) 24 < k := ⟨_, Nat.lt_succ_self _⟩
  have : NeZero k := ⟨(Nat.zero_lt_of_lt hk).ne'⟩
  exact Split.drawnSteps_of_plan ⟨ka, k, k, a + 1, 0⟩ rfl a.succ_pos hka (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) ((laws _ a.le_succ (Nat.zero_lt_of_lt hk)).mono fun _ h _ label col => (h label col).2)

theorem encryption_of_dec (hT : TableAt' δ w) (hW : DecAt δ w fun n => n.log2 ^ i)
    (hw : UpExp w α) (hα : α < 1) (hints : HardAt γ) (one : 1 < γ) (lt : β < γ) (one' : 1 < δ) (lt' : β < δ) :
    EncryptionAtLevel PolyTime β := by
  obtain ⟨β₃, above, below₃⟩ := _root_.exists_between (show max β 1 < min γ δ from
    max_lt (lt_min lt lt') (lt_min one one'))
  obtain ⟨belowγ, belowδ⟩ := lt_min_iff.1 below₃
  obtain ⟨β₂, above, below₂⟩ := _root_.exists_between above
  obtain ⟨β₁, above, below₁⟩ := _root_.exists_between above
  obtain ⟨more, one₁⟩ := max_lt_iff.1 above
  have one₂ := one₁.trans below₁
  have one₃ := one₂.trans below₂
  obtain ⟨p, ℓ, m, blocks, saves, saves', low, computed⟩ :=
    exists_blocksInTimeAt' hT hW hw hα hints one₃ belowγ belowδ
  exact (ccaInTime_of_drawn (blocks.tablesInTimeAt one₃ below₂)
    ((drawnSteps' hT hW hw hα hints one belowγ one' belowδ).comp low (by linarith) below₂)
    computed (saves.sub_of saves' 30) one₂ below₁).encryptionAtLevel one₁ more

theorem encryption_of_table (hT : TableAt' δ w) (hw : UpExp w α) (hα : α < 1) (hints : HardAt γ) (one : 1 < γ)
    (lt : β < γ) (one' : 1 < δ) (lt' : β < δ) : EncryptionAtLevel PolyTime β :=
  let ⟨_, _, _, hα', hw', le, dec⟩ := decAt_of_tableAt hT hw hα one'
  encryption_of_dec (hT.mono le) dec hw' hα' hints one lt one' lt'

end Pke.WeakPrfs
