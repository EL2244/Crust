import BlockCiphers.SchemeSecurity.PadsAndRows.RowsOnSmallTrees
import BlockCiphers.SchemeSecurity.Background.Arithmetic.ComparingSecurityLevels
import BlockCiphers.SchemeSecurity.Background.Arithmetic.FiniteSpacesOfTables
import BlockCiphers.SchemeSecurity.Encryption.DrawingTreeSetSystems
import BlockCiphers.SchemeSecurity.Encryption.ExponentialTimePrimitives
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.IndependentFactors.RunningTime.OneBitStretchAtCut
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.IndependentFactors.RunningTime.SignatureForAllCodes
import ThreeXors.IndependentFactors.Shifts.Reduction.ColorsOfNodes

/-! For a suitable choice of parameters (`Plan`), security of the quadratic generator at a cut (`cutLaw`) gives
pseudorandom generators that can be drawn and computed (`drawnSteps_of_plan`). The set system is drawn at random and
tested for large intersections, and this test rarely fails. -/

open scoped Classical

section
noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif

namespace Time

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (ι a)]

/-! ## The levels -/

variable {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] {σ : ∀ a, System (Nd a) (C a) (X a)} {b d : α → ℕ}

omit [∀ a, (C a).IsCoded] in
theorem uLevels_shapeLevels {τ : α → Shape} (hτ : UShape e τ) {floor : ∀ a, X a → (τ a).Floor}
    (label : ∀ a, X a → (C a).Label) (col : ∀ a, X a → (τ a).Node → ∀ φ, Fin ((τ a).cols φ))
    (hfloor : PTime e floor) : ULevels e fun a => shapeLevels (floor a) (label a) (col a) := by
  have := hτ.half
  have := hτ.steps
  have := hfloor.listed
  refine ⟨?_, ?_, ?_⟩ <;> unfold shapeLevels <;> ptime

end Time

end Pke.IndependentFactors
end
end

section
noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Filter Notions

theorem _root_.Pke.Keys.Plan.nonempty_index (p : Keys.Plan) (ha : 0 < p.a) {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (p.Index n) :=
  ⟨⟨0, Nat.mul_pos two_pos ha⟩, ∅, Nat.succ_le_succ ((Nat.sqrt_pos.2 (Nat.log_pos one_lt_two hn)).trans_le (Nat.le_add_left ..))⟩

namespace Quad

/-- For all labels and columns, the named tree has pads, laws of rows and carried tables. -/
theorem exists_plan_supply {F : Notions.Family} {e : ℕ} (hF : InNC1 F) (he : 2 ≤ e) (A : ℕ) :
    ∃ a K : ℕ, ∀ p : Keys.Plan, a ≤ p.a → ∀ᶠ n in atTop, ∀ {C : Codes} (label : Fin n → C.Label) (col : p.Cols n)
      {R V Jx : Type} [Bits R] [Fintype V] [Fintype Jx] (φ : R × (V → F2) → V → Pke.V (n ^ e)) (v₀ : V) {s s' : ℕ}
      {ε : ℝ}, 0 < p.k → len R ≤ 2 ^ n → Fintype.card V ≤ 2 ^ p.u n → 2 ^ (8 * p.u n) ≤ Fintype.card Jx →
      Fintype.card Jx ≤ 2 ^ n → HasProgs φ (n ^ A) → Pseudorandom s ε (curryFamily F (n ^ e)) → ¬Solved φ v₀ s ε →
      3 * s' + 2 ^ (K * n) ≤ s → Supply (p.system label col) (p.Index n) Jx (n ^ e) φ v₀ (4 * (p.k * p.u n))
        (2 ^ (K * n)) s' (2 ^ (K * n) * ε) := by
  obtain ⟨a₁, pad⟩ := exists_plan_holds hF he
  obtain ⟨a₂, K₂, rows⟩ := exists_plan_rows hF he A
  obtain ⟨K₃, carries⟩ := carriesAll_of_inNC1 hF he A
  refine ⟨a₁ + a₂ + 1, K₂ + K₃ + 1, fun p ha => ?_⟩
  rcases p.k.eq_zero_or_pos with hk | hk
  · exact .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos => absurd hk pos.ne'
  filter_upwards [pad p (by omega) hk, rows p (by omega) hk, carries p.u p.lowExp_u, p.eventually_fits,
    eventually_ge_atTop 2]
    with n pad rows carries h hn C label col R V Jx _ _ _ φ v₀ s s' ε _ hR hV few hJx hφ prf hard hs
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have nonneg : 0 ≤ ε := prf.nonneg
  have loss {i j : ℕ} (h : i ≤ j) : (2 : ℝ) ^ i * ε ≤ 2 ^ j * ε := by gcongr; exact one_le_two
  have short := h.short
  have chunk := h.chunk
  have : p.u n ≤ p.k * p.u n := Nat.le_mul_of_pos_left _ hk
  have split : (K₂ + K₃ + 1) * n = K₂ * n + K₃ * n + n := by ring
  have level : s' ≤ s := le_trans (by omega) ((Nat.le_add_right (3 * s') _).trans hs)
  have room {K : ℕ} (h : K * n ≤ (K₂ + K₃ + 1) * n) : 3 * s' + 2 ^ (K * n) ≤ s :=
    (Nat.add_le_add_left (pow h) _).trans hs
  have node := (p.system label col).card_padTree_node h.card_node h.card_index (p.system label col).last (n ^ e)
  have item : Fintype.card (Item V ((p.padTree label col (p.system label col).last (n ^ e)).Node ×
      (p.padTree label col (p.system label col).last (n ^ e)).Node)) ≤ 2 ^ (6 * p.u n + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hV hV) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul node node))).trans_eq
      (by ring)
  exact {
    inner := (p.nonempty_index (by omega) hn).map fun j =>
      (⟨(p.system label col).root, Nat.mul_pos (Nat.mul_pos two_pos p.ka.succ_pos) (p.shape n).steps_pos⟩, j)
    pad := ⟨_, _, (pad label col _ le_rfl s ε prf).mono le_rfl level (loss (by omega))⟩
    rows d hd D Sg S hD := (rows label col d hd φ v₀ hR hV ((pow (by omega)).trans few) hJx hφ prf hard
      (room (by omega)) D Sg S hD).mono le_rfl (loss (by omega))
    carries := (carries φ _ s s' ε hR (hV.trans (pow (by omega))) (item.trans (pow (by omega))) hφ prf
      (room (by omega))).mono (((Nat.mul_le_mul_left _ item).trans ((pow_add ..).ge.trans (pow (by omega)))).trans few)
        (pow (by omega)) le_rfl (loss (by omega))
    hard := fun h => hard (h.mono level (by simpa using loss (i := 0) (Nat.zero_le _))) }

end Quad

end Pke.IndependentFactors
end
end

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Split
open Filter Finset Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Pass Pke.IndependentFactors.Time Unif

variable {δ α β β' γ : ℝ} {w : ℕ → ℕ} {i : ℕ}

/-- Generators on `n` coordinates, given a plan that has sufficiently many regions. -/
theorem drawnSteps_of_plan (P : Keys.Plan) [NeZero P.k] (same : P.m = P.k) (ha : 0 < P.a) (hka : 42 ≤ P.ka)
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

end Pke.Split
