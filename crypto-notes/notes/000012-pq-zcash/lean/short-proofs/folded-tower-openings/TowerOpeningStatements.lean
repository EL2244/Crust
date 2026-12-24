import FoldTower.TowerGrinding
import FoldTower.ClosedCountingBound
import FoldTower.ParameterTableFigures
import PolyMultipliers.ClosedInstances
import PolyMultipliers.WiderForms
/-!
# Opening tests of folded Reed-Solomon towers: the statements

`R = r + 1`, `l - 1 = r + ν`, `q = Fintype.card F`. Errors are the labels of the coins.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests.TowerResults
open PolyMultLevels
variable {B F V : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [AddCommGroup V] [Module F V]
  (c : Code B F) {h r τ a j : ℕ} {lag : Bool}

/-! ## Setting -/

/-- Folding all variables evaluates the multilinear polynomial, in either basis. -/
theorem value_formula (y : Fin h → F) (f : Tab h V) :
    foldAll lag y f = ∑ b, (∏ i, if b i then y i else if lag then 1 - y i else 1) • f b := foldAll_eq lag y f

/-- The usual cells exist if `k ≤ 2^ν` and give the multilinear extension. -/
theorem cells_standard {k ν : ℕ} (hk : k ≤ 2 ^ ν) : ∃ idx : Fin k → Fin ν → Bool,
    Function.Injective (cellsOf (F := F) idx) ∧ ∀ (z : Fin ν → F) g,
      foldAll true z (cellsOf (F := F) idx g) = ∑ I, g I * ∏ i, if idx I i then z i else 1 - z i :=
  let ⟨idx, hi⟩ := idx_exists hk; ⟨idx, cellsOf_inj hi, cellsOf_ext idx⟩

theorem one_line_through {y y' : F} (hy : y ≠ y') (g g' : Tab h V) :
    ∃! l, fold lag y l = g ∧ fold lag y' l = g' :=
  existsUnique_of_exists_of_unique (line_exists hy g g') fun _ _ e e' =>
    line_unique hy (e.1.trans e'.1.symm) (e.2.trans e'.2.symm)

theorem lists (hJ : c.n * (c.k - 1) < a ^ 2) (hk : c.k ≤ a) (U : c.Oracle h) (L : Finset (Tab h c.Row))
    (hL : ∀ f ∈ L, a ≤ #(c.fit f U)) : #L ≤ JJ c.n c.k a := c.lists hJ hk U L hL

theorem formats {U : c.Oracle h} {f : Tab h c.Row} (W : Submodule B (Tab h F)) (hU : ∀ x, U x ∈ W)
    (hf : c.k ≤ #(c.fit f U)) : c.InFormat W f := c.format W hU hf

theorem points_strata {X : Type} [Fintype X] {t : ℕ} (σ : Strata X t) : Spread σ.pts := strata σ

theorem points_uniform {X : Type} [Fintype X] (t : ℕ) : Spread (id : (Fin t → X) → _) := spread_uniform t

theorem merge_independent {I : Type} [Fintype I] : Merge (id : (I → F) → I → F) 1 := merge_uniform

theorem merge_by_powers {I : Type} [Fintype I] {d : I → ℕ} (hd : d.Injective) (h0 : ∀ i, 0 < d i) {m : ℕ}
    (hm : ∀ i, d i ≤ m) : Merge (fun (γ : F) i => γ ^ d i) m := merge_powers hd h0 hm

theorem decoder_exists : ∃ dec, c.Decodes dec := c.decoder_exists

/-- Sumcheck rounds are sound for tables, at `2/q` a round. -/
theorem rounds_sound (s : Fin τ → F) (n : ℕ) {w : Dual F (Tab (h + 1) V)} {cl : F} {f : Tab (h + 1) V}
    (hf : w f ≠ cl) : (Inner.round lag (2 / Fintype.card F) s w cl
      (Inner.rounds lag (2 / Fintype.card F) n h)).Sound lag f :=
  Inner.round_sound (Inner.rounds_sound h) hf

/-! ## Lines, chains, towers -/

theorem fold_fit_card (ha : a ≤ c.n) (l : Tab (h + 1) c.Row) (U : c.Oracle (h + 1)) :
    #{y | a ≤ #(c.fit (fold c.lag y l) (c.foldO y U)) ∧
      j < #(c.fit (fold c.lag y l) (c.foldO y U) \ c.fit l U)} ≤ cc c.n a j :=
  c.one_line ha l U _ fun _ hy => (mem_filter.1 hy).2

/-- Inside any `Π`: `L`, `E` are the lines and coins chosen at the first fold, `N` bounds
`D + λ c`, only folds have bad sets (`times 0`), and `η` is what the premise costs. -/
theorem fold_budget (hk : c.k + (r + 2) * j ≤ a) (ha : a ≤ c.n) {P : ℕ → ℕ → Prop} {N : ℕ} {η : ℝ≥0}
    (hP : ∀ lam D, P lam D → D + lam * cc c.n a j ≤ N) {W : Submodule B (Tab (r + 1) F)}
    {U : c.Oracle (r + 1)} (hU : ∀ x, U x ∈ W) {z : c.Pts τ (r + 1)} (hA : c.AllLined a P η U z)
    {v s : Fin τ → F} {L : Finset (Tab (r + 1) c.Row)} {E : Finset F} (hN : #E + #L * cc c.n a j ≤ N)
    (hL : ∀ y ∉ E, ∀ g, c.Survivor a U z v s y g → ∃ l ∈ L, g = fold c.lag y l)
    {π : Inner F c.Row τ (r + 1)} (hπ : π.First s) :
    let Λ := {l ∈ L | a - j ≤ #(c.fit l U)}
    (∀ f ∈ Λ, c.InFormat W f) ∧
    ((π.times 0).run (N / Fintype.card F + η) (fun p => (z p).1) v).RBR fun o => ∀ g,
      let S := c.fitRow g fun x => foldAll c.lag o.y (U x)
      (∀ p, c.ext (z p).2 g = o.vals p) → a + r * j ≤ #S →
      ∃ f ∈ Λ, g = foldAll c.lag o.y f ∧ #(S \ c.fit f U) ≤ (r + 1) * j ∧
        ∀ dec, c.Decodes dec → (fun b => dec (fun x => U x b) S) = f :=
  ⟨fun _ hf => c.format W hU (le_trans (by simp only [add_mul] at hk; omega) (mem_filter.1 hf).2),
    (c.chain_given hk ha hP le_rfl hA hN hL hπ).mono fun _ ho g hv => ho g hv _ rfl⟩

/-- Any number of levels, any mix of ways, any `Π`, formats, bases, samples, points and
merging coins that meet `OK`. First doomed prefixes, then bad sets; `Λ` reads the first step only. -/
theorem tower_rbr_sound {lv : Level B F} (h : lv.OK) : ∃ Λ : lv.Commit → Finset lv.Table,
    (∀ cm, #(Λ cm) ≤ lv.L ∧ ∀ f ∈ Λ cm, lv.InFormat lv.W f ∧ lv.a - lv.j ≤ #(lv.fit f fun x => cm.U x)) ∧
    ∀ (T : Tower lv) (St : Type) (π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1))
      (Wit : lv.Commit × St → lv.Table → Prop), T.OK → (∀ cm st, (π cm st).First cm.s) →
      (∀ cm st f, lv.InFormat lv.W f → ¬ Wit (cm, st) f → (π cm st).Sound lv.lag f) →
      let tower := lv.proto (fun cm st => (π cm st).times lv.L) T.after
      tower.Doomed Wit ∧ tower.Knowledge fun hd f => Wit hd f ∧ f ∈ Λ hd.1 :=
  let ⟨Λ, h1, h2⟩ := main h
  ⟨Λ, h1, fun T St π Wit a b d => ⟨doomed_mono (fun _ _ e => e.1) (h2 T St π Wit a b d),
    (h2 T St π Wit a b d).knowledge⟩⟩

/-- Honest tables pass: the prover commits to the columns of f. -/
theorem tower_rbr_complete {lv : Level B F} {T : Tower lv} (hT : T.Fits) {St : Type}
    {π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1)} {f : lv.Table} (hf : lv.InFormat lv.W f)
    (st : St) (hπ : ∀ cm : lv.Commit, (∀ x, cm.U x = lv.col f x) → lv.Has (lv.z cm.ξ) cm.v f →
      (cm.s = fun p => lv.val (lv.rest (lv.z cm.ξ) p) (slope lv.lag f)) →
      lv.Honest (π cm st) (lv.z cm.ξ) f) :
    (lv.proto (fun cm st => (π cm st).times lv.L) T.after).Complete fun o =>
      o.st.2 = st ∧ o.accept ∧ ∀ x, o.st.1.U x = lv.col f x := by
  refine ⟨fun x => ⟨lv.col f x, lv.col_mem hf x⟩, fun ξ => ⟨(fun p => lv.val (lv.z ξ p) f,
    fun p => lv.val (lv.rest (lv.z ξ) p) (slope lv.lag f), st), (Proto.complete_bind _ _).2 ?_⟩⟩
  refine (lv.run_honest _ (lv.z ξ) _ f (lv.honest_times _ _ _ (hπ ⟨_, ξ, _, _⟩ (fun _ => rfl) (fun _ => rfl) rfl))
    fun _ => rfl).mono fun o ho => (Proto.complete_bind _ _).2
      ((T.after_complete hT _ _ ⟨ho.2.1, ho.2.2, fun x => lv.ev_foldAll _ _ x⟩).mono
        fun o' ho' => ⟨rfl, ⟨ho.1, ho'⟩, fun _ => rfl⟩)

/-- Erasures, and likewise cosets, reading rules and larger labels. -/
theorem stricter_verifier {St Wit : Type} {Rel : St → Wit → Prop} {π π' : Proto (Outcome St Wit)}
    (h : Refines π π') (h' : π'.Doomed Rel) : π.Doomed Rel := h.doomed h'

/-! ## Three ways -/

theorem samples_line_folds {Ξ : Type} [Fintype Ξ] {κ : ℝ≥0} {D : ℕ} (z : Ξ → c.Pts τ (r + 1)) (hκ : c.Kills z κ)
    (hJ : c.n * (c.k - 1) < a ^ 2) (hk : c.k ≤ a) (hD : 1 ≤ D) (U : c.Oracle (r + 1)) :
    let η := eta (Fintype.card F) (JJ c.n c.k a) D (r + 1) κ
    Pr (fun ξ => ¬ c.AllLined a (fun lam D' => lam = 1 ∧ D' = D) η U (z ξ)) ≤ η :=
  c.samples_line_folds z hκ hJ hk hD U

theorem lined_by_values_uniform : c.Kills (id : c.Pts τ (r + 1) → _) (((r + c.ν : ℕ) / Fintype.card F) ^ τ) :=
  c.kills_uniform

theorem lined_by_values_coded (i₁ i₂ : Fin c.ν) {x : Fin τ → F} (hx : x.Injective) :
    c.Kills (c.coded i₁ i₂ x : c.Pts τ (r + 1) → _) (((r + c.ν : ℕ) / Fintype.card F) ^ (τ - 3)) :=
  c.kills_coded i₁ i₂ hx

theorem unique_decoding_line (h2 : c.n + c.k ≤ 2 * a) (ha : a ≤ c.n) (U : c.Oracle (h + 1))
    (hY : GG c.n c.k a < #{y | ∃ g, a ≤ #(c.fit g (c.foldO y U))}) :
    ∃ l, ∀ y g, a ≤ #(c.fit g (c.foldO y U)) → g = fold c.lag y l :=
  c.unique_decoding_line h2 ha U hY fun _ hy => (mem_filter.1 hy).2

theorem unique_decoding_lined (h2 : c.n + c.k ≤ 2 * a) (ha : a ≤ c.n) (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)) :
    c.Lined a 0 (GG c.n c.k a) U z ∨ c.Lined a 1 0 U z := c.unique_decoding_lined h2 ha U z

/-- Under `Star` and `k ≤ a`, the oracle `U` at `z` is `Lined` with the count `N0`. -/
theorem johnson_count {ω d₁ d₂ : ℕ} (hs : Star c.n c.k a ω d₁ d₂) (hk : c.k ≤ a) (U : c.Oracle (h + 1))
    (z : c.Pts τ (h + 1)) : c.Lined a d₁ (N0 c.n c.k a d₁ d₂) U z := c.johnson_count hs hk U z

theorem johnson_count_floor {n k : ℕ} (d₁ d₂ : ℕ) (h1 : 1 ≤ k) (hk : k ≤ a) (ha : a ≤ n) : (N0 n k a d₁ d₂ : ℝ) ≤
    2 * d₁ * d₂ + d₁ * (1 + 4 * (k - 1) * d₂) * ((n - (k - 1)) / (a - (k - 1))) := N0_le d₁ d₂ h1 hk ha

theorem johnson_count_closed {n k ω : ℕ} (k2 : 2 ≤ k) (kn : k ≤ n) (w1 : 1 ≤ ω)
    (ha : (1 + 1 / (2 * ω)) * √(n * (k - 1)) ≤ a) {χ : ℝ} (hχ : χ = (ω + 1 / 2) * √(n / (k - 1))) :
    χ ≤ ω * a / (k - 1) ∧ Star n k a ω (⌈χ⌉₊ - 1) ⌈χ ^ 2 / 3⌉₊ := closed_form k2 kn w1 ha hχ

/-! ## Last level, oracle proof, hashing -/

/-- Masks: in the Lagrange basis equal rows fold to `P`. -/
theorem mask_fold (y : Fin (r + 1) → F) {f : Tab (r + 1) V} {P : V}
    (h : ∀ b : Fin (r + 1) → Bool, b (Fin.last r) = true → f b = P) : foldAll true y f =
    (1 - y (Fin.last r)) • foldAll true (Fin.init y) (fun b => f (Fin.snoc b false)) + y (Fin.last r) • P :=
  masked_fold y h

/-- Masks: claim and residuals are merged, then quadratic rounds follow (there `h = 1`, `m = 3`). -/
theorem mask_merge {Γ I : Type} [Fintype Γ] [Fintype I] {m n : ℕ} {cf : Γ → I → F} (hM : Merge cf m)
    (w₀ : Dual F (Tab h V)) (v₀ : F) (w : I → Dual F (Tab h V)) (v : I → F) {f : Tab h V}
    (hf : ¬ (w₀ f = v₀ ∧ ∀ i, w i f = v i)) :
    (Inner.coin (m / Fintype.card F) Γ fun γ => Inner.rounds (τ := τ) lag (2 / Fintype.card F) n h
      (w₀ + ∑ i, cf γ i • w i) (v₀ + ∑ i, cf γ i * v i)).Sound lag f := merged_round hM w₀ v₀ w v hf

/-- A last-level proof in dual form in place of the clear row: its array is read as the
row, and `Π⁺` is its inner protocol. `h₁` is the soundness hypothesis on that proof. -/
theorem last_level {B₀ B' K I W Ch : Type} [Field B₀] [Field B'] [Field K] [Algebra B₀ B'] [Algebra B₀ F]
    [Algebra B' K] [FiniteDimensional B₀ B'] [FiniteDimensional B₀ F] [Fintype I] [Fintype W] [Fintype Ch]
    {Dom : Finset B'} {μ H s t N N' As : ℕ} (σ : Split B₀ B' I μ) {τ : B' →ₗ[B₀] B₀} {bs : I → B'[X]}
    (hb : σ.IsDual τ bs) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) (A : Solver (μ * H) r Dom W Unit)
    (pr : Projection B₀ H) (hH : 0 < H) {Off : Set (Fin s → Unit → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {ε₁ : ℝ≥0} (h₁ : FirstRound Off z N' As (CommonDenom (μ * H) r) ε₁)
    {str : Fin t → Finset Dom} (hd : Pairwise fun q q' => Disjoint (str q) (str q'))
    {lv : Level B F} (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m)
    (idx : (W × Unit) × I → Fin N → Bool) (read : Table B₀ ((W × Unit) × I) H → lv.Row)
    {wt : lv.Side → Dual F (Tab N F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)) :
    let k₂ := μ * H + finrank B₀ F * μ - 1
    let Th : ℕ := max As (k₂ + r) - 1
    let test := fun p : lv.Hand => (p.points 1 M 0 0 fun w cl =>
      Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0 ![] ![]
    (Tower.other fun p => (compile Off ε₁ z N'
      (fun _ (_ : Unit) => second (test p) (fun o => {h | o.w h = o.cl}) H
        ((H + finrank B₀ B' * r - 1 : ℕ) / #Z) Z k₂ (fun _ ζ g => aeval ζ (σ.lam τ g)) fun o =>
        σ.multiplier bs fun i => ∏ u, if idx i u then o.y u else if lag then 1 - o.y u else 1)
      ((Th / t) ^ t / ∏ q, (#(str q) : ℝ≥0)) (stratified str)
      fun U S => some fun i : (W × Unit) × I => pr.pr (σ.cmpRat (A.fracs U S i.1) i.2)).bind fun o =>
        .done ⟨(), o.accept, o.extracted.map read⟩).OK :=
  fun p => doomed_map _ _ _ (fun _ e => e) (fun _ _ e => e) (compile_doomed.1 (dual_projected σ hb hZ A pr
    hH h₁ (fun _ => last_tables hs hM lag idx read hE p) (lastRound_strata' hd _)))

/-- Such weights exist for every linear reading. -/
theorem last_level_weights {B₀ J : Type} [Field B₀] [Algebra B₀ F] [Fintype J] {H N : ℕ} {lv : Level B F}
    {idx : J → Fin N → Bool} (hi : idx.Injective) (read : Table B₀ J H →ₗ[B₀] lv.Row) :
    ∃ wt : lv.Side → Dual F (Tab N F[X]), ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f) :=
  last_weights hi read

/-- `Π⁺` is sound for fixed arrays, so every form of the last-level proof applies. -/
theorem last_level_tables {B₀ J : Type} [Field B₀] [Algebra B₀ F] [Fintype J] {H N : ℕ} {lv : Level B F}
    (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m) (lag : Bool)
    (idx : J → Fin N → Bool) (read : Table B₀ J H → lv.Row) {wt : lv.Side → Dual F (Tab N F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)) (p : lv.Hand) :
    S1 (fun f => p.Valid (read f))
      ((p.points 1 M 0 0 fun w cl => Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0
        ![] ![]) (fun o j => ∏ i, if idx j i then o.y i else if lag then 1 - o.y i else 1)
      fun o => {h | o.w h = o.cl} :=
  last_tables hs hM lag idx read hE p

/-- The direct form of the last-level proof, for `last_level_any`. -/
theorem last_level_direct {B' K W Ch Q : Type} [Field B'] [Field K] [Algebra B' F] [Algebra B' K]
    [Fintype W] [Fintype Ch] [Fintype Q] {Dom : Finset B'} {k s N N' As : ℕ} (hk : 0 < k)
    (A : Solver k r Dom W Unit) (pr : Projection B' k) {Off : Set (Fin s → Unit → Dom → K)}
    {z : Ch → Fin s → W → K[X]} {ε₁ εq : ℝ≥0} (h₁ : FirstRound Off z N' As (CommonDenom k r) ε₁)
    {pts : Q → Set Dom} (hq : LastRound pts (max (As - 1) (k + r - 1)) εq)
    {lv : Level B F} (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m)
    (idx : W × Unit → Fin N → Bool) (read : Table B' (W × Unit) k → lv.Row)
    {wt : lv.Side → Dual F (Tab N F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)) (p : lv.Hand) :
    (compile Off ε₁ z N' (fun _ (_ : Unit) => direct ((p.points 1 M 0 0 fun w cl =>
        Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0 ![] ![])
      (fun o i => ∏ u, if idx i u then o.y u else if lag then 1 - o.y u else 1)
      (fun o => {h | o.w h = o.cl}) k) εq pts
      fun U S => some fun i => pr.pr (A.fracs U S i)).Knowledge fun _ f => p.Valid (read f) :=
  compile_knowledge' A h₁ (fun _ _ => direct_projected hk le_rfl pr (last_tables hs hM lag idx read hE p)) hq

/-- The dual form, with any points. -/
theorem last_level_dual {B₀ B' K I W Ch Q : Type} [Fintype Q]
    [Field B₀] [Field B'] [Field K] [Algebra B₀ B'] [Algebra B₀ F]
    [Algebra B' K] [FiniteDimensional B₀ B'] [FiniteDimensional B₀ F] [Fintype I] [Fintype W] [Fintype Ch]
    {Dom : Finset B'} {μ H s N N' As : ℕ} (σ : Split B₀ B' I μ) {τ : B' →ₗ[B₀] B₀} {bs : I → B'[X]}
    (hb : σ.IsDual τ bs) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) (A : Solver (μ * H) r Dom W Unit)
    (pr : Projection B₀ H) (hH : 0 < H) {Off : Set (Fin s → Unit → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {ε₁ εq : ℝ≥0} (h₁ : FirstRound Off z N' As (CommonDenom (μ * H) r) ε₁)
    {pts : Q → Set Dom} (hq : LastRound pts (max As (μ * H + finrank B₀ F * μ - 1 + r) - 1) εq)
    {lv : Level B F} (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m)
    (idx : (W × Unit) × I → Fin N → Bool) (read : Table B₀ ((W × Unit) × I) H → lv.Row)
    {wt : lv.Side → Dual F (Tab N F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)) (p : lv.Hand) :
    (compile Off ε₁ z N' (fun _ (_ : Unit) => second ((p.points 1 M 0 0 fun w cl =>
        Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0 ![] ![])
      (fun o => {h | o.w h = o.cl}) H ((H + finrank B₀ B' * r - 1 : ℕ) / #Z) Z
      (μ * H + finrank B₀ F * μ - 1) (fun _ ζ g => aeval ζ (σ.lam τ g)) fun o =>
        σ.multiplier bs fun i => ∏ u, if idx i u then o.y u else if lag then 1 - o.y u else 1) εq pts
      fun U S => some fun i : (W × Unit) × I => pr.pr (σ.cmpRat (A.fracs U S i.1) i.2)).Knowledge
      fun _ f => p.Valid (read f) :=
  dual_projected σ hb hZ A pr hH h₁ (fun _ => last_tables hs hM lag idx read hE p) hq

/-- Any compiled last-level proof that begins its inner protocol with the points ends a tower, in the
interactive and in the oracle form. -/
theorem last_level_any {B' K L W M' Ch Q Wit Pos Col : Type} [Inhabited Col] [Field B'] [Field K] [Field L] [Algebra B' K]
    [Algebra B' L] [Fintype W] [Fintype M'] [Fintype Ch] [Fintype Q]
    {Dom : Finset B'} {s N N' : ℕ} {Off : Set (Fin s → M' → Dom → K)} {ε₁ εq : ℝ≥0}
    {z : Ch → Fin s → W → K[X]} {pts : Q → List Dom} {ex : (W → M' → Dom → B') → Finset Dom → Option Wit}
    {lv : Level B F} {M : Merger F (lv.Eqs 0)} {R : lv.Side → F → Inner F V 0 N}
    {rest : Ch → Out F V 0 N → Proto (Final (W × M') L)} (read : Wit → lv.Row)
    (h : ∀ p : lv.Hand, (compile Off ε₁ z N' (fun χ (_ : Unit) => ((p.points 1 M 0 0 R).run 0 ![] ![]).bind
      (rest χ)) εq (fun q => {x | x ∈ pts q}) ex).Knowledge fun _ f => p.Valid (read f))
    (pos : Dom → Pos) (off : Col → Fin s → M' → K) (row : Col → W → M' → B')
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) :
    (Tower.other fun p => (compile Off ε₁ z N' (fun χ (_ : Unit) => ((p.points 1 M 0 0 R).run 0 ![] ![]).bind
      (rest χ)) εq (fun q => {x | x ∈ pts q}) ex).bind fun o =>
        .done ⟨(), o.accept, o.extracted.map read⟩).OK ∧
    Ending.Knows (lv := lv) fun ρ j y p => (Iop.last (j + 1) pos off row ε₁ z N' (fun χ (_ : Unit) =>
      (ρ.points j y p 1 M 0 0 fun w cl => (R w cl).run 0 ![] ![]).bind fun o => .lift (rest χ o))
      εq pts).bind fun o => .done (o.2, fun Us =>
        let st := o.1.state z off row (Us[j + 1]?.getD default ∘ pos)
        (ex st.U st.S).map read) :=
  ⟨fun p => doomed_map _ _ _ (fun _ e => e) (fun _ _ e => e) (compile_doomed.1 (h p)),
    last_iop read h pos off row hOff⟩

/-- The two fit together. -/
example {B' K W Ch Q Pos Col : Type} [Inhabited Col] [Field B'] [Field K] [Algebra B' F] [Algebra B' K]
    [Fintype W] [Fintype Ch] [Fintype Q] {Dom : Finset B'} {k s N N' As : ℕ} (hk : 0 < k)
    (A : Solver k r Dom W Unit) (pr : Projection B' k)
    {z : Ch → Fin s → W → K[X]} {ε₁ εq : ℝ≥0}
    (h₁ : FirstRound (Dom := Dom) (M := Unit) Set.univ z N' As (CommonDenom k r) ε₁)
    {pts : Q → List Dom} (hq : LastRound (fun q => {x | x ∈ pts q}) (max (As - 1) (k + r - 1)) εq)
    {lv : Level B F} (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m)
    (idx : W × Unit → Fin N → Bool) (read : Table B' (W × Unit) k → lv.Row)
    {wt : lv.Side → Dual F (Tab N F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f))
    (pos : Dom → Pos) (off : Col → _) row :=
  last_level_any read (last_level_direct (lag := true) hk A pr h₁ hq hs hM idx read hE) pos off row
    fun _ => trivial

section Oracle
variable {Pos Col Pre St : Type} [Inhabited Col] {lv : Level B F} (h₀ : lv.OK) {T : Tower lv} (hT : T.OK)
  {π : Pre → lv.Ξ → (Fin lv.τ → F) × (Fin lv.τ → F) × St → Inner F lv.Row lv.τ (lv.r + 1)}
  {Wit : Pre → lv.Commit × St → lv.Table → Prop} (hF : ∀ u ξ m, (π u ξ m).First m.2.1)
  (hS : ∀ u cm st f, lv.InFormat lv.W f → ¬ Wit u (cm, st) f → (π u cm.ξ (cm.v, cm.s, st)).Sound lv.lag f)
  (ρ : Pre → Read lv Pos Col) (rs : Pre → T.Reads Pos Col)
include h₀ hT hF hS

/-- The tower as an oracle proof, with bad sets. A first message u fixes places and parsing, and the extracted
table lies in a list that reads the first step only. -/
theorem tower_rbr_oracle : ∃ Λ, lv.IsList Λ ∧
    ((towerIop π ρ rs).toProto []).RBR (Extracts (fun u hd f => Wit u hd f ∧ f ∈ Λ hd.1) ρ) := by
  obtain ⟨Λ, l1, l2⟩ := Level.level_iop (Pos := Pos) (Col := Col) h₀
  refine ⟨Λ, l1, fun u => iop_compose ?_⟩
  exact (l2 St (fun cm st => (π u cm.ξ (cm.v, cm.s, st)).times lv.L) (Wit u) (ρ u) [] _ _
    (fun cm st => Inner.first_times _ (hF u cm.ξ (cm.v, cm.s, st))) (fun cm st => Inner.joint_times _ _
      ((card_filter_le _ _).trans (l1 cm).1) fun f hf =>
        hS u cm st f ((l1 cm).2 f (mem_filter.1 hf).1).1 (mem_filter.1 hf).2)
    (fun U ξ m => iop_lift _ _) (T.iop_rbr h₀.2.2.2.1 hT (rs u) (ρ u) [])).mono fun o ho acc => ho.2 acc

/-- The same for the verifier that rejects erased columns, however they are parsed. -/
theorem tower_rbr_erasures (erased : Col → Prop) : ∃ Λ, lv.IsList Λ ∧
    ((strict erased (towerIop π ρ rs)).toProto []).RBR
      fun o => ∀ o' ∈ o.1, Extracts (fun u hd f => Wit u hd f ∧ f ∈ Λ hd.1) ρ (o', o.2) :=
  (tower_rbr_oracle h₀ hT hF hS ρ rs).imp fun _ h => ⟨h.1, strict_rbr erased _ _ h.2⟩

/-- Joined to the hashing bound (plain format, one root a round); Ground says that the labels, after grinding, are at most ε. -/
theorem tower_rbr_hashed : ∃ Λ, lv.IsList Λ ∧ ∀ {Str Lab Ext : Type} [Fintype Lab] [Fintype Ext] {ε : ℝ}, 0 ≤ ε →
    ∀ fmt : (towerIop π ρ rs).Format Str (Lab × Ext), (towerIop π ρ rs).Ground ε fmt →
    ∀ (path : Pos → List Bool) {Inp : Type} [Fintype Inp] (tag : Inp → Query Col Lab (ℕ × Str)) {n : ℕ}
      {adv : Prog Inp (Lab × Ext)}, adv.Bound n →
    Pr (fun H : Inp → Lab × Ext =>
      let log := adv.run tag H []
      let opens := fun root x c => Path log 0 root (path x) c
      ∃ i l p s o, Iop.Chain opens log ⟨towerIop π ρ rs, fmt, []⟩ i l p ∧
        Iop.Ends opens s p.2.2 o p.1 p.2.1 ∧
        ¬ Extracts (fun u hd f => Wit u hd f ∧ f ∈ Λ hd.1) ρ (o, p.2.2.map (descent log path))) ≤
      n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab) :=
  (tower_rbr_oracle h₀ hT hF hS ρ rs).imp fun _ h =>
    ⟨h.1, fun hε fmt hg path _ _ tag _ _ hn => Iop.trees_sound hε h.2 fmt hg path tag hn⟩

omit h₀ hT hF hS in
/-- The oracle proof is complete. -/
theorem tower_rbr_oracle_complete (hT : T.Fits) (u : Pre) (hρ : (ρ u).Onto) (hrs : T.Onto (rs u))
    {f : lv.Table} (hf : lv.InFormat lv.W f) (st : St) (hπ : ∀ ξ, lv.Honest (π u ξ (fun p => lv.val (lv.z ξ p) f,
      fun p => lv.val (lv.rest (lv.z ξ) p) (slope lv.lag f), st)) (lv.z ξ) f) :
    ((towerIop π ρ rs).toProto []).Complete fun o => o.1.2.1.2.2.2 = st ∧ o.1.2.2.1 :=
  ⟨u, iop_complete (Read.level_complete (Us := []) hρ
    (π := fun cm st => (π u cm.ξ (cm.v, cm.s, st)).times lv.L) hf st
    (fun cm _ a b => lv.honest_times _ _ _ (by rw [b, ← funext a]; exact hπ _)) (fun _ _ _ => iop_lift _ _)
    (T.iop_passes hT _ hrs _ []))⟩
end Oracle

/-! ## The parameter rows -/

theorem tower_levels_hold : rows.length = 31 ∧ ∀ x ∈ rows, x.Holds := rows_hold
theorem leaf_levels_hold : leaves.length = 2 ∧ ∀ x ∈ leaves, x.Holds := leaves_hold
theorem history_inner : Bits (33 * (2 ^ 31 / 2 ^ 192)) 0 15590 := FoldTowerTests.history_inner
theorem ratio : (rows.filter fun x => x.wn matches .values ..).length = 27 ∧
    ∀ x ∈ rows.filter fun x => x.wn matches .values .., 10000 * x.A ^ 2 < 11881 * (x.k * x.n) := rows_ratio
theorem levels_by_count : rowsCount.length = 27 ∧ ∀ x ∈ rowsCount, x.Holds := rowsCount_hold
theorem history_tuned : rowsTuned.length = 3 ∧ (∀ x ∈ rowsTuned, x.Holds) ∧
    Bits (575 * (2 ^ 31 / 2 ^ 192)) 0 14370 := rowsTuned_hold
theorem merge_sizes : rowsMerge.length = 2 ∧ ∀ x ∈ rowsMerge, x.Holds := rowsMerge_hold
theorem levels_tight : ∀ x ∈ rows, ¬ Bits (ptsErr x.q x.n x.A x.t x.Lp x.m) x.gp (x.bp + 1) := rows_tight
theorem one_query_fewer : ∀ i : Fin 28, ∀ x ∈ rows[i.1]?,
    (Bits (ptsErr x.q x.n x.A (x.t - 1) x.Lp x.m) x.gp 13200 ↔ i.1 ∈ [0, 10, 18, 23, 27]) := rows_fewer
theorem example_level : cc (2 ^ 21) 304852 284 = 6289 ∧ 304852 + (4 - 1) * 284 = 305704 ∧
    2 ^ 128 * eta (2 ^ 128) (JJ (2 ^ 21) 44288 304852) 776 4 (((19 : ℕ) / (2 ^ 128 : ℕ)) ^ 7) < 1123 ∧
    776 + 6289 + 2 + 1123 < 2 ^ 13 ∧ Bits ((305703 / 2 ^ 21) ^ 40) 0 11112 := example_figures
theorem value_bytes : ∀ x ∈ rows, match x.wn with
    | .values _ τ' => if x.R = 8 then 16 * (τ' + 3) * (x.R + 1) = 2016 else 16 * τ' * (x.R + 1) ∈ [384, 560]
    | _ => True := rows_bytes

theorem bits_target {x : ℝ≥0} {g N b : ℕ} (h : Bits x g N) (hb : 100 * b ≤ N) : x / 2 ^ g ≤ 1 / 2 ^ b :=
  h.target hb

theorem row_ok {x : Row} {lv : Level B F} (h : x.Holds) (hm : x.Matches lv) (hq : Spread lv.pts)
    (hd : lv.Decodes lv.dec) (hz : match x.wn with
      | .values _ τ' => lv.Kills lv.z (((lv.r + lv.ν : ℕ) / Fintype.card F) ^ τ')
      | _ => lv.τ = 0) : lv.OK := Row.level_ok h hm hq hd hz

/-- Its labels have the listed bits. -/
theorem row_bits {x : Row} {lv : Level B F} (h : x.Holds) (hm : x.Matches lv) :
    Bits lv.η x.gf x.bs ∧ Bits (lv.L * (x.roots / Fintype.card F) + lv.ε) x.gf x.bf ∧
    Bits (zetaErr (Fintype.card F) lv.k x.Lp) 0 x.bz ∧
    Bits (ptsErr (Fintype.card F) lv.n lv.A lv.t x.Lp x.m) x.gp x.bp ∧
    Bits (2 / Fintype.card F) x.gl (100 * x.target) ∧
    lv.L = match x.wn with | .count .. => x.J | _ => 1 := Row.level_bits h hm

/-- A tower with the numbers of rows, ground as listed, meets the grinding hypothesis of `tower_rbr_hashed` at `ε = 2^-b`. -/
theorem rows_ground {Pos Col Pre St Str Ans : Type} [Inhabited Col] [Fintype Ans] {lv : Level B F}
    {T : Tower lv} {g : ℝ≥0 → ℕ} {b : ℕ} {x : Row} {xs : List Row} (m : x.Matches lv) (hT : T.Matches x xs)
    (hs : ∀ y ∈ x :: xs, y.Holds ∧ y.Ground g ∧ b ≤ y.target) (h2 : ∀ y ∈ xs, y.roots = 2)
    {π : Pre → lv.Ξ → (Fin lv.τ → F) × (Fin lv.τ → F) × St → Inner F lv.Row lv.τ (lv.r + 1)}
    (hπ : ∀ u ξ m, (π u ξ m).Labels (x.roots / Fintype.card F)
      fun e => lv.L * e / 2 ^ g (lv.L * e) ≤ 1 / 2 ^ b)
    {ρ : Pre → Read lv Pos Col} {rs : Pre → T.Reads Pos Col} {fmt : (towerIop π ρ rs).Format Str Ans}
    (hd : Grinds g _ fmt) : (towerIop π ρ rs).Ground (1 / 2 ^ b) fmt := tower_ground m hT hs h2 hπ hd

/-! ## Non-vacuity -/

theorem chains_cover : chains.length = 9 ∧ chains.flatMap Chain.rows = rows := FoldTowerTests.chains_cover

/-- Towers with the numbers of the nine chains, and one that mixes two ways, exist and meet all
hypotheses; total error at most `2^-100` without grinding. -/
theorem chains_closed : ∀ c ∈ mixed :: chains, ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F)
    (_ : Fintype F), Nat.card B = 2 ^ 32 ∧ c.Realised B F := FoldTowerTests.chains_closed
end FoldTowerTests.TowerResults
