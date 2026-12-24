import Join.SealClosing
/-! Completeness of the seal and of its closing, with columns of bounded length. -/
open Finset Module Classical Polynomial
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger Seal BlockRowFolds PolyMultLevels PolyMultLevels.Iop
def Thin {Bk : Type} (n : ℕ) (Us : List (ℕ → List Bk)) : Prop := ∀ U ∈ Us, ∀ q, (U q).length ≤ n
theorem Thin.add {Bk : Type} {n} {Us : List (ℕ → List Bk)} (h : Thin n Us) {U} (u : ∀ q, U q ≠ [] ∧ (U q).length ≤ n) : Thin n (Us ++ [U]) :=
  List.forall_mem_append.2 ⟨h, List.forall_mem_singleton.2 fun q => (u q).2⟩
section
variable {K B Bk : Type} [Field K] [Fintype K] [Field B] [Fintype B] [Algebra B K] (n : ℕ)
/-- Shuts, on columns of at most n blocks. -/
def Shuts' {Y : Type} (ι : IStage ℕ (List Bk) K Y) (Hon : (Y → K) → Prop) : Prop := ∀ Us cl φ, Hon φ → Thin n Us →
  (∀ U, Closes ⊤ (fun c Us' => Us' = Us ++ [U] ∧ c.1 ∧ c.2.1 φ = c.2.2) cl (Us ++ [U]) false) →
  Closes ⊤ (fun o Us' => o.1 ∧ Thin n Us') (ι Us.length cl) Us false
def Writes' {C : Type} (pos : B → ℕ) (rd : List Bk → C) (p : C → Prop) : Prop := (∀ x, pos x < 2 ^ 32) ∧
  ∀ U0 : B → C, (∀ x, p (U0 x)) → ∃ U : ℕ → List Bk, (∀ q, U q ≠ [] ∧ (U q).length ≤ n) ∧ ∀ x, rd (U (pos x)) = U0 x
variable {n}
theorem shuts_last' (L : Last B K) (h2 : 2 ≤ L.c) (he : ∀ j g, L.ent j g = g.coeff j) (D As m ε₁ εζ εγ εq) {Q : Type} [Fintype Q]
    [Nonempty Q] {t} (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ D) {pos} {rd : List Bk → _} (w : Writes' n pos rd fun _ => True) :
    Shuts' n (ilast L D As m ε₁ εζ εγ εq pts pos rd) fun φ => ∀ y : L.Words, y.1.1 ∉ Set.range L.idx → φ y = 0 := by
  intro Us cl φ hon bd h
  have : Finite (Dual K (L.Words → K)) := Module.finite_of_finite K
  have := Fintype.ofFinite {c : Prop × Dual K (L.Words → K) × K // c.1 ∧ c.2.1 φ = c.2.2}
  have z := L.ne.to_subtype
  obtain ⟨⟨D', U0⟩, k⟩ := StageTowerChecks.last_comp L h2 he D As m ε₁ εζ εγ εq pts hp
    (.coin 0 {c : Prop × Dual K (L.Words → K) × K // c.1 ∧ c.2.1 φ = c.2.2} fun c => .done c.1) φ hon fun c => c.2
  obtain ⟨U, ne, e⟩ := w.2 U0 fun _ => trivial
  refine ⟨rfl, U, fun q => (ne q).1, ⟨⟨fun _ => (z.some, 0)⟩, le_top⟩, fun s => (k s).imp fun v k => Closes.bind (fun c _ x => ?_) _ (h U)⟩
  rw [x.1]
  refine wins_lift (live_cube _ _ _) ((Proto.complete_bind _ _).1 (k ⟨c, x.2⟩)) fun o k =>
    wins_lift (live_cube _ _ _) ((Proto.complete_bind _ _).1 k) fun o' k => k.imp fun p k => ⟨⟨z, le_top⟩, fun ζ => (k ζ).imp fun v' k =>
      ⟨⟨inferInstance, le_top⟩, fun γ => (k γ).imp fun g k => ⟨⟨inferInstance, le_top⟩, fun q => read_pts w.1 (U := U) (by simp) _ fun c y => ?_⟩⟩⟩
  refine ⟨rfl, (k q).imp_right (.imp_right (.imp_right fun a i => mem_filter.2 ⟨hp q i, ?_⟩)), bd.add ne⟩
  simpa only [Last.Pass, y, e] using (mem_filter.1 (a i)).2
theorem shuts_inner' (l : Lvl B K) (he : 0 < l.e) [Nonempty l.Z] {Ξ Q J X : Type} [Fintype Ξ] [Nonempty Ξ] [Fintype Q] [Nonempty Q]
    [Fintype J] [Fintype X] {τ r t a m : ℕ} (z : Ξ → l.c.Pts τ (r + 1)) (εs εf εχ ε₈ εq) (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ l.c.Dom) (hm : finrank B K = 2 ^ m) (e : Basis J B K)
    (es : J → K) (hes : ∀ j j', Algebra.trace B K (es j * e j') = if j' = j then 1 else 0) (bas : J → X → B[X]) {up Hon}
    (hup : Shuts' n up Hon) (span : ∀ G : B[X], G.degree < l.N₁ → ∃ φ, Hon φ ∧ readG e bas φ = G) {pos} {rd : List Bk → _} {rows}
    (w : Writes' n pos rd fun c : FoldTowerTests.Tab (r + 1) K => ∀ b ∉ rows, c b = 0) :
    Shuts' n (iinner l a m z εs εf εχ ε₈ εq pts es bas pos rd up) fun φ => ∀ y, y.1 ∉ (rows : Set _) → φ y = 0 := by
  intro Us cl T hon bd h
  let φ : FoldTowerTests.Tab (r + 1) l.c.Row := fun b I => T (b, I)
  obtain ⟨U, ne, u⟩ := w.2 (fun x b => (l.c.poly (φ b)).eval (algebraMap B K x)) fun x b n => by
    simp [show φ b = 0 from funext fun I => hon _ n, FoldTowerTests.Code.poly]
  refine ⟨rfl, U, fun q => (ne q).1, ⟨inferInstance, le_top⟩, fun ξ => ⟨(fun t => l.c.val (z ξ t) φ, fun t => l.c.val (l.c.rest (z ξ) t) (FoldTowerTests.slope l.c.lag φ)),
    Closes.bind (fun c _ x => ?_) _ (h U)⟩⟩
  have k := StageTowerChecks.run_complete l he εf εχ ε₈ (z ξ) φ (c.2.1.comp words)
  rw [show (c.2.1.comp words) φ = c.2.2 from x.2.2] at k
  rw [x.1]
  refine wins_lift (live_run _ _ _ _ _ _ _ _ _) k fun o ⟨t1, G, g1, g2⟩ => ?_
  obtain ⟨ψ, p1, rfl⟩ := span G g1.1
  rw [show Us.length + 1 = (Us ++ [U]).length by simp]
  refine Closes.bind (fun _ _ y => by exact ⟨rfl, ⟨x.2.1, t1, y.1⟩, y.2⟩) _ (hup _ _ ψ p1 (bd.add ne) fun U' => ⟨⟨inferInstance, le_top⟩, fun b =>
    read_pts w.1 (U := U) (by simp) _ fun c' y => wins_lift (live_switch _ _ _ _) ?_ fun _ z => ⟨rfl, rfl, hp _, z⟩⟩)
  have := (Proto.complete_bind _ _).1 (StageTowerChecks.hand_complete εq o.2 (fun x => FoldTowerTests.foldAll l.c.lag o.1 fun b =>
    (l.c.poly (φ b)).eval (algebraMap B K x)) pts hp hm e es hes bas ψ g1 g2 b)
  simpa only [Lvl.End.right, y, u, Proto.Complete] using this
theorem Shuts'.mono {Y : Type} {ι : IStage ℕ (List Bk) K Y} {H H'} (h : Shuts' n ι H) (k : ∀ φ, H' φ → H φ) : Shuts' n ι H' :=
  fun Us cl φ z => h Us cl φ (k φ z)
variable [Algebra F2 K]
theorem writes' (hB : Fintype.card B = 2 ^ 32) {w : ℕ} (wn : w < n) {I : Type} (ρ : Fin w ↪ I) :
    Writes' n (posB (B := B)) (rdK (K := K) ρ) fun c => ∀ b ∉ Set.range ρ, c b = 0 := by
  have i : Function.Injective (posB (B := B)) := Fin.val_injective.comp (Equiv.injective _)
  refine ⟨fun x => hB ▸ Fin.is_lt _, fun U h => ⟨fun q => Function.extend posB (fun x => List.ofFn (U x ∘ ρ)) (fun _ => []) q ++ [0],
    fun q => ⟨by simp, ?_⟩, fun x => funext fun b => ?_⟩⟩
  · by_cases r : ∃ x : B, posB x = q
    · obtain ⟨x, rfl⟩ := r
      simpa [i.extend_apply] using Nat.succ_le_of_lt wn
    · dsimp only; rw [Function.extend_apply' _ _ _ r]; exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt wn)
  by_cases r : b ∈ Set.range ρ
  · obtain ⟨r, rfl⟩ := r
    simp [rdK, ρ.injective.extend_apply, i.extend_apply, List.getElem?_append_left]
  · exact (Function.extend_apply' _ _ _ r).trans (h x b r).symm
theorem built_shuts' (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card K = 2 ^ 128) {N : ℕ} (hN : N = 2 ^ 64) {top : Lv} {d} (wn : top.w < n ∧ 16 < n)
    (H : (top.last d).Holds) (h : top.w ≤ 2 ^ top.R ∧ 2 ≤ top.k ∧ top.k < top.n) (l) : Seal.Chain top l → (∀ v ∈ l, (v.1.inner v.2).Holds) →
    ∃ (Y : Type) (_ : Fintype Y) (S : (ℕ → ℝ≥0) → BlockRowFolds.Stage K Y × IStage ℕ (List K) K Y) (ι : Fin (low l top).w × Fin (low l top).k ↪ Y),
      Seal.Built B top l Y S ∧ ∀ ε, Shuts' n (S ε).2 fun φ => ∀ y ∉ Set.range ι, φ y = 0 := by
  have h4 := rank4 hB hF
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  induction l with
  | nil =>
    intro _ _
    have s11 : top.n ≤ 2 ^ 31 := H.shape.2.2.2.2.2.2.2.2.2.2
    obtain ⟨D, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := top.n) (by rw [card_univ, hB]; omega)
    obtain ⟨l, -, a2, a3, a4, -, -, -, a8⟩ := BlockRowFolds.level_exists (F := K) D (ν := top.lm) (H := top.H) (lc := top.k) 0 0 h.2.1
      (hn ▸ h.2.2) Nat.lt_two_pow_self.le h4
    rw [hB, hF, ← pow_mul] at a8
    obtain ⟨L, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := BlockRowFolds.last_exists l (card_pos.1 (by omega)) h.1 top.np
    have c : Fin top.k ≃ (Fin L.ν → Bool) × Fin L.H := Fintype.equivOfCardEq (by simp [b2, a2, b3, a4]; rfl)
    exact ⟨_, inferInstance, _, (((finCongr b5.symm).toEmbedding.trans L.idx).prodMap c.toEmbedding).trans
      (Equiv.prodAssoc _ _ _).symm.toEmbedding, .last L ⟨b7.trans h4, by rw [b4, l.hk, a3, a4]; rfl, b5, b6, b3.trans a4, b1,
        b2.trans a2, b8 ▸ a8⟩ D hn _ (near64 hN D hn (by omega)) posB (rdK (.refl _)), fun _ Us cl φ z => shuts_last' L (by omega) b9 _ _ _ _ _ _ _ _
        (fun q i => (word _ _ _).2) ((writes' hB (b5 ▸ wn.1) (.refl _)).imp_right fun k U _ => k U fun _ b n => absurd ⟨b, rfl⟩ n) Us cl φ
        fun y n => z y fun ⟨a, e⟩ => n ⟨_, congrArg (·.1.1) e⟩⟩
  | cons v r ih =>
    intro ch hs
    obtain ⟨Y, _, S, ι, t, c⟩ := ih ch.2 fun v hv => hs v (List.mem_cons_of_mem _ hv)
    have Hv := hs v List.mem_cons_self
    have : Module.Finite B K := Module.Finite.of_finite
    obtain ⟨D, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := v.1.n) (by rw [card_univ, hB]; exact Hv.fits.2.1)
    obtain ⟨l, a1, a2, a3, a4, a5, a6, a7, a8⟩ := BlockRowFolds.level_exists (F := K) D 9 v.1.t3 Hv.fits.2.2.2.2.2.1
      (hn ▸ Hv.fits.2.2.2.2.2.2) Hv.fits.1 h4
    rw [hB, hF, ← pow_mul] at a8
    have := (card_pos.1 (by omega : 0 < #l.Z)).to_subtype
    have hk : l.c.k = v.1.k := by rw [l.hk, a3, a4]; rfl
    let e := finBasis B K
    obtain ⟨κ⟩ := Function.Embedding.nonempty_of_card_le (α := Fin l.N₁)
      (β := Fin (finrank B K) × Fin (low r top).w × Fin (low r top).k) (by
        have := ch.1.2.2.2
        simp only [Lvl.N₁, Fintype.card_prod, Fintype.card_fin, hk, a3, a5, h4, Lv.inner]; omega)
    obtain ⟨bas, b1, b2⟩ := StageTowerChecks.bas_exists e (· ∈ Set.range ι) (κ.trans ((Function.Embedding.refl _).prodMap ι)) fun i => ⟨_, rfl⟩
    have hes : ∀ j j', Algebra.trace B K (e.traceDual j * e j') = @ite _ (j' = j) (Classical.propDecidable _) 1 0 :=
      fun j j' => by rw [e.trace_traceDual_mul]; try simp [eq_comm]
    subst a1
    obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le (α := Fin v.1.w) (β := Fin (3 + 1) → Bool) (by simpa using ch.1.2.1)
    exact ⟨_, inferInstance, _, ρ.prodMap (finCongr hk.symm).toEmbedding, .inner v l ⟨a2, a3, a4, a5, a6, a7, hn, a8⟩ _
      (near64 hN _ hn (Nat.zero_lt_of_lt l.c.lt)) e _ hes bas b1 posB (rdK ρ) t, fun _ => by
      dsimp only
      exact Shuts'.mono (shuts_inner' l (by omega) _ _ _ _ _ _ _ (fun q i => (word _ _ _).2) h4 e _ hes bas (c _) b2 (writes' hB (ch.1.2.1.trans_lt wn.2) ρ))
        fun φ z y n => z y fun ⟨a, e⟩ => n ⟨_, congrArg (·.1) e⟩⟩

theorem ents_small : ∀ E ∈ ents, E.top.w < 1024 ∧ E.lv0.gf ≤ 32 ∧ (∀ i ∈ Seal.bits E.top E.ins, i ≤ 32) ∧ (Seal.bits E.top E.ins).length ≤ 1024 := by
  decide +kernel
/-- Verifiers built to all entries, complete on columns of at most 1,024 words. -/
theorem back_exists (cB : Fintype.card B = 2 ^ 32) (cK : Fintype.card K = 2 ^ 128) :
    ∃ (Y : {E // E ∈ ents} → Type) (_ : ∀ E, Fintype (Y E)) (Sg : ∀ E, (ℕ → ℝ≥0) → BlockRowFolds.Stage K (Y E) × IStage ℕ (List K) K (Y E))
      (κ : ∀ E, Fin E.1.lv0.w × Fin E.1.lv0.k ↪ Y E), (∀ E, Seal.Built B E.1.top E.1.ins (Y E) (Sg E)) ∧
      ∀ E, Shuts' 1024 (Sg E 0).2 fun φ => ∀ y ∉ Set.range (κ E), φ y = 0 := by
  choose Y i Sg κ b c using fun E : {E // E ∈ Seal.ents} => have h := Seal.ents_hold _ E.2
    built_shuts' (n := 1024) cB cK rfl ⟨(ents_small _ E.2).1, by decide⟩ h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  exact ⟨Y, i, Sg, κ, b, fun E => c E 0⟩
end
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (x : Θ.Sh)
def Honest' : Prop := ∀ E, Shuts' 1024 (Θ.Sg E 0).2 fun φ => ∀ y ∉ Set.range (Θ.κ E), φ y = 0
theorem closes' (hon : Θ.Honest') (met : Θ.Met x) : Closes ⊤ (fun o Us => (o.1 = x ∧ o.2.1) ∧ Thin 1024 Us) ((Θ.lists d0).on 0 x) [] false := by
  choose v hv using met
  let l := GroupPlan.lg (Θ.ent x).1.J
  let s : (Σ a, Fin (GroupPlan.cnt _ a) × Fin (GroupPlan.ty Θ.pr x.1.1 a).C) → Cube l := fun z => GroupPlan.site l (Θ.ord _) z.1 z.2.1 z.2.2
  have r := fun z : Σ a, Fin (GroupPlan.cnt _ a) × Fin (GroupPlan.ty Θ.pr x.1.1 a).C => And.intro z.2.1.2 (z.2.2.2.trans_le (Prg.le _))
  have lt := fun z => (GroupPlan.no_lt (Θ.ord _) (r z).1 (r z).2 fun _ _ => mem_univ _).trans_le (first_entry x.1.2.2).choose_spec.2.2
  have e : ∀ z, Nat.ofBits (s z) = GroupPlan.no (Θ.ord _) z.1 z.2.1 z.2.2 := fun z =>
    (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt ((lt z).trans_le (Nat.le_pow_clog one_lt_two _)))
  have inj : Function.Injective s := fun z z' h => by
    obtain ⟨a, b, c⟩ := GroupPlan.no_inj _ (r z).1 (r z).2 (r z').1 (r z').2 ((e z).symm.trans ((congrArg _ h).trans (e z')))
    obtain ⟨_, _, _⟩ := z; obtain ⟨_, _, _⟩ := z'
    cases a; cases Fin.ext b; cases Fin.ext c; rfl
  obtain ⟨φ, a, b⟩ := table_onto Θ.e (Y := Θ.Y (Θ.ent x)) (loc := (Θ.lists d0).loc x) (fun _ _ _ => Ent.loc_inj (ents_hold _ (Θ.ent x).2).shape _ _ _ _)
    (Function.extend s (fun z => (Θ.p.In 3).symm (v z.1 z.2.1 z.2.1.2 z.2.2)) 0) fun y n => by
      rw [Function.extend_apply' _ _ _ fun ⟨z, q⟩ => absurd (lt z) (not_lt.2 (((Ent.loc_none (ents_hold _ (Θ.ent x).2).shape _ _ _ _ y).1 n).trans_eq
        ((congrArg _ q.symm).trans (e z))))]; rfl
  have c := ((Θ.lists d0).T x).front_complete (X := Θ.Y (Θ.ent x)) Θ.e ((Θ.lists d0).loc x) (dim7 Θ.cards.2) Θ.dual (φ := φ) (by
    rw [b]
    refine (GroupPlan.plan_rows x.1.2 _ _ _ _ _ _).2 fun a i h => (congrArg _ (funext fun m => ?_)).trans (hv a i h)
    exact congrArg (fun t => up K (Θ.p.io t)) ((congrArg _ (inj.extend_apply _ _ ⟨a, ⟨i, h⟩, m⟩)).trans (Equiv.apply_symm_apply _ _)))
  exact Closes.bind (fun _ _ y => by exact ⟨rfl, ⟨rfl, y.1⟩, y.2⟩) _ (hon _ [] _ φ (fun y n => a y fun _ _ q => n (Ent.loc_range (ents_hold _ (Θ.ent x).2).shape _ _ _ _ q)) nofun
    fun U => closes_lift (live_front (Y := Θ.Y (Θ.ent x)) _ _ _ _) (c.mono fun _ y => ⟨rfl, y⟩))
end Types
end LoggedLedger
