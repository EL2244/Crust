import Join.SealCompleteness
import Join.SealTop
/-! Closing, short of its chance: lists whose records have inputs that meet the rows get a seal that the seal test accepts. Verifiers
with columns of w words, and formats, exist. -/
open Finset Module Classical
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger Seal BlockRowFolds PolyMultLevels
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (x : Θ.Sh)
def Honest : Prop := ∀ E, Shuts (Θ.Sg E 0).2 fun φ => ∀ y ∉ Set.range (Θ.κ E), φ y = 0
def Met : Prop := ∀ a, ∀ i < GroupPlan.cnt _ a, ∃ v : Fin _ → _, (GroupPlan.ty Θ.pr x.1.1 a).row (GroupPlan.rc _ a i) (fun m => up K (Θ.p.io (v m))) = 0
theorem closes (hon : Θ.Honest) (met : Θ.Met x) : Closes ⊤ (fun o _ => o.1 = x ∧ o.2.1) ((Θ.lists d0).on 0 x) [] false := by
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
  exact Closes.bind (fun _ _ y => by exact ⟨rfl, rfl, y⟩) _ (hon _ [] _ φ (fun y n => a y fun _ _ q => n (Ent.loc_range (ents_hold _ (Θ.ent x).2).shape _ _ _ _ q))
    fun U => closes_lift (live_front (Y := Θ.Y (Θ.ent x)) _ _ _ _) (c.mono fun _ y => ⟨rfl, y⟩))
end Types
/-- The table H holds an accepted seal of the list x; so the check holds for each of its items. -/
def Closer.Takes {G : Spec S} (Θ : Closer B K K' Yy J Z G Bk) (x : Θ.Sh) (H : Θ.seals.V.W → G.A) : Prop :=
  (∃ o rs, Θ.seals.V.Holds Θ.seals.π Θ.fmt (some ∘ H) o rs ∧ o.1 = x ∧ o.2.1) ∧ ∀ y z, Θ.At x y z → Θ.seals.V9 (some ∘ H) y
/-- **Completeness, compiled**, for a spec G and a total table H whose nonces reach every event of positive chance. -/
theorem Closer.complete {G : Spec S} (Θ : Closer B K K' Yy J Z G Bk) [Inhabited Θ.Wd] (x) (first : Θ.fmt.1 = Prod.fst) {n}
    (c : Closes n (fun o _ => o.1 = x ∧ o.2.1) ((Θ.lists Θ.d0).on 0 x) [] false) (f : Fair n G.μ _ (Θ.fmt.2 x) []) (H : Θ.seals.V.W → G.A)
    (luck : ∀ st d E, 0 < G.μ.P E → ∃ i, E (H (.round 0 0 st d i))) : Θ.Takes x H := by
  obtain ⟨k, e⟩ := Sq.ev_all (g := Θ.seals.V.gr (some ∘ H)) (fun w => ⟨_, _, rfl, rfl⟩) (Θ.tm x)
  obtain ⟨o, rs, -, u, rfl, a⟩ := Closes.holds luck (it := Θ.it) (π0 := Θ.seals.π) (f0 := Θ.fmt) _ _ _ [] _ none _ _ _ _ c f .nil .init (.sid e)
    fun s q _ => ⟨fun _ _ _ _ t => ⟨x, (congrFun first s).trans q, t⟩, fun _ _ t => ⟨x, (congrFun first s).trans q, t⟩⟩
  exact ⟨⟨o, rs, u, rfl, a⟩, fun y z h => ⟨(o, rs), u, a, z, h⟩⟩

theorem Shuts.mono {Y : Type} {ι : IStage ℕ (List Bk) K Y} {H H'} (h : Shuts ι H) (k : ∀ φ, H' φ → H φ) : Shuts ι H' :=
  fun Us cl φ z => h Us cl φ (k φ z)
noncomputable def posB (x : B) : ℕ := Fintype.equivFin B x
/-- A column holds w words, for the rows ρ. -/
noncomputable def rdK {w : ℕ} {I : Type} (ρ : Fin w ↪ I) (c : List K) : I → K := Function.extend ρ (c.getD · 0) 0
theorem writes (hB : Fintype.card B = 2 ^ 32) {w : ℕ} {I : Type} (ρ : Fin w ↪ I) :
    Writes (posB (B := B)) (rdK (K := K) ρ) fun c => ∀ b ∉ Set.range ρ, c b = 0 := by
  have i : Function.Injective (posB (B := B)) := Fin.val_injective.comp (Equiv.injective _)
  refine ⟨fun x => hB ▸ Fin.is_lt _, fun U h => ⟨fun q => Function.extend posB (fun x => List.ofFn (U x ∘ ρ)) (fun _ => []) q ++ [0],
    by simp, fun x => funext fun b => ?_⟩⟩
  by_cases r : b ∈ Set.range ρ
  · obtain ⟨r, rfl⟩ := r
    simp [rdK, ρ.injective.extend_apply, i.extend_apply, List.getElem?_append_left]
  · exact (Function.extend_apply' _ _ _ r).trans (h x b r).symm
theorem built_shuts (hB : Fintype.card B = 2 ^ 32) (hF : Fintype.card K = 2 ^ 128) {N : ℕ} (hN : N = 2 ^ 64) {top : Lv} {d}
    (H : (top.last d).Holds) (h : top.w ≤ 2 ^ top.R ∧ 2 ≤ top.k ∧ top.k < top.n) (l) : Seal.Chain top l → (∀ v ∈ l, (v.1.inner v.2).Holds) →
    ∃ (Y : Type) (_ : Fintype Y) (S : (ℕ → ℝ≥0) → BlockRowFolds.Stage K Y × IStage ℕ (List K) K Y) (ι : Fin (low l top).w × Fin (low l top).k ↪ Y),
      Seal.Built B top l Y S ∧ ∀ ε, Shuts (S ε).2 fun φ => ∀ y ∉ Set.range ι, φ y = 0 := by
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
        b2.trans a2, b8 ▸ a8⟩ D hn _ (near64 hN D hn (by omega)) posB (rdK (.refl _)), fun _ Us cl φ z => shuts_last L (by omega) b9 _ _ _ _ _ _ _ _
        (fun q i => (word _ _ _).2) ((writes hB (.refl _)).imp_right fun k U _ => k U fun _ b n => absurd ⟨b, rfl⟩ n) Us cl φ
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
      exact Shuts.mono (shuts_inner l (by omega) _ _ _ _ _ _ _ (fun q i => (word _ _ _).2) h4 e _ hes bas (c _) b2 (writes hB ρ))
        fun φ z y n => z y fun ⟨a, e⟩ => n ⟨_, congrArg (·.1) e⟩⟩

section
variable {O X Wd A An : Type}
/-- All messages, with their places. -/
def Msgs : Iop ℕ (List Bk) O → Type
  | .done _ => Empty
  | .send M k => M ⊕ Σ m, Msgs (k m)
  | @Iop.coin _ _ _ _ _ _ k => Σ c, Msgs (k c)
  | .commit k => Msgs k
  | .read _ _ k => Σ c, Msgs (k c)
theorem exists_fmt [Fintype A] [Fintype An] [Nonempty An] {ν : Law A} {u : A → An} (hu : ∀ E, ν.P (fun a => E (u a)) = Pr E)
    (π : Iop ℕ (List Bk) O) : ∀ (_ : Msgs π ↪ Wd) bs pre, ∃ f : π.Format (X × List Wd) A,
      Grinds ν π f bs ∧ ∀ n : ℕ, 2 ^ bs.sum * n < Fintype.card An → Fair n ν π f pre := by
  induction π with
  | done => exact fun _ _ _ => ⟨(), trivial, fun _ _ => trivial⟩
  | commit _ ih => exact ih
  | read _ _ _ ih =>
    intro ι bs pre
    choose f a b using fun c => ih c ((Function.Embedding.sigmaMk c).trans ι) bs pre
    exact ⟨f, a, fun n h c => b c n h⟩
  | send _ _ ih =>
    intro ι bs pre
    choose f a b using fun m => ih m (((Function.Embedding.sigmaMk m).trans .inr).trans ι) bs (pre ++ [ι (.inl m)])
    refine ⟨(fun s => s.2[pre.length]?.bind (Function.partialInv (ι ∘ .inl)), f), a, fun n h m => ⟨_, ?_, b m n h⟩⟩
    rintro ⟨_, _⟩ ⟨t, rfl⟩
    exact (congrArg (Option.bind · _) (by simp : _ = some (ι (.inl m)))).trans
      (Function.partialInv_left (ι.injective.comp Sum.inl_injective) m)
  | coin _ C _ ih =>
    intro ι bs pre
    choose f a b using fun c => ih c ((Function.Embedding.sigmaMk c).trans ι) bs.tail []
    obtain ⟨g, hg⟩ := exists_coin (Ans := An) C (bs.headD 0)
    have s : bs.headD 0 ≤ bs.sum ∧ bs.tail.sum ≤ bs.sum := by cases bs <;> simp
    refine ⟨(g ∘ u, f), fun c => ⟨(hu (g · = some c)).trans_le (hg c).2, a c⟩, fun n h => ⟨fun ⟨⟨c⟩, le⟩ => ?_, fun c => b c n
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos s.2)).trans_lt h)⟩⟩
    refine lt_of_lt_of_le ?_ ((hg c).1.trans ((hu (g · = some c)).ge.trans (ν.P_mono fun _ e n => nomatch e.symm.trans n)))
    have : Nonempty C := ⟨c⟩
    rw [sub_pos, div_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast
      (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos s.1) (Nat.cast_le.1 le)).trans_lt h)
end
def Tm.map {L L' : Type} (f : L → L') : Tm L → Tm L'
  | .c0 l => .c0 (f l)
  | .c1 l a => .c1 (f l) (a.map f)
  | .c2 l a b => .c2 (f l) (a.map f) (b.map f)
theorem Tm.map_inj {L L' : Type} {f : L → L'} (h : Function.Injective f) : Function.Injective (Tm.map f) := fun a => by
  induction a <;> rintro (_ | _ | _) e <;> simp only [map, reduceCtorEq, c0.injEq, c1.injEq, c2.injEq] at e ⊢ <;> aesop
/-- More roles L, and longer answers. -/
noncomputable def Spec.wide (G : Spec S) (L : Type) (n : ℕ) : Spec S :=
  { G with
    Lb := G.Lb ⊕ L, A := G.A × Fin (n + 1), finA := inferInstance
    ty := fun i => (G.ty i).map .inl, tid := fun i => (G.tid i).map .inl
    iT := (Tm.map_inj Sum.inl_injective).comp G.iT, iI := (Tm.map_inj Sum.inl_injective).comp G.iI
    μ := G.μ.prod (TapeTheorems.Law.uniform _), lk := fun a => G.lk a.1, par := fun i j a => G.par i j a.1
    unif := fun f => (Law.E_prod _ _ _).trans ((Law.E_congr _ fun a => Law.E_const _ (f (G.lk a))).trans (G.unif f))
    coins := fun i j h f => (Law.E_prod _ _ _).trans ((Law.E_congr _ fun a => Law.E_const _ (f ((G.par i j a).map (G.lk a, ·)))).trans
      (G.coins i j h f)) }
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (G : Spec S) (n : ℕ)
abbrev Wd := Option (Msgs (Θ.lists d0).ver)
noncomputable abbrev wide := G.wide (Sq Θ.Sh (Θ.Wd d0) Bk S.Link) n
theorem fmts (x) : ∃ f : ((Θ.lists d0).on 0 x).Format (Option Θ.Sh × List (Θ.Wd d0)) (Θ.wide d0 G n).A, Grinds (Θ.wide d0 G n).μ _ f
    ((Θ.lists d0).bits x) ∧ ∀ m : ℕ, 2 ^ ((Θ.lists d0).bits x).sum * m < Fintype.card (Fin (n + 1)) → Fair m (Θ.wide d0 G n).μ _ f [] :=
  exists_fmt (u := Prod.snd) (fun E => (Law.E_prod _ _ _).trans ((Law.E_const _ ((TapeTheorems.Law.uniform _).P E)).trans (by
    simp only [Law.P, Law.E, TapeTheorems.Law.uniform, Pr, ← mul_sum, sum_ind]; rw [one_div_mul_eq_div]))) _
    (((Function.Embedding.sigmaMk (β := fun x => Msgs ((Θ.lists d0).on 0 x)) x).trans .inr).trans .some) _ _
/-- Any types have a closer, on an oracle with more roles and answers of any further length. -/
noncomputable def closer : Closer B K K' Yy J Z (Θ.wide d0 G n) Bk :=
  { Θ with
    Lb := Θ.Sh, Wd := Θ.Wd d0, d0 := d0, tm := .c0, it := fun _ _ => Tm3.c0.inj, role := .inr
    fmt := (Prod.fst, fun x => (Θ.fmts d0 G n x).choose), grinds := fun x => (Θ.fmts d0 G n x).choose_spec.1 }
/-- From some length of answers on, it closes every list whose rows are met. -/
theorem closer_closes (x) (hon : Θ.Honest) (met : Θ.Met x) : ∀ᶠ n : ℕ in .atTop, let c := Θ.closer d0 G n; ∀ H : c.seals.V.W → _,
    (∀ st d E, 0 < (Θ.wide d0 G n).μ.P E → ∃ i, E (H (.round 0 0 st d i))) → c.Takes x H := by
  obtain ⟨m, h⟩ := (Θ.closes d0 x hon met).fin.exists
  exact (Filter.eventually_ge_atTop _).mono fun n le => have : Inhabited (Θ.closer d0 G n).Wd := ⟨none⟩; (Θ.closer d0 G n).complete x rfl h
    ((Θ.fmts d0 G n x).choose_spec.2 m ((Nat.lt_succ_of_le le).trans_eq (Fintype.card_fin _).symm))
end Types
/-- Such tables H exist: for any law ν, some H reaches every event of positive chance. -/
theorem lucky {Lb Wd Lab A : Type} [Fintype A] (ν : Law A) : ∃ H : Sq Lb Wd Bk Lab → A, ∀ st d E, 0 < ν.P E → ∃ i, E (H (.round 0 0 st d i)) := by
  have : Nonempty A := (nonempty_of_sum_ne_zero (ν.total.trans_ne one_ne_zero)).to_type
  obtain ⟨f, s⟩ := exists_surjective_nat A
  exact ⟨fun | .round _ _ _ _ i => f i | _ => f 0, fun _ _ E p => s.exists.1 (by_contra fun n =>
    p.not_ge ((ν.P_mono fun a e => n ⟨a, e⟩).trans ν.P_false.le))⟩
end LoggedLedger
