import FoldTower.TowerCompleteness
import FoldTower.SamplesStrataCells
import FoldTower.TowerOracleProof
import PolyMultipliers.LevelsAsOracleProofs
import PolyMultipliers.SeveralTrees
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F Pos Col : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [Inhabited Col]

namespace Read
variable {lv : Level B F} (ρ : Read lv Pos Col) {St : Type}

lemma points_runs {V : Type} [AddCommGroup V] [Module F V] {τ h e j : ℕ} (y : Fin (lv.r + 1) → F)
    (p : lv.Hand) (L : ℕ) (M : Merger F (lv.Eqs e)) (ζ u : F) (K : lv.Side → F → Inner F V τ h)
    (ε : ℝ≥0) (z v) {Us : List (Pos → Col)} {U : Pos → Col} (hU : Us[j]? = some U) :
    (ρ.points j y p L M ζ u fun w cl => (K w cl).run ε z v).Runs Us
      (((ρ.hand y p U).points L M ζ u K).run ε z v) := by
  unfold Iop.Runs points Level.Hand.points
  simp only [Iop.toProto, Proto.bind, Inner.run]
  congr 1
  funext c
  obtain ⟨cols, e', h⟩ := iop_readAll j (List.ofFn fun i => ρ.pos (lv.pts c.1 i)) Us
  have h1 : ∀ i, (ρ.hand y p cols).rhs u c.1 i = (ρ.hand y p U).rhs (e := e) u c.1 i := by
    rintro (i | i | i)
    · have := h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      simp only [Level.Hand.rhs, hand, this, hU, Option.getD_some]
    · rfl
    · rfl
  have h2 : ∀ g i, (ρ.hand y p U).lhs ζ c.1 g i = p.lhs (e := e) ζ c.1 g i := by
    rintro g (i | i | i) <;> rfl
  rw [iop_bind, e']
  simp only [Proto.bind, h1, h2]
  exact iop_lift _ Us

end Read

lemma get_last {α : Type} {Us L : List α} {U : α} (h : Us ++ [U] <+: L) : L[Us.length]? = some U := by
  obtain ⟨t, rfl⟩ := h; simp

theorem Level.level_iop {lv : Level B F} (h : lv.OK) : ∃ Λ : lv.Commit → Finset lv.Table,
    (∀ cm, #(Λ cm) ≤ lv.L ∧ ∀ f ∈ Λ cm, lv.InFormat lv.W f ∧ lv.a - lv.j ≤ #(lv.fit f fun x => cm.U x)) ∧
    ∀ (St : Type) (π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1))
      (Rel : lv.Commit × St → lv.Table → Prop) (ρ : Read lv Pos Col) (Us : List (Pos → Col)) ι next,
      (∀ cm st, (π cm st).First cm.s) →
      (∀ cm st, (π cm st).Joint lv.lag ({f ∈ Λ cm | ¬ Rel (cm, st) f} : Finset _)) →
      (∀ U ξ m, Iop.Runs (ι ξ m) (Us ++ [U])
        ((π (ρ.commit U ξ m) m.2.2).run lv.ε (fun p => (lv.z ξ p).1) m.1)) →
      (∀ U y p, (Iop.toProto (next y p) (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧
        (o.1.1 → ∃ g ∈ o.1.2 o.2, (ρ.hand y p U).Valid g)) →
      ((ρ.level Us.length ι next).toProto Us).RBR fun o => Us <+: o.2 ∧ (o.1.2.1 → ∃ f ∈ o.1.2.2 o.2,
        Rel (ρ.commit (o.2[Us.length]?.getD default) o.1.1.1 o.1.1.2, o.1.1.2.2.2) f ∧
        f ∈ Λ (ρ.commit (o.2[Us.length]?.getD default) o.1.1.1 o.1.1.2)) := by
  obtain ⟨Λ, h1, h2⟩ := front h
  refine ⟨Λ, h1, fun St π Rel ρ Us ι next hF hJ hι hN U => ?_⟩
  obtain ⟨bad, b1, b2⟩ := h2 fun x => ρ.parse (U (ρ.pos x))
  refine ⟨bad, b1, fun ξ hb m => iop_compose ?_⟩
  rw [hι U ξ m]
  refine (Proto.rbr_bind _ _).2 ((b2 (ρ.commit U ξ m) rfl hb _ _ (hF _ _) (hJ _ m.2.2)).mono
    fun o ho => iop_compose ((hN U _ _).mono fun o' ho' => ⟨(List.prefix_append _ _).trans ho'.1, ?_⟩))
  rintro ⟨ok, acc⟩
  obtain ⟨g, e, hg⟩ := ho'.2 acc
  simp only [get_last ho'.1, Option.getD_some]
  exact ⟨_, Option.mem_map_of_mem _ e, ho ok g hg⟩

lemma test_runs {lv lv' : Level B F} (ρ : Read lv Pos Col) {j : ℕ} (y : Fin (lv.r + 1) → F) (p : lv.Hand)
    (M : Merger F (lv.Eqs (if 1 < lv'.L then 1 else 0))) (wt : lv.Side → Dual F lv'.Table) (ξ : lv'.Ξ)
    (m : (Fin lv'.τ → F) × (Fin lv'.τ → F) × Unit) {Us : List (Pos → Col)} {U : Pos → Col}
    (hU : Us[j]? = some U) :
    Iop.Runs (if 1 < lv'.L then .coin (zetaErr (Fintype.card F) lv.k lv'.L) F fun ζ => .send F fun u =>
        ρ.points j y p lv'.L M ζ u fun w cl => (Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1
          (wt w) cl (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).run lv'.ε
            (fun i => (lv'.z ξ i).1) m.1
      else ρ.points j y p lv'.L M 0 0 fun w cl => (Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1
          (wt w) cl (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).run lv'.ε
            (fun i => (lv'.z ξ i).1) m.1) Us
      ((lv.extra lv'.L fun ζ u => (ρ.hand y p U).points lv'.L M ζ u fun w cl =>
        Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1 (wt w) cl
          (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).run lv'.ε
            (fun i => (lv'.z ξ i).1) m.1) := by
  have key := fun ζ u => ρ.points_runs y p lv'.L M ζ u (fun w cl =>
      Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1 (wt w) cl
        (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)) lv'.ε (fun i => (lv'.z ξ i).1) m.1
      hU
  unfold Level.extra
  split
  · unfold Iop.Runs at key ⊢
    simp only [Iop.toProto, Inner.run, Proto.bind, key]
  · exact key 0 0

theorem Tower.iop_rbr {lv : Level B F} (T : Tower lv) : Spread lv.pts → T.OK →
    ∀ (rs : T.Reads Pos Col) (ρ : Read lv Pos Col) Us U y p,
      ((T.iop rs ρ Us.length y p).toProto (Us ++ [U])).RBR fun o => Us ++ [U] <+: o.2 ∧
        (o.1.1 → ∃ g ∈ o.1.2 o.2, (ρ.hand y p U).Valid g) := by
  induction T with
  | other next => exact fun _ _ rs => rs.2
  | clear M lag N lay wt =>
    intro hs h rs ρ Us U y p g
    refine iop_compose ?_
    rw [ρ.points_runs y p 1 M 0 0 _ 0 _ _ (get_last List.prefix_rfl)]
    refine (Proto.rbr_bind _ _).2 ?_
    by_cases hg : (ρ.hand y p U).Valid g
    · exact Proto.rbr_of_forall (fun o => ⟨List.prefix_rfl, fun _ => ⟨g, rfl, hg⟩⟩) _
    · exact (clear_rbr hs h.1 lag (h.2 · · g) _ hg).mono fun o ho => ⟨List.prefix_rfl, fun e => (ho e).elim⟩
  | @step lv lv' M lay wt rest ih =>
    intro hs ⟨h', hM, _, hW, hE, hR⟩ rs ρ Us U y p
    obtain ⟨Λ, l1, l2⟩ := Level.level_iop (Pos := Pos) (Col := Col) h'
    have hl : Us.length + 1 = (Us ++ [U]).length := by simp
    refine iop_compose ?_
    rw [hl]
    refine (l2 Unit _ (fun _ f => (ρ.hand y p U).Valid (Function.invFun lay f)) rs.1 (Us ++ [U]) _ _
        ?_ (fun cm _ => test_joint hs hM hE _ cm.s
          ((card_filter_le _ _).trans (l1 cm).1) fun f hf =>
            ⟨(hW f).1 ((l1 cm).2 f (mem_filter.1 hf).1).1, (mem_filter.1 hf).2⟩) (fun U' ξ m => ?_)
        (ih h'.2.2.2.1 hR rs.2 rs.1 _)).mono fun o ho => ⟨ho.1, fun acc => ?_⟩
    · exact fun cm _ => test_first fun _ _ _ _ => rfl
    · exact test_runs ρ y p M wt ξ m (get_last (List.prefix_append (Us ++ [U]) [U']))
    · obtain ⟨f, e, hf, -⟩ := ho.2 acc
      exact ⟨_, Option.mem_map_of_mem _ e, hf⟩

lemma iop_complete {O O' : Type} {ι : Iop Pos Col O} {f : O → Iop Pos Col O'} {Us : List (Pos → Col)}
    {good : O' × List (Pos → Col) → Prop}
    (h : (ι.toProto Us).Complete fun o => ((f o.1).toProto o.2).Complete good) :
    ((ι.bind f).toProto Us).Complete good := by
  rw [iop_bind]
  exact (Proto.complete_bind _ _).2 h

theorem Read.level_complete {lv : Level B F} {St : Type} {ρ : Read lv Pos Col} (hρ : ρ.Onto)
    {π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1)} {f : lv.Table} (hf : lv.InFormat lv.W f) (st : St)
    (hπ : ∀ cm : lv.Commit, (∀ x, cm.U x = lv.col f x) → lv.Has (lv.z cm.ξ) cm.v f →
      (cm.s = fun p => lv.val (lv.rest (lv.z cm.ξ) p) (slope lv.lag f)) → lv.Honest (π cm st) (lv.z cm.ξ) f)
    {Us : List (Pos → Col)} {ι next} (hι : ∀ U ξ m, Iop.Runs (ι ξ m) (Us ++ [U])
      ((π (ρ.commit U ξ m) m.2.2).run lv.ε (fun p => (lv.z ξ p).1) m.1))
    (hN : ∀ U y p g, (ρ.hand y p U).Perfect g →
      (Iop.toProto (next y p) (Us ++ [U])).Complete fun o => o.1.1) :
    ((ρ.level Us.length ι next).toProto Us).Complete fun o => o.1.1.2.2.2 = st ∧ o.1.2.1 := by
  obtain ⟨U, hU⟩ := hρ fun x => ⟨lv.col f x, lv.col_mem hf x⟩
  have hU' : ∀ x, (ρ.parse (U (ρ.pos x))).1 = lv.col f x := fun x => congrArg Subtype.val (congrFun hU x)
  refine ⟨U, fun ξ => ⟨(fun p => lv.val (lv.z ξ p) f,
    fun p => lv.val (lv.rest (lv.z ξ) p) (slope lv.lag f), st), iop_complete ?_⟩⟩
  rw [hι]
  refine (Proto.complete_bind _ _).2 ((lv.run_honest _ (lv.z ξ) _ f (hπ (ρ.commit U ξ _) hU'
    (fun _ => rfl) rfl) fun _ => rfl).mono fun o ho => iop_complete
      ((hN U _ _ _ ⟨ho.2.1, ho.2.2, fun x => ?_⟩).mono fun o' ho' => ⟨rfl, ho.1, ho'⟩))
  exact (lv.ev_foldAll _ _ x).trans (congrArg _ (hU' x).symm)

theorem Tower.iop_passes {lv : Level B F} (T : Tower lv) : T.Fits →
    ∀ rs : T.Reads Pos Col, T.Onto rs → (T.iop rs).Passes := by
  induction T with
  | other next => exact fun _ _ h => h
  | clear M lag N lay wt =>
    intro h rs _ ρ Us U y p g hg
    refine ⟨g, iop_complete ?_⟩
    rw [ρ.points_runs y p 1 M 0 0 _ 0 _ _ (get_last List.prefix_rfl)]
    exact (Proto.complete_bind _ _).2 (clear_complete M lag h hg)
  | @step lv lv' M lay wt rest ih =>
    intro ⟨hW, hE, hR⟩ rs ho ρ Us U y p g hg
    have hl : Us.length + 1 = (Us ++ [U]).length := by simp
    refine iop_complete ?_
    rw [hl]
    exact (Read.level_complete (π := fun cm => Function.const Unit _) ho.1 (hW g) () (fun cm _ _ hs => test_honest M hE hg cm hs)
      (fun U' ξ m => by exact test_runs ρ y p M wt ξ m (get_last (List.prefix_append (Us ++ [U]) [U'])))
      (ih hR rs.2 ho.2 rs.1 _)).mono fun o h => h.2

theorem last_iop {B' K L W M' Ch Q Wit V : Type} [Field B'] [Field K] [Field L] [Algebra B' K]
    [Algebra B' L] [Fintype W] [Fintype M'] [Fintype Ch] [Fintype Q] [AddCommGroup V] [Module F V]
    {Dom : Finset B'} {s N N' : ℕ} {Off : Set (Fin s → M' → Dom → K)} {ε₁ εq : ℝ≥0}
    {z : Ch → Fin s → W → K[X]} {pts : Q → List Dom} {ex : (W → M' → Dom → B') → Finset Dom → Option Wit}
    {lv : Level B F} {M : Merger F (lv.Eqs 0)} {R : lv.Side → F → Inner F V 0 N}
    {rest : Ch → Out F V 0 N → Proto (Final (W × M') L)} (read : Wit → lv.Row)
    (h : ∀ p : lv.Hand, (compile Off ε₁ z N' (fun χ (_ : Unit) => ((p.points 1 M 0 0 R).run 0 ![] ![]).bind
      (rest χ)) εq (fun q => {x | x ∈ pts q}) ex).Knowledge fun _ f => p.Valid (read f))
    (pos : Dom → Pos) (off : Col → Fin s → M' → K) (row : Col → W → M' → B')
    (hOff : ∀ cols : Dom → Col, (fun a c x => off (cols x) a c) ∈ Off) :
    Ending.Knows (lv := lv) fun ρ j y p => (Iop.last (j + 1) pos off row ε₁ z N' (fun χ (_ : Unit) =>
      (ρ.points j y p 1 M 0 0 fun w cl => (R w cl).run 0 ![] ![]).bind fun o => .lift (rest χ o))
      εq pts).bind fun o => .done (o.2, fun Us =>
        let st := o.1.state z off row (Us[j + 1]?.getD default ∘ pos)
        (ex st.U st.S).map read) := by
  intro ρ Us U y p
  have hl : Us.length + 1 = (Us ++ [U]).length := by simp
  refine iop_compose ?_
  rw [hl]
  refine (iop_last (h (ρ.hand y p U)) pos off row hOff fun U' χ _ => iop_runs_bind (ρ.points_runs y p 1 M 0 0
    R 0 _ _ (get_last (List.prefix_append (Us ++ [U]) [U']))) fun o => iop_lift _ _).mono ?_
  rintro o ⟨U', e, ho⟩
  refine ⟨e ▸ List.prefix_append _ _, fun acc => ?_⟩
  obtain ⟨w, e', hw⟩ := ho acc
  simp only [e, get_last List.prefix_rfl, Option.getD_some]
  exact ⟨_, Option.mem_map_of_mem _ e', hw⟩

section Last
variable {B₀ J : Type} [Field B₀] [Algebra B₀ F] [Fintype J] {H N : ℕ} {lv : Level B F}

theorem last_tables (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m) (lag : Bool)
    (idx : J → Fin N → Bool) (read : Table B₀ J H → lv.Row) {wt : lv.Side → Dual F (Tab N F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)) (p : lv.Hand) :
    S1 (fun f => p.Valid (read f))
      ((p.points 1 M 0 0 fun w cl => Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0
        ![] ![]) (fun o j => ∏ i, if idx j i then o.y i else if lag then 1 - o.y i else 1)
      fun o => {h | o.w h = o.cl} := by
  refine fun f hf => (clear_rbr hs hM lag (hE · · f) p hf).mono fun o ho e => ho (Eq.trans ?_ e)
  congr 1
  simp only [foldAll_eq, embed, PolyMultLevels.fold, smul_sum]
  rw [sum_comm]
  simp [smul_eq_C_mul]

theorem last_weights {idx : J → Fin N → Bool} (hi : idx.Injective) (read : Table B₀ J H →ₗ[B₀] lv.Row) :
    ∃ wt : lv.Side → Dual F (Tab N F[X]), ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f) := by
  have : ∀ φ : lv.Row → F, ∃ u : Dual F (Tab N F[X]), ∀ w : Dual F lv.Row, φ = w →
      ∀ f, u (embed idx f) = w (read f) := fun φ => by
    by_cases h : ∃ w : Dual F lv.Row, φ = w
    · obtain ⟨w, rfl⟩ := h
      obtain ⟨u, hu⟩ := linear_form hi ((w.restrictScalars B₀).comp read)
      refine ⟨∑ b, (u b).comp (LinearMap.proj b), fun w' e f => ?_⟩
      rw [← congrFun e]
      refine Eq.trans ?_ (hu f).symm
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, embed, map_sum]
      rw [sum_comm]
      simp [apply_ite]
    · exact ⟨0, fun w e => (h ⟨w, e⟩).elim⟩
  choose wt h using this
  exact ⟨fun s => wt s.2, fun _ w => h w w rfl⟩
end Last
end FoldTowerTests
