import PaidCells.NamedTable
import PaidCells.OneRoot
import PayingToy.MineFromEmpty
/-! The block prover as a program whose table the reader returns. -/
open Finset Module Classical
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger Seal BlockRowFolds PolyMultLevels
namespace Wp
variable {W A O : Type}
/-- Outputs lie in G, beside the table of the calls made from t on. -/
def OutsT (G : (W → Option A) → O → Prop) : Wp W A O → (W → Option A) → Prop
  | done o, t => G t o
  | coin _ _ nx, t => ∀ i, OutsT G (nx i) t
  | ask w nx, t => ∀ a, OutsT G (nx a) (Function.update t w (some a))
theorem OutsT.outs {G} {G' : O → Prop} (k : ∀ t o, G t o → G' o) (p : Wp W A O) : ∀ t, p.OutsT G t → p.Outs G' := by
  induction p with
  | done => exact fun _ => k _ _
  | coin _ _ _ ih => exact fun t h i => ih i t (h i)
  | ask _ _ ih => exact fun t h a => ih a _ (h a)
theorem OutsT.imp {G G'} (k : ∀ t o, G t o → G' t o) (p : Wp W A O) : ∀ t, p.OutsT G t → p.OutsT G' t := by
  induction p with
  | done => exact fun _ => k _ _
  | coin _ _ _ ih => exact fun t h i => ih i t (h i)
  | ask _ _ ih => exact fun t h a => ih a _ (h a)
theorem outsT_next {G} (out : (W → Option A) → O) (h : ∀ t, G t (out t)) (p : Wp W A Unit) : ∀ t, (p.next (fun tb _ => done (out tb)) t).OutsT G t := by
  induction p with
  | done => exact h
  | coin _ _ _ ih => exact fun t i => ih i t
  | ask _ _ ih => exact fun t a => ih a _
theorem Reach.run' [Fintype A] {μ : W → Law A} {S tr n ε Q} (h : Reach μ S tr n ε Q) (out : (W → Option A) → O) {G} (g : ∀ t, G t (out t)) :
    ∃ p : Wp W A O, p.Within S n ∧ p.OutsT G tr ∧
    ∀ k : (W → Option A) → O → Prop, (∀ tb, Q tb → k tb (out tb)) → 1 - ε ≤ p.val μ (fun tb o => ind (k tb o)) tr := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨p.next (fun tb _ => done (out tb)) tr, a.next (m := 0) fun _ _ => by trivial, outsT_next out g _ _, fun k q => ?_⟩
  rw [val_next]
  refine le_trans ?_ (val_mono (k := fun tb _ => -1 * ind (¬ Q tb) + 1) a fun tb _ x => ?_)
  · rw [val_affine (-1) 1 fun tb _ => ind (¬ Q tb)]; linarith
  · rw [ind_not]
    exact le_trans (by linarith) (ind_mono (q tb))
end Wp
variable {B K K' Yy J Bk : Type} [Field K] [Fintype K] [Algebra F2 K] [Field B] [Fintype B] [Algebra B K] [Field K'] [Fintype K']
  [Algebra F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
  {Z : Reads (F.heads is) P}
theorem Calls.out3' {X : Calls S} {O O1 O2 O3 : Type} (fin : X.Tab → O2 → O3) (g : X.Tab → O1 → O2) (f : X.Tab → O → O1) {A} (p : Wp X.W X.A O) :
    ∀ t tr tm tb L o', p.OutsT A t → (X.lift fin ((p.track f t).track g t) tr tm).Runs tb L o' → ∃ a b o, A b o ∧ o' = fin a (g b (f b o)) := by
  induction p with
  | done o => exact fun _ _ _ _ _ _ u h => ⟨_, _, _, u, h.2⟩
  | coin n μ nx ih => exact fun _ _ _ _ _ _ u ⟨i, hh⟩ => ih i _ _ _ _ _ _ (u i) hh
  | ask w nx ih =>
    intro t tr tm tb L o' u
    rw [Wp.track, Wp.track, Calls.lift]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ _ (u _)
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [fun ⟨_, _, _, ⟨_, hh⟩, _⟩ => ih _ _ _ _ _ _ _ (u _) hh, fun ⟨_, hh⟩ => ih _ _ _ _ _ _ _ (u _) hh]
/-- What the game outputs: the reader sees the table that the program saw. -/
theorem Bare.outs' (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε) (em) {A} (h : X.p.OutsT A fun _ => none) (H) : ∃ a b o, A b o ∧
    (X.whole.reading Λ em).game.out H = X.vet a (Λ.v9 (b ∘ em) (Λ.read (b ∘ em)) (X.toReads.whole o)) :=
  Calls.out3' _ _ _ X.p _ _ _ _ _ _ h (Prog.runs (X.whole.reading Λ em).game.fl (X.whole.reading Λ em).game.p _ H)
theorem built_commit {top l Y} {Sg : (ℕ → ℝ≥0) → Stage K Y × IStage ℕ (List Bk) K Y} (h : Seal.Built B top l Y Sg) (ε j cl) :
    ∃ k, (Sg ε).2 j cl = .commit k := by cases h <;> exact ⟨_, rfl⟩
namespace Lists
variable {St : Type} [Fintype St] (Λ : Lists B K K' St J ℕ (List Bk) Z)
/-- An accepted run's first oracle names some words. -/
def Names (o : Λ.O × List (ℕ → List Bk)) : Prop := o.1.2.1 → ∃ φ, o.1.2.2 (o.2.headD default) φ
theorem names_safe {A Str : Type} [Fintype A] (V : Wires A ℕ (List Bk) Str) (fmt : Λ.ver.Format Str A) (grinds : ∀ x, Grinds V.ν _ (fmt.2 x) (Λ.bits x)) :
    Safe V.ν (1 / 2 ^ 133) Λ.Names Λ.ver fmt [] := fun x => by
  obtain ⟨ε, t, i, g⟩ := (Λ.built x).lst Λ.cards.1 Λ.cards.2 (Λ.hE x) Λ.es (Λ.T x) (Λ.hD x) (Λ.hb x) (Λ.loc x)
  refine Like.safe (G := fun _ : Λ.O => True)
    (good := fun o => ∃ U, [U] <+: o.2 ∧ (o.1.2.1 → ∃ φ, o.1.2.2 U φ ∧ (Λ.T o.1.1).Rows (Plan.table Λ.e (Λ.loc o.1.1) φ))) ?_
    (p := Λ.on ε x) ((built_like (Λ.built x) _ _ _ _ _ (.refl _)).bind fun _ => .refl _) _ _ _ (g.map _) (grinds x)
    (iall fun _ => trivial)
    (PolyMultLevels.iop_compose (i.rbr [] _ _ (fun _ => PolyMultLevels.iop_lift _ _) _ ((Λ.T x).tower_rbr Λ.e (Λ.loc x) (dim7 Λ.cards.2) Λ.dual t)))
  rintro ⟨o, _⟩ - ⟨U, ⟨_, rfl⟩, h⟩ a
  exact (h a).imp fun _ => And.left
theorem on_commit (x) : ∃ k, Λ.on 0 x = .commit k := by
  obtain ⟨k, e⟩ := built_commit (Λ.built x) 0 0 (.lift ((Λ.T x).front 7 Λ.es (Λ.loc x)))
  rw [on, e]; exact ⟨_, rfl⟩
end Lists
namespace Types
variable (Θ : Types K B K' Yy J ℕ (List Bk) Z) (d0 : Data F) (Gd : Θ.It → Data F → Prop)
def Pinned : Prop := ∀ E, E.1.ins = [] → Pins 1024 (Θ.Sg E 0).2 fun φ => ∀ y ∉ Set.range (Θ.κ E), φ y = 0
/-- The records of x have inputs that meet the rows and spell data in Gd; x is small. -/
def Spelt (x : Θ.Sh) : Prop := (∀ a, ∀ i < GroupPlan.cnt _ a, ∃ v : Fin _ → _,
  (GroupPlan.ty Θ.pr x.1.1 a).row (GroupPlan.rc _ a i) (fun m => up K (Θ.p.io (v m))) = 0 ∧ Gd (GroupPlan.rc _ a i) (Θ.dec x.1.1[a].1 (GroupPlan.rc _ a i) v)) ∧
  (Θ.ent x).1.ins = [] ∧ (GroupPlan.bits (Θ.ord x.1.1) 5).length ≤ 2 ^ 20
/-- Any output under x whose first oracle names words is read in Gd. -/
def Good (x : Θ.Sh) (U : ℕ → List Bk) (o : (Θ.lists d0).O) : Prop := o.1 = x ∧ ∀ Us : List (ℕ → List Bk), Us.headD default = U → (∃ φ, o.2.2 U φ) →
  ∀ y, (Θ.lists d0).has o.1 y → Gd (Θ.key y) ((Θ.lists d0).dec o.1 ((Θ.lists d0).table o Us) y)
theorem closes'' (hon : Θ.Pinned) (x) (met : Θ.Spelt Gd x) : Closes ⊤ (fun o Us => (o.1 = x ∧ o.2.1) ∧ Thin 1024 Us ∧ ∃ U, Us = [U] ∧
    ∀ U', (∀ q < 2 ^ 32, U' q = U q) → IAll (Θ.Good d0 Gd x U') ((Θ.lists d0).on 0 x)) ((Θ.lists d0).on 0 x) [] false := by
  choose v hv gd using met.1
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
  have sv : ∀ a i h m, Θ.p.In 3 (Plan.table Θ.e ((Θ.lists d0).loc x) φ (GroupPlan.site l (Θ.ord _) a i m)) = v a i h m := fun a i h m =>
    (congrArg _ ((congrFun b _).trans (inj.extend_apply _ _ ⟨a, ⟨i, h⟩, m⟩))).trans (Equiv.apply_symm_apply _ _)
  have c := ((Θ.lists d0).T x).front_complete (X := Θ.Y (Θ.ent x)) Θ.e ((Θ.lists d0).loc x) (dim7 Θ.cards.2) Θ.dual (φ := φ)
    ((GroupPlan.plan_rows x.1.2 _ _ _ _ _ _).2 fun a i h => (congrArg _ (funext fun m => congrArg (fun t => up K (Θ.p.io t)) (sv a i h m))).trans (hv a i h))
  suffices key : ∀ U' (o : Prop × ((ℕ → List Bk) → (Θ.Y (Θ.ent x) → K) → Prop)), (∀ φ', o.2 U' φ' → φ' = φ) → Θ.Good d0 Gd x U' ⟨x, o⟩ from
    Closes.bind (fun _ _ y => by exact ⟨rfl, ⟨rfl, y.1⟩, y.2.1, y.2.2.imp fun U => .imp_right fun p U' u => IAll.bind (key U') _ (p U' u)⟩) _
    (hon _ met.2.1 _ φ (fun y n => a y fun _ _ q => n (Ent.loc_range (ents_hold _ (Θ.ent x).2).shape _ _ _ _ q))
    fun U => closes_lift (live_front (Y := Θ.Y (Θ.ent x)) _ _ _ _) (c.mono fun _ y => ⟨rfl, y⟩)).2
  intro _ o one
  refine ⟨rfl, fun Us eU ex y h => ?_⟩
  subst eU
  have t : (Θ.lists d0).table ⟨x, o⟩ Us = Plan.table Θ.e ((Θ.lists d0).loc x) φ := congrArg _ ((dif_pos ex).trans (one _ ex.choose_spec))
  rw [t]
  refine (congrArg (Gd _) ((dif_pos h).trans (congrArg (Θ.dec _ _) (funext (sv _ _ h.choose_spec.1))))).mpr ?_
  exact (congrArg (fun ρ => Gd ρ (Θ.dec _ ρ (v _ _ h.choose_spec.1))) h.choose_spec.2.2).mp (gd _ _ h.choose_spec.1)
variable (G : Spec S)
/-- The log is sound and has no pair of digests. -/
def Clean (m) (ts : (Θ.closer' d0 G m).seals.V.Tab) : Prop := ∃ seen, (Θ.closer' d0 G m).seals.V.Inv (Θ.closer' d0 G m).seals.π (Θ.closer' d0 G m).fmt
  (1 / 2 ^ 133) (Θ.lists d0).Names seen ts
/-- The reader returns data in Gd. -/
def Gives (m) (ts : (Θ.closer' d0 G m).seals.V.Tab) : Prop := ∀ e : Ent F, (Θ.closer' d0 G m).seals.V9 ts e.bare →
  ∃ β, Gd (Θ.key e.bare) β ∧ (Θ.closer' d0 G m).seals.read ts e = e.bare.fill β
theorem shut1' (hon : Θ.Pinned) (x) (met : Θ.Spelt Gd x) : ∀ᶠ m : ℕ in .atTop,
    let c := Θ.closer' d0 G m; ∀ tr : (Θ.wide' d0 G m).W → Option (Θ.wide' d0 G m).A, (∀ l, tr (.other l) = none) →
    Wp.Reach (fun _ => (Θ.wide' d0 G m).μ) (fun w => ∃ l, w = .other l) tr (2 ^ 100) (1 / 2 ^ 10)
      fun tb => (∀ y z, Θ.At x y z → c.seals.V9 (tb ∘ c.call) y) ∧ (Θ.Clean d0 G m (tb ∘ c.call) → Θ.Gives d0 Gd G m (tb ∘ c.call)) := by
  obtain ⟨n, h⟩ := (Θ.closes'' d0 Gd hon x met).fin.exists
  obtain ⟨b1, b2⟩ := Θ.bits_small d0 x met.2.2
  refine (Filter.eventually_ge_atTop (2 ^ (32 + 1) * n)).mono fun m le => ?_
  intro c tr fr
  have f := (Θ.fmts' d0 G m x).choose_spec.2 32 n b1 ((Nat.le_succ_of_le le).trans_eq (Fintype.card_fin _).symm)
  have r := (Θ.lists d0).rnds x
  obtain ⟨Tc, hc, tc⟩ : ∃ Tc, 2 ^ 32 * (1024 + 1) - 1 ≤ Tc ∧ Tc ≤ 2 ^ 43 := ⟨_, by norm_num, le_rfl⟩
  refine (Wp.Reach.rename (μ := fun _ => (Θ.wide' d0 G m).μ) (tr := tr) (T := fun _ => True) c.beside.inj
    (R := fun tb => (∀ y z, Θ.At x y z → c.seals.V9 tb y) ∧ (Θ.Clean d0 G m tb → Θ.Gives d0 Gd G m tb))
    (Wp.Reach.ask (.con x []) trivial (by positivity) fun tb a g e =>
    (Closes.reach' (j := 31) (fun _ _ z => z.2.1) hc (some x) (it := c.it) (π0 := c.seals.π) (f0 := c.fmt) _ _ _ [] _ none _ _ _ _ _ tb h f r .nil .init
      (.sid (.c0 ⟨a, e, rfl⟩)) (fun i _ b st d k => (g.2 (.round i b st d k) nofun).trans (fr _))
      (fun i b st d k _ u => nomatch ((g.2 (.round i b st d k) nofun).trans (fr _)).symm.trans u) (fun _ => ⟨rfl, rfl, fun _ => (Θ.lists d0).on_commit x⟩)
      fun _ _ s q _ => ⟨fun _ _ _ _ t => ⟨x, q, t⟩, fun _ _ t => ⟨x, q, t⟩⟩).imp ?_)).mono (fun _ ⟨_, _, e⟩ => ⟨_, e⟩) ?_ ?_ fun _ _ => id
  · rintro t - ⟨o, rs, _, u, ⟨⟨rfl, v⟩, -, U, rfl, pin⟩, rs', op, fi⟩
    refine ⟨fun y z w => ⟨(o, rs), u, v, z, w⟩, fun ⟨_, iv⟩ e v9 => ⟨_, ?_, dif_pos v9⟩⟩
    obtain ⟨ho, ac, ha⟩ := v9.choose_spec
    obtain ⟨k, _, oq, -, rfl⟩ := List.forall₂_cons_right_iff.1 op
    have dk : ∀ q : ℕ, q < 2 ^ 32 → c.seals.V.desc t k q = U q := fun q l => by
      have y := oq q l
      exact (dif_pos ⟨_, y⟩).trans (c.seals.V.uniqO _ _ _ _ _ iv.bij (Exists.choose_spec ⟨_, y⟩) y)
    obtain ⟨g, _, ⟨⟩, hd⟩ := fi.holds iv.bij (Θ.lists d0).on_commit (pin _ dk) ho
    have hU : (v9.choose.2.map (c.seals.V.desc t)).headD default = c.seals.V.desc t k := by
      rw [List.headD_eq_head?_getD, List.head?_map]
      exact congrArg (fun z => (Option.map (c.seals.V.desc t) z).getD default) hd
    exact g.2 _ hU (hU ▸ iv.sound ho ac) _ ha
  · generalize ((Θ.lists d0).bits x).length = k at b2
    have : k * (Tc + 1 + 2 ^ (32 + 1 + 31)) ≤ 2 ^ 21 * 2 ^ 65 := Nat.mul_le_mul b2 (by omega)
    exact (Nat.succ_le_succ (Nat.add_le_add this tc)).trans (by norm_num)
  · have : (((Θ.lists d0).bits x).length : ℝ) ≤ 2 ^ 21 := by exact_mod_cast b2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
/-- **The miner**: it outputs out r r' only if the reader of its own table returns data in Gd, and does so but for chance 2^-8. -/
theorem mine' (hon : Θ.Pinned) (lk : 2 ^ 256 ≤ Fintype.card S.Link) (L L' : Lp G) (ν : ℕ ↪ S.Cl)
    (sh : S.Rec → S.Rec → Θ.Sh) (met : ∀ r r', L.Gives r → L'.Gives r' → Θ.Spelt Gd (sh r r'))
    {O : Type} (out : S.Rec → S.Rec → O) (idle : O) : ∃ m, let c := Θ.closer' d0 G m; let W := Θ.wide' d0 G m
    ∃ p : Wp W.W W.A O, p.Costs (fun w => (W.flds w).length) (2 ^ 101) (2 ^ 102) ∧
      p.OutsT (fun tb o => o = idle ∨ ∃ r r', L.Gives r ∧ L'.Gives r' ∧ o = out r r' ∧ Θ.Gives d0 Gd G m (tb ∘ c.call)) (fun _ => none) ∧
      ∀ k : W.calls.Tab → O → Prop, (∀ tb r r', L.Gives r → L'.Gives r' → W.Asked tb r → W.Asked tb r' →
        (∀ y z, Θ.At (sh r r') y z → c.seals.V9 (tb ∘ c.call) y) → k tb (out r r')) →
      1 - 1 / 2 ^ 8 ≤ p.val (fun _ => W.μ) (fun tb o => ind (k tb o)) fun _ => none := by
  let M := fun (L : Lp G) (c : Fin 2) => {r | Made L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13)) r ∧ L.Gives r}
  have f : ∀ L c, (M L c).Finite := fun L c => (Made.finite L.id L.hd L.nv (fun l n => (L.dg l, ν (2 * n + c))) (2 ^ (32 + 1 + 13))).subset fun _ h => h.1
  obtain ⟨m, h⟩ := ((Filter.eventually_all_finite ((f L 0).image2 sh (f L' 1))).2 fun x m => Θ.shut1' d0 Gd G hon x (by
    obtain ⟨r, a, r', b, rfl⟩ := m; exact met r r' a.2 b.2)).exists
  refine ⟨m, ?_⟩
  intro c W
  let Q := fun (tb : W.calls.Tab) (z : S.Rec × S.Rec) => L.Gives z.1 ∧ L'.Gives z.2 ∧ W.Asked tb z.1 ∧ W.Asked tb z.2 ∧
    ∀ y i, Θ.At (sh z.1 z.2) y i → c.seals.V9 (tb ∘ c.call) y
  have r : Wp.Reach (fun _ => W.μ) (fun w => (W.flds w).length ≤ 2) (fun _ => none) (2 ^ 101) (3 / 2 ^ 10)
      fun tb => (∃ z, Q tb z) ∧ (Θ.Clean d0 G m (tb ∘ c.call) → Θ.Gives d0 Gd G m (tb ∘ c.call)) :=
    ((L.reach ν 0 _ m _ fun _ _ _ _ _ => rfl).bind (fun _ => And.left) (by positivity) fun t1 g1 ⟨r, a1, a2, a3⟩ =>
      (L'.reach ν 1 _ m t1 fun _ _ _ _ _ => g1.2 _ fun x => absurd (x.2.2 _ _ _ _ _ _ rfl) (by decide)).bind (fun _ => And.left) (by positivity)
        fun t2 g2 ⟨r', b1, b2, b3⟩ => (h _ ⟨r, ⟨a1, a2⟩, r', ⟨b1, b2⟩, rfl⟩ t2 fun l => (g2.2 _ fun x => x.2.1 l rfl).trans (g1.2 _ fun x => x.2.1 l rfl)).mono
          (by rintro _ ⟨_, rfl⟩; exact Nat.zero_le _) le_rfl le_rfl fun t3 g3 v => ⟨⟨(r, r'), a2, b2, (a3.grow g2).grow g3, b3.grow g3, v.1⟩, v.2⟩).le
      (by norm_num) (by norm_num)
  have r' := (Wires.reach_inv (V := c.seals.V) (fun _ => W.μ) ⟨c.call, c.beside.inj⟩ (fun _ => rfl) (by positivity)
    ((Θ.lists d0).names_safe c.seals.V c.fmt c.grinds) r).le (ε' := 1 / 2 ^ 8) le_rfl (by
      have lk : (2 : ℝ) ^ 256 ≤ Fintype.card c.seals.V.Lab := by exact_mod_cast lk
      have : (2 * ((2 ^ 101 : ℕ) : ℝ) ^ 2 + (2 ^ 101 : ℕ)) / Fintype.card c.seals.V.Lab ≤ (2 * ((2 ^ 101 : ℕ) : ℝ) ^ 2 + (2 ^ 101 : ℕ)) / 2 ^ 256 := by gcongr
      refine (add_le_add le_rfl (add_le_add le_rfl this)).trans ?_
      norm_num)
  let Q' := fun tb z => Q tb z ∧ Θ.Gives d0 Gd G m (tb ∘ c.call)
  obtain ⟨p, a, b, e⟩ := r'.run' (fun tb => (pick (Q' tb)).elim idle fun z => out z.1 z.2)
    (G := fun tb o => o = idle ∨ ∃ r r', L.Gives r ∧ L'.Gives r' ∧ o = out r r' ∧ Θ.Gives d0 Gd G m (tb ∘ c.call)) fun tb => by
      cases x : pick (Q' tb) with
      | none => exact .inl rfl
      | some z => exact .inr ⟨_, _, (pick_mem x).1.1, (pick_mem x).1.2.1, rfl, (pick_mem x).2⟩
  refine ⟨p, a.costs (fun _ => id) (by norm_num), b, fun k hk => e k fun tb q => ?_⟩
  have q' : ∃ z, Q' tb z := q.1.1.imp fun _ y => ⟨y, q.1.2 q.2⟩
  rw [pick, dif_pos q']
  obtain ⟨⟨x1, x2, x3, x4, x5⟩, -⟩ := q'.choose_spec
  exact hk _ _ _ x1 x2 x3 x4 x5
end Types
end LoggedLedger
#print axioms LoggedLedger.Types.mine'
