import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Core.Proof.Tables
import Common.OracleGames.Proof.Relabel
/-! # The simulated game of Vrf.Aborts is hybrid 0 -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Quantum Streams Qrom Claims
namespace Sim
section Fixed
variable {Z Z' Q α β σ τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} (g : (z : Z) → V z)
theorem map (p : Prog Z V α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f := Common.Hop.fixed_bind g p _
theorem ret (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem draw (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem ask (z : Z) : fixed g (call z : Prog Z V _) = .pure (g z) := rfl
theorem leaves {E : α → Prop} {p : Prog Z V α} (h : Leaves E p) : ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret a => intro b hb; rwa [(PMF.mem_support_pure_iff ..).1 hb]
  | draw p k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
theorem renamed (e : Z' → Z) (m : (z : Z') → V (e z) → V' z) (p : Prog Z' V' α) :
    fixed g (Common.renamed e m p) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
/-- Two hosts on two tables, of which the second follows the first. -/
theorem follows (g' : (z : Z') → V' z) {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)}
    (abs : σ → τ) {Inv : τ → Prop} (keep : ∀ x t, Inv t → Leaves (Inv ·.2) (h' x t))
    (e : ∀ x s, Inv (abs s) → (fixed g (h x s)).map (fun r => (r.1, abs r.2)) = fixed g' (h' x (abs s))) (p : Prog Q R α) :
    ∀ s, Inv (abs s) → (fixed g (p.serve h s)).map Prod.fst = (fixed g' (p.serve h' (abs s))).map Prod.fst := by
  induction p with
  | ret a => intro s _; exact (PMF.pure_map _ (a, s)).trans (PMF.pure_map Prod.fst (a, abs s)).symm
  | draw p k ih => intro s hs; exact (PMF.map_bind ..).trans ((congrArg p.bind (funext fun b => ih b s hs)).trans (PMF.map_bind ..).symm)
  | ask x k ih =>
    intro s hs
    show (fixed g (h x s >>= _)).map _ = (fixed g' (h' x (abs s) >>= _)).map _
    rw [Common.Hop.fixed_bind, Common.Hop.fixed_bind, ← e x s hs, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine bind_congr_support _ fun r hr => ih r.1 r.2 ?_
    exact leaves g' (keep x _ hs) (r.1, abs r.2) (e x s hs ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
end Fixed

variable {P : Params}
abbrev Split (P : Params) : Bytes ⊕ Bytes → Type := Two (fun _ => P.Stream) fun _ => P.Stream
def place (P : Params) (p : Bytes) : Bytes ⊕ Bytes := if kind P p = .hash 1 then .inr p else .inl p
def read : (c : Bytes ⊕ Bytes) → Split P c → P.Stream | .inl _, v => v | .inr _, v => v
/-- The one table that two tables make. -/
def joined (g : Qrom.Table (Split P)) (p : Bytes) : P.Stream := read (place P p) (g (place P p))
theorem joined_one (g : Qrom.Table (Split P)) {p} (h : kind P p = .hash 1) : joined g p = g (.inr p) := by
  have (c) (e : c = .inr p) : read c (g c) = g (.inr p) := by subst e; rfl
  exact this _ (if_pos h)
theorem joined_other (g : Qrom.Table (Split P)) {p} (h : kind P p ≠ .hash 1) : joined g p = g (.inl p) := by
  have (c) (e : c = .inl p) : read c (g c) = g (.inl p) := by subst e; rfl
  exact this _ (if_neg h)
theorem split {α : Type} (p : Hashing P α) : (rom P).law p =
    (Aborts.world (X := Bytes) (Y := P.Stream) (rom P)).law (Common.renamed (place P) (fun z => read (place P z)) p) := by
  refine .trans ?_ (Proof.law_random_two (fun _ => unif P.Stream) (fun _ => unif P.Stream) _).symm
  rw [rom, Env.law_random, Env.law_random]
  refine (lazy_renamed (fun a b e => ?_) (fun z => ?_) p (fun _ => none) (fun _ => none) fun _ => rfl).symm
  · simpa [place, apply_ite (Sum.elim id id)] using congrArg (Sum.elim id id) e
  · generalize place P z = c; cases c <;> exact PMF.map_id _

abbrev Points (P : Params) := List (Bytes × P.Stream)
abbrev aborts := Aborts.host (V := fun _ : Bytes => P.Stream) (Z := Bytes) fun r : Walk.Request P => Walk.simulate r.2
/-- What a verdict adds to the programmed points. -/
def note (u : Walk.Known P) (l : Points P) : Verdict P → Hashing P (Points P)
  | .passed y _ => (fun σ => (u.point y, overBits σ fun j => decide (Odd (y.1 j))) :: l) <$> sample (unif P.Stream)
  | _ => pure l
variable (g : Qrom.Table (Split P)) (g' : Bytes → P.Stream)
theorem attempt (r : Walk.Request P) (s : Points P × ℕ) : fixed g (aborts (.attempt r) s) =
    ((ends P).map r.2.judge).bind fun v => (fixed g' (note r.2 s.1 v)).map fun l => (v, l, s.2 + 1) := by
  show fixed g (_ <$> sample _) = _
  rw [map, draw, PMF.bind_map]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun e => ?_))
  dsimp only [Function.comp]
  show (unif P.Stream >>= fun s => _).map _ = _
  generalize r.2.judge e = v
  cases v
  case passed => simp only [note, map, draw, PMF.map_comp]; exact PMF.map_comp ..
  all_goals exact (PMF.map_comp ..).trans ((PMF.bind_const ..).trans (PMF.pure_map (fun l => (_, l, s.2 + 1)) s.1).symm)
theorem attempts (r : Walk.Request P) (as : List ℕ) : ∀ s : Points P × ℕ,
    (fixed g ((untilBody (fun _ => call (R := Answers P) (.attempt r)) as).serve aborts s)).map (fun z => (z.1, z.2.1)) =
    (fixed g' (untilBody (fun _ => sample ((ends P).map r.2.judge)) as)).bind fun z =>
      (fixed g' (z.2.foldlM (note r.2) s.1)).map (z, ·) := by
  induction as with
  | nil => intro s; simp [untilBody, ret, PMF.pure_map]
  | cons a as ih =>
    intro s
    simp only [untilBody, serve_seq, serve_call, Common.Hop.fixed_bind, draw, attempt g g', PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun e => ?_)
    dsimp only [Function.comp]
    generalize r.2.judge e = v
    by_cases hv : v.body.isSome
    · simp [hv, ret, PMF.map, Function.comp_def]
    · simp only [if_neg hv, Common.serve_map, map, PMF.bind_map, PMF.map_comp, List.foldlM_cons, Common.Hop.fixed_bind, Function.comp_def, PMF.map_bind]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun l => ?_)
      have := congrArg (PMF.map fun z => ((z.1.1, v :: z.1.2), z.2)) (ih (l, s.2 + 1))
      simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def] using this
theorem routed (p : Bytes) (s : Points P × ℕ) (h : ∀ e ∈ s.1, kind P e.1 = .hash 1) :
    fixed g ((route P p).serve aborts s) = (fixed (joined g) (lookup call (s.1, []) p)).map (·, s) := by
  unfold route lookup
  split_ifs with k
  · rw [serve_call]
    refine (map g _ _).trans (congrArg _ ?_)
    dsimp only
    rw [show (fun x : Bytes × P.Stream => @decide (x.1 = p) (propDecidable _)) = fun x => decide (x.1 = p) from
      funext fun _ => by congr]
    generalize s.1.find? _ = o
    cases o
    exacts [congrArg PMF.pure (joined_one g k).symm, rfl]
  · rw [List.find?_eq_none.2 fun e he => by simpa using fun c : e.1 = p => k (c ▸ h e he), serve_call]
    exact (map g _ _).trans (congrArg _ (congrArg PMF.pure (joined_other g k).symm))
theorem pk_length (k : Public P) : k.pk.length = P.offset 7 := keyBytes_length k.K k.K7
theorem plain (k : Public P) (x : Input) {t : Fin 256} (ht : t ≠ 1) (d : Bytes) (s : Points P × ℕ) :
    fixed g ((route P (hashIn P k.pk x t d)).serve aborts s) = .pure (joined g (hashIn P k.pk x t d), s) := by
  have : kind P (hashIn P k.pk x t d) ≠ .hash 1 := by rw [kind_hash (pk_length k)]; simpa using ht
  rw [route, if_neg this, serve_call, joined_other g this]; rfl
theorem notes_keep (u : Walk.Known P) (hu : u.pk.length = P.offset 7) (vs : List (Verdict P)) :
    ∀ l : Points P, (∀ e ∈ l, kind P e.1 = .hash 1) → Leaves (fun l => ∀ e ∈ l, kind P e.1 = .hash 1) (vs.foldlM (note u) l) := by
  induction vs with
  | nil => exact fun l h => h
  | cons v vs ih =>
    intro l h
    refine Hop.leaves_bind (P := fun l => ∀ e ∈ l, kind P e.1 = .hash 1) ?_ ih
    cases v
    case passed => exact fun σ => List.forall_mem_cons.2 ⟨kind_hash hu .., h⟩
    all_goals exact h
abbrev Held (P : Params) := (Public P × Unit × Vec P.n6) × Notes P
/-- The host of hybrid 0. -/
def outer : (x : Bytes ⊕ Ask) → Held P → Hashing P (Reply P x × Held P) :=
  (simCode (J := Unit) (D := Unit × Vec P.n6) (fun _ => (fun k => (k.1, (), k.2.k)) <$> idealKey P) (fun _ p => (fun s => s) <$> call p) fun d x => do
    let w := dot P (inputVec P (← hash P d.1.pk x 0 [])) d.2.2
    pure (claimOf P w, digits P w)).host
def inner : (x : Bytes ⊕ Ask) → Key P × Memo P → Prog (Calls P) (Answers P) (Reply P x × Key P × Memo P) :=
  (honest (route P) (fun r _ _ => call (R := Answers P) (.attempt r)) true
    ((idealKey P).via fun p => call (R := Answers P) (.other p))).host
def seen (u : (Key P × Memo P) × Points P × ℕ) : Held P := ((u.1.1.1, (), u.1.1.2.k), u.2.1, u.1.2)
def finish (u : Walk.Known P) (rep : List Bool) (rnd : Seed) (s : Notes P) : Hashing P ((Option Bytes × Leak P) × Notes P) := do
  let r ← untilBody (fun _ => sample ((ends P).map u.judge)) (List.range 4096)
  let l ← r.2.foldlM (note u) s.1
  let a := (r.1.map (· ++ u.claim), rep, some u.claim, r.2)
  pure (a, l, ((u.x, rnd), a) :: s.2)
theorem judge_mk (K K7 pk x b c) : Walk.Known.judge (P := P) ⟨K, K7, pk, x, b, c⟩ = judge K K7 b c := by rw [Walk.Known.judge]
theorem simProve_eq (H : Bytes → Hashing P P.Stream) (claim : Input → Hashing P (Option Bytes)) (k : Public P) (x rnd s) :
    simProve H claim k x rnd s = (s.2.find? (·.1 = (x, rnd))).elim (do
      let σ ← H (hashIn P k.pk x 0 []); let o ← claim x
      o.elim (pure ((none, k.repeats, none, []), s.1, ((x, rnd), none, k.repeats, none, []) :: s.2)) fun c =>
        finish ⟨k.K, k.K7, k.pk, x, inputVec P σ, c⟩ k.repeats rnd s) fun e => pure (e.2, s) := by
  unfold simProve finish
  generalize List.range 4096 = as
  generalize s.2.find? _ = o
  cases o with
  | some e => rfl
  | none =>
    refine congrArg (_ >>= ·) (funext fun σ => congrArg (_ >>= ·) (funext fun o => ?_))
    cases o with
    | none => rfl
    | some c =>
      simp only [Option.elim]
      rw [judge_mk]
      refine bind_congr fun r => ?_
      refine congrArg (fun f => List.foldlM f s.1 r.2 >>= _) ?_
      funext l v; cases v
      case passed => simp only [note, Walk.Known.point]
      all_goals rfl
theorem finish_keeps (u : Walk.Known P) (hu : u.pk.length = P.offset 7) (rep rnd) (s : Notes P) (h : ∀ e ∈ s.1, kind P e.1 = .hash 1) :
    Leaves (fun r => ∀ e ∈ r.2.1, kind P e.1 = .hash 1) (finish u rep rnd s) := by
  unfold finish
  generalize List.range 4096 = as
  exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => Hop.leaves_bind (notes_keep u hu r.2 _ h) fun _ h => h
attribute [local irreducible] finish in
theorem keeps (x) (t : Held P) (h : ∀ e ∈ t.2.1, kind P e.1 = .hash 1) :
    Leaves (fun r => ∀ e ∈ r.2.2.1, kind P e.1 = .hash 1) (outer x t) := by
  rcases x with p | e | (⟨i, x, rnd⟩ | i) | e
  · exact Hop.leaves_map _ fun _ => h
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => h
  · refine Hop.leaves_bind (P := fun r : _ × Notes P => ∀ e ∈ r.2.1, kind P e.1 = .hash 1) ?_ fun _ h => h
    rw [simProve_eq]
    generalize t.2.2.find? _ = o
    cases o with
    | some e => exact h
    | none =>
      refine Hop.leaves_bind (Hop.leaves_true _) fun σ _ => Hop.leaves_bind (Hop.leaves_true _) fun c _ => ?_
      cases c with
      | none => exact h
      | some c =>
        simp only [Option.elim]
        have := finish_keeps ⟨t.1.1.K, t.1.1.K7, t.1.1.pk, x, inputVec P σ, c⟩ (pk_length t.1.1) t.1.1.repeats rnd t.2 h
        assumption
  · exact h
  · exact e.elim
theorem proves (k : Key P) (m : Memo P) (s : Points P × ℕ) (x : Input) (rnd : Seed) :
    (fixed g ((proveBy (route P) (fun r _ _ => call (R := Answers P) (.attempt r)) k x rnd).serve aborts s)).map
      (fun r => (r.1, r.2.1, ((x, rnd), r.1) :: m)) = let σ := joined g (hashIn P k.1.pk x 0 [])
    fixed (joined g) ((claimOf P (dot P (inputVec P σ) k.2.k)).elim
      (pure ((none, k.1.repeats, none, []), s.1, ((x, rnd), none, k.1.repeats, none, []) :: m)) fun c =>
        finish ⟨k.1.K, k.1.K7, k.1.pk, x, inputVec P σ, c⟩ k.1.repeats rnd (s.1, m)) := by
  rw [proveBy, serve_seq, Common.Hop.fixed_bind, plain g _ _ (by decide), PMF.pure_bind]
  dsimp only
  cases claimOf P (dot P (inputVec P (joined g (hashIn P k.1.pk x 0 []))) k.2.k) with
  | none => exact PMF.pure_map ..
  | some c =>
    have := congrArg (PMF.map fun z : (Option Bytes × List (Verdict P)) × Points P =>
        let a : Option Bytes × Leak P := (z.1.1.map (· ++ c), k.1.repeats, some c, z.1.2); (a, z.2, ((x, rnd), a) :: m))
      (attempts g (joined g) (k.2, ⟨k.1.K, k.1.K7, k.1.pk, x, inputVec P (joined g (hashIn P k.1.pk x 0 [])), c⟩) (List.range 4096) s)
    simp only [finish, Option.elim, serve_seq, serve_pure, Common.Hop.fixed_bind, ret, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def] at this ⊢
    exact this
theorem step (x) (u : (Key P × Memo P) × Points P × ℕ) (h : ∀ e ∈ u.2.1, kind P e.1 = .hash 1) :
    (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (inner x u.1).serve aborts u.2)).map (fun r => (r.1, seen r.2)) =
      fixed (joined g) (outer x (seen u)) := by
  obtain ⟨⟨k, m⟩, s⟩ := u
  rcases x with p | e | (⟨i, x, rnd⟩ | i) | e
  · show (fixed g (_ <$> (((·, (k, m)) <$> route P p : Prog _ _ (P.Stream × _)).serve aborts s))).map _ =
      fixed _ ((·, seen ((k, m), s)) <$> lookup (fun p => (fun s => s) <$> call p) (s.1, m) p : Prog _ _ (P.Stream × _))
    simp only [Common.serve_map, map, routed g p s h, PMF.map_comp, lookup]
    cases s.1.find? (·.1 = p) <;> rfl
  · simp [inner, outer, honest, simCode, map, Common.Hop.fixed_bind, plain, ask, seen, Lattice.hash, PMF.pure_map]
  · let f (r : (Option Bytes × Leak P) × Notes P) : (Option Bytes × Leak P) × Held P := (r.1, (k.1, (), k.2.k), r.2)
    refine .trans ?_ (map (joined g) (simProve _ _ k.1 x rnd (s.1, m)) f).symm
    simp only [simProve_eq, inner, honest, if_true]
    cases m.find? (·.1 = (x, rnd)) with
    | some e => simp [ret, PMF.pure_map, seen, f]
    | none =>
      refine .trans ?_ (congrArg (PMF.map f) (proves g k m s x rnd))
      rw [map]
      refine (congrArg _ (congrArg _ ((congrArg _ (Common.serve_map ..)).trans (map ..)))).trans ?_
      simp only [PMF.map_comp]; rfl
  · exact (congrArg _ (ret ..)).trans (PMF.pure_map ..)
  · exact e.elim
theorem after (D : Player P Prop) (k : Key P) : (fixed g ((outside P D k).serve aborts ([], 0))).map Prod.fst =
    (fixed (joined g) ((D fun _ => k.1.pk).serve outer ((k.1, (), k.2.k), [], []))).map Prod.fst := by
  refine .trans ?_ (follows g (joined g) seen (Inv := fun t => ∀ e ∈ t.2.1, kind P e.1 = .hash 1) keeps (step g) _
    ((k, []), [], 0) (by simp [seen]))
  show (fixed g (((D fun _ => k.1.pk).serve inner (k, []) >>= fun r => pure r.1).serve aborts ([], 0))).map _ = _
  simp only [serve_seq, serve_serve_pair, serve_pure, Common.Hop.fixed_bind, map, ret, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    Function.comp_def]
  rfl
variable [NeZero P.q]
abbrev zero (P : Params) [NeZero P.q] := hybrid P (J := Unit) 0 (fun _ _ s => s) fun _ _ U => U
theorem first : (fixed g (left (idealKey P))).map (fun k => ((fun _ => k.1.pk, (k.1, (), k.2.k), [], []) : _ × Held P)) =
    fixed (joined g) ((zero P).first ()) := by
  have a : sharedAt (joined g) = sharedAt fun p => g (.inl p) :=
    congrArg (Shared.draw P) (funext fun i => joined_other g (by rw [kind_matrix]; simp))
  have b (d) : joined g (xofIn P 2 d) = g (.inl (xofIn P 2 d)) := joined_other g (by simp)
  have c (g : Bytes → P.Stream) : fixed g (shared P) = .pure (sharedAt g) := by
    simpa [ret] using fixed_shared_bind g pure
  have l {α : Type} (p : Hashing P α) : fixed g (left p) = fixed (fun p => g (.inl p)) p := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg p.bind (funext ih)
    | ask z k ih => exact ih _
  rw [l]
  have d (g : Bytes → P.Stream) : fixed g ((shared P).via fun p => (fun s => s) <$> call p) = fixed g (shared P) := rfl
  simp only [zero, hybrid, simCode, idealKey, keyFrom, xof, map, Common.Hop.fixed_bind, draw, ret, ask, c, d, a, b, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  have m (U K : Head P) : Head.mix 0 U K = K := rfl
  refine congrArg _ (funext fun S => ?_)
  conv_rhs => enter [2, U]; rw [m]
  exact (PMF.bind_const ..).symm
theorem tables (D : Player P Prop) :
    fixed g (Prod.fst <$> (left (idealKey P) >>= fun k => (outside P D k).serve aborts ([], 0))) =
      fixed (joined g) ((zero P).run D ()) := by
  rw [Code.run, map, Common.Hop.fixed_bind, Common.Hop.fixed_bind, PMF.map_bind, ← first g]
  refine .trans (congrArg _ (funext fun k => (after g D k).trans ?_)) (PMF.bind_map ..).symm
  exact (map (joined g) ((D fun _ => k.1.pk).serve outer ((k.1, (), k.2.k), [], [])) Prod.fst).symm
omit [NeZero P.q] in
theorem sim_eq (D : Player P Prop) : simGame P D = (Aborts.world (X := Bytes) (Y := P.Stream) (rom P)).Pr
    (Prod.fst <$> (left (idealKey P) >>= fun k => (outside P D k).serve aborts ([], 0))) := by
  rw [Env.Pr, Env.law_map, PMF.map_apply, simGame, Aborts.simulated, Core.mass, PMF.toOuterMeasure_apply]
  exact congrArg _ (tsum_congr fun r => by simp [Set.indicator]; rfl)
end Sim
theorem simulated : Simulated := fun P _ _ D _ _ _ _ _ _ => by
  show simGame P D = ((rom P).law ((Sim.zero P).run D ()) True).toReal
  rw [Sim.sim_eq, Sim.split]
  have w : Whole (Aborts.world (X := Bytes) (Y := P.Stream) (rom P)) :=
    Proof.whole_beside (Proof.whole_random _) (Proof.whole_random _)
  rw [← Env.Pr]
  refine Proof.pr_eq (Proof.whole_tabled w _) fun g => ?_
  rw [Sim.tables, Sim.renamed]; rfl
end Vrf.Lattice.Secrecy
