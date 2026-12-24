import Vrf.Vole.Padded.Proof.Twin
import Vrf.Nizk.Proof.Counts
/-! From the form that is handed the messages to the form that pads them. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Nizk Prog

theorem serve_abs_same {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (p : Prog Q R α) (s : σ) :
    ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw l k ih => exact Same.right (sample l) fun b => ih b s
  | ask x k ih =>
    rw [ask_eq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind]
    refine (Same.right (h x s) fun r => ih r.1 r.2).trans ?_
    have := (e x s).left fun r => (k r.1).serve h' r.2
    rwa [bind_map_left] at this
theorem mem_take_filterMap {α β : Type} {l : List α} {f : α → Option β} {t : ℕ} {a b} (h : a ∈ l.take t) (e : f a = some b) :
    b ∈ (l.filterMap f).take t :=
  (List.prefix_take_iff.2 ⟨(List.take_prefix t l).filterMap f, (List.length_filterMap_le _ _).trans (List.length_take_le _ _)⟩).subset
    (List.mem_filterMap.2 ⟨a, h, e⟩)

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (F : Faker O)
  {St W K G α : Type} {RG : G → Type} (U : Outer R St W K) (once : Prop) (t : ℕ)
namespace Padded
abbrev Entry := {x : (St × W) × Bits S.Wit × R.Say // U.rel x.1.1 x.1.2 ∧ x.2 ∈ (U.wit x.1.1 x.1.2).support} × Option (O.Made F)
abbrev Mem := List (Entry O F U) × Log V × Log V
def outer (n : Mem O F U) : List (St × W) × (O.system F U once t).State :=
  (n.1.map (·.1.1.1), ⟨n.1.map fun x => (x.1.1.1.1, x.2), n.1.map (·.1.1.1.1), n.2.1, n.2.2, False, False⟩)
def inner (n : Mem O F U) : List ((R.St × R.Say) × Bits S.Wit) × (O.system F (Outer.hiding (Outer.leak R)) once t).State :=
  (n.1.map fun x => ((U.st x.1.1.1.1, x.1.1.2.2), x.1.1.2.1),
    ⟨n.1.map fun x => ((U.st x.1.1.1.1, x.1.1.2.2), x.2), n.1.map fun x => (U.st x.1.1.1.1, x.1.1.2.2), n.2.1, n.2.2, False, False⟩)
/-- The simulated world with the prover's messages, which keeps all that either system keeps. -/
def host : (c : Ask G Z St W) → Mem O F U → World RG V (c.Reply RG V (Proof O) × Mem O F U)
  | .other g, n => (·, n) <$> call (Sum.inl g)
  | .hash z, n => own (match n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z with
    | some v => pure (v, n.1, ⟨z, v⟩ :: n.2.1, n.2.2)
    | none => (fun v => (v, n.1, ⟨z, v⟩ :: n.2.1, ⟨z, v⟩ :: n.2.2)) <$> call z)
  | .prove s w, n => if h : U.rel s w then sample (U.wit s w) >>= fun y => if h' : y ∈ (U.wit s w).support then
      (fun r => (r.1.map (·.π), (⟨((s, w), y), h, h'⟩, r.1) :: n.1, n.2.1, r.2)) <$> own (record (O.fake F (U.st s, y.2)) n.2.2)
      else pure (none, n) else pure (none, n)
variable {once t} (ho : ¬ once)
include ho
theorem simulate_eq {St W K : Type} (U : Outer R St W K) (s l) : (O.system F U once t).simulate s l =
    sample (U.fake s) >>= fun y => (fun m => (m.map (·.π), (s, m) :: l)) <$> O.fake F (U.st s, y) := by
  have : (l.find? fun y : St × Option (O.Made F) => decide (once ∧ U.st y.1 = U.st s)) = none :=
    List.find?_eq_none.2 fun _ _ => by simp [ho]
  simp only [Ops.system, this]; rfl
theorem own_simulate {St W K : Type} (U : Outer R St W K) (s l L) :
    (own (record ((O.system F U once t).simulate s l) L) : World RG V _) = sample (U.fake s) >>= fun y =>
      (fun r => ((r.1.map (·.π), (s, r.1) :: l), r.2)) <$> own (record (O.fake F (U.st s, y)) L) := by
  have (l : List (St × Option (O.Made F))) : (own (record (sample (U.fake s) >>= fun y =>
      (fun m => (m.map (·.π), (s, m) :: l)) <$> O.fake F (U.st s, y)) L) : World RG V _) = sample (U.fake s) >>= fun y =>
      (fun r => ((r.1.map (·.π), (s, r.1) :: l), r.2)) <$> own (record (O.fake F (U.st s, y)) L) := by
    simp only [record, own, serve_seq, serve_sample, bind_map_left, via_bind, via_sample, serve_map, via_map]
  rw [simulate_eq O F ho]; exact this l
theorem map_simulate {St W K β : Type} (U : Outer R St W K) (s) (u : (O.system F U once t).State) (f : _ → β) :
    f <$> (O.system F U once t).idealHost (RG := RG) true (.simulate s) u = sample (U.fake s) >>= fun y => (fun r =>
      f (r.1.map (·.π), { u with sim := (s, r.1) :: u.sim, simulated := s :: u.simulated, log := r.2 })) <$>
        own (record (O.fake F (U.st s, y)) u.log) := by
  have aux : ∀ {A B C D E : Type} (p : World RG V A) (k : A → World RG V B) (g : B → C) (g' : C → D) (f : D → E),
      f <$> g' <$> (p >>= fun y => g <$> k y) = p >>= fun y => (fun r => f (g' (g r))) <$> k y := by
    intros; simp only [_root_.map_bind, Functor.map_map]
  rw [System.idealHost, own_simulate O F ho]
  exact aux ..
theorem outer_same (hp : U.Padded) (B : Asker RG V St W (Proof O) α) :
    ((fun r => ((r.1, (outer O F U once t r.2).1), (outer O F U once t r.2).2)) <$> B.serve (host O F U) ([], [], [])).Same
      ((O.system F U once t).ideal true ((O.system F U once t).forget B)) := by
  rw [System.ideal, System.forget, serve_serve_pair]
  have := (serve_abs_same (outer O F U once t) (h := host (RG := RG) O F U) (h' := fun x u =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((O.system F U once t).forgetHost x u.1).serve ((O.system F U once t).idealHost true) u.2)
    (fun c n => ?_) B ([], [], [])).map fun r => ((r.1, r.2.1), r.2.2)
  · rwa [Functor.map_map] at this
  cases c with
  | other g => exact .refl _
  | hash z =>
    refine .of_eq ?_
    have : (O.system F U once t).set (outer O F U once t n).2.sim z = n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z :=
      List.findSome?_map
    simp only [host, System.forgetHost, serve_map, serve_call, System.idealHost, System.query, this]
    cases n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z <;> rfl
  | prove s w =>
    simp only [host, System.forgetHost]
    by_cases h : U.rel s w
    swap
    · rw [dif_neg h, if_neg fun e : (O.system F U once t).Admits _ s w => h e.1]; exact .refl _
    rw [dif_pos h, if_pos (show (O.system F U once t).Admits _ s w from ⟨h, fun o => (ho o).elim⟩), _root_.map_bind]
    let g := fun r : Option (O.Made F) × Log V => ((r.1.map (·.π), (s, w) :: (outer O F U once t n).1,
      ⟨(s, r.1) :: (outer O F U once t n).2.sim, s :: (outer O F U once t n).2.simulated, n.2.1, r.2, False, False⟩) :
      Option (Proof O) × List (St × W) × (O.system F U once t).State)
    refine (Same.sample_right _ (f' := fun y => g <$> own (record (O.fake F (U.st s, y.2)) n.2.2)) fun y hy => ?_).trans ?_
    · rw [dif_pos hy, Functor.map_map]; exact .refl _
    have a := ((((Same.sample_map (U.wit s w) Prod.snd fun y => O.fake F (U.st s, y)).symm.trans
      (fake_same O F (U.st s) (hp s w h))).serve (fun z L => (fun v => (v, (⟨z, v⟩ :: L : Log V))) <$> call z) n.2.2).via
      fun z => call (R := Two RG V) (Sum.inr z)).map g
    refine (Same.of_eq ?_).trans (a.trans (.of_eq ?_))
    · simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, _root_.map_bind]; rfl
    · simp only [serve_map, serve_call, map_simulate O F ho, serve_seq, serve_sample, bind_map_left,
        via_bind, via_sample, _root_.map_bind, via_map, Functor.map_map]
      rfl
variable (hh : U.Honest) (hc : U.Cuts)
include hh hc
theorem admits {s w y} (h : U.rel s w) (hy : y ∈ (U.wit s w).support) (L) : (O.system F (Outer.hiding (Outer.leak R)) once t).Admits L (U.st s, y.2) y.1 :=
  ⟨⟨hh s w h y hy, fun y' e => by
    obtain rfl : y' = (y.1, y.2) := (PMF.mem_support_pure_iff _ _).1 e
    exact (hc s w h y hy).2⟩, fun o => (ho o).elim⟩
theorem inner_same (B : Asker RG V St W (Proof O) α) :
    ((fun r => ((r.1, (inner O F U once t r.2).1), (inner O F U once t r.2).2)) <$> B.serve (host O F U) ([], [], [])).Same
      ((O.system F (Outer.hiding (Outer.leak R)) once t).ideal true ((O.system F (Outer.hiding (Outer.leak R)) once t).forget (U.leaking B))) := by
  rw [System.ideal, System.forget, serve_serve_pair, Outer.leaking, serve_via]
  refine (Same.of_eq ?_).trans ((serve_abs_same (inner O F U once t) (h := host (RG := RG) O F U) (fun c n => ?_) B
    ([], [], [])).map fun r => ((r.1, r.2.1), r.2.2))
  · rw [Functor.map_map]
  cases c with
  | other g => exact .refl _
  | hash z =>
    refine .of_eq ?_
    have : (O.system F (Outer.hiding (Outer.leak R)) once t).set (inner O F U once t n).2.sim z =
        n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z := List.findSome?_map
    simp only [host, System.forgetHost, serve_map, serve_call, System.idealHost, System.query, this]
    cases n.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.h z <;> rfl
  | prove s w =>
    simp only [host]
    by_cases h : U.rel s w
    swap
    · rw [dif_neg h, if_neg h]; exact .refl _
    rw [dif_pos h, if_pos h, _root_.map_bind, serve_seq, serve_sample, bind_map_left]
    refine Same.sample_right _ fun y hy => ?_
    simp only [dif_pos hy, serve_call, System.forgetHost, if_pos (admits O F U ho hh hc h hy _), serve_map,
      map_simulate O F ho, Functor.map_map]
    refine (Same.of_eq ?_).trans ((Same.sample_pure y.2 _).symm.map _)
    rw [Functor.map_map]; rfl
theorem real_same (B : Asker RG V St W (Proof O) α) :
    ((O.system F U once t).real B).Same ((O.system F (Outer.hiding (Outer.leak R)) once t).real (U.leaking B)) := by
  have form : ∀ {St W K : Type} (U : Outer R St W K) (B : Asker RG V St W (Proof O) α), (O.system F U once t).real B = B.via fun
      | .other g => call (Sum.inl g) | .hash z => call (Sum.inr z)
      | .prove s w => if U.rel s w then own ((O.system F U once t).prove s w) else pure none := fun U B =>
    serve_fst (Inv := fun _ => True) (fun _ _ _ => Common.Hop.leaves_true _) (fun c L _ => by
      cases c with
      | prove s w =>
        have : (O.system F U once t).Admits L s w ↔ U.rel s w := ⟨And.left, fun h => ⟨h, fun o => (ho o).elim⟩⟩
        simp only [System.realHost, this]; split_ifs <;> simp
      | _ => rfl) B trivial
  rw [form, form, Outer.leaking, via_via]
  refine Same.via_host _ fun c => ?_
  cases c with
  | prove s w =>
    dsimp only
    split_ifs with h
    · simp only [Ops.system, own_bind, own_sample, via_bind, via_sample, via_call]
      refine Same.sample_right _ fun y hy => ?_
      rw [if_pos (admits O F U (t := t) ho hh hc h hy []).1]
      exact (Same.sample_pure (y.1, y.2) fun a => own (O.prove (U.st s, a.2) a.1)).symm
    · exact .refl _
  | _ => exact .refl _
theorem slack_le (hi : Function.Injective U.st) (hp : U.Padded) (E : Env (G ⊕ Z) (Two RG V)) (B : Asker RG V St W (Proof O) Prop) :
    (O.system F U once t).slack E B ≤ (O.system F (Outer.hiding (Outer.leak R)) once t).slack E (U.leaking B) := by
  unfold System.slack System.orGuessed
  rw [(real_same O F U ho hh hc B).pr, System.ideal_bind, System.ideal_bind,
    ← (((outer_same O F U ho hp B).left _).map _).pr, ← (((inner_same O F U ho hh hc B).left _).map _).pr]
  refine sub_le_sub_left (Below.pr ?_ E) _
  simp only [bind_map_left, _root_.map_bind]
  refine Below.right _ fun r => Below.pure (Or.imp_right ?_)
  rintro ⟨x, hx, g⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, g⟩ := List.mem_flatMap.1 g
  refine ⟨e.1.1.1, List.mem_map.2 ⟨e, he, rfl⟩, List.mem_flatMap.2 ⟨z, hz, ?_⟩⟩
  let C := r.2.1.flatMap fun y => y.2.elim [] fun m => (F.guess m.σ m.π m.note z).map (y.1.1, ·)
  have c0 : (O.system F (Outer.hiding (Outer.leak R)) once t).guess (inner O F U once t r.2).2.sim z =
      (C.take t).map fun c => ((U.st c.1.1.1, c.1.2.2), c.2) := by
    rw [List.map_take, List.map_flatMap]
    simp only [Ops.system, inner, List.flatMap_map]
    congr 2; funext y; cases y.2 <;> simp [Outer.hiding, Outer.leak]
  have c1 : (O.system F U once t).guess (outer O F U once t r.2).2.sim z = (C.filterMap fun c => (U.proj c.2).map (c.1.1.1, ·)).take t := by
    rw [List.filterMap_flatMap]
    simp only [Ops.system, outer, List.flatMap_map]
    congr 2; funext y; cases y.2 <;> simp [List.map_filterMap, List.filterMap_map]
  rw [c0] at g
  obtain ⟨c, hc', g⟩ := List.mem_map.1 g
  simp only [Prod.mk.injEq] at g
  rw [c1]
  refine mem_take_filterMap hc' ?_
  rw [g.2, hi g.1.1]
  exact congrArg (Option.map _) (hc _ _ e.1.2.1 _ e.1.2.2).1
end Padded
theorem leaking_fits {P : Type} {B : Asker RG V St W P α} {q n} (h : B.Fits q n) : (U.leaking B).Fits q n := by
  refine ⟨calls_via_one (fun c => ?_) h.1, calls_via_one (fun c => ?_) h.2⟩ <;> cases c <;> dsimp only <;> (try split_ifs) <;>
    simp [Law.Calls, call, sample, Bind.bind, Prog.bind, Pure.pure]
/-- The usual case: at each list of challenges the prover's messages are the simulator's at shifted pads. -/
theorem heard_shift {a b : R.Say} (h0 : a.1 = b.1) (l) (δ : S.Pad → S.K) (h : ∀ u, R.said (a.2 u) l = R.said (b.2 (u + δ)) l) :
    R.heard (pure a) l = R.heard (pure b) l := ext_mean fun g => by
  simp only [Rel.heard, mean_bind, mean_pure', mean_map, h, h0]
  exact mean_unif_equiv (Equiv.addRight δ) fun u => g (b.1, R.said (b.2 u) l)
theorem paddedHides : PaddedHides := fun _ _ _ _ O F _ _ _ U _ _ ho hi hh hp hc =>
  ⟨fun _ _ => Padded.slack_le O F U ho hh hc hi hp, fun _ _ h G RG E B q n f =>
    (Padded.slack_le O F U ho hh hc hi hp _ B).trans (h G RG E _ q n (leaking_fits U f))⟩
end Vrf.Vole
