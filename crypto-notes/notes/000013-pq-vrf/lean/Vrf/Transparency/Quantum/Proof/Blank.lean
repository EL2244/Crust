import Vrf.Transparency.Quantum.Statement.Blank
import Vrf.Vole.Padded.Main
/-! The simulator with blank messages has the law of the one that is handed the messages. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Vole Gadget Shape
open Common.Prog (Same)
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z W β : Type} {V : Z → Type}
namespace Pads

/-- The draws with no pads, the messages, and the draws to keep at each list of challenges. -/
abbrev Sent (R : Rel S.K S.Wit S.Pad) := S.Draws × (List R.Ch → R.Msg) × (List R.Ch → S.Draws)
def withPads (d : S.Draws) (u : S.Pad → S.K) : S.Draws := (d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, u)
theorem twin_rounds {Salt F : Type} (C : Chain R V Salt F) {μ μ' : PMF (Sent R)} (E : Sent R → Prop)
    (f : C.D × List (R.Ch × R.Msg) → Sent R → Prog Z V β) (k : ℕ) (h : C.D) (l)
    (t : ∀ h' l', l <:+ l' → l'.length = l.length + k → Twin μ μ' (fun a => E a ∧ R.said a.2.1 (l'.map Prod.fst) = l') (f (h', l'))) :
    Twin μ μ' (fun a => E a ∧ R.said a.2.1 (l.map Prod.fst) = l) fun a => C.rounds k (fun _ => a.2.1) h l >>= fun r => f r a := by
  induction k generalizing h l with
  | zero => exact t h l (List.suffix_refl _) rfl
  | succ k ih =>
    simp only [Chain.rounds, LawfulMonad.bind_assoc]
    refine Twin.bind _ fun c => Twin.split (fun a : Sent R => a.2.1 (c :: l.map Prod.fst))
      (P := fun b a => C.next k h b >>= fun h => C.rounds k (fun _ => a.2.1) h ((c, b) :: l) >>= fun r => f r a) fun b => ?_
    refine Twin.congr (E' := fun a => E a ∧ R.said a.2.1 (((c, b) :: l).map Prod.fst) = (c, b) :: l)
      (Twin.bind _ fun h' => ih h' _ fun h'' l' s e => t h'' l'
      ((List.suffix_cons _ _).trans s) (by simp at e; omega)) (fun a => ?_) fun _ _ => rfl
    simp only [List.map_cons, Rel.said, List.cons.injEq, Prod.mk.injEq, true_and]; tauto
theorem said_congr {a a' : List R.Ch → R.Msg} : ∀ {l : List R.Ch}, (∀ l', l' <:+ l → l' ≠ [] → a l' = a' l') → R.said a l = R.said a' l
  | [], _ => rfl
  | c :: l, h => by
    rw [Rel.said, Rel.said, h _ (List.suffix_refl _) (List.cons_ne_nil _ _),
      said_congr fun l' s n => h l' (s.trans (List.suffix_cons _ _)) n]

variable (B : Blank R W) (O : Ops R Z V) (F : Faker O)
section
variable (s : R.St) (m0 : R.M0) (σ : O.Salt) (c : S.Chal) (d : S.Draws) (t : S.Tapes) (r : S.Rows) (z : S.E → Bits S.Mask) (q : S.Tags)
def close (M : R.Mat) (b : R.Msg) (x : O.C.D × List (R.Ch × R.Msg)) (say : List R.Ch → R.Msg) : Prog Z V O.Seen := do
  let χ ← O.C.chi x.1
  let h ← O.C.third x.1 d.2.2.2.2.1 (Rel.const (R.batch s m0 x.2 χ) d.2.2.2.2.1 q (S.lift c))
  pure ⟨t, label r, z, q, M, x.2, χ, h, fun i =>
    ⟨m0, d.2.2.2.1, b, fun j => say ((x.2.map Prod.fst).drop (R.more - 1 - j)), d.2.2.2.2.1, c, i⟩⟩
def mid (h : O.C.D) (Mc : R.Mat × R.Ch) (b : R.Msg) : Prog Z V O.C.D :=
  O.C.second h d.2.2.2.1 (R.beta s m0 Mc.1 d.2.2.2.1 q (S.lift c)) b
def front (y : S.Leaves S.Seed) : Prog Z V (S.Tapes × S.Rows × (S.E → Bits S.Mask) × S.Tags × O.C.D × R.Mat × R.Ch) := do
  let t : S.Tapes := (fun t i j => t ⟨i, j⟩) <| ← allD fun x : Σ i, Idx (S.n i) =>
    if x.2 = part c x.1 then pure (d.2.2.1 x.1, 0, 0) else O.leaf σ x.1 x.2 (y x.1 x.2)
  let r := corrected (rows y t c) d.1 c
  let z ← all fun e => O.hash σ (fun i j => (t i j).1) e (label r e)
  let h ← O.C.first s σ (fun i j => (t i j).1, d.1, d.2.1) m0
  pure (t, r, z, tags r fun e => z e + form e c • d.2.1 e, h, ← O.C.one h)
theorem look_eq (tell y) : O.look (s, m0, tell) σ c y d = front O s m0 σ c (withPads d 0) y >>= fun x =>
    mid O s m0 c (withPads d 0) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 (tell d.2.2.2.2.2 [x.2.2.2.2.2.2]) >>= fun h =>
    O.C.rounds R.more (fun _ => tell d.2.2.2.2.2) h [(x.2.2.2.2.2.2, tell d.2.2.2.2.2 [x.2.2.2.2.2.2])] >>= fun v =>
    close O s m0 c (withPads d 0) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 (tell d.2.2.2.2.2 [x.2.2.2.2.2.2]) v (tell d.2.2.2.2.2) := by
  simp only [front, LawfulMonad.bind_assoc, pure_bind]; rfl
theorem close_map {γ : Type} (M b x say) (f : List R.Ch → O.Seen → γ) :
    (fun v => f (v.l.map Prod.fst) v) <$> close O s m0 c d t r z q M b x say = f (x.2.map Prod.fst) <$> close O s m0 c d t r z q M b x say := by
  simp only [close, _root_.map_bind, map_pure]
end
theorem look_same {s : R.St} {w : W} (e0 : (B.say s w).1 = (B.blank s).1)
    (e : ∀ u l l', l' <:+ l → l' ≠ [] → (B.say s w).2 u l' = (B.blank s).2 (u + B.shift s w l) l')
    (σ c) (pre : Prog Z V (Option (S.Leaves S.Seed × β))) {γ : Type} (out : β → S.Draws → O.Seen → γ) (stop : γ) :
    (sample (unif S.Draws) >>= fun d => pre >>= fun y => y.elim (pure stop) fun y => out y.2 d <$> O.look (s, B.say s w) σ c y.1 d).Same
    (sample (unif S.Draws) >>= fun d => pre >>= fun y => y.elim (pure stop) fun y =>
      (fun v => out y.2 (withPads d (d.2.2.2.2.2 - B.shift s w (v.l.map Prod.fst))) v) <$> O.look (s, B.blank s) σ c y.1 d) := by
  let m0 := (B.blank s).1
  let g (d : S.Draws) : Sent R := (withPads d 0, (B.say s w).2 d.2.2.2.2.2, fun _ => d)
  let g' (d : S.Draws) : Sent R := (withPads d 0, (B.blank s).2 d.2.2.2.2.2, fun l => withPads d (d.2.2.2.2.2 - B.shift s w l))
  let last (d₀ : S.Draws) (y : β) (x : S.Tapes × S.Rows × (S.E → Bits S.Mask) × S.Tags × O.C.D × R.Mat × R.Ch) (b : R.Msg)
      (v : O.C.D × List (R.Ch × R.Msg)) (d : S.Draws) (a : Sent R) : Prog Z V γ :=
    out y d <$> close O s m0 c d₀ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 b v a.2.1
  let tail (d₀ : S.Draws) (y : β) (x : S.Tapes × S.Rows × (S.E → Bits S.Mask) × S.Tags × O.C.D × R.Mat × R.Ch) (b : R.Msg)
      (a : Sent R) : Prog Z V γ := mid O s m0 c d₀ x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 b >>= fun h =>
    O.C.rounds R.more (fun _ => a.2.1) h [(x.2.2.2.2.2.2, b)] >>= fun v => last d₀ y x b v (a.2.2 (v.2.map Prod.fst)) a
  let P (d₀ : S.Draws) (a : Sent R) : Prog Z V γ := pre >>= fun y => y.elim (pure stop) fun y =>
    front O s m0 σ c d₀ y.1 >>= fun x => tail d₀ y.2 x (a.2.1 [x.2.2.2.2.2.2]) a
  have key : Twin ((unif S.Draws).map g) ((unif S.Draws).map g') (fun _ => True) fun a => P a.1 a := by
    refine Twin.split (fun a : Sent R => a.1) (P := P) fun d₀ => .bind _ fun y => ?_
    cases y with
    | none => exact .fixed (by simp only [mean_map]; rfl) fun _ _ _ _ => rfl
    | some y =>
    refine .bind _ fun x => Twin.split (fun a : Sent R => a.2.1 [x.2.2.2.2.2.2]) (P := tail d₀ y.2 x) fun b => .bind _ fun h => ?_
    refine Twin.congr (twin_rounds O.C (fun a => a.1 = d₀) (fun v a => last d₀ y.2 x b v (a.2.2 (v.2.map Prod.fst)) a) _ h
      [(x.2.2.2.2.2.2, b)] fun h' l _ hl => ?_) (fun a => by simp [Rel.said, and_comm]) fun _ _ => rfl
    refine Twin.split (fun a : Sent R => a.2.2 (l.map Prod.fst)) (P := last d₀ y.2 x b (h', l)) fun d => Twin.fixed ?_ fun a a' ha ha' => ?_
    · simp only [mean_map]
      let δ := B.shift s w (l.map Prod.fst)
      let ε : S.Draws ≃ S.Draws := ⟨fun d => withPads d (d.2.2.2.2.2 + δ), fun d => withPads d (d.2.2.2.2.2 - δ),
        fun d => by simp [withPads], fun d => by simp [withPads]⟩
      rw [← mean_unif_congr ε (fun d' => ind ((g' d').2.2 _ = d ∧ _))]
      refine mean_congr _ fun d' _ => ind_congr ?_
      have : R.said ((B.say s w).2 d'.2.2.2.2.2) (l.map Prod.fst) = R.said ((B.blank s).2 (d'.2.2.2.2.2 + δ)) (l.map Prod.fst) :=
        said_congr fun l' hs n => e _ _ l' hs n
      simp [g, g', ε, withPads, this, δ]
    · have d2 : ∀ j : Fin R.more, a.2.1 ((l.map Prod.fst).drop (R.more - 1 - j)) = a'.2.1 ((l.map Prod.fst).drop (R.more - 1 - j)) :=
        fun j => said_suffix (ha.2.2.trans ha'.2.2.symm) (List.drop_suffix _ _) (by simp [hl]; omega)
      simp only [last, close, d2]
  have := key.same
  refine ((Same.of_eq ?_).trans ((Same.sample_map _ g fun a => P a.1 a).symm.trans (this.trans (Same.sample_map _ g' _)))).trans (.of_eq ?_)
  · refine bind_congr fun d => bind_congr fun y => ?_
    cases y; rfl
    rw [Option.elim_some, show B.say s w = (m0, (B.say s w).2) from Prod.ext e0 rfl, look_eq]
    simp only [_root_.map_bind]; rfl
  · refine bind_congr fun d => bind_congr fun y => ?_
    cases y; rfl
    rw [Option.elim_some, Option.elim_some, show B.blank s = (m0, (B.blank s).2) from rfl, look_eq]
    simp only [_root_.map_bind]
    exact bind_congr fun x => bind_congr fun h => bind_congr fun v =>
      (close_map O (f := fun l v => out _ (withPads d (d.2.2.2.2.2 - B.shift s w l)) v) ..).symm
theorem keep_same {s : R.St} {w : W} (e0 : (B.say s w).1 = (B.blank s).1)
    (e : ∀ u l l', l' <:+ l → l' ≠ [] → (B.say s w).2 u l' = (B.blank s).2 (u + B.shift s w l) l') :
    (O.keep F (s, B.say s w)).Same (Option.map (B.unshift · w) <$> O.keep F (s, B.blank s)) := by
  simp only [Ops.keep, _root_.map_bind]
  refine .right _ fun sent => .right _ fun σ => .right _ fun plan => ?_
  rcases F.found plan with _ | ⟨i, c⟩
  · exact .refl _
  simp only [_root_.map_bind]
  refine .right _ fun o => ?_
  have := look_same B O e0 e σ c (sample (unif S.Left) >>= fun left => Option.map (·, left) <$> O.T.regrow σ c o)
    (fun left d v => (some ⟨(s, B.say s w), sent, σ, plan, i, c, o, d, left, v⟩ : Option (O.Kept F))) none
  refine (Same.of_eq ?_).trans (this.trans (.of_eq ?_)) <;>
  · simp only [LawfulMonad.bind_assoc, bind_map_left]
    refine bind_congr fun d => bind_congr fun left => bind_congr fun y => ?_
    cases y <;> simp [Blank.unshift, withPads]

theorem serve_same_inv {Q Q' α σ τ : Type} {A : Q → Type} {A' : Q' → Type} (abs : σ → τ)
    {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {h' : (x : Q) → τ → Prog Q' A' (A x × τ)} {Inv : σ → Prop}
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (e : ∀ x s, Inv s → ((fun r => (r.1, abs r.2)) <$> h x s).Same (h' x (abs s))) (p : Prog Q A α) (s : σ) (hs : Inv s) :
    ((fun r => (r.1, abs r.2)) <$> p.serve h s).Same (p.serve h' (abs s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw l k ih => exact Same.right (sample l) fun b => ih b s hs
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind]
    rw [bind_congr_leaves (keep x s hs) (g := fun r => if Inv r.2 then (fun r => (r.1, abs r.2)) <$> (k r.1).serve h r.2
      else (k r.1).serve h' (abs r.2)) fun r hr => (if_pos hr).symm]
    refine (Same.right (h x s) (f' := fun r => (k r.1).serve h' (abs r.2)) fun r => ?_).trans ?_
    · split
      · exact ih r.1 r.2 ‹_›
      · exact .refl _
    have := (e x s hs).left fun r => (k r.1).serve h' r.2
    rwa [bind_map_left] at this
theorem keep_x (x) : Leaves (fun y => ∀ m ∈ y, m.x = x) (O.keep F x) := by
  refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
    Hop.leaves_bind (Hop.leaves_true _) fun plan _ => ?_
  rcases F.found plan with _ | ⟨i, c⟩
  · exact nofun
  iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  refine Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
  cases y
  · exact nofun
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ m hm => by cases hm; rfl
variable {O F} in
/-- The list of the simulator that is handed the messages. -/
def honest (wit : R.St → Option W) (l : List (R.St × Option (O.Kept F))) : List (R.St × Option (O.Kept F)) :=
  l.map fun y => (y.1, y.2.map fun m => (wit m.x.1).elim m (B.unshift m))
end Pads
open Pads in
theorem blanks : Blanks := by
  intro S R Z W G α V RG O F T B rel once wit p ok valid blind
  let Inv (u : List (R.St × Option (O.Kept F)) × List R.St) : Prop :=
    ∀ y ∈ u.1, (wit y.1).isSome ∧ ∀ m ∈ y.2, m.x.1 = y.1 ∧ y.1 ∈ u.2
  let up (m : O.Kept F) := (wit m.x.1).elim m (B.unshift m)
  have same {β : Type} (f : O.Kept F → β) (h : ∀ m w, f (B.unshift m w) = f m) (m) : f (up m) = f m := by
    unfold up; cases wit m.x.1; exacts [rfl, h ..]
  rw [Ops.Tells.simulate, via_map, via_serve]
  refine Same.trans (.of_eq ?_) ((serve_same_inv (σ := List (R.St × Option (O.Kept F)) × List R.St) (fun u => honest B wit u.1) (h := (B.tester T once).host wit) (Inv := Inv)
    (fun c u hu => ?_) (fun c u hu => ?_) p ([], []) nofun).map Prod.fst)
  · rw [Functor.map_map]; rfl
  · rcases c with g | z | s
    · exact leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => hu)
    · exact leaves_map_iff.2 (leaves_mono (Hop.leaves_true _) fun _ _ => hu)
    · simp only [Tester.host]
      split
      swap; exact hu
      have old : ∀ y ∈ u.1, (wit y.1).isSome ∧ ∀ m ∈ y.2, m.x.1 = y.1 ∧ y.1 ∈ s :: u.2 := fun y hy =>
        ⟨(hu y hy).1, fun m hm => ⟨((hu y hy).2 m hm).1, .tail _ ((hu y hy).2 m hm).2⟩⟩
      refine leaves_map_iff.2 (leaves_own ?_)
      simp only [Blank.tester]
      split
      · exact old
      · refine leaves_map_iff.2 (leaves_mono (keep_x O F _) fun m hm y hy => ?_)
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨‹_›, fun m' h => ⟨congrArg Prod.fst (hm m' h), .head _⟩⟩
        · exact old y hy
  · rcases c with g | z | s
    · exact .of_eq ((Functor.map_map ..).trans (by simp [Ops.Tells.host, Wits.answer]))
    · refine .of_eq ?_
      simp only [Tester.host, Ops.Tells.host, via_map]
      refine (Functor.map_map ..).trans (congrArg _ ?_)
      have a : ((honest B wit u.1).findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z) =
          u.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z := by
        rw [honest, List.findSome?_map]; congr 1; funext y
        simp only [Function.comp, Option.bind_map]; congr 1; funext m
        exact same (fun m => F.install m.plan m.v.h z) (fun _ _ => rfl) m
      have b : ((honest B wit u.1).findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·)) =
          (u.1.findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·)).map fun x => (up x.1, x.2) := by
        rw [honest, List.findSome?_map, List.map_findSome?]; congr 1; funext y
        simp only [Function.comp, Option.bind_map, Option.map_bind, Option.map_map]; congr 1; funext m
        exact congrArg (Option.map _) (same (fun m => T.guess m z) (fun m w => congrFun (blind m w) z) m)
      simp only [Ops.Tells.query, a, b, Tester.answer, Blank.tester, Blank.target]
      cases u.1.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z with
      | some v => rfl
      | none =>
      cases e : u.1.findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·) with
      | none => simp [own, Wits.answer]
      | some x =>
      obtain ⟨m, δ⟩ := x
      obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some e
      obtain ⟨m', hm, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hu y hy).1
      obtain ⟨e₁, e₂⟩ := (hu y hy).2 m hm
      rw [← e₁] at hw e₂
      have u₁ : up m = B.unshift m w := by simp only [up, hw, Option.elim_some]
      have x₁ : (B.unshift m w).x.1 = m.x.1 := rfl
      simp only [Option.map_some, u₁, x₁, via_bind, via_call, Wits.answer, Blank.wits, hw, Core.left, via_pure, map_pure, pure_bind,
        Option.bind_some, Option.none_or]
      by_cases c : S.cut (B.str m.x.1 w) = δ
      · subst c
        simp only [(ok _ _ (valid _ _ hw)).1, Option.filter_some, decide_true, if_true, Option.map_some, Option.any_some, e₂, hw, and_self,
          Option.bind_some]
        cases T.tell (B.unshift m w) (B.str m.x.1 w) z <;> rfl
      · rw [if_neg c, if_neg]; rfl
        cases h : (B.read m.x.1 δ).filter fun w => S.cut (B.str m.x.1 w) = δ with
        | none => simp
        | some w' =>
          have := (Option.filter_eq_some_iff.1 h).2
          simp only [Option.map_some, Option.any_some, hw, decide_eq_true_eq, Option.some.injEq] at this ⊢
          exact fun k => c (k.2 ▸ this)
    · have a : ((honest B wit u.1).find? fun y => decide (once ∧ y.1 = s)) =
          (u.1.find? fun y => decide (once ∧ y.1 = s)).map fun y => (y.1, y.2.map up) := by rw [honest, List.find?_map]; rfl
      simp only [Tester.host, Ops.Tells.host, Blank.tester, a]
      cases e : u.1.find? fun y => decide (once ∧ y.1 = s) with
      | some y =>
        have := (hu y (List.mem_of_find?_eq_some e)).1
        have e' := List.find?_some e
        rw [(of_decide_eq_true e').2] at this
        refine .of_eq ?_
        simp only [this, if_true, Option.map_some, own, via_pure, map_pure, Option.map_map]
        congr 3; funext m; exact (same (·.proof) (fun _ _ => rfl) m).symm
      | none =>
      simp only [Option.map_none, via_bind, via_call, Wits.answer, Blank.wits, Core.left, via_pure, map_pure, pure_bind]
      cases hw : wit s with
      | none => exact .refl _
      | some w =>
      have k := ok _ _ (valid _ _ hw)
      simp only [Option.isSome_some, if_true, Option.map_some, via_bind, via_via, via_call, via_pure, own, via_map, Functor.map_map]
      refine Same.trans (.of_eq ?_) (((keep_same B O F k.2.1 k.2.2).via _).left _).symm
      rw [via_map, bind_map_left, ← bind_pure_comp]
      refine bind_congr_leaves (leaves_via (keep_x O F _) _) fun m hm => ?_
      rcases m with _ | m
      · rfl
      · have : (wit m.x.1).elim m (B.unshift m) = B.unshift m w := by rw [hm m rfl, hw]; rfl
        simp only [honest, List.map_cons, Option.map_some, this]; rfl
end Vrf.Transparency.Post
