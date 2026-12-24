import Vrf.Vole.Proof.Hide.Lazy
import Vrf.Vole.Proof.ExplainParts
import Vrf.Vole.Proof.ExplainOne
/-! # The honest prover on tables that hold the hidden entries -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
namespace Setup
variable {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ}
abbrev Tb (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := Tab (Pt.Ans (R := R) (X := X))
abbrev Tables (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := (z : Pt R X) → z.Ans

variable (s : A.St) (w : A.W) (sent : X.Sent) (σ : X.Salt)
abbrev said : R.St × R.Say := (A.U.st s, A.a s)
/-- The prover up to the last digest, and all of it, from its coins. -/
def front (k : A.T.Tops × (S.Mask → Bits S.Spare)) := A.T.grow σ k.1 (A.x s w ∘ .inl) >>= fun y => A.O.upto (said s) (A.x s w) σ y k.2
def rest (k : A.T.Tops × (S.Mask → Bits S.Spare)) : Run X R (Option (Proof A.O)) := do
  let r ← front s w σ k
  Option.map (fun y => r.2 y.2.1 sent y.1 y.2.2) <$> ζ.search A.O r.1 (A.T.reveal σ k.1 (A.x s w ∘ .inl)) (List.finRange _)
theorem prove_at : ζ.prove A.O (said s) (A.x s w) = A.O.nonce >>= fun sent => A.O.salt (A.U.st s) sent >>= fun σ =>
    A.O.coins (A.U.st s) σ (A.x s w) >>= rest s w sent σ := by
  rw [ζ.prove_eq]
  refine bind_congr fun sent => bind_congr fun σ => bind_congr fun k => ?_
  exact (LawfulMonad.bind_assoc ..).symm
theorem prove_eq {A : Setup R X} (s : A.St) (w : A.W) : A.O.prove (said s) (A.x s w) = A.O.nonce >>= fun sent =>
    A.O.salt (A.U.st s) sent >>= fun σ => A.O.coins (A.U.st s) σ (A.x s w) >>= rest s w sent σ := prove_at s w
/-- A simulated proof with the simulator's draws and views. -/
abbrev Full (A : Setup R X ζ) := A.O.Made A.F × S.Draws × S.Leaves S.Seed × A.O.Seen
def body (plan : A.F.Plan) (i : Fin X.counters) (c : S.Chal) (o : A.T.Open) (d : S.Draws) : Run X R (Option A.Full) := do
  let some y ← A.T.regrow σ c o | pure none
  let v ← A.O.look (said s) σ c y d
  pure (some (⟨σ, A.O.shown d v sent i o, ← A.F.note σ (A.O.shown d v sent i o), v.h, plan⟩, d, y, v))
def tail : Run X R (Option A.Full) := do
  let plan ← sample A.F.plan
  let some (i, c) := A.F.found plan | pure none
  let o ← sample (A.opening c); let d ← sample (unif S.Draws)
  body s sent σ plan i c o d
theorem fake_tail : (A.O.fake A.F (said s)).Same
    (Option.map Prod.fst <$> (A.O.nonce >>= fun sent => A.O.salt (A.U.st s) sent >>= tail s sent)) := by
  refine (A.O.parts.2 A.F _).trans (.of_eq ?_)
  rw [_root_.map_bind]
  refine bind_congr fun sent => ?_
  erw [_root_.map_bind]
  refine bind_congr fun σ => ?_
  erw [tail, _root_.map_bind]
  refine bind_congr fun plan => ?_
  rcases A.F.found plan with _ | ⟨i, c⟩
  · rfl
  · simp only [_root_.map_bind, body]
    refine bind_congr fun o => bind_congr fun d => bind_congr fun y => ?_
    cases y
    · rfl
    · simp only [_root_.map_bind, map_pure, Option.map_some]

/-! ## The hidden entries -/
variable (c : S.Chal) (o : A.T.Open) (u : A.Y.Rest)
def coinsTab (k : A.T.Tops × (S.Mask → Bits S.Spare)) : Tb R X :=
  if A.co.once then update (fun _ => none) (coinsAt s w σ) (some (A.e.symm k.1, k.2)) else fun _ => none
def leafAt (i : Fin S.τ) : Pt R X := .leaf σ i (part c i) (A.Y.seed (A.x s w ∘ .inl) c o u i)
def labelAt (t : S.Tapes) (l : S.E → Bits S.Label) (k : S.E) : Pt R X :=
  .label σ (X.tag fun i j => (t i j).1) k (l k + S.cut (A.x s w))
/-- Coins, nodes and leaves. -/
def early (y : S.Unseen) : Tb R X := atop (atop (coinsTab s w σ (A.Y.top (A.x s w ∘ .inl) c o u, y.2.1))
  (A.Y.nodes σ (A.x s w ∘ .inl) c o u)) (put (leafAt s w σ c o u) y.1)
/-- All entries of a simulated proof. -/
def entries (b : A.Full) (γ : A.Y.Rest × S.Left) : Tb R X :=
  let y := Ops.explain (said s) (A.x s w) b.1.π.later.c b.2.1 γ.2 b.2.2.2
  atop (atop (early s w b.1.σ b.1.π.later.c b.1.π.opening γ.1 y) (put (labelAt s w b.1.σ b.2.2.2.t b.2.2.2.lab) y.2.2))
    (A.F.install b.1.plan b.1.h)
theorem leafAt_inj : Injective (leafAt s w σ c o u) := fun _ _ e => by injection e
theorem labelAt_inj (t l) : Injective (labelAt s w σ t l) := fun _ _ e => by injection e
variable {s w σ c o u}
theorem coinsTab_ne {k z} (h : coinsTab s w σ k z ≠ none) : A.co.once ∧ z = coinsAt s w σ := by
  unfold coinsTab at h
  split at h
  · exact ⟨‹_›, by_contra fun e => h (update_of_ne e ..)⟩
  · exact (h rfl).elim
theorem early_ne {y z} (h : early s w σ c o u y z ≠ none) : (A.co.once ∧ z = coinsAt s w σ) ∨ A.Y.inTree σ (A.x s w) c o u z := by
  rcases atop_ne h with h | h
  · exact (atop_ne h).imp coinsTab_ne .inl
  · exact .inr (.inr (put_ne h))
theorem install_ne {p : A.F.Plan} {h : X.D} {z} (e : A.F.install p h z ≠ none) : ∃ i, z = .grind h i ∨ z = .delta h i := by
  cases z with
  | grind h' i => exact ⟨i, .inl (by rw [show h' = h from by_contra fun n => e (if_neg n)])⟩
  | delta h' i => exact ⟨i, .inr (by rw [show h' = h from by_contra fun n => e (if_neg n)])⟩
  | _ => exact (e rfl).elim
theorem early_parts {g : Tables R X} {y} (h : Extends g (early s w σ c o u y)) :
    Extends g (coinsTab s w σ (A.Y.top (A.x s w ∘ .inl) c o u, y.2.1)) ∧ Extends g (A.Y.nodes σ (A.x s w ∘ .inl) c o u) ∧
      ∀ i, g (leafAt s w σ c o u i) = y.1 i := by
  have h' := h.left fun z e => by_contra fun n => by
    obtain ⟨i, rfl⟩ := put_ne n
    rcases atop_ne e with e | e
    · cases (coinsTab_ne e).2
    · obtain ⟨_, _, e, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; cases e
  refine ⟨h'.left fun z e => by_contra fun n => ?_, h'.right, fun i => h.right _ _ (put_at (leafAt_inj ..) _ i)⟩
  obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ n
  cases (coinsTab_ne e).2

/-! ## Values -/
variable {g : Tables R X} {plan : A.F.Plan} {i : Fin X.counters} {d : S.Draws} {y : S.Leaves S.Seed}
theorem found_ok (h : A.F.found plan = some (i, c)) : ζ.takes c ∧ A.short c := by
  rw [found_eq] at h
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have := List.find?_some hj
  exact (of_decide_eq_true this).2
theorem later_c (v) (e : v = val g (A.O.look (said s) σ c y d)) (i) : (v.later i).c = c := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  subst e; simp only [Ops.look, val_bind, val_pure]
theorem val_body (e : val g (A.T.regrow σ c o) = some y) : let v := val g (A.O.look (said s) σ c y d)
    val g (body s sent σ plan i c o d) = some (⟨σ, A.O.shown d v sent i o, v.lab, v.h, plan⟩, d, y, v) := by
  intro v
  have hc := later_c v rfl i
  obtain ⟨_, _, _, hv⟩ := Ops.looks (O := A.O) g (said s) σ c y d
  have : val g (A.F.note σ (A.O.shown d v sent i o)) = v.lab := by
    show val g (A.O.labels σ _) = _
    simp only [Ops.labels, Ops.shown, hc, val_bind]
    erw [e]
    simp only [val_bind, val_pure, val_allD, val_ite]
    rw [hv.lab, hv.t]
  simp only [body, val_bind, e, val_pure]
  rw [this]
theorem val_search {h : X.D} (hp : Extends g (A.F.install plan h)) (hf : A.F.found plan = some (i, c)) {a δ}
    (ho : val g (A.T.reveal σ a δ c) = some o) :
    val g (ζ.search A.O h (A.T.reveal σ a δ) (List.finRange _)) = some (i, c, o) := by
  rw [found_eq] at hf
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 hf
  cases e
  have last (j) : val g (A.O.C.last h j) = if (plan j).1.val < X.num then some (ζ.chal (plan j)) else none := by
    have a := hp (.grind h j) (plan j).1 (if_pos rfl)
    have b := hp (.delta h j) (plan j).2 (if_pos rfl)
    exact (ζ.val_last g h j).trans (by rw [a, b])
  refine ζ.val_search_find A.O g h _ (fun j => ζ.chal (plan j)) _ (fun k => ?_) _ hj ho
  rw [last]
  by_cases a : (plan k).1.val < X.num
  · rw [if_pos a]
    refine ⟨fun e => ⟨rfl, (of_decide_eq_true e).2.1⟩, fun e => .inr ⟨_, rfl, ?_⟩⟩
    exact (Classical.em _).symm.imp_right fun b => A.Y.long _ _ _ _ _ fun c => of_decide_eq_false e ⟨a, b, c⟩
  · rw [if_neg a]
    exact ⟨fun e => (a (of_decide_eq_true e).1).elim, fun _ => .inl rfl⟩
variable [ζ.Fine] (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hx : R.Holds (said s) (A.x s w)) (hf : A.F.found plan = some (i, c))
  (ho : o ∈ (A.opening c).support) (e : val g (A.T.regrow σ c o) = some y) {v} (ev : val g (A.O.look (said s) σ c y d) = v) {left}
  (h1 : Extends g (early s w σ c o u (Ops.explain (said s) (A.x s w) c d left v)))
  (h2 : Extends g (put (labelAt s w σ v.t v.lab) (Ops.explain (said s) (A.x s w) c d left v).2.2))
include hS hR hx hf ho e ev h1 h2
theorem val_front : let r := val g (front s w σ (A.Y.top (A.x s w ∘ .inl) c o u, (Ops.explain (said s) (A.x s w) c d left v).2.1))
    r.1 = v.h ∧ r.2 c = A.O.shown d v := by
  obtain ⟨-, n, l⟩ := early_parts h1
  obtain ⟨-, ⟨y', hy, off⟩, hid⟩ := A.Y.opens σ _ c u g (found_ok hf).2 o ho n
  obtain rfl : y = y' := Option.some.inj (e.symm.trans hy)
  subst ev
  simp only [front, val_bind]
  refine explains' S R _ _ A.O g (said s) (A.x s w) σ c y _ d left hS hR hx (Ending.Fine.wide hS.inj _ (found_ok hf).1) off (fun i _ => (hid i).2)
    (fun i => ?_) fun k => h2 _ _ (put_at (labelAt_inj ..) _ k)
  rw [(hid i).1]; exact l i
theorem val_rest (h3 : Extends g (A.F.install plan v.h)) :
    val g (rest s w sent σ (A.Y.top (A.x s w ∘ .inl) c o u, (Ops.explain (said s) (A.x s w) c d left v).2.1)) =
      some (A.O.shown d v sent i o) := by
  obtain ⟨a, b⟩ := val_front hS hR hx hf ho e ev h1 h2
  simp only [rest, val_bind, val_map, a]
  rw [val_search h3 hf (A.Y.opens σ _ c u g (found_ok hf).2 o ho (early_parts h1).2.1).1]
  exact congrArg some (congrFun (congrFun (congrFun b sent) i) o)
end Setup
end Vrf.Vole
