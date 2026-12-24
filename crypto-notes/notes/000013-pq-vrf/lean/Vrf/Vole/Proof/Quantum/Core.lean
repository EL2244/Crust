import Vrf.Vole.Proof.Quantum.Plan
import Vrf.Vole.Proof.ExplainParts
import Vrf.Vole.Proof.ExplainOne
/-! # What the prover and the simulator read, and that they agree on tables with the hidden entries -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}

theorem Ending.search_congr (ζ : Ending X) {Z : Type} {V : Z → Type} (O : Ops R Z V) {g g' : (z : Z) → V z} {h reveal}
    (h1 : ∀ i, val g (O.C.last h i) = val g' (O.C.last h i)) (h2 : ∀ c, val g (reveal c) = val g' (reveal c)) (l) :
    val g (ζ.search O h reveal l) = val g' (ζ.search O h reveal l) := by
  induction l with
  | nil => rw [ζ.search_nil]; rfl
  | cons i l ih =>
    simp only [ζ.search_cons, val_bind, ← h1]
    rcases val g (O.C.last h i) with _ | c
    · exact ih
    · simp only [Option.elim_some, val_ite, val_bind, ← h2, ih]
      rcases val g (reveal c) with _ | o
      · simp only [Option.elim_none, ih]
      · rfl
/-- All choices of a hashed form. -/
structure Kit (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (ζ : Ending X := .plain) where
  (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (e : X.Tops ≃ T.Tops) (C : X.Chain R) (sa : Salting R.St X.Sent X.Salt)
  (co : Coins X.Key X.Sent) (d : C.D → X.D) (n : C.counters = X.counters) (H : Paths T)
  (path : X.Salt → T.Open → S.Chal → Pt R X → List (Bits S.Label))
  (A : (hashed T e C sa co).Tells (ζ.fakerOn d n H.short H.opening path))
  (I : X.Salt → C.D → Prop) (J : X.Salt → Pt R X → Prop) (chain : ChainOk C d n I J ζ)
  (plain : C.Plain) (wide : Injective S.lift → ∀ c, ζ.takes c → S.Wide c)
def Pt.isLabel (σ : X.Salt) : Pt R X → Prop | .label σ' .. => σ' = σ | _ => False
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
abbrev O := hashed κ.T κ.e κ.C κ.sa κ.co
abbrev F : Faker κ.O := ζ.fakerOn κ.d κ.n κ.H.short κ.H.opening κ.path
abbrev Coin := κ.T.Tops × (S.Mask → Bits S.Spare)
def front (x : R.St × R.Say) (w : Bits S.Wit) (σ : X.Salt) (k : κ.Coin) :=
  κ.T.grow σ k.1 (w ∘ .inl) >>= fun y => κ.O.upto x w σ y k.2
def rest (x : R.St × R.Say) (w : Bits S.Wit) (sent : X.Sent) (σ : X.Salt) (k : κ.Coin) : Run X R (Option (Proof κ.O)) := do
  let r ← κ.front x w σ k
  Option.map (fun y => r.2 y.2.1 sent y.1 y.2.2) <$> ζ.search κ.O r.1 (κ.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)
theorem plainO : κ.O.Plain :=
  ⟨κ.plain, fun _ _ => by unfold O hashed; cases κ.sa <;> first | exact noDraw_call _ | trivial, fun _ _ _ _ => noDraw_call _,
    fun _ _ _ _ => noDraw_call _⟩
theorem prove_eq (x w) : ζ.prove κ.O x w = κ.O.nonce >>= fun sent => κ.O.salt x.1 sent >>= fun σ =>
    κ.O.coins x.1 σ w >>= κ.rest x w sent σ := by
  rw [ζ.prove_eq]
  refine bind_congr fun sent => bind_congr fun σ => bind_congr fun k => ?_
  exact (LawfulMonad.bind_assoc ..).symm
variable {κ} {g g' : Tab X R} {σ : X.Salt}
theorem rounds_congr (hJ : ∀ z, κ.J σ z → g z = g' z) (k a) {h} (l) (hI : κ.I σ h) :
    val g (κ.C.rounds k a h l) = val g' (κ.C.rounds k a h l) ∧ κ.I σ (val g (κ.C.rounds k a h l)).1 := by
  induction k generalizing h l with
  | zero => exact ⟨rfl, hI⟩
  | succ k ih =>
    simp only [Chain.rounds, val_bind]
    rw [← (κ.chain.ask σ k h hI).2 g g' hJ, ← (κ.chain.next σ k h _ hI).1.2 g g' hJ]
    exact ih _ _ ((κ.chain.next σ k h _ hI).2 g)
theorem talk_congr (hJ : ∀ z, κ.J σ z → g z = g' z) (s f m0 say u v) :
    val g (κ.C.talk s σ f m0 say u v) = val g' (κ.C.talk s σ f m0 say u v) ∧ κ.I σ (val g (κ.C.talk s σ f m0 say u v)).1 := by
  have c := κ.chain
  have i1 := (c.first s σ f m0).2 g
  simp only [Chain.talk, val_bind, val_pure]
  rw [← (c.first s σ f m0).1.2 g g' hJ, ← (c.one σ _ i1).2 g g' hJ, ← (c.second σ _ _ _ _ i1).1.2 g g' hJ,
    ← (rounds_congr hJ _ _ _ ((c.second σ _ _ _ _ i1).2 g)).1]
  have i3 := fun α β m a l => (rounds_congr hJ R.more a l ((c.second σ _ α β m i1).2 g)).2
  rw [← (c.chi σ _ (i3 ..)).2 g g' hJ, ← (c.third σ _ _ _ (i3 ..)).1.2 g g' hJ]
  exact ⟨rfl, (c.third σ _ _ _ (i3 ..)).2 g⟩
theorem look_congr (hJ : ∀ z, κ.J σ z → g z = g' z) {x c s d}
    (hl : ∀ i j, j ≠ part c i → g (.leaf σ i j (s i j)) = g' (.leaf σ i j (s i j)))
    (hz : let v := val g (κ.O.look x σ c s d); ∀ k, g (.label σ (X.tag fun i j => (v.t i j).1) k (v.lab k)) =
      g' (.label σ (X.tag fun i j => (v.t i j).1) k (v.lab k))) :
    val g (κ.O.look x σ c s d) = val g' (κ.O.look x σ c s d) ∧ κ.I σ (val g (κ.O.look x σ c s d)).h := by
  obtain ⟨h₁, c₁, h₂, a⟩ := Ops.looks (O := κ.O) g x σ c s d
  obtain ⟨h₁', c₁', h₂', b⟩ := Ops.looks (O := κ.O) g' x σ c s d
  generalize val g (κ.O.look x σ c s d) = v at *
  generalize val g' (κ.O.look x σ c s d) = v' at *
  have C := κ.chain
  have et : v.t = v'.t := by
    rw [a.t, b.t]; funext i j
    split
    · rfl
    · exact hl i j ‹_›
  have el : v.lab = v'.lab := by rw [a.lab, b.lab, et]
  have ez : v.z = v'.z := by rw [a.z, b.z, ← et, ← el]; exact funext hz
  have eq : v.q = v'.q := by rw [a.q, b.q, et, ez]
  have i1 : κ.I σ h₁ := a.first ▸ (C.first ..).2 g
  obtain rfl : h₁ = h₁' := by rw [a.first, b.first, ← et]; exact (C.first ..).1.2 g g' hJ
  obtain ⟨eM, rfl⟩ := Prod.mk.inj (a.one.trans (((C.one σ _ i1).2 g g' hJ).trans b.one.symm))
  have r := fun α β m a l => rounds_congr hJ R.more a l ((C.second σ _ α β m i1).2 g)
  obtain ⟨rfl, eL⟩ : h₂ = h₂' ∧ v.l = v'.l := Prod.mk.inj (by
    rw [a.rounds, b.rounds, ← eM, ← eq]
    exact (r ..).1.trans (congrArg (fun h => val g' (κ.C.rounds _ _ h _)) ((C.second σ _ _ _ _ i1).1.2 g g' hJ)))
  have i2 : κ.I σ h₂ := by rw [show h₂ = _ from congrArg Prod.fst a.rounds]; exact (r ..).2
  have ec : v.χ = v'.χ := a.chi.trans (((C.chi σ _ i2).2 g g' hJ).trans b.chi.symm)
  have eh : v.h = v'.h := by rw [a.h, b.h, ← eL, ← ec, ← eq]; exact (C.third σ _ _ _ i2).1.2 g g' hJ
  refine ⟨?_, a.h ▸ (C.third σ _ _ _ i2).2 g⟩
  have el' : v.later = v'.later := by rw [a.later, b.later, eL]
  cases v; cases v'; simp_all

/-! ## The prover reads its own points -/
def Mine (κ : Kit R X ζ) (σ : X.Salt) (z : Pt R X) : Prop := z.isTree σ ∨ z.isLabel σ ∨ κ.J σ z
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
omit ok [Fintype (Pt R X)] in
theorem node_tree {z : Pt R X} (h : z.isNode σ) : z.isTree σ := by cases z <;> first | exact h | exact h.elim
omit ok [Fintype (Pt R X)] in
theorem front_val (g : Tab X R) (x w k) : val g (κ.front x w σ k) =
    let a := val g (κ.O.commit w σ k); let b := val g (κ.C.talk x.1 σ a.1 x.2.1 (x.2.2 a.2.1) a.2.2.1 a.2.2.2)
    (b.1, fun c sent i o => ⟨sent, a.1.2.1, a.1.2.2, o, fun i => a.1.1 i (part c i), b.2 c i⟩) := by
  obtain ⟨s, m0, tell⟩ := x
  simp only [front, Ops.upto, Ops.commit, Chain.talk, val_bind, val_pure, val_allD, val_all]
  rfl
theorem commit_congr (hm : ∀ z, z.isTree σ ∨ z.isLabel σ → g z = g' z) (w k) :
    val g (κ.O.commit w σ k) = val g' (κ.O.commit w σ k) := by
  have e1 := (ok.grow σ k.1 (w ∘ .inl)).2 g g' fun z h => hm z (.inl (node_tree h))
  have e2 : ∀ i j s, val g (κ.O.leaf σ i j s) = val g' (κ.O.leaf σ i j s) := fun i j s => hm (.leaf σ i j s) (.inl rfl)
  have e3 : ∀ t k l, val g (κ.O.hash σ t k l) = val g' (κ.O.hash σ t k l) := fun t k l => hm (.label σ _ k l) (.inr rfl)
  have e1' : val g' (κ.O.T.grow σ k.1 (w ∘ .inl)) = val g (κ.O.T.grow σ k.1 (w ∘ .inl)) := e1.symm
  simp only [Ops.commit, val_bind, val_pure, val_allD, val_all, e1', ← e2, ← e3]
theorem front_congr (hm : ∀ z, κ.Mine σ z → g z = g' z) (x w k) :
    val g (κ.front x w σ k) = val g' (κ.front x w σ k) ∧ κ.I σ (val g (κ.front x w σ k)).1 := by
  have t := talk_congr (κ := κ) fun z h => hm z (.inr (.inr h))
  rw [front_val, front_val, ← commit_congr ok (fun z h => hm z (h.imp_right .inl)) w k]
  simp only [← fun s f m a u v => (t s f m a u v).1]
  exact ⟨by trivial, (t ..).2⟩
omit ok [Fintype (Pt R X)] in
theorem val_last (h i) : val g (κ.O.C.last h i) = if (g (.grind (κ.d h) (i.cast κ.n))).val < X.num then
    some (ζ.chal (g (.grind (κ.d h) (i.cast κ.n)), g (.delta (κ.d h) (i.cast κ.n)))) else none := by
  show val g (κ.C.last h i) = _
  erw [κ.chain.last]
  exact ζ.val_last g ..
theorem search_same (hm : ∀ z, z.isNode σ → g z = g' z) {h} (hh : ∀ i, g (.grind (κ.d h) i) = g' (.grind (κ.d h) i) ∧
    g (.delta (κ.d h) i) = g' (.delta (κ.d h) i)) (a δ l) :
    val g (ζ.search κ.O h (κ.T.reveal σ a δ) l) = val g' (ζ.search κ.O h (κ.T.reveal σ a δ) l) :=
  ζ.search_congr κ.O (fun i => (val_last h i).trans (Eq.trans (by rw [(hh _).1, (hh _).2]) (val_last h i).symm))
    (fun c => (ok.reveal σ a δ c).2 g g' hm) l
omit ok in
theorem search_congr {κ : Kit R X} (ok : κ.H.Ok ε) (hm : ∀ z, z.isNode σ → g z = g' z) {h} (hh : ∀ i,
    g (.grind (κ.d h) i) = g' (.grind (κ.d h) i) ∧ g (.delta (κ.d h) i) = g' (.delta (κ.d h) i)) (a δ l) :
    val g (κ.O.search h (κ.T.reveal σ a δ) l) = val g' (κ.O.search h (κ.T.reveal σ a δ) l) := search_same ok hm hh a δ l
theorem rest_congr (hm : ∀ z, κ.Mine σ z → g z = g' z) {x w k} (hh : let h := (val g (κ.front x w σ k)).1; ∀ i,
    g (.grind (κ.d h) i) = g' (.grind (κ.d h) i) ∧ g (.delta (κ.d h) i) = g' (.delta (κ.d h) i)) (sent) :
    val g (κ.rest x w sent σ k) = val g' (κ.rest x w sent σ k) := by
  simp only [rest, val_bind, val_map, ← (front_congr ok hm x w k).1]
  rw [search_same ok (fun z h => hm z (.inl (node_tree h))) hh]
theorem noDraw_rest (x w sent k) : NoDraw (κ.rest x w sent σ k) := by
  have hO : κ.O.Plain := κ.plainO
  have c := κ.plain
  refine noDraw_bind (noDraw_bind (ok.grow ..).1 fun _ => ?_) fun _ => noDraw_map _ (ζ.noDraw_search c.last (fun _ => (ok.reveal ..).1) _)
  exact noDraw_bind (noDraw_allD fun _ => hO.leaf _ _ _ _) fun _ =>
    noDraw_bind (noDraw_all fun _ => hO.hash _ _ _ _) fun _ => noDraw_bind (noDraw_all fun _ => hO.hash _ _ _ _) fun _ =>
    noDraw_bind (c.first _ _ _ _) fun _ => noDraw_bind (c.one _) fun _ => noDraw_bind (c.second _ _ _ _) fun _ =>
    noDraw_bind (Chain.noDraw_rounds c _ _ _ _) fun _ => noDraw_bind (c.chi _) fun _ => noDraw_bind (c.third _ _ _) fun _ => trivial
omit ok [Fintype (Pt R X)] in
theorem noDraw_look (x c s d) : NoDraw (κ.O.look x σ c s d) := by
  have hO : κ.O.Plain := κ.plainO
  have c := κ.plain
  exact noDraw_bind (noDraw_allD fun _ => noDraw_ite trivial (hO.leaf _ _ _ _)) fun _ =>
    noDraw_bind (noDraw_all fun _ => hO.hash _ _ _ _) fun _ =>
    noDraw_bind (c.first _ _ _ _) fun _ => noDraw_bind (c.one _) fun _ => noDraw_bind (c.second _ _ _ _) fun _ =>
    noDraw_bind (Chain.noDraw_rounds c _ _ _ _) fun _ => noDraw_bind (c.chi _) fun _ => noDraw_bind (c.third _ _ _) fun _ => trivial
end Kit
end Vrf.Vole
