import Vrf.Ring.Quantum.Proof.Hide.Ends
import Vrf.Vole.Proof.Quantum.Gaps
import Vrf.Ring.Proof.Instance
import Vrf.Ring.Proof.Nonzero
/-! # On tables with the hidden entries the prover sends the page's proof, through the same digests -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
/-- The chain that also keeps the first two digests. -/
@[reducible] def noting {T : Shape} {R : Rel T.K T.Wit T.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) : Ops R Z V :=
  { O with C := {
      D := O.C.D × O.C.D × O.C.D, counters := O.C.counters, first s σ f m := (fun h => (h, h, h)) <$> O.C.first s σ f m
      one h := O.C.one h.1, second h α β m := (fun y => (y, h.2.1, y)) <$> O.C.second h.1 α β m, ask k h := O.C.ask k h.1
      next k h m := (·, h.2) <$> O.C.next k h.1 m, chi h := O.C.chi h.1, third h a b := (·, h.2) <$> O.C.third h.1 a b
      last h := O.C.last h.1 } }
theorem search_found {T : Shape} {R : Rel T.K T.Wit T.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : (z : Z) → V z) (h : O.C.D) (reveal)
    (ch : Fin O.C.counters → T.Chal) (p : Fin O.C.counters → Bool)
    (hp : ∀ k, (p k = true → val g (O.C.last h k) = some (ch k) ∧ ch k ≠ 0) ∧ (p k = false → val g (O.C.last h k) = none ∨
      ∃ c, val g (O.C.last h k) = some c ∧ (c = 0 ∨ val g (reveal c) = none))) (l) {j o} (hj : l.find? p = some j)
    (ho : val g (reveal (ch j)) = some o) : val g (O.search h reveal l) = some (j, ch j, o) := by
  induction l with
  | nil => cases hj
  | cons k l ih =>
    rw [List.find?_cons] at hj
    simp only [Ops.search, val_bind]
    split at hj
    · next e =>
      cases hj
      obtain ⟨a, b⟩ := (hp _).1 e
      simp only [a, if_neg b, val_bind, ho, val_pure]
    · next e =>
      obtain a | ⟨c, a, b⟩ := (hp _).2 e
      · simp only [a, ih hj]
      · by_cases z : c = 0
        · simp only [a, if_pos z, ih hj]
        · simp only [a, if_neg z, val_bind, b.resolve_left z, ih hj]
variable {S : Setup} {X M : Type} {g g' : Pts S X M} {s : Req S X M} {x : Draw S X M}
variable (S X M) in
abbrev kit : Kit (S := Sh S X M) (S.whole X M).R (S.whole X M).X :=
  digestKit (.refl _) .hashed .fresh (S.whole X M).paths (fun _ _ _ _ => []) ⟨fun _ _ => none, fun _ _ _ => none⟩
theorem Req.holds (hβ : LinearIndependent (ZMod 2) S.β) (s : Req S X M) : (S.whole X M).R.Holds s.msg s.str :=
  S.honest X M hβ _ _ s.2 _ ((PMF.mem_support_pure_iff ..).2 rfl)
theorem Req.cut_ne (s : Req S X M) : (Sh S X M).cut s.str ≠ 0 := honest_ne_zero _ _ _ _
theorem found_ok {P : Plan S} {y} (h : found X M P = some y) : y.2 ≠ 0 ∧ Whole.size (F := S.whole X M) y.2 ≤ S.cap :=
  Kit.found_ok (κ := kit S X M) h
theorem chal_eq {P : Plan S} {y} (h : found X M P = some y) : chal X M P = y.2 := by rw [chal, h]; rfl
/-- The points of the chain that a proof reads. -/
def Link : S.Point X M → Prop | .first none .. | .one _ | .second .. | .chi _ | .third .. => True | _ => False
/-- The simulator reads the salt, the opened seeds and leaves, the verifier's labels and the chain. -/
theorem faker_seen (hb : S.z.binds = false) (hs : g (.salt s.1.1 x.1) = g' (.salt s.1.1 x.1)) (hJ : ∀ z, Link z → g z = g' z) :
    let σ := faker.σ s x g; let c := chal X M x.2.1; let a := seeds g σ c x.2.2.1; let v := seen s x σ g
    seeds g' σ c x.2.2.1 = a → (∀ i j, j ≠ part c i → g (.leaf σ i j (a i j)) = g' (.leaf σ i j (a i j))) →
    (∀ k, let z := Pt.label σ ((S.whole X M).X.tag fun i j => (v.t i j).1) k (v.lab k); g z = g' z) →
    faker.ys s x g = faker.ys s x g' ∧ v = seen s x σ g' := by
  intro σ c a v hn hl hz
  have e : let v' := seen s x σ g'; v.t = v'.t ∧ v.lab = v'.lab ∧ v.z = v'.z ∧ v.q = v'.q := by
    obtain ⟨_, _, _, A⟩ := Ops.looks (O := O S X M) g s.msg σ c a x.2.2.2.1
    obtain ⟨_, _, _, B⟩ := Ops.looks (O := O S X M) g' s.msg σ c a x.2.2.2.1
    rw [seen, hn]
    generalize val g' ((O S X M).look ..) = v' at *
    have et : v.t = v'.t := A.t.trans (Eq.trans (funext₂ fun i j => ite_congr rfl (fun _ => rfl) (hl i j)) B.t.symm)
    have el : v.lab = v'.lab := A.lab.trans (et ▸ B.lab.symm)
    have ez : v.z = v'.z := A.z.trans ((funext hz).trans (et ▸ el ▸ B.z.symm))
    exact ⟨et, el, ez, A.q.trans (et ▸ ez ▸ B.q.symm)⟩
  have e0 : faker.σ s x g' = σ := hs.symm
  have e1 : faker.h₁ s x g = faker.h₁ s x g' := by
    rw [Talk.h₁, Talk.h₁, e0, hJ (.first none ..) trivial]
    exact congrArg (fun t : (Sh S X M).Tapes => g' (.first none σ (fun i j => (t i j).1, _) ())) e.1
  have e2 : faker.h₂ s x g = faker.h₂ s x g' := by
    simp only [Talk.h₂]
    rw [e0, ← e1, hJ (.second ..) trivial, hJ (.one _) trivial]
    exact congrArg (fun q => g' (.second _ _ (Rel.beta (S := Sh S X M) _ _ _ _ _ q _) ())) e.2.2.2
  have e3 : faker.h₃ s x g = faker.h₃ s x g' := by
    simp only [Talk.h₃]
    rw [e0, ← e2, hJ (.third ..) trivial, hJ (.chi _) trivial]
    exact congrArg (fun q => g' (.third _ _ (Rel.const (S := Sh S X M) _ _ q _))) e.2.2.2
  have ys : faker.ys s x g = faker.ys s x g' := funext fun | 0 => rfl | 1 => hs | 2 => e1 | 3 => e2 | _ + 4 => e3
  exact ⟨ys, (seen_eq hb ys e (hJ (.one _) trivial) (hJ (.chi _) trivial)).trans (by rw [e0])⟩
theorem faker_keep (hb : S.z.binds = false) (hs : g (.salt s.1.1 x.1) = g' (.salt s.1.1 x.1)) (hJ : ∀ z, Link z → g z = g' z) :
    let σ := faker.σ s x g; let c := chal X M x.2.1; let a := seeds g σ c x.2.2.1; let v := seen s x σ g
    seeds g' σ c x.2.2.1 = a → (∀ i j, j ≠ part c i → g (.leaf σ i j (a i j)) = g' (.leaf σ i j (a i j))) →
    (∀ k, let z := Pt.label σ ((S.whole X M).X.tag fun i j => (v.t i j).1) k (v.lab k); g z = g' z) →
    faker.ys s x g = faker.ys s x g' ∧ pageAt s x g = pageAt s x g' := by
  intro σ c a v hn hl hz
  obtain ⟨ys, e⟩ := faker_seen hb hs hJ hn hl hz
  refine ⟨ys, funext fun i => ?_⟩
  simp only [pageAt]
  rw [show faker.σ s x g' = σ from hs.symm, ← e]
theorem val_search {h} {P : Plan S} (hp : ∀ i, g (.grind h i) = (P i).1 ∧ g (.delta h i) = (P i).2) {i c} (hf : found X M P = some (i, c))
    {σ a δ o} (ho : val g ((O S X M).T.reveal σ a δ c) = some o) :
    val g ((O S X M).search h ((O S X M).T.reveal σ a δ) (List.finRange _)) = some (i, c, o) := by
  obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 hf
  cases e
  refine search_found (O S X M) g h _ (fun j => (P j).2) (fun j => decide ((P j).1.val < S.z.num ∧
    (P j).2 ≠ 0 ∧ Whole.size (F := S.whole X M) (P j).2 ≤ S.cap)) (fun k => ?_) _ (j := j) (Eq.trans (congrArg (List.find? · _) (funext fun _ => decide_eq_decide.2 Iff.rfl)) hj) ho
  rw [val_last, (hp _).1, (hp _).2]
  by_cases b : (P k).1.val < S.z.num
  · rw [if_pos b]
    refine ⟨fun e => ⟨rfl, (of_decide_eq_true e).2.1⟩, fun e => .inr ⟨_, rfl, ?_⟩⟩
    exact (Classical.em _).imp_right fun n => (wholeOpens (S.whole X M) σ _ δ).1 (not_le.1 fun c => of_decide_eq_false e ⟨b, n, c⟩) a g
  · rw [if_neg b]
    exact ⟨fun e => (b (of_decide_eq_true e).1).elim, fun _ => .inl rfl⟩
variable (hb : S.z.binds = false) (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β)
include hb hS hβ
/-- On one table. -/
theorem agree_same {i} (hf : found X M x.2.1 = some (i, chal X M x.2.1))
    (len : x.2.2.1.length = Whole.size (F := S.whole X M) (chal X M x.2.1)) (u : (S.whole X M).Rest) :
    let m := pageAt s x g i; let y := Whole.hidden (F := S.whole X M) m.σ m.c m.o u; let t := m.unseen s.str
    (∀ z v, y.2 z = some v → g z = v) → (∀ i, g (.leaf m.σ i (part m.c i) (u (.inr ⟨i, part m.c i⟩))) = t.1 i) →
    (∀ k, g (.label m.σ ((S.whole X M).X.tag fun i j => (m.v.t i j).1) k (m.v.lab k + (Sh S X M).cut s.str)) = t.2.2 k) →
    prover.ys s (x.1, y.1, t.2.1) g = faker.ys s x g ∧
      ((∀ i, g (.grind m.v.h i) = (x.2.1 i).1 ∧ g (.delta m.v.h i) = (x.2.1 i).2) → proved s (x.1, y.1, t.2.1) g = some (shown m)) := by
  intro m y t hn hl hz
  obtain ⟨c0, sh⟩ := found_ok hf
  obtain ⟨rv, ⟨a, ha, off⟩, hid⟩ := ((wholeOpens (S.whole X M) m.σ m.c (s.str ∘ .inl)).2 sh).2 m.o u g len hn
  have es : seeds g m.σ m.c m.o = a := congrArg (Option.getD · default) ha
  have sum : ∀ i, S.G.lead i → ∑ j, (Sh S X M).head (val g ((O S X M).T.grow m.σ y.1 (s.str ∘ .inl)) i j) = s.str ∘ .inl :=
    fun _ _ => Subsingleton.elim (α := Empty → F2) _ _
  have A := explains _ _ _ _ (O S X M) g s.msg s.str m.σ m.c (seeds g m.σ m.c m.o) _ m.d m.left hS (S.graded X M) (s.holds hβ) c0
    (es ▸ off) sum (fun i => by erw [hid i]; exact hl i) hz
  have a := looks hb s x g
  obtain ⟨h₁, _, h₂, b⟩ := Ops.looks (O := noting (O S X M)) g s.msg m.σ m.c (seeds g m.σ m.c m.o) m.d
  have B := explains _ _ _ _ (noting (O S X M)) g s.msg s.str m.σ m.c (seeds g m.σ m.c m.o) _ m.d m.left hS (S.graded X M) (s.holds hβ) c0
    (es ▸ off) sum
  generalize val g ((noting (O S X M)).look ..) = v' at b B
  have et : v'.t = m.v.t := b.t.trans a.t.symm
  have el : v'.lab = m.v.lab := b.lab.trans (et ▸ a.lab.symm)
  have ez : v'.z = m.v.z := b.z.trans (et ▸ el ▸ a.z.symm)
  have eq : v'.q = m.v.q := b.q.trans (et ▸ ez ▸ a.q.symm)
  have e1 : h₁ = (faker.h₁ s x g, faker.h₁ s x g, faker.h₁ s x g) := b.first.trans ((val_map ..).trans (et ▸ a.first ▸ rfl))
  subst e1
  have eM : v'.M = m.v.M := congrArg Prod.fst (b.one.trans a.one.symm)
  have e2 : (h₂, v'.l) = ((faker.h₂ s x g, faker.h₁ s x g, faker.h₂ s x g), m.v.l) := by
    rw [b.rounds, eM, eq, show faker.h₂ s x g = _ from congrArg Prod.fst a.rounds, show m.v.l = _ from congrArg Prod.snd a.rounds]; rfl
  obtain ⟨rfl, eL⟩ := Prod.mk.inj e2
  have ec : v'.χ = m.v.χ := b.chi.trans a.chi.symm
  have eX : Ops.explain s.msg s.str m.c m.d m.left v' = t := by
    simp only [t, Ops.Kept.unseen, Ops.explain, Ops.masks, et, ez, eq, eM, eL, ec]; rfl
  simp only [eX, et, el] at B
  have e := congrArg Prod.snd ((B (fun i => by erw [hid i]; exact hl i) hz).1.trans b.h)
  have f (O' : Ops (S := Sh S X M) (S.whole X M).R _ _) (σ) (k : O'.T.Tops × _) : val g (O'.upto s.msg s.str σ (val g (O'.T.grow σ k.1 (s.str ∘ .inl))) k.2) =
      let a := val g (O'.commit s.str σ k); let b := val g (O'.C.talk s.1.1 σ a.1 () (fun _ => ()) a.2.2.1 a.2.2.2)
      (b.1, fun c sent i o => ⟨sent, a.1.2.1, a.1.2.2, o, fun i => a.1.1 i (part c i), b.2 c i⟩) := by
    simp only [Req.msg, Ops.upto, Ops.commit, Chain.talk, val_bind, val_pure, val_allD, val_all]
    rfl
  have d := draft_val hb s (x.1, y.1, t.2.1) g
  have A1 := (congrArg Prod.fst (f (O S X M) m.σ (y.1, t.2.1))).symm.trans A.1
  have A2 := (congrArg (·.2 m.c) (f (O S X M) m.σ (y.1, t.2.1))).symm.trans A.2
  have p3 : prover.h₃ s (x.1, y.1, t.2.1) g = m.v.h := by
    refine (congrArg Prod.fst d).symm.trans (Eq.trans ?_ A1)
    simp only [Ops.draft, val_bind, val_pure]; rfl
  have p12 : (prover.h₁ s (x.1, y.1, t.2.1) g, prover.h₂ s (x.1, y.1, t.2.1) g) = (faker.h₁ s x g, faker.h₂ s x g) := by
    refine Eq.trans ?_ ((congrArg (·.1.2) (f (noting (O S X M)) m.σ (y.1, t.2.1))).symm.trans (e.trans (congrArg Prod.snd (val_map ..))))
    simp only [Chain.talk, val_bind, val_pure, val_map, val_first hb]; rfl
  refine ⟨funext fun | 0 => rfl | 1 => rfl | 2 => congrArg Prod.fst p12 | 3 => congrArg Prod.snd p12 | _ + 4 => p3.trans (seen_h hb ..), fun hp => ?_⟩
  have sr := val_search hp hf rv
  have d1 : (val g ((O S X M).draft s.msg s.str x.1 m.σ (y.1, t.2.1))).1 = m.v.h := (congrArg Prod.fst d).trans p3
  refine (congrArg (Option.map _) ((congrArg (fun h => val g ((O S X M).search h _ _)) d1).trans sr)).trans (congrArg some (Prod.ext ?_ ?_))
  · refine Eq.trans ?_ (congrFun₃ A2 x.1 i m.o)
    simp only [Ops.draft, val_bind, val_pure]; rfl
  · exact congrArg Fin.val ((congrArg (fun h => g (.grind h i)) d1).trans (hp i).1)
end Vrf.Ring.Hide
