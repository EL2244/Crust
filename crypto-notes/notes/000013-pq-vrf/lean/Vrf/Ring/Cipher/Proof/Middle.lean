import Vrf.Ring.Cipher.Proof.Laws
/-! # The prover and the simulator on new tables, as kernels of the planting -/
noncomputable section
namespace Vrf.Ring.HideAes
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Qrom Vrf.Late Gadget Shape Fintype Setup Hide
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} {a : S.Aes X M} (hS : S.G.Exact) {s : Req S X M} {r : S.z.Sent} {σ : S.z.Salt}
variable (s r σ) in
/-- The simulator's draws whose hidden entries are y. -/
def explained (P : Plan S) (o : List S.Seed) (g : Pts S X M) (y : (Sh S X M).Unseen) : Draw S X M :=
  let d := ((O S X M).explainEquiv g s.msg s.str σ (chal X M P) (seeds g σ (chal X M P) o) hS).symm y; (r, P, o, d.1, d.2)
theorem explained_unseen {g : Pts S X M} (e : g (.salt s.1.1 r) = σ) (P o y i) : (pageAt s (explained hS s r σ P o g y) g i).unseen s.str = y := by
  subst e; exact ((O S X M).explainEquiv g s.msg s.str _ _ _ hS).apply_symm_apply y
def tagOf (g : Pts S X M) (σ : S.z.Salt) (c : S.G.Chal) (o : List S.Seed) (t : @Tapes S X M) : Option (S.G.Leaves S.Com) :=
  (S.whole X M).X.tag fun i j => (tapesOf (S := Sh S X M) g σ c (seeds g σ c o) t i j).1
def lackOf (s : Req S X M) (g : Pts S X M) (σ : S.z.Salt) (c : S.G.Chal) (o : List S.Seed) (t : @Tapes S X M) : S.G.E → Vole.Bits (Wire S.c) :=
  lacking (S := Sh S X M) g σ c (seeds g σ c o) s.str t
theorem Grown.lack {E} {g g' : Pts S X M} (h : Grown a E g) (h' : Grown a E g') (c o t) :
    tagOf g σ c o t = tagOf g' σ c o t ∧ lackOf s g σ c o t = lackOf s g' σ c o t := by
  have e := seeds_congr (σ := σ) (fun z n => h.same h' (Kit.node_tree n)) c o
  have e' : tapesOf (S := Sh S X M) g σ c (seeds g σ c o) t = tapesOf (S := Sh S X M) g' σ c (seeds g' σ c o) t := by
    rw [← e]; funext i j; simp only [tapesOf, h.same h' (σ := σ) (z := .leaf ..) rfl]
  exact ⟨by rw [tagOf, tagOf, e'], funext fun k => by rw [lackOf, lackOf, lacking, lacking, e', e]⟩
theorem page_lack (x : Draw S X M) (g : Pts S X M) (i) : let m := pageAt s x g i; let t := (m.unseen s.str).1
    ((S.whole X M).X.tag fun i j => (m.v.t i j).1) = tagOf g m.σ m.c m.o t ∧ ∀ k, m.v.lab k + (Sh S X M).cut s.str = lackOf s g m.σ m.c m.o t k := by
  have := Kit.lack_eq (κ := kit S X M) (g := g) (σ := faker.σ s x g) (x := s.msg) (w := s.str) (sent := x.1) (P := x.2.1) (i := i)
    (c := chal X M x.2.1) (o := x.2.2.1) (d := x.2.2.2.1) (left := x.2.2.2.2)
  exact ⟨congrArg (fun t : (Sh S X M).Tapes => (S.whole X M).X.tag fun i j => (t i j).1) this.1, congrFun this.2⟩
theorem shadow_eq (m : S.Page X M) (e : m.x.1 = s.1.1) (T : Slate ℓ X M) (b) : setPlan m.v.h m.plan (setLab m.σ ((S.whole X M).X.tag fun i j => (m.v.t i j).1)
    (fun k => m.v.lab k + (Sh S X M).cut s.str) (m.unseen s.str).2.2 T) b = (shadow m s.1.2 T b).getD (T b) := by
  obtain ⟨_ | _ | ⟨z, _⟩, hb⟩ := b <;> (try cases z) <;> try rfl
  case grind h i => simp only [setPlan, shadow, planAt, Page.sets]; split <;> rfl
  case label σ' t k l _ =>
    simp only [setPlan, setLab, shadow, planAt, labAt, Page.sets, Page.guess, Page.tell, e, Option.getD_none, Option.none_or]
    by_cases c : σ' = m.σ ∧ t = (S.whole X M).X.tag fun i j => (m.v.t i j).1
    · rw [if_pos c, Option.map_some, Option.getD_some]
      refine congrArg (Option.getD · _) (if_congr ⟨fun h => ?_, fun h => ⟨c.1, c.2, ?_⟩⟩ rfl rfl)
      · rw [h.2.2, add_right_comm, add_self2, zero_add]; rfl
      · rw [show (Sh S X M).cut s.str = _ from h, add_comm l, ← add_assoc, add_self2, zero_add]
    · rw [if_neg c, if_neg fun h => c ⟨h.1, h.2.1⟩]; rfl
variable (hb : S.z.binds = false) (hβ : LinearIndependent (ZMod 2) S.β)
include hb hβ
include hS in
theorem wide_page {m : Model ℓ X M} {E} (hg : ∀ T, Grown a E (m.pts T)) {T y i} (hf : found X M y.2.1 = some (i, chal X M y.2.1))
    (len : y.2.2.1.length = Whole.size (F := S.whole X M) (chal X M y.2.1)) (u : (S.whole X M).Rest) {t k z} {pg} (hpg : pageAt s y (m.pts T) i = pg)
    (un : pg.unseen s.str = (t, k, z)) (hn : ∀ g, Grown a E g → (∀ z v, (Whole.hidden (F := S.whole X M) pg.σ pg.c pg.o u).2 z = some v → g z = v) ∧
      ∀ i, g (.leaf pg.σ i (part pg.c i) (u (.inr ⟨i, part pg.c i⟩))) = t i) {T' x}
    (eT : T' = setLab pg.σ ((S.whole X M).X.tag fun i j => (pg.v.t i j).1) (fun k => pg.v.lab k + (Sh S X M).cut s.str) (pg.unseen s.str).2.2 T)
    (hx : x = (y.1, (Whole.hidden (F := S.whole X M) pg.σ pg.c pg.o u).1, k)) :
    (realRun m).wide 5 s x (setPlan (prover.h₃ s x (m.pts T')) y.2.1 T') = (simRun m).wide 5 s y T := by
  have key (T₂ : Slate ℓ X M) (h : ∀ b, (∀ h i, b ≠ grindAt h i) → T' b = T₂ b) : faker.ys s y (m.pts T) = faker.ys s y (m.pts T₂) ∧
      prover.ys s x (m.pts T₂) = faker.ys s y (m.pts T) ∧ ((∀ i, m.pts T₂ (.grind pg.v.h i) = (y.2.1 i).1 ∧ m.pts T₂ (.delta pg.v.h i) = (y.2.1 i).2) →
        proved s x (m.pts T₂) = some (shown pg)) := by
    have off (b) (n : (∀ h i, b ≠ grindAt h i) ∧ ∀ σ t k l, b ≠ labelAt σ t k l) : T b = T₂ b := (setLab_off fun _ => n.2 _ _ _ _).symm.trans ((congrFun eT b).symm.trans (h b n.1))
    obtain ⟨k1, k2⟩ := faker_keep hb (s := s) (x := y) (g := m.pts T) (g' := m.pts T₂)
      (m.pts_via off ⟨⟨fun _ _ => nofun, fun _ _ _ _ => nofun⟩, fun _ => ⟨fun _ _ => nofun, fun _ _ _ _ => nofun⟩⟩) (fun z n => m.pts_via off (by
        cases z with
        | first a => cases a <;> first | exact n.elim | exact ⟨fun _ _ => ⟨fun _ _ => nofun, fun _ _ _ _ => nofun⟩, fun _ => ⟨fun _ _ => nofun, fun _ _ _ _ => nofun⟩⟩
        | _ => first | exact n.elim | exact fun _ _ => ⟨fun _ _ => nofun, fun _ _ _ _ => nofun⟩))
      (seeds_congr (fun z n => (hg _).same (hg _) (Kit.node_tree n)) ..) (fun _ _ _ => (hg _).same (hg _) (z := .leaf ..) rfl) fun k => by
        refine (m.pts_label ..).trans (Eq.trans ?_ ((h (labelAt ..) fun _ _ => nofun).trans (m.pts_label ..).symm))
        rw [eT, ← hpg]
        refine (setLab_off fun k' c => s.cut_ne ?_).symm
        injection c with c; injection c with c; injection c with c; injection c with _ _ c1 c2
        subst c1; exact left_eq_add.1 c2
    have A := agree_same hb hS hβ (g := m.pts T₂) (s := s) (x := y) hf len u
    dsimp only at A
    rw [show pageAt s y (m.pts T₂) i = pg from (congrFun k2 i).symm.trans hpg, un, ← k1, ← hx] at A
    have lab (k') : T' (labelAt pg.σ ((S.whole X M).X.tag fun i j => (pg.v.t i j).1) k' (pg.v.lab k' + (Sh S X M).cut s.str)) = z k' := by
      rw [eT, un]; exact setLab_at ..
    exact ⟨k1, A (hn _ (hg _)).1 (hn _ (hg _)).2 fun k' => (m.pts_label ..).trans ((h (labelAt ..) fun _ _ e => by cases e).symm.trans (lab k'))⟩
  have h3 : prover.h₃ s x (m.pts T') = pg.v.h := (congrFun (key T' fun _ _ => rfl).2.1 4).trans ((seen_h hb s y (m.pts T)).symm.trans (congrArg (·.v.h) hpg))
  obtain ⟨-, k1, k2⟩ := key (setPlan pg.v.h y.2.1 T') fun b n => (setPlan_off (n _)).symm
  have pe : page s y (m.pts T) = some pg := by rw [page, hf, ← hpg]; rfl
  simp only [h3, Kinds.Run.wide, realRun, simRun, k1, pe, k2 fun i => ⟨(m.pts_grind ..).trans (congrArg _ (setPlan_at ..)),
    (m.pts_delta ..).trans (congrArg _ (setPlan_at ..))⟩, Option.map_some, Option.elim_some, reduceCtorEq]
  congr 1; funext b
  simp only [Late.cover, Option.none_or]
  split
  · rw [eT, show y.2.1 = pg.plan from hpg ▸ rfl]; refine (congrArg some (shadow_eq pg (hpg ▸ rfl) T b)).trans ?_
    cases shadow pg s.1.2 T b <;> rfl
  · next n => rw [show shadow pg s.1.2 T b = none from by_contra fun c => n (shadow_under hb m (hpg ▸ c))]; rfl
/-- With the lacking labels and the plan written, the prover's record is the simulator's. -/
theorem wide_agree {m : Model ℓ X M} {E} (hg : ∀ T, Grown a E (m.pts T)) {T} (e : m.pts T (.salt s.1.1 r) = σ) {P i} (hf : found X M P = some (i, chal X M P))
    {o} (len : o.length = Whole.size (F := S.whole X M) (chal X M P)) (u : (S.whole X M).Rest) (t k z)
    (hn : ∀ g, Grown a E g → (∀ z v, (Whole.hidden (F := S.whole X M) σ (chal X M P) o u).2 z = some v → g z = v) ∧
      ∀ i, g (.leaf σ i (part (chal X M P) i) (u (.inr ⟨i, part (chal X M P) i⟩))) = t i) :
    let T' := setLab σ (tagOf (grown a E) σ (chal X M P) o t) (lackOf s (grown a E) σ (chal X M P) o t) z T
    let x := (r, (Whole.hidden (F := S.whole X M) σ (chal X M P) o u).1, k)
    (realRun m).wide 5 s x (setPlan (prover.h₃ s x (m.pts T')) P T') = (simRun m).wide 5 s (explained hS s r σ P o (m.pts T) (t, k, z)) T := by
  have un := explained_unseen hS e P o (t, k, z) i
  obtain ⟨l1, l2⟩ := page_lack (s := s) (explained hS s r σ P o (m.pts T) (t, k, z)) (m.pts T) i
  have l := (hg T).lack (s := s) (σ := σ) (grown_ok E) (chal X M P) o t
  subst e
  refine wide_page hS hb hβ hg (y := explained hS s r _ P o (m.pts T) (t, k, z)) hf len u rfl un hn ?_ rfl
  rw [l1, funext l2, un]; exact congrArg₂ (setLab _ · · z T) l.1.symm l.2.symm
end Vrf.Ring.HideAes
