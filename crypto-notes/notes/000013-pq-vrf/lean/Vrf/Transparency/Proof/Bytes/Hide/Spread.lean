import Vrf.Transparency.Proof.Bytes.Hide.Rare
/-! # On fresh tables the points of a proof are spread

The trees and leaves are those of Vrf.Vole.Whole, read through even maps. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Function
open Fintype (card)
open scoped ENNReal
variable {cap cn : ℕ}

section Transfer
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (e : Z → Pt) (m : (z : Z) → Fin (2 ^ cap) → V z) {A : Z → Prop}
theorem transfer (inj : ∀ z z', A z → A z' → e z = e z' → z = z') (hm : ∀ z, A z → ∀ φ, mean (unif _) (fun v => φ (m z v)) = mean (ν z) φ)
    (z₀ : Pt) (E : α → Prop) {p : Prog Z V α} (hp : Only A p) (T : Tb cap) (U : Tab V) (r : ∀ z, A z → U z = (T (e z)).map (m z))
    (k : T z₀ ≠ none → ∃ z, A z ∧ e z = z₀) :
    mean (lawWith (ro (law cap)) (p.via fun z => m z <$> call (R := Ans cap) (e z)) T) (fun r => ind (r.2 z₀ ≠ none ∨ E r.1)) ≤
      mean (lawWith (ro ν) p U) fun r => ind ((∃ z, A z ∧ e z = z₀ ∧ r.2 z ≠ none) ∨ E r.1) := by
  induction p generalizing T U with
  | ret a =>
    simp only [Prog.via, lawWith, mean_pure]
    refine ind_mono (Or.imp_left fun h => ?_)
    obtain ⟨z, a, rfl⟩ := k h
    exact ⟨z, a, rfl, by rw [r z a]; simpa using h⟩
  | draw l f ih => exact (mean_bind ..).trans_le (le_of_le_of_eq (mean_mono _ fun b _ => ih b (hp b) T U r k) (mean_bind ..).symm)
  | ask z f ih =>
    refine (mean_bind ..).trans_le (le_of_le_of_eq ?_ (mean_bind ..).symm)
    rcases h : T (e z) with _ | v
    · rw [ro_none _ h, ro_none ν (by rw [r z hp.1, h]; rfl), mean_map, mean_map, ← hm z hp.1]
      refine mean_mono _ fun v _ => ih _ (hp.2 _) _ _ (fun y a => ?_) fun n => ?_
      · by_cases c : y = z
        · subst c; simp
        · dsimp only; rw [update_of_ne c, update_of_ne fun o => c (inj _ _ a hp.1 o), r y a]
      · by_cases c : z₀ = e z
        · exact ⟨z, hp.1, c.symm⟩
        · exact k (by rwa [show (v, update T (e z) (some v)).2 z₀ = T z₀ from update_of_ne c ..] at n)
    · rw [ro_some _ h, ro_some ν (v := m z v) (by rw [r z hp.1, h]; rfl), mean_pure, mean_pure]
      exact ih _ (hp.2 _) T U r k
end Transfer
section Via
variable {Z Z' ι P Seed : Type} {V : Z → Type} {V' : Z' → Type} (f : (z : Z) → Prog Z' V' (V z))
theorem via_allD {β : ι → Type} [Fintype ι] (p : (i : ι) → Prog Z V (β i)) : (allD p).via f = allD fun i => (p i).via f := by
  have (l : List ι) : (allD.go p l).via f = allD.go (fun i => (p i).via f) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [allD.go, via_bind, ih, via_pure]
  simp only [allD, via_map, this]
variable (X : P → Seed → Prog Z V (Seed × Seed))
theorem via_grow (t : Tr P ι) (s) : (t.grow X s).via f = t.grow (fun p s => (X p s).via f) s := by
  induction t generalizing s with
  | leaf => rfl
  | node p l r a b => simp only [Tr.grow, via_bind, a, b, via_pure]
theorem via_regrow (hid) (t : Tr P ι) (o) : (t.regrow X hid o).via f = t.regrow (fun p s => (X p s).via f) hid o := by
  induction t generalizing o with
  | leaf => rfl
  | node p l r a b =>
    simp only [Tr.regrow, via_ite, via_bind, a]
    congr 1
    · cases o.head? <;> simp only [Option.elim, via_map, via_grow, via_pure]
    · refine bind_congr fun y => ?_
      rcases y with _ | ⟨x, o⟩
      · rfl
      simp only [via_bind, b]
      refine bind_congr fun y => ?_
      rcases y with _ | ⟨x, o⟩ <;> rfl
theorem via_whole {G : Gadget} {Tail Pad Com Salt : Type} [Fintype Tail] [Fintype Pad] [Fintype Seed] [Inhabited Seed] [Fintype Com] [Inhabited Com]
    {dm ln n : ℕ} (t) (X : Salt → P → Seed → Prog Z V (Seed × Seed)) (σ c o) :
    ((wholeTree (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) G t n X).regrow σ c o).via f =
      (wholeTree (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) G t n fun σ p s => (X σ p s).via f).regrow σ c o := by
  simp only [wholeTree, via_ite]
  refine if_congr Iff.rfl rfl ((via_bind ..).trans ?_)
  erw [via_regrow]
  refine bind_congr fun y => ?_
  rcases y with _ | ⟨x, o⟩
  · rfl
  refine (via_bind ..).trans ?_
  erw [via_regrow]
  refine bind_congr fun y => ?_
  rcases y with _ | ⟨x, o⟩ <;> rfl
theorem via_seen {S : Shape} {R : Rel S.K S.Wit S.Pad} {grow : Prog Z V (Option (S.Leaves S.Seed))} (O : Ops R Z V) (O' : Ops R Pt (Ans cap))
    (f : (z : Z) → Run cap (V z)) {σ σ' c o hid} (a : grow.via f = O'.T.regrow σ' c o) (b : ∀ i j s, (O.leaf σ i j s).via f = O'.leaf σ' i j s) :
    (grow >>= fun s => (s.getD default, ·) <$> O.opened σ c (s.getD default) hid).via f = Veil.seen O' σ' c o hid := by
  simp only [Veil.seen, via_bind, a, via_map, Ops.opened, via_allD, via_ite, b, via_pure]
end Via
section From
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
def spreadOf (O : Ops R Pt (Ans cap)) (op : PMF O.T.Open) (pt : S.E → Bits S.Label → Pt) (σ : O.Salt) (c : S.Chal) (w : Bits S.Wit) (z : Pt) : ℝ≥0∞ :=
  mean op fun o => mean (unif S.Draws) fun d => mean (lawWith (ro (law cap)) (Veil.seen O σ c o d.2.2.1) fun _ => none)
    fun r => ind (r.2 z ≠ none ∨ ∃ e, z = pt e (Veil.labelsOf c d.1 r.1 e) ∨ z = pt e (Veil.labelsOf c d.1 r.1 e + S.cut w))
theorem spread_from {X : Space (S := S)} {T : Trees S (Vole.Pt.Ans (R := R) (X := X)) X.Salt} {short opening} (Y : Vole.Veil T short opening)
    {ε} (h : Y.Spread ε) (e₀ : X.Tops ≃ T.Tops) (sa : Salting R.St X.Sent X.Salt) (co : Coins X.Key X.Sent) {O : Ops R Pt (Ans cap)} (eo : T.Open → O.T.Open) {pt σ σ' c} (w) (hc : short c)
    (e : Vole.Pt R X → Pt) (m : (z : Vole.Pt R X) → Fin (2 ^ cap) → z.Ans) {A : Vole.Pt R X → Prop}
    (side : ∀ z, ((∃ p s, z = .node σ p s) ∨ ∃ i j s, z = .leaf σ i j s) → A z) (inj : ∀ z z', A z → A z' → e z = e z' → z = z')
    (hm : ∀ z, A z → ∀ φ, mean (unif _) (fun v => φ (m z v)) = mean (Vole.Pt.law z) φ)
    (grow : ∀ o, (T.regrow σ c o).via (fun z => m z <$> call (R := Ans cap) (e z)) = O.T.regrow σ' c (eo o))
    (leaf : ∀ i j s, m (.leaf σ i j s) <$> call (R := Ans cap) (e (.leaf σ i j s)) = O.leaf σ' i j s) (t : X.Tag)
    (off : ∀ z k l, A z → e z ≠ pt k l) (pinj : ∀ k l k' l', pt k l = pt k' l' → k = k' ∧ l = l') (z : Pt) :
    spreadOf O ((opening c).map eo) pt σ' c w z ≤ ε := by
  obtain ⟨y, h₁, h₂⟩ : ∃ y, (∀ y', A y' → e y' = z → y' = y) ∧ ∀ k l, z = pt k l → y = .label σ t k l := by
    by_cases a : ∃ k l, z = pt k l
    · obtain ⟨k, l, rfl⟩ := a
      exact ⟨.label σ t k l, fun y a n => (off y k l a n).elim, fun k' l' n => by obtain ⟨rfl, rfl⟩ := pinj _ _ _ _ n; rfl⟩
    by_cases b : ∃ y, A y ∧ e y = z
    · obtain ⟨y, s, rfl⟩ := b
      exact ⟨y, fun y' s' => inj _ _ s' s, fun k l n => (a ⟨k, l, n⟩).elim⟩
    · exact ⟨.one (Classical.arbitrary _), fun y s n => (b ⟨y, s, n⟩).elim, fun k l n => (a ⟨k, l, n⟩).elim⟩
  refine le_trans ?_ (h e₀ sa co σ w c y hc)
  rw [spreadOf, mean_map]
  refine mean_mono _ fun o _ => le_mean _ fun u _ => mean_mono _ fun d _ => ?_
  rw [← via_seen (Vole.hashed T e₀ (digests R X) sa co) O _ (grow o) fun i j s => (via_call ..).trans (leaf i j s)]
  have onl : Only A (T.regrow σ c o >>= fun s => (s.getD default, ·) <$> (Vole.hashed T e₀ (digests R X) sa co).opened σ c (s.getD default) d.2.2.1) :=
    only_bind ((Y.regrow_only σ c o).mono fun _ ⟨p, s, a, _⟩ => side _ (.inl ⟨p, s, a⟩)) fun _ =>
      only_map _ (only_map _ (only_allD fun _ => only_ite (fun _ => only_pure _) fun _ => only_call (side _ (.inr ⟨_, _, _, rfl⟩))))
  refine (transfer Vole.Pt.law e m inj hm z (fun y => ∃ e, z = pt e (Veil.labelsOf c d.1 y e) ∨ z = pt e (Veil.labelsOf c d.1 y e + S.cut w)) onl
    (fun _ => none) (fun _ => none) (fun _ _ => rfl) fun n => (n rfl).elim).trans (mean_ind_mono _ fun r _ => ?_)
  rintro (⟨y', a, b, n⟩ | ⟨k, n | n⟩)
  exacts [.inl (h₁ y' a b ▸ n), .inr (.inr ⟨t, k, .inl (h₂ _ _ n)⟩), .inr (.inr ⟨t, k, .inr (h₂ _ _ n)⟩)]
end From

namespace Item
variable (x : Item cap)
@[reducible] def twin : Vole.Whole :=
  { G, Tail := x.T, Pad := x.z.Pad, Com := Word 256, dm := 8, ln := 4, co := .fresh, t := 0, Seed := Word 128, P := ℕ, sa := .hashed
    z := { Salt := Word 128, Sent := Unit, D := Unit, Key := Unit, counters := 0, num := 0, den := 1, covers := false, binds := true }
    R := x.L.rel, tree := (heap 2, heap 3), cap := 106, formed }
def labelPt (σ : Word 128) (e : G.E) (l : Bits x.T) : Pt := .label σ (prodNo e) (numb x.F.at' l)
def place : x.twin.Z → Pt | .node σ p s => .tree σ p s | .leaf σ i j s => .leaf σ (leafNode i (index j)) s | _ => .seed 0
def part' : (z : x.twin.Z) → Fin (2 ^ cap) → z.Ans | .node .., v => kidsOf v | .leaf _ i .., v => x.tapeOf i v | _, _ => Classical.arbitrary _
def Side (z : x.twin.Z) : Prop := (∃ σ p s, z = .node σ p s) ∨ ∃ σ i j s, z = .leaf σ i j s
theorem prodNo_inj : Injective prodNo := fun _ _ e => finSigmaFinEquiv.injective (Fin.ext e)
theorem labelPt_inj {σ k l k' l'} (e : x.labelPt σ k l = x.labelPt σ k' l') : k = k' ∧ l = l' :=
  ⟨prodNo_inj (Pt.label.inj e).2.1, numb_injective (at_inj _) (Pt.label.inj e).2.2⟩
theorem spread (hc : x.F.tape + 256 ≤ cap) (hl : 128 ≤ x.F.ℓ) (w : Bits x.S.Wit) (σ : Word 128) (c : G.Chal) (h : Form.seeds c ≤ 106) (z : Pt) :
    spreadOf x.O ((x.F.faker cn).opening c) (x.labelPt σ) σ c w z ≤ 2 / 2 ^ 128 := by
  have sp := x.twin.spread (ε := 2 / 2 ^ 128) exact_G.used (by rw [card_T]; gcongr; norm_num) (by
    rw [show card x.twin.Seed = 2 ^ 128 from Fintype.card_fin _, ENNReal.div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]; exact le_mul_of_one_le_right' (a := (2 ^ 128 : ℝ≥0∞)⁻¹) (b := 2) one_le_two)
  refine le_of_eq_of_le (congrArg (spreadOf x.O · _ σ c w z) (PMF.map_id _).symm) (spread_from x.twin.veil sp (.refl _) .hashed .fresh (O := x.O) id w h
    x.place x.part' (A := x.Side) (σ := σ) (fun z h => h.imp (⟨σ, ·⟩) (⟨σ, ·⟩)) ?_ ?_ (fun o => via_whole ..) (fun _ _ _ => rfl) none ?_
    (fun _ _ _ _ => x.labelPt_inj) z)
  · rintro _ _ (⟨_, _, _, rfl⟩ | ⟨_, i, j, _, rfl⟩) (⟨_, _, _, rfl⟩ | ⟨_, i', j', _, rfl⟩) e
    · obtain ⟨a, rfl, b⟩ := Pt.tree.inj e; rw [Fin.ext a, Fin.ext b]
    · cases e
    · cases e
    · obtain ⟨a, p, b⟩ := Pt.leaf.inj e
      cases leaf_inj (y := ⟨i, j⟩) (y' := ⟨i', j'⟩) p; rw [Fin.ext a, Fin.ext b]
  · rintro _ (⟨_, _, _, rfl⟩ | ⟨_, i, j, _, rfl⟩) φ
    · exact ((even_kids (by omega)).mean φ).trans (mean_unif_inst _)
    · exact (@Even.mean _ _ _ (_) _ _ _ (x.even_tape hc i) φ).trans (mean_unif_inst _)
  · rintro _ _ _ (⟨_, _, _, rfl⟩ | ⟨_, i, j, _, rfl⟩) <;> nofun
end Item
end Vrf.Transparency.Bytes
