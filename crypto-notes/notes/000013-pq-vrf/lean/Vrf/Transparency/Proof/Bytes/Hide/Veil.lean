import Vrf.Transparency.Proof.Bytes.Hide.Tree
import Vrf.Vole.Proof.Hide.Compare
/-! # One proof: the prover with its hidden entries drawn ahead, against the simulator

This follows Vrf.Vole.Proof.Hide for the points of the crate. An entry holds what the prover reads and a uniform rest. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Function
open scoped ENNReal
variable {cap : ℕ} {S : Shape} {R : Rel S.K S.Wit S.Pad}

def Pt.sort : Pt → ℕ | .tree .. => 0 | .leaf .. => 1 | .label .. => 2 | .last .. => 3 | _ => 4
abbrev Twig (cap : ℕ) := Seeds × Rests cap
theorem only_of_calls {Z α : Type} {V : Z → Type} {o : Z → Bool} {p : Prog Z V α} (h : p.Calls o 0) : Only (o · = false) p := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨by simpa using h.1, fun v => ih v (by simpa using h.2 v)⟩
theorem last_sort {z : Pt} (h : isLast z = false) : z.sort ≠ 3 := by cases z <;> simp_all [isLast, Pt.sort]
theorem sc_lift {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [j : Fintype ((i : ι) → B i)]
    [j' : Fintype (ι → Fin (2 ^ cap))] {f : (i : ι) → Fin (2 ^ cap) → B i} (h : ∀ i, Even (f i)) (p : Run cap Prop) {pt : ι → Pt} (hp : Injective pt)
    {T : Tb cap} (hT : ∀ i, T (pt i) = none) : sc (law cap) p T = mean (unif ((i : ι) → B i)) fun b => mean (unif (ι → Fin (2 ^ cap))) fun a =>
      sc (law cap) p (atop T (put pt fun i => lift (f i) (b i) (a i))) := by
  obtain rfl : j = Pi.instFintype := Subsingleton.elim _ _
  obtain rfl : j' = Pi.instFintype := Subsingleton.elim _ _
  exact (sc_put (V := Ans cap) p hp hT).trans (mean_lift h fun a => sc (law cap) p (atop T (put pt a)))
/-- What the proof uses of the hashes of one statement. -/
structure Veil (O : Ops R Pt (Ans cap)) (F : Faker O) (s : R.St) where
  short : S.Chal → Prop
  root : O.Salt → Word 128 → Run cap O.T.Tops
  top : S.Chal → O.T.Open → Twig cap → O.T.Tops
  nodes : O.Salt → S.Chal → O.T.Open → Twig cap → Tb cap
  leafPt : O.Salt → S.Chal → Twig cap → Fin S.τ → Pt
  seed : S.Chal → Twig cap → Fin S.τ → S.Seed
  tape : (i : Fin S.τ) → Fin (2 ^ cap) → S.Tape i
  labelPt : O.Salt → S.E → Bits S.Label → Pt
  hash : Fin (2 ^ cap) → Bits S.Mask
  note : F.Note → S.E → Bits S.Label
  spot : O.C.D → Pt → Prop
  find : O.Salt → O.T.Tops → O.C.D → Run cap (Option (Fin O.C.counters × S.Chal × O.T.Open))
  (a b : ℕ) (fair : Fair O s a b) (early : Avoids O s isLast)
  root_only : ∀ σ ρ, Only (·.sort = 0) (root σ ρ)
  grow_only : ∀ σ a δ, Only (·.sort = 0) (O.T.grow σ a δ)
  regrow_only : ∀ σ c o, Only (·.sort = 0) (O.T.regrow σ c o)
  leaf_only : ∀ σ i j s, Only (·.sort = 1) (O.leaf σ i j s)
  leaf_val : ∀ g σ c u i, val g (O.leaf σ i (part c i) (seed c u i)) = tape i (g (leafPt σ c u i))
  hash_val : ∀ g σ t e l, val g (O.hash σ t e l) = hash (g (labelPt σ e l))
  (even_tape : ∀ i, Even (tape i)) (even_hash : Even hash)
  leaf_inj : ∀ σ c u, Injective (leafPt σ c u)
  label_inj : ∀ σ (l : S.E → Bits S.Label), Injective fun e => labelPt σ e (l e)
  nodes_sort : ∀ σ c o u z, nodes σ c o u z ≠ none → z.sort = 0
  (leaf_sort : ∀ σ c u i, (leafPt σ c u i).sort = 1) (label_sort : ∀ σ e l, (labelPt σ e l).sort = 2) (spot_sort : ∀ h z, spot h z → z.sort = 3)
  found_ok : ∀ p i c, F.found p = some (i, c) → c ≠ 0 ∧ short c
  search : ∀ g p h i c σ a δ o, Extends g (F.install p h) → F.found p = some (i, c) → val g (O.T.reveal σ a δ c) = some o →
    val g (find σ a h) = some (i, c, o)
  find_plain : ∀ σ a h, NoDraw (find σ a h)
  install_ne : ∀ p h z, F.install p h z ≠ none → spot h z
  install_law : ∀ p h T, (∀ z, spot h z → T z = none) → sc (law cap) p T = mean F.plan fun y => sc (law cap) p (atop T (F.install y h))
  grown : ∀ σ c, short c → ∀ (P : O.T.Tops → Run cap Prop) T (D : Pt → Prop), (∀ z, T z ≠ none → D z) →
    mean (unif (Word 128)) (fun ρ => sc (law cap) (root σ ρ >>= P) T) ≤ mean (F.opening c) fun o => mean (unif (Twig cap)) fun u =>
      if ∃ z, nodes σ c o u z ≠ none ∧ D z then 1 else sc (law cap) (P (top c o u)) (atop T (nodes σ c o u))
  opens : ∀ σ δ c u g, short c → ∀ o ∈ (F.opening c).support, Extends g (nodes σ c o u) →
    let s' := val g (O.T.grow σ (top c o u) δ)
    val g (O.T.reveal σ (top c o u) δ c) = some o ∧ (∃ s ∈ val g (O.T.regrow σ c o), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
      ∀ i, s' i (part c i) = seed c u i
  regrows : ∀ σ c, short c → ∀ o ∈ (F.opening c).support, Leaves (·.isSome) (O.T.regrow σ c o)
  (head : Subsingleton (Bits S.Head)) (left : Subsingleton S.Left)
  note_val : ∀ g σ π, note (val g (F.note σ π)) = val g (O.labels σ π)
  note_plain : ∀ σ π, NoDraw (F.note σ π)
abbrev Coin (cap : ℕ) (S : Shape) := Twig cap × (Fin S.τ → Fin (2 ^ cap)) × (S.E → Fin (2 ^ cap))
abbrev Whole (O : Ops R Pt (Ans cap)) (F : Faker O) := O.Made F × S.Draws × S.Leaves S.Seed × O.Seen

namespace Veil
variable {O : Ops R Pt (Ans cap)} {F : Faker O} {s : R.St} (Y : Veil O F s) (a : R.Say) (w : Bits S.Wit) (sent : O.Sent) (σ : O.Salt)
def front (s : R.St) (a : R.Say) (w : Bits S.Wit) (σ : O.Salt) (k : O.T.Tops × (S.Mask → Bits S.Spare)) :=
  O.T.grow σ k.1 (w ∘ .inl) >>= fun y => O.upto (s, a) w σ y k.2
def rest (k : O.T.Tops × (S.Mask → Bits S.Spare)) :
    Run cap (Option (Proof O)) := do
  let r ← front s a w σ k
  Option.map (fun y => r.2 y.2.1 sent y.1 y.2.2) <$> Y.find σ k.1 r.1
def body (s : R.St) (a : R.Say) (sent : O.Sent) (σ : O.Salt) (plan : F.Plan) (i : Fin O.C.counters) (c : S.Chal) (o : O.T.Open) (d : S.Draws) :
    Run cap (Option (Whole O F)) := do
  let some y ← O.T.regrow σ c o | pure none
  let v ← O.look (s, a) σ c y d
  pure (some (⟨σ, O.shown d v sent i o, ← F.note σ (O.shown d v sent i o), v.h, plan⟩, d, y, v))
def tail (F : Faker O) (s : R.St) (a : R.Say) (sent : O.Sent) (σ : O.Salt) : Run cap (Option (Whole O F)) := do
  let plan ← sample F.plan
  let some (i, c) := F.found plan | pure none
  let o ← sample (F.opening c); let d ← sample (unif S.Draws)
  body s a sent σ plan i c o d
theorem fake_tail : (O.fake F (s, a)).Same (Option.map Prod.fst <$> (O.nonce >>= fun sent => O.salt s sent >>= tail F s a sent)) := by
  refine (O.parts.2 F _).trans (.of_eq ?_)
  rw [_root_.map_bind]
  refine bind_congr fun sent => ?_
  erw [_root_.map_bind]
  refine bind_congr fun σ => ?_
  erw [tail, _root_.map_bind]
  refine bind_congr fun plan => ?_
  rcases F.found plan with _ | ⟨i, c⟩
  · rfl
  · simp only [_root_.map_bind, body]
    refine bind_congr fun o => bind_congr fun d => bind_congr fun y => ?_
    cases y
    · rfl
    · simp only [_root_.map_bind, map_pure, Option.map_some]
variable (c : S.Chal) (o : O.T.Open)
/-- Nodes and leaves, labels, and all entries of a simulated proof. -/
def early' (γ : Coin cap S) (y : (i : Fin S.τ) → S.Tape i) : Tb cap :=
  atop (Y.nodes σ c o γ.1) (Vole.put (Y.leafPt σ c γ.1) fun i => lift (Y.tape i) (y i) (γ.2.1 i))
def marks (l : S.E → Bits S.Label) (y : S.E → Bits S.Mask) (r : S.E → Fin (2 ^ cap)) : Tb cap :=
  Vole.put (fun e => Y.labelPt σ e (l e + S.cut w)) fun e => lift Y.hash (y e) (r e)
def unseen (s : R.St) (a : R.Say) (w : Bits S.Wit) (c : S.Chal) (d : S.Draws) (v : O.Seen) := Ops.explain (s, a) w c d (Classical.arbitrary _) v
def entries (b : Whole O F) (γ : Coin cap S) : Tb cap :=
  let y := unseen s a w b.1.π.later.c b.2.1 b.2.2.2
  atop (atop (Y.early' b.1.σ b.1.π.later.c b.1.π.opening γ y.1) (Y.marks w b.1.σ b.2.2.2.lab y.2.2 γ.2.2)) (F.install b.1.plan b.1.h)
/-- The hidden points of a proof. -/
def hid (m : O.Made F) (u : Twig cap) (z : Pt) : Prop := Y.nodes m.σ m.π.later.c m.π.opening u z ≠ none ∨
  (∃ i, z = Y.leafPt m.σ m.π.later.c u i) ∨ ∃ e, z = Y.labelPt m.σ e (Y.note m.note e + S.cut w)
variable {Y a w sent σ c o} {γ : Coin cap S} {g : Full cap} {plan : F.Plan} {i : Fin O.C.counters} {d : S.Draws} {y : S.Leaves S.Seed}
theorem early_ne {t z} (h : Y.early' σ c o γ t z ≠ none) : Y.nodes σ c o γ.1 z ≠ none ∨ ∃ i, z = Y.leafPt σ c γ.1 i := (atop_ne h).imp_right Vole.put_ne
theorem early_sort {t z} (h : Y.early' σ c o γ t z ≠ none) : z.sort ≤ 1 := by
  rcases early_ne h with h | ⟨i, rfl⟩
  exacts [(Y.nodes_sort _ _ _ _ _ h).trans_le zero_le_one, (Y.leaf_sort ..).le]
theorem marks_sort {l t r z} (h : Y.marks w σ l t r z ≠ none) : z.sort = 2 := by obtain ⟨e, rfl⟩ := Vole.put_ne h; exact Y.label_sort ..
variable (Y) in
include Y in
theorem install_sort {h z} (e : F.install plan h z ≠ none) : z.sort = 3 := Y.spot_sort _ _ (Y.install_ne _ _ _ e)
theorem later_c (v) (e : v = val g (O.look (s, a) σ c y d)) (i) : (v.later i).c = c := by
  obtain ⟨fix, garbled, hidden, α, a, pads⟩ := d
  subst e; simp only [Ops.look, val_bind, val_pure]
structure Ran (Y : Veil O F s) (g : Full cap) (a : R.Say) (sent : O.Sent) (σ : O.Salt) (plan : F.Plan) (i : Fin O.C.counters) (c : S.Chal)
    (o : O.T.Open) (d : S.Draws) (f : Whole O F) : Prop where
  seeds : val g (O.T.regrow σ c o) = some f.2.2.1
  view : val g (O.look (s, a) σ c f.2.2.1 d) = f.2.2.2
  eq : f.1 = ⟨σ, O.shown d f.2.2.2 sent i o, f.1.note, f.2.2.2.h, plan⟩
  note : Y.note f.1.note = f.2.2.2.lab
  draws : f.2.1 = d
  chal : f.1.π.later.c = c
theorem val_body (e : val g (O.T.regrow σ c o) = some y) : let v := val g (O.look (s, a) σ c y d)
    val g (body s a sent σ plan i c o d) = some (⟨σ, O.shown d v sent i o, val g (F.note σ (O.shown d v sent i o)), v.h, plan⟩, d, y, v) := by
  simp only [body, val_bind, e, val_pure]
variable (Y) in
theorem ran {f} (h : val g (body s a sent σ plan i c o d) = some f) : Ran Y g a sent σ plan i c o d f := by
  rcases e : val g (O.T.regrow σ c o) with _ | y
  · simp only [body, val_bind, e] at h; cases h
  rw [val_body e] at h
  cases h
  have hc := later_c (g := g) (s := s) (a := a) (σ := σ) (c := c) (y := y) (d := d) _ rfl i
  refine ⟨e, rfl, rfl, (Y.note_val ..).trans ?_, rfl, hc⟩
  obtain ⟨_, _, _, hv⟩ := Ops.looks (O := O) g (s, a) σ c y d
  simp only [Ops.labels, Ops.shown, hc, val_bind]
  erw [e]
  simp only [val_bind, val_pure, val_allD, val_ite]
  rw [hv.lab, hv.t]
theorem three {t l x r} {H : Tb cap} (hH : ∀ z, H z ≠ none → z.sort = 3) (h : Extends g (atop (atop (Y.early' σ c o γ t) (Y.marks w σ l x r)) H)) :
    Extends g (Y.early' σ c o γ t) ∧ Extends g (Y.marks w σ l x r) := by
  have := h.left fun z e => by_contra fun n => (atop_ne e).elim (fun e => by have := early_sort e; have := hH z n; omega)
    fun e => by have := marks_sort e; have := hH z n; omega
  exact ⟨this.left fun z e => by_contra fun n => by have := early_sort e; have := marks_sort n; omega, this.right⟩
section Values
variable (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hx : R.Holds (s, a) w) (hf : F.found plan = some (i, c)) (ho : o ∈ (F.opening c).support)
  (e : val g (O.T.regrow σ c o) = some y) {v} (ev : val g (O.look (s, a) σ c y d) = v)
  (h1 : Extends g (Y.early' σ c o γ (unseen s a w c d v).1)) (h2 : Extends g (Y.marks w σ v.lab (unseen s a w c d v).2.2 γ.2.2))
include hS hR hx hf ho e ev h1 h2
theorem val_front : let r := val g (front s a w σ (Y.top c o γ.1, (unseen s a w c d v).2.1))
    (r.1 = v.h ∧ r.2 c = O.shown d v) ∧ val g (O.T.reveal σ (Y.top c o γ.1) (w ∘ .inl) c) = some o := by
  have n := h1.left fun z e => by_contra fun n => by
    obtain ⟨i, rfl⟩ := Vole.put_ne n; have := Y.nodes_sort _ _ _ _ _ e; rw [Y.leaf_sort] at this; cases this
  obtain ⟨r, ⟨y', hy, off⟩, hid⟩ := Y.opens σ (w ∘ .inl) c γ.1 g (Y.found_ok _ _ _ hf).2 o ho n
  obtain rfl : y = y' := Option.some.inj (e.symm.trans hy)
  subst ev
  refine ⟨?_, r⟩
  simp only [front, val_bind]
  refine explains S R _ _ O g (s, a) w σ c y _ d _ hS hR hx (Y.found_ok _ _ _ hf).1 off (fun i _ => Y.head.elim ..) (fun i => ?_) fun k => ?_
  · rw [hid i, Y.leaf_val, h1.right _ _ (put_at (Y.leaf_inj ..) _ i)]; exact (Y.even_tape i).lift_part ..
  · rw [Y.hash_val, h2 _ _ (put_at (Y.label_inj σ _) _ k)]; exact Y.even_hash.lift_part ..
theorem val_rest (h3 : Extends g (F.install plan v.h)) :
    val g (Y.rest a w sent σ (Y.top c o γ.1, (unseen s a w c d v).2.1)) = some (O.shown d v sent i o) := by
  obtain ⟨⟨a, b⟩, r⟩ := val_front hS hR hx hf ho e ev h1 h2
  simp only [rest, val_bind, val_map, a]
  rw [Y.search _ _ _ _ _ _ _ _ _ h3 hf r]
  exact congrArg some (congrFun (congrFun (congrFun b sent) i) o)
end Values

/-! ## Drawn ahead -/
variable (Y a w sent σ) (φ : Option (Proof O) → Run cap Prop) (D : Pt → Prop)
include Y in
theorem only_front (k) : Only (·.sort ≠ 3) (front s a w σ k) := by
  have H := Y.early
  refine only_bind ((Y.grow_only ..).mono fun z h => by omega) fun _ => (only_of_calls (o := isLast) ?_).mono fun _ => last_sort
  obtain ⟨m0, tell⟩ := a
  exact zero_bind (calls_zero_allD fun _ => H.leaf ..) fun _ => zero_bind (calls_zero_all fun _ => H.hash ..) fun _ =>
    zero_bind (calls_zero_all fun _ => H.hash ..) fun _ => zero_bind (H.first ..) fun _ => zero_bind (H.one _) fun _ =>
    zero_bind (H.second ..) fun _ => zero_bind (H.rounds ..) fun _ => zero_bind (H.chi _) fun _ => zero_bind (H.third ..) fun _ => trivial
def seen (O : Ops R Pt (Ans cap)) (σ : O.Salt) (c : S.Chal) (o : O.T.Open) (hid : Fin S.τ → S.Com) : Run cap (S.Leaves S.Seed × S.Tapes) :=
  O.T.regrow σ c o >>= fun y => (y.getD default, ·) <$> O.opened σ c (y.getD default) hid
include Y in
theorem only_seen (c o hid) : Only (·.sort ≤ 1) (seen O σ c o hid) :=
  only_bind ((Y.regrow_only ..).mono fun z h => by omega) fun _ =>
    only_map _ (only_map _ (only_allD fun _ => only_ite (fun _ => trivial) fun _ => (Y.leaf_only ..).mono fun z h => by omega))
def labs (w : Bits S.Wit) (c : S.Chal) (y : (i : Fin S.τ) → S.Tape i) (k : S.Mask → Bits S.Spare) (r : S.Leaves S.Seed × S.Tapes) :=
  Shape.label (corrected (rows r.1 r.2 c) (fixes r.1 (fun i j => if j = part c i then y i else r.2 i j) w k) c)
def planned (plan : F.Plan) (k : O.T.Tops × (S.Mask → Bits S.Spare)) : Run cap Prop := front s a w σ k >>= fun r =>
  if ∃ z, Y.spot r.1 z ∧ D z then pure True else (Y.rest a w sent σ k >>= φ).via (patch (F.install plan r.1))
def veiled (plan : F.Plan) (c : S.Chal) (o : O.T.Open) (γ : Coin cap S) (y : S.Unseen) : Run cap Prop :=
  seen O σ c o (fun i => (y.1 i).1) >>= fun r =>
    if ∃ z, (∃ k, z = Y.labelPt σ k (labs w c y.1 y.2.1 r k + S.cut w)) ∧ D z then pure True else
      (Y.planned a w sent σ φ D plan (Y.top c o γ.1, y.2.1)).via (patch (Y.marks w σ (labs w c y.1 y.2.1 r) y.2.2 γ.2.2))
variable {T : Tb cap}
theorem sc_veiled (plan c o u r x k) (hT : ∀ z, z.sort = 2 → T z ≠ none → D z) :
    sc (law cap) (Y.planned a w sent σ φ D plan (Y.top c o u, k)) T ≤ mean (unif _) fun y => mean (unif _) fun r' =>
      sc (law cap) (Y.veiled a w sent σ φ D plan c o (u, r, r') (x, k, y)) T := by
  unfold veiled
  dsimp only
  generalize Y.planned a w sent σ φ D plan (Y.top c o u, k) = p
  refine le_of_le_of_eq (sc_named (law cap) p (kind := (·.sort = 2)) ((Y.only_seen σ c o fun i => (x i).1).mono fun z h => by omega)
    (spot := fun r z => ∃ e, z = Y.labelPt σ e (labs w c x k r e + S.cut w)) (by rintro _ _ ⟨_, rfl⟩; exact Y.label_sort ..)
    (unif ((S.E → Bits S.Mask) × (S.E → Fin (2 ^ cap)))) (fun r y => Y.marks w σ (labs w c x k r) y.1 y.2) (fun r T' h => ?_) hT) (mean_unif_prod _)
  exact (sc_lift (B := fun _ : S.E => Bits S.Mask) (fun _ => Y.even_hash) p (Y.label_inj σ fun e => labs w c x k r e + S.cut w)
    fun e => h _ ⟨e, rfl⟩).trans (mean_unif_prod fun y : (S.E → Bits S.Mask) × (S.E → Fin (2 ^ cap)) =>
      sc (law cap) p (atop T' (Y.marks w σ (labs w c x k r) y.1 y.2))).symm
theorem ahead (hD : ∀ z, T z ≠ none → D z) : mean (unif (Word 128)) (fun ρ => mean (unif (S.Mask → Bits S.Spare)) fun k =>
      sc (law cap) (Y.root σ ρ >>= fun t => Y.rest a w sent σ (t, k) >>= φ) T) ≤
    mean F.plan fun plan => (F.found plan).elim 1 fun y => mean (F.opening y.2) fun o => mean (unif (Coin cap S)) fun γ =>
      mean (unif S.Unseen) fun v => if ∃ z, Y.early' σ y.2 o γ v.1 z ≠ none ∧ D z then 1 else
        sc (law cap) (Y.veiled a w sent σ φ D plan y.2 o γ v) (atop T (Y.early' σ y.2 o γ v.1)) := by
  refine le_trans (b := mean F.plan fun plan => mean (unif _) fun k => mean (unif (Word 128)) fun ρ =>
    sc (law cap) (Y.root σ ρ >>= fun t => Y.planned a w sent σ φ D plan (t, k)) T) ?_ (mean_mono _ fun plan _ => ?_)
  · rw [mean_comm, mean_comm F.plan]
    refine mean_mono _ fun k _ => ?_
    rw [mean_comm F.plan]
    refine mean_mono _ fun ρ _ => ?_
    simp only [sc_bind _ (Y.root σ ρ)]
    rw [mean_comm F.plan]
    refine mean_mono _ fun r hr => sc_named (law cap) (Y.rest a w sent σ (r.1, k) >>= φ) (kind := (·.sort = 3)) (D := D)
      (Y.only_front a w σ (r.1, k)) (spot := fun r => Y.spot r.1) (fun _ => Y.spot_sort _) F.plan (fun r plan => F.install plan r.1)
      (fun r => Y.install_law _ r.1) fun z a b => hD z ?_
    rwa [(Y.root_only σ ρ).keeps _ hr (by omega)] at b
  rcases hf : F.found plan with _ | ⟨i, c⟩
  · exact mean_le_one _ fun _ => mean_le_one _ fun _ => sc_le_one ..
  simp only [Option.elim]
  refine (mean_mono _ fun k _ => Y.grown σ c (Y.found_ok _ _ _ hf).2 _ T D hD).trans ?_
  rw [mean_comm]
  refine mean_mono _ fun o _ => ?_
  rw [mean_comm, mean_unif_prod (α := Twig cap) (β := (Fin S.τ → Fin (2 ^ cap)) × (S.E → Fin (2 ^ cap)))]
  refine mean_mono _ fun u _ => ?_
  simp only [mean_unif_prod (α := Fin S.τ → Fin (2 ^ cap)), mean_unseen]
  refine le_of_le_of_eq (b := mean (unif _) fun k => mean (unif _) fun x => mean (unif _) fun r => mean (unif _) fun y => mean (unif _) fun r' =>
    if ∃ z, Y.early' σ c o (u, r, r') x z ≠ none ∧ D z then 1 else
      sc (law cap) (Y.veiled a w sent σ φ D plan c o (u, r, r') (x, k, y)) (atop T (Y.early' σ c o (u, r, r') x))) (mean_mono _ fun k _ => ?_) ?_
  swap
  · rw [mean_comm]
    simp only [mean_comm (unif (S.Mask → Bits S.Spare)) (unif (Fin S.τ → Fin (2 ^ cap)))]
    rw [mean_comm]
    refine congrArg _ (funext fun r => ?_)
    simp only [mean_comm (unif (S.E → Bits S.Mask)) (unif (S.E → Fin (2 ^ cap))), mean_comm (unif (S.Mask → Bits S.Spare)) (unif (S.E → Fin (2 ^ cap)))]
    rw [mean_comm]
  by_cases b : ∃ z, (Y.nodes σ c o u z ≠ none ∨ ∃ i, z = Y.leafPt σ c u i) ∧ D z
  · obtain ⟨z, n, b⟩ := b
    refine le_trans (b := 1) (by split; exacts [le_rfl, sc_le_one ..]) (le_mean _ fun x _ => le_mean _ fun _ _ => le_mean _ fun _ _ =>
      le_mean _ fun _ _ => le_of_eq (if_pos ⟨z, fun e => ?_, b⟩).symm)
    rcases n with n | ⟨i, rfl⟩
    exacts [n (atop_eq_none.1 e).1, put_full (Y.leaf_inj ..) _ i (atop_eq_none.1 e).2]
  rw [if_neg fun ⟨z, n, d⟩ => b ⟨z, .inl n, d⟩]
  refine (sc_lift Y.even_tape _ (Y.leaf_inj σ c u) fun i => atop_eq_none.2 ⟨by_contra fun e => b ⟨_, .inr ⟨i, rfl⟩, hD _ e⟩, by_contra fun e => by
    have := Y.nodes_sort _ _ _ _ _ e; rw [Y.leaf_sort] at this; cases this⟩).trans_le
    (mean_mono _ fun x _ => mean_mono _ fun r _ => ?_)
  have m (r') : ¬ ∃ z, Y.early' σ c o (u, r, r') x z ≠ none ∧ D z := fun ⟨z, e, d⟩ => b ⟨z, early_ne e, d⟩
  simp only [if_neg (m _)]
  rw [atop_assoc]
  exact Y.sc_veiled a w sent σ φ D plan c o u r x k fun z a e => hD z ((atop_ne e).resolve_right fun e => by
    have := early_sort (γ := (u, r, fun _ => 0)) (t := x) e; omega)
end Veil
end Vrf.Transparency.Bytes
