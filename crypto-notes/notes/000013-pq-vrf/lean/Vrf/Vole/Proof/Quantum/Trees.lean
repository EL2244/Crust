import Vrf.Vole.Proof.Quantum.Slice
import Vrf.Vole.Proof.Quantum.DirectOk
/-! # Step 2: the hidden paths are drawn ahead for each salt, and written when the salt is used -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
/-- Each point that a proof reads lies in the slot of its salt, or in none. -/
structure Placed (slot : Pt R X → Option X.Salt) : Prop where
  own : ∀ σ z, z.isTree σ ∨ z.isLabel σ → slot z = some σ
  chain : ∀ σ z, κ.J σ z → slot z = some σ ∨ slot z = none
  last : ∀ σ h i z, κ.I σ h → z = .grind (κ.d h) i ∨ z = .delta (κ.d h) i → slot z = some σ ∨ slot z = none
  salt : ∀ z, Pt.isSalt z → slot z = none
abbrev Tapes1 (S : Shape) := (i : Fin S.τ) → S.Tape i
def shifted (w : Bits S.Wit) (x : Plan X × κ.T.Tops) : κ.T.Tops := (κ.found x.1).elim x.2 fun y => κ.H.shift (w ∘ .inl) y.2 x.2
/-- The kept proof whose hidden entries are y. -/
def explained (hS : S.Exact) (g : Tab X R) (σ : X.Salt) (s : R.St) (r : Note R X) (P : Plan X) (a : Fin κ.C.counters × S.Chal × κ.H.Y)
    (y : S.Unseen) : κ.Kept :=
  let o := κ.H.opens (r.2.1 ∘ .inl) a.2.1 a.2.2
  let d := (κ.O.explainEquiv g (s, r.2.2) r.2.1 σ a.2.1 (κ.seeds g σ a.2.1 o) hS).symm y
  κ.mk' g (s, r.2.2) r.1 σ P a.1 a.2.1 o d.1 d.2
@[reducible] def paths (hS : S.Exact) (wit : Wit0 R) (slot : Pt R X → Option X.Salt) :
    Slots (Pt.Ans (R := R) (X := X)) R.St (Proof κ.O) X.Salt where
  N := Note R X
  X := Plan X × κ.T.Tops
  W := κ.Drawn × κ.T.Tops × Tapes1 S
  U := κ.H.U
  slot := slot
  pick := κ.pick wit
  coins _ := unif _
  cell _ := κ.drawn.bind fun a => (unif _).map (a, ·)
  rest _ := κ.H.rest
  plant σ w u g := w.1.2.elim ((w.1.1, w.2.1), g) fun a =>
    ((w.1.1, κ.H.base a.2.1 a.2.2 u), Late.fill (κ.H.hid σ a.2.1 a.2.2 u w.2.2) g)
  stuck w := w.1.2 = none
  left σ r s x g := (unif _).bind fun k => (unif _).map (κ.midAt g s σ r (κ.shifted r.2.1 x, k) x.1)
  both σ r s w g := w.1.2.elim (.pure (none, fun _ => none, fun _ => none)) fun a => (unif _).bind fun k => (unif _).map fun z =>
    (fun m : κ.Kept => (some m.proof, (planOv (κ.d m.v.h) m.plan).or (lack m r.2.1), writes m r.2.1))
      (κ.explained hS g σ s r w.1.1 a (w.2.2, k, z))
variable {κ} {hS : S.Exact} {wit : Wit0 R} {slot : Pt R X → Option X.Salt}
theorem explained_unseen (g σ s r P a y) : (κ.explained hS g σ s r P a y).unseen r.2.1 = y :=
  (κ.O.explainEquiv g (s, r.2.2) r.2.1 σ a.2.1 _ hS).apply_symm_apply y
theorem paths_left : (κ.paths hS wit slot).serveL = κ.mid wit := by
  refine funext fun g => funext fun s => congrArg _ (funext fun y => ?_)
  rcases y with _ | ⟨σ, r⟩
  · rfl
  refine ext_mean fun φ => ?_
  simp only [Option.elim_some, midK, mean_bind, mean_map]
  rw [mean_unif_prod, mean_comm (unif κ.T.Tops)]
  refine congrArg _ (funext fun P => ?_)
  simp only [shifted]
  cases κ.found P with
  | none => rfl
  | some y =>
    exact mean_unif_equiv (κ.H.shift (r.2.1 ∘ .inl) y.2) fun a => mean (unif _) fun k => mean (unif _) fun z =>
      φ ⟨(κ.midAt g s σ r (a, k) P z).1, some σ, (κ.midAt g s σ r (a, k) P z).2, False⟩
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
include ok
theorem paths_right : (κ.paths hS wit slot).serveR = κ.simulated wit := by
  refine funext fun g => funext fun s => congrArg _ (funext fun y => ?_)
  rcases y with _ | ⟨σ, r⟩
  · rfl
  refine ext_mean fun φ => ?_
  simp only [Option.elim_some, mean_bind, mean_map, keepLaw_eq, mean_drawn]
  refine congrArg _ (funext fun P => ?_)
  rcases κ.found P with _ | ⟨i, c⟩
  · simp [outOf]
  simp only [Option.elim_some, mean_bind, mean_map, ← ok.opening (r.2.1 ∘ .inl) c]
  refine congrArg _ (funext fun y => ?_)
  let ψ (m : κ.Kept) := φ (outOf σ r.2.1 (some m))
  have := mean_explain κ.O g (s, r.2.2) r.2.1 σ c (κ.seeds g σ c (κ.H.opens (r.2.1 ∘ .inl) c y)) hS fun z =>
    ψ (κ.explained hS g σ s r P (i, c, y) z)
  rw [mean_unif_prod] at this
  conv at this => lhs; enter [2, t]; rw [mean_unif_prod]
  rw [mean_unif_prod]
  dsimp only
  refine ((mean_const _ _).trans (Eq.trans ?_ this)).trans (congrArg _ (funext fun d => congrArg _ (funext fun l => congrArg ψ ?_)))
  · simp [ψ, outOf]
  · have e := (κ.O.explainEquiv g (s, r.2.2) r.2.1 σ c (κ.seeds g σ c (κ.H.opens (r.2.1 ∘ .inl) c y)) hS).symm_apply_apply (d, l)
    rw [Ops.explainEquiv_apply] at e
    simp only [explained]
    erw [e]
theorem paths_law (σ) (φ : (Plan X × κ.T.Tops) × Tab X R → ℝ≥0∞) : mean (((κ.paths hS wit slot).cell σ).bind fun w =>
    ((κ.paths hS wit slot).rest σ).bind fun u => (pi Pt.law).map ((κ.paths hS wit slot).plant σ w u)) φ =
    mean (((κ.paths hS wit slot).coins σ).bind fun x => (pi Pt.law).map (x, ·)) φ := by
  simp only [mean_bind, mean_map, mean_drawn]
  rw [mean_unif_prod]
  refine congrArg _ (funext fun P => ?_)
  rcases e : κ.found P with _ | ⟨i, c⟩
  · simp only [Option.elim_none, mean_const]
    rw [mean_unif_prod]; simp only [mean_const]
  · have := congrArg (mean · fun r => φ ((P, r.1), r.2)) (ok.law σ c (found_ok e).2)
    simp only [mean_bind, mean_map] at this
    simp only [Option.elim_some, ← this]
    refine congrArg _ (funext fun y => ?_)
    rw [mean_unif_prod]
    dsimp only
    refine (mean_const _ _).trans ?_
    rw [mean_comm]
    refine congrArg _ (funext fun u => ?_)
    rw [law_leaves σ c (κ.H.seed c y u), mean_comm]; simp only [Paths.hid, fill_or]
theorem paths_agree (hR : R.Graded (S.dm + 1)) {g s σ} {r : Note R X} (hx : R.Holds (s, r.2.2) r.2.1) (hw : Nonempty S.E → S.cut r.2.1 ≠ 0)
    {P i c y} (hm : (P, some (i, c, y)) ∈ κ.drawn.support) (u t k z) {m} (e : m = κ.explained hS g σ s r P (i, c, y) (t, k, z)) :
    κ.midAt (Late.fill (κ.H.hid σ c y u t) g) s σ r (κ.H.shift (r.2.1 ∘ .inl) c (κ.H.base c y u), k) P z =
      (some m.proof, (planOv (κ.d m.v.h) m.plan).or (lack m r.2.1)) := by
  obtain ⟨hf, hy⟩ := mem_drawn hm
  have sh := (found_ok hf).2
  have un : m.unseen r.2.1 = (t, k, z) := e ▸ explained_unseen ..
  set g' := Late.fill (κ.H.hid σ c y u t) g with hg
  have nd : ∀ z, z.isNode σ → g' z = Late.fill (κ.H.nodes σ c y u) g z := fun z hz => by
    cases z <;> first | exact hz.elim | simp [hg, Late.fill, Paths.hid, Ov.or, leafOv]
  have lf : ∀ i j s, g' (.leaf σ i j s) = (leafOv σ c (κ.H.seed c y u) t (.leaf σ i j s)).getD (g (.leaf σ i j s)) :=
    fun i j s => by simp only [hg, Late.fill, Paths.hid, Ov.or, ok.own σ c y u (.leaf σ i j s) id, Option.none_or]
  obtain ⟨rv, ⟨s', hs, off⟩, hid, -⟩ := ok.opened σ (r.2.1 ∘ .inl) c y hy u g' sh fun z v e => by
    rw [nd z (by_contra fun n => by simp [ok.own σ c y u z n] at e), Late.fill, e]; rfl
  have es : κ.seeds g' σ c (κ.H.opens (r.2.1 ∘ .inl) c y) = κ.seeds g σ c (κ.H.opens (r.2.1 ∘ .inl) c y) := by
    rw [seeds, seeds, ← ok.unread σ _ c y hy u g sh, (ok.regrow ..).2 g' _ nd]
  have es' : κ.seeds g σ c (κ.H.opens (r.2.1 ∘ .inl) c y) = s' := by rw [← es, seeds, show val g' _ = some s' from hs]; rfl
  have tp : tapesOf g' σ c s' t = tapesOf g σ c s' t := by
    funext i j; simp only [tapesOf]; split
    · rfl
    · next n => rw [lf]; simp [leafOv, n]
  obtain ⟨a, b⟩ : m.v.t = tapesOf g σ c s' t ∧ (fun k => m.v.lab k + S.cut r.2.1) = lacking g σ c s' r.2.1 t := by
    have := lack_eq (κ := κ) (g := g) (σ := σ) (x := (s, r.2.2)) (w := r.2.1) (sent := r.1) (P := P) (i := i) (c := c)
      (o := κ.H.opens (r.2.1 ∘ .inl) c y) (d := m.d) (left := m.left)
    simp only at this
    rw [show κ.mk' g (s, r.2.2) r.1 σ P i c (κ.H.opens (r.2.1 ∘ .inl) c y) m.d m.left = m from by rw [e]; rfl, un, es'] at this
    exact this
  have ht : (fun i => g' (.leaf σ i (part c i) (val g' (κ.T.grow σ (κ.H.shift (r.2.1 ∘ .inl) c (κ.H.base c y u)) (r.2.1 ∘ .inl)) i
      (part c i)))) = t := funext fun i => by rw [hid i, lf]; simp [leafOv]
  have lb : κ.labs g' σ r.2.1 (κ.H.shift (r.2.1 ∘ .inl) c (κ.H.base c y u)) P z = lack m r.2.1 := by
    rw [labs, labPos, show κ.found' P = some (i, c) from hf, Option.bind_some, rv, Option.map_some, Option.elim_some, ht, es, es', lack, un,
      b, a, show m.σ = σ from by rw [e]; rfl, show lacking g' σ c s' r.2.1 t = lacking g σ c s' r.2.1 t from
        funext fun k => by rw [lacking, lacking, tp]]
    refine congrArg (fun C => labOv σ (X.tag C) _ _) (funext fun i => funext fun j => ?_)
    simp only [coms, comsOf, tapesOf]
    split
    · next n => rw [n, ← ht]
    · next n => rw [off i j n, lf]; simp [leafOv, n]
  have em : m = κ.mk' g (s, r.2.2) r.1 σ P i c (κ.H.opens (r.2.1 ∘ .inl) c y) m.d m.left := by rw [e]; rfl
  have h1 : ∀ z, z.isTree σ → Late.fill (lack m r.2.1) g' z = Late.fill (κ.H.hid σ c y u (m.unseen r.2.1).1) g z := fun z n => by
    rw [un]; exact fill_none (lack_none (by cases z <;> first | exact id | exact n.elim))
  have h2 : ∀ z, z.isLabel σ → Late.fill (lack m r.2.1) g' z = Late.fill (lack m r.2.1) g z := fun z n =>
    fill_congr (fill_none (hid_none ok (by cases z <;> first | exact id | exact n.elim)))
  have h3 : ∀ z, κ.J σ z → Late.fill (lack m r.2.1) g' z = g z := fun z n =>
    (fill_none (lack_none fun c => chain_off (κ.chain.sub _ _ n) _ (.inr c))).trans
      (fill_none (hid_none ok fun c => chain_off (κ.chain.sub _ _ n) _ (.inl c)))
  have fr := (agree_front ok hS hR hx hw hf hy em h1 h2 h3).1
  rw [un] at fr
  have pl : m.plan = P := by rw [e]; rfl
  simp only [midAt, lb, lastOf, fr, pl]
  refine congrArg (·, _) ?_
  have := agree ok hS hR hx hw hf hy em (g' := Late.fill (planOv (κ.d m.v.h) P) (Late.fill (lack m r.2.1) g'))
    (fun z n => (fill_none (plan_none (mine_last ok (.inl n)))).trans (h1 z n))
    (fun z n => (fill_none (plan_none (mine_last ok (.inr (.inl n))))).trans (h2 z n))
    (fun z n => (fill_none (plan_none (mine_last ok (.inr (.inr n))))).trans (h3 z n)) fun j => by simp [Late.fill, planOv]
  rw [un] at this
  exact this
theorem paths_ok (hR : R.Graded (S.dm + 1)) (af : κ.H.After κ.F κ.A ε) (pl : κ.Placed slot) (hv : Valid wit) :
    (κ.paths hS wit slot).Ok (pi Pt.law) (fun _ => True) ε := by
  have cell {σ} {w : κ.Drawn × κ.T.Tops × Tapes1 S} (h : w ∈ ((κ.paths hS wit slot).cell σ).support) : w.1 ∈ κ.drawn.support := by
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ha
  have mem {σ r s P a b g y} (hy : y ∈ ((κ.paths hS wit slot).both σ r s ((P, some a), b) g).support) : ∃ k z m,
      m = κ.explained hS g σ s r P a (b.2, k, z) ∧ y = (some m.proof, (planOv (κ.d m.v.h) m.plan).or (lack m r.2.1), writes m r.2.1) := by
    obtain ⟨k, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨k, z, _, rfl, rfl⟩
  refine ⟨fun σ => ext_mean (paths_law ok σ), fun g g' h => pick_congr (fun z n => h z (pl.salt z n)) wit, fun σ w u g g' h => ?_,
    fun σ w u g z h => ?_, fun σ r s x g g' h => ?_, fun g s σ r hp w hw u _ ns => ?_, fun σ r s w g y hy z => ?_,
    fun σ g z _ _ => ?_, fun g s σ r hp w hw ns _ y hy z hz => ?_⟩
  · obtain ⟨⟨P, _ | a⟩, b⟩ := w
    exacts [⟨rfl, h⟩, ⟨rfl, fun z n => fill_congr (h z n)⟩]
  · obtain ⟨⟨P, _ | a⟩, b⟩ := w
    exacts [rfl, fill_none (hid_none ok fun n => h (pl.own σ z (.inl n)))]
  · refine congrArg (unif _).bind (funext fun k => congrArg (PMF.map · (unif _)) (funext fun y => midAt_congr ok (fun z n => h z ?_)
      (fun d i I => ⟨h _ (pl.last σ d i _ I (.inl rfl)), h _ (pl.last σ d i _ I (.inr rfl))⟩) ..))
    rcases n with n | n | n
    exacts [.inl (pl.own σ z (.inl n)), .inl (pl.own σ z (.inr n)), pl.chain σ z n]
  · obtain ⟨⟨P, _ | ⟨i, c, y⟩⟩, b⟩ := w
    · exact (ns rfl).elim
    have hm := cell hw
    simp only [Option.elim_some, shifted, show κ.found P = some (i, c) from (mem_drawn hm).1, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun k => congrArg (PMF.map · _) (funext fun z => ?_))
    exact paths_agree ok hR (hv s _ (picked hp).1).1 (hv s _ (picked hp).1).2 hm u b.2 k z rfl
  · obtain ⟨⟨P, _ | a⟩, b⟩ := w
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
      exact ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨k, y', m, e, rfl⟩ := mem hy
    have ms : m.σ = σ := by rw [e]; rfl
    have I : κ.I σ m.v.h := by rw [e]; exact mk_I ..
    have t (n : slot z ≠ some σ) : lack m r.2.1 z = none ∧ told κ.tells m r.2.1 z = none :=
      ⟨lack_none fun c => n (pl.own σ z (.inr (ms ▸ c))), by
        cases b : κ.tells.guess m z with
        | none => rw [told, b]; rfl
        | some δ => exact (n (pl.own σ z (ms ▸ guess_salt af b))).elim⟩
    refine ⟨fun h => ?_, fun k' h ne => ?_⟩
    · have := t fun c => nomatch (show slot z = none from h).symm.trans c
      simp only [writes, Ov.or, this.1, this.2]
    · have := t fun c => ne (Option.some.inj ((show slot z = some k' from h).symm.trans c))
      have p : planOv (κ.d m.v.h) m.plan z = none := by_contra fun c => by
        obtain ⟨i, c⟩ := planOv_ne c
        rcases pl.last σ _ i z I c with c | c <;> replace c := (show slot z = some k' from h).symm.trans c
        exacts [ne (Option.some.inj c), nomatch c]
      simp only [writes, Ov.or, this.1, this.2, p, Option.or_none, and_self]
  · simp only [mean_bind, mean_map, mean_drawn]
    refine mean_le _ fun P _ => ?_
    rcases f : κ.found P with _ | ⟨i, c⟩
    · simp
    · exact le_trans (mean_mono _ fun y _ => mean_le _ fun b _ => mean_mono _ fun u _ => ind_mono fun n =>
        ⟨b.2, fun c => n (fill_none c)⟩) (ok.before σ c z (found_ok f).2)
  · obtain ⟨⟨P, _ | ⟨i, c, y'⟩⟩, b⟩ := w
    · exact (ns rfl).elim
    obtain ⟨k, y'', m, e, rfl⟩ := mem hy
    have hm := mem_drawn (cell hw)
    have un : b.2 = (m.unseen r.2.1).1 := by rw [e, explained_unseen]
    obtain ⟨ms, mc⟩ : σ = m.σ ∧ c = m.c := by rw [e]; exact ⟨rfl, rfl⟩
    refine le_of_eq_of_le (congrArg _ (funext fun u => ?_)) (after_share ok af (m := m) (w := r.2.1) (y := y') (g := g) (mc ▸ hm.2)
      (by rw [e]; rfl) (mc ▸ (found_ok hm.1).2) z)
    simp only [Option.elim_some, un, ← ms, ← mc]
    refine congrArg (fun a => ind (a ≠ _)) ?_
    simp only [Ov.or, Late.fill]
    cases planOv (κ.d m.v.h) m.plan z with
    | some v => rfl
    | none =>
      by_cases n : z.isTree σ
      · rw [lack_none (by cases z <;> first | exact id | exact n.elim)]; rfl
      · rw [hid_none ok n]; rfl
end Kit
end Vrf.Vole
