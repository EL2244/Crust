import Vrf.Ring.Cipher.Proof.Middle
/-! # The middle step in the suite Aes -/
noncomputable section
namespace Vrf.Ring.HideAes
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Qrom Vrf.Late Gadget Shape Fintype Setup Hide
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} {a : S.Aes X M} (hS : S.G.Exact) {s : Req S X M} {r : S.z.Sent} {σ : S.z.Salt}
variable (a) in
/-- Models whose trees come from the cipher, and in which nothing else does. -/
structure Clan (μ : Cip S → Model ℓ X M) : Prop where
  grown : ∀ E T, Grown a E ((μ E).pts T)
  off : ∀ E E' T (z : S.Point X M), (∀ σ, ¬ z.isTree σ) → (μ E).pts T z = (μ E').pts T z
  mix : ∀ E E', (μ E).mix = (μ E').mix
variable {μ : Cip S → Model ℓ X M} (fam : Clan a μ) (hb : S.z.binds = false) (hβ : LinearIndependent (ZMod 2) S.β)
include fam hb in
theorem wide_keep {E E' T P o} (e : (μ E).pts T (.salt s.1.1 r) = σ)
    (h : ∀ z ∈ (points (grown a E) σ (chal X M P) o).flatMap (pairs a), E' (z.1, ()) z.2 = E (z.1, ()) z.2) (y) :
    (simRun (μ E)).wide 5 s (explained hS s r σ P o ((μ E).pts T) y) T = (simRun (μ E')).wide 5 s (explained hS s r σ P o ((μ E').pts T) y) T := by
  obtain ⟨k1, k2⟩ := kept (fam.grown E T) (fam.grown E' T) h
  have e' : (μ E').pts T (.salt s.1.1 r) = σ := (fam.off _ _ _ (.salt ..) fun _ => id).trans e
  subst e
  have key (d l) := faker_seen hb (s := s) (x := (r, P, o, d, l)) (g := (μ E).pts T) (g' := (μ E').pts T) e'.symm
    (fun z n => fam.off _ _ _ _ fun _ c => by cases z <;> first | exact c | exact n) k1 (fun i j n => (k2 i j n).symm)
    fun _ => fam.off _ _ _ (.label ..) fun _ => id
  let σ : S.z.Salt := (μ E).pts T (.salt s.1.1 r)
  have q : (O S X M).explainEquiv ((μ E).pts T) s.msg s.str σ (chal X M P) (seeds ((μ E).pts T) σ (chal X M P) o) hS =
      (O S X M).explainEquiv ((μ E').pts T) s.msg s.str σ (chal X M P) (seeds ((μ E').pts T) σ (chal X M P) o) hS :=
    Equiv.ext fun y => congrArg (Ops.explain _ _ _ _ _) (key y.1 y.2).2
  have pg (d l) : page s (r, P, o, d, l) ((μ E).pts T) = page s (r, P, o, d, l) ((μ E').pts T) := by
    unfold page pageAt
    dsimp only
    rw [show faker.σ s (r, P, o, d, l) ((μ E').pts T) = faker.σ s (r, P, o, d, l) ((μ E).pts T) from e', ← (key d l).2]
  simp only [Kinds.Run.wide, simRun, explained]
  rw [q, pg, (key ..).1]
variable [Fintype (Spot ℓ X M)] {B : Type} [Fintype B] (κ : Count a B) (g : Slate ℓ X M) (n : ℕ)
abbrev Spares (S : Setup) (X M : Type) := (Sh S X M).Mask → Vole.Bits S.G.Spare
abbrev Rec (ℓ : S.Lanes) (X M : Type) := Out (Spot.Ans (ℓ := ℓ) (X := X) (M := M)) (Reply S X M) Unit
variable (μ) in
def both (s : Req S X M) (σ : S.z.Salt) (P : Plan S) (o : List S.Seed) (t : @Tapes S X M) (E : Cip S) : PMF (Rec ℓ X M) :=
  (unif S.z.Sent).bind fun r => (unif (Spares S X M)).bind fun k => (fresh g).bind fun T => (unif (Labs S X M)).map fun z =>
    let T₁ := setSalt (μ E) s r σ T; (simRun (μ E)).wide 5 s (explained hS s r σ P o ((μ E).pts T₁) (t, k, z)) T₁
variable (μ) in
def left (s : Req S X M) (σ : S.z.Salt) (P : Plan S) (tops : S.Seed × S.Seed) (E : Cip S) : PMF (Rec ℓ X M) :=
  (unif S.z.Sent).bind fun r => (unif (Spares S X M)).bind fun k => (fresh g).map fun T =>
    let T₁ := setSalt (μ E) s r σ T; (realRun (μ E)).wide 5 s (r, tops, k) (setPlan (prover.h₃ s (r, tops, k) ((μ E).pts T₁)) P T₁)
def kers : (grid κ).Kers (Req S X M) (Rec ℓ X M) where
  μ := n
  blocks := a.blocks
  both s b w := both hS μ g s (κ.part.symm (b, w.1.2)) w.1.1 (opens a (chal X M w.1.1) w.2) (tapes a w.2)
  left s b P ω := left μ g s (κ.part.symm (b, P.2)) P.1 (tops a (chal X M P.1) ω)
  stuck P := found X M P.1 = none
  reads b w E := (points (grown a E) (κ.part.symm (b, w.1.2)) (chal X M w.1.1) (opens a (chal X M w.1.1) w.2)).flatMap (pairs a)
  short _ _ _ := (points_few ..).1
  blind s b P x hx ω y := by
    obtain ⟨x, h, rfl⟩ := List.mem_map.1 hx
    rcases e : found X M P.1 with _ | c <;> rw [e] at h
    · cases h
    · exact congrArg _ (chal_eq e ▸ tops_blind h ω y)
  agree s b P ω E E' ns h k := by
    obtain ⟨⟨i, c⟩, e⟩ := Option.ne_none_iff_exists'.1 ns
    obtain rfl : c = chal X M P.1 := (chal_eq e).symm
    have hd (g) (hg : Grown a E' g) := held (κ := κ) (σ := κ.part.symm (b, P.2)) hg (ω := ω) (c := chal X M P.1) fun x hx => by
      rw [κ.part.apply_symm_apply]; exact h _ (List.mem_map_of_mem (by rw [e]; exact hx))
    refine ext_mean fun φ => ?_
    simp only [left, both, mean_bind, mean_map]
    refine congrArg _ (funext fun r => congrArg _ (funext fun q => (law_lab g _ (κ.part.symm (b, P.2))
      (tagOf (grown a E') (κ.part.symm (b, P.2)) (chal X M P.1) (opens a (chal X M P.1) fun y => ω (.inr y)) (tapes a fun y => ω (.inr y)))
      (lackOf s (grown a E') (κ.part.symm (b, P.2)) (chal X M P.1) (opens a (chal X M P.1) fun y => ω (.inr y)) (tapes a fun y => ω (.inr y)))).trans (congrArg _ (funext fun T => congrArg _ (funext fun z => congrArg φ ?_)))))
    rw [salt_lab, ← (hd _ (grown_ok E')).1, wide_agree hS hb hβ (fam.grown E') (pts_set ..) e (length_opens ..) _ _ q z fun g hg => (hd g hg).2,
      wide_keep hS fam hb (pts_set ..) k, setSalt, setSalt, fam.mix E E']
variable {hS hb hβ κ g n}
theorem mids_eq (E) : (kers hS fam hb hβ κ g n).mids E = freshReal (μ E) g := funext fun s => ext_mean fun φ => by
  simp only [Grid.Kers.mids, kers, left, freshReal, Kinds.Run.new, mean_bind, mean_map]
  let F (σ P a) := mean (unif S.z.Sent) fun r => mean (unif (Spares S X M)) fun k => mean (fresh g) fun T =>
    φ ((realRun (μ E)).wide 5 s (r, a, k) (setPlan (prover.h₃ s (r, a, k) ((μ E).pts (setSalt (μ E) s r σ T))) P (setSalt (μ E) s r σ T)))
  letI i₁ : Fintype (Places a) := inferInstance
  letI i₂ : Fintype (Plan S × κ.Rest) := inferInstance
  have e1 (b) : (mean (unif ((Plan S × κ.Rest) × Places a)) fun x => F (κ.part.symm (b, x.1.2)) x.1.1 (tops a (chal X M x.1.1) x.2)) =
      mean (unif κ.Rest) fun ρ => mean (unif (S.Seed × S.Seed)) fun a => mean (unif (Plan S)) fun P => F (κ.part.symm (b, ρ)) P a := by
    rw [mean_unif_prod, mean_unif_prod, mean_comm]
    simp only [tops_law _ (F _ _), mean_comm (unif (Plan S))]
  have := κ.ne
  refine ((congrArg _ (funext fun b => (mean_unif_any ..).trans (e1 b))).trans ((mean_unif_prod fun x : B × κ.Rest => mean (unif (S.Seed × S.Seed))
    fun a => mean (unif (Plan S)) fun P => F (κ.part.symm x) P a).symm.trans (mean_unif_congr κ.part.symm fun σ =>
      mean (unif (S.Seed × S.Seed)) fun a => mean (unif (Plan S)) fun P => F σ P a))).trans ?_
  refine Eq.symm ((mean_unif_any _ inferInstance _).trans ?_)
  rw [mean_unif_prod]
  conv_lhs => enter [2, r]; rw [mean_unif_prod]
  rw [mean_comm (unif S.z.Salt), mean_comm (unif S.z.Sent)]
  refine congrArg _ (funext fun a => ?_)
  conv_rhs => enter [2, σ]; rw [mean_comm]
  rw [mean_comm (unif S.z.Salt)]
  refine congrArg _ (funext fun r => ?_)
  conv_rhs => enter [2, σ]; rw [mean_comm]
  rw [mean_comm (unif S.z.Salt)]
  refine congrArg _ (funext fun k => ?_)
  conv_rhs => enter [2, σ]; rw [mean_comm]
  rw [mean_comm (unif S.z.Salt)]
  rw [law_plan g _ (fun T => prover.h₃ s (r, a, k) ((μ E).pts T)) fun T T' h => (same_plan h).h₃ prover_own le_rfl, law_salt (μ E) s r]
theorem mean_three {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (f : α → β → γ → ℝ≥0∞) :
    (mean (unif (α × β × γ)) fun y => f y.1 y.2.1 y.2.2) = mean (unif α) fun a => mean (unif β) fun b => mean (unif γ) (f a b) := by
  simp only [mean_unif_prod]
omit [Fintype (Spot ℓ X M)] in
theorem explained_law (g' : Pts S X M) (P o) (ψ : Draw S X M → ℝ≥0∞) :
    (mean (unif (@Tapes S X M)) fun t => mean (unif (Spares S X M)) fun k => mean (unif (Labs S X M)) fun z => ψ (explained hS s r σ P o g' (t, k, z))) =
      mean (draws _) fun d => mean (lefts _) fun l => ψ (r, P, o, d, l) := by
  have := mean_explain (O S X M) g' s.msg s.str σ (chal X M P) (seeds g' σ (chal X M P) o) hS fun y => ψ (explained hS s r σ P o g' y)
  refine Eq.trans ?_ (this.trans (congrArg _ (funext fun d => congrArg _ (funext fun l => congrArg ψ ?_))))
  · generalize explained hS s r σ P o g' = f
    exact Eq.symm ((mean_unif_any ..).trans (mean_three fun t k z => ψ (f (t, k, z))))
  exact congrArg (fun y : _ × _ => (r, P, o, y.1, y.2)) (((O S X M).explainEquiv g' s.msg s.str σ (chal X M P) _ hS).symm_apply_apply (d, l))
theorem both_law (E P o) (φ : Rec ℓ X M → ℝ≥0∞) : (mean (unif S.z.Salt) fun σ => mean (unif _) fun t => mean (both hS μ g s σ P o t E) φ) =
    mean (unif S.z.Sent) fun r => mean (draws _) fun d => mean (lefts _) fun l => mean (fresh g) fun T => φ ((simRun (μ E)).wide 5 s (r, P, o, d, l) T) := by
  simp only [both, mean_bind, mean_map]
  conv_lhs => enter [2, σ]; rw [mean_comm]
  rw [mean_comm (unif S.z.Salt)]
  refine congrArg _ (funext fun r => ?_)
  conv_lhs => enter [2, σ, 2, t]; rw [mean_comm]
  conv_lhs => enter [2, σ]; rw [mean_comm]
  conv_rhs => enter [2, d]; rw [mean_comm]
  rw [mean_comm (unif S.z.Salt), mean_comm (draws _), law_salt (μ E) s r g fun T => mean (draws _) fun d => mean (lefts _) fun l =>
    φ ((simRun (μ E)).wide 5 s (r, P, o, d, l) T)]
  exact congrArg _ (funext fun T => congrArg _ (funext fun σ => explained_law _ P o fun x => φ ((simRun (μ E)).wide 5 s x _)))
theorem sims_eq (ev : ∀ i, (unif _).map (a.cut i) = unif _) (E) : (kers hS fam hb hβ κ g n).sims E = freshSim (μ E) g := funext fun s => ext_mean fun φ => by
  have l (P o) := both_law (hS := hS) (μ := μ) (g := g) (s := s) E P o φ
  simp only [Grid.Kers.sims, kers, freshSim, Kinds.Run.new, mean_bind, mean_map]
  rw [show (simRun (μ E)).ξ s = Hide.drawn from rfl]
  simp only [Hide.drawn, mean_bind, mean_map]
  rw [mean_comm (unif S.z.Sent)]
  conv_rhs => enter [2, P]; rw [mean_comm]
  erw [← funext fun P => congrArg (mean (opening X M (chal X M P))) (funext (l P))]
  generalize both hS μ g s = F
  letI i₁ : Fintype (Shw a → S.Seed) := inferInstance
  letI i₂ : Fintype (Plan S × κ.Rest) := inferInstance
  have := κ.ne
  conv_rhs => enter [2, P]; rw [mean_comm]
  rw [mean_comm (unif (Plan S)), ← mean_unif_congr κ.part.symm, mean_unif_prod (α := B)]
  refine congrArg _ (funext fun b => (mean_unif_any _ inferInstance _).trans ?_)
  rw [mean_unif_prod, mean_unif_prod, mean_comm]
  exact congrArg _ (funext fun ρ => congrArg _ (funext fun P => (mean_unif_any ..).trans
    (shown_law ev (chal X M P) fun o t => mean (F (κ.part.symm (b, ρ)) P o t E) φ)))
end Vrf.Ring.HideAes
