import Vrf.Ring.Cipher.Proof.Trees
import Vrf.Ring.Quantum.Proof.Hide.Agree
/-! # The salt, the plan and the lacking labels may be drawn first and written -/
noncomputable section
namespace Vrf.Ring.HideAes
open Classical Common Common.Subgaussian Function Vrf.Vole Vrf.Qrom Vrf.Late Gadget Shape Fintype Setup Hide
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} (m : Model ℓ X M) (s : Req S X M) (r : S.z.Sent)
abbrev Req.key := (s.1.1.1.x, s.1.1.1.m, s.1.1.1.v, r)
def ring (T : Slate ℓ X M) : Fin 1 → S.z.D := fun _ => T (inner (.inl s.1.1.1.root))
def setSalt (σ : S.z.Salt) (T : Slate ℓ X M) : Slate ℓ X M :=
  update T (saltAt (Req.key s r) (ring s T)) ((m.mix (Req.key s r) (ring s T)).symm σ)
def planAt (h : S.z.D) (P : Plan S) : (b : S.Hash ℓ X M) → Option b.Read
  | .rest ⟨.grind h' i, _⟩ => if h' = h then some (P i) else none
  | _ => none
def setPlan (h : S.z.D) (P : Plan S) (T : Slate ℓ X M) : Slate ℓ X M := fun b => (planAt h P b.1).getD (T b)
abbrev Labs (S : Setup) (X M : Type) := S.G.E → Vole.Bits (Sh S X M).Mask
def labAt (σ : S.z.Salt) (t : Option (S.G.Leaves S.Com)) (l : S.G.E → Vole.Bits (Wire S.c)) (y : Labs S X M) : (b : S.Hash ℓ X M) → Option b.Read
  | .rest ⟨.label σ' t' k l', _⟩ => if σ' = σ ∧ t' = t ∧ l' = l k then some (y k) else none
  | _ => none
def setLab (σ : S.z.Salt) (t : Option (S.G.Leaves S.Com)) (l : S.G.E → Vole.Bits (Wire S.c)) (y : Labs S X M) (T : Slate ℓ X M) : Slate ℓ X M := fun b => (labAt σ t l y b.1).getD (T b)
variable {m s r}
theorem ring_set (σ T) : ring s (setSalt m s r σ T) = ring s T := funext fun _ => update_of_ne (fun e => by cases e) _ T
theorem pts_set (σ T) : m.pts (setSalt m s r σ T) (.salt s.1.1 r) = σ :=
  (m.pts_salt ..).trans ((congrArg (fun d => m.mix (Req.key s r) d (setSalt m s r σ T (saltAt (Req.key s r) d))) (ring_set σ T)).trans
    ((congrArg _ (update_self ..)).trans (Equiv.apply_symm_apply ..)))
theorem planAt_ne {h P} {b : Spot ℓ X M} (n : planAt h P b.1 ≠ none) : ∃ i, b = grindAt h i := by
  obtain ⟨_ | _ | ⟨z, _⟩, hb⟩ := b <;> (try cases z) <;> try exact (n rfl).elim
  obtain rfl := by_contra fun c => n (if_neg c); exact ⟨_, rfl⟩
theorem labAt_ne {σ t l} {y : Labs S X M} {b : Spot ℓ X M} (n : labAt σ t l y b.1 ≠ none) : ∃ k, b = labelAt σ t k (l k) := by
  obtain ⟨_ | _ | ⟨z, _⟩, hb⟩ := b <;> (try cases z) <;> try exact (n rfl).elim
  obtain ⟨rfl, rfl, rfl⟩ := by_contra fun c => n (if_neg c); exact ⟨_, rfl⟩
theorem setPlan_off {h P} {T : Slate ℓ X M} {b} (n : ∀ i, b ≠ grindAt h i) : setPlan h P T b = T b := by
  rw [setPlan, show planAt h P b.1 = none from by_contra fun c => (planAt_ne c).elim n]; rfl
theorem setLab_off {σ t l y} {T : Slate ℓ X M} {b} (n : ∀ k, b ≠ labelAt σ t k (l k)) : setLab σ t l y T b = T b := by
  rw [setLab, show labAt σ t l y b.1 = none from by_contra fun c => (labAt_ne c).elim n]; rfl
theorem setPlan_at (h P) (T : Slate ℓ X M) (i) : setPlan h P T (grindAt h i) = P i := congrArg (Option.getD · _) (if_pos rfl)
theorem setLab_at (σ t l y) (T : Slate ℓ X M) (k) : setLab σ t l y T (labelAt σ t k (l k)) = y k := congrArg (Option.getD · _) (if_pos ⟨rfl, rfl, rfl⟩)
theorem salt_lab (σ σ' t l y) (T : Slate ℓ X M) : setSalt m s r σ (setLab σ' t l y T) = setLab σ' t l y (setSalt m s r σ T) := by
  funext b
  by_cases c : b = saltAt (Req.key s r) (ring s T)
  · subst c; exact (update_self ..).trans (update_self (β := Spot.Ans) (saltAt (Req.key s r) (ring s T)) _ T).symm
  · exact (update_of_ne c ..).trans (congrArg (Option.getD _) (update_of_ne c ..).symm)
/-- A talk does not read the last points before its last digest. -/
theorem same_plan {C} {t : Talk S X M C} {x} {T T' : Slate ℓ X M} (h : ∀ b, (∀ h i, b ≠ grindAt h i) → T b = T' b) :
    t.Same s x (m.pts T) 7 (m.pts T') := Talk.same_of m h fun z n => by
  cases z with
  | first s' => cases s' <;> first | exact ⟨fun _ _ _ _ => nofun, fun _ _ _ => nofun⟩ | exact nomatch n.1.1
  | _ => first | exact ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩ | exact absurd n.2 (by omega) | exact fun _ _ _ _ => nofun | exact n.elim
variable [Fintype (Spot ℓ X M)] (g : Slate ℓ X M) (φ : Slate ℓ X M → ℝ≥0∞)
abbrev fresh : PMF (Slate ℓ X M) := pi ((kinds ℓ X M).laws Spot.law g)
theorem law_at {b : Spot ℓ X M} (h : kind b.1 ≠ none) : (kinds ℓ X M).laws Spot.law g b = unif _ := if_pos (marked_iff.2 h)
variable (m s r) in
theorem law_salt : mean (fresh g) φ = mean (fresh g) fun T => mean (unif _) fun σ => φ (setSalt m s r σ T) :=
  mean_write (I := Unit) _ (fun b => salted b.1) (fun T _ => saltAt (Req.key s r) (ring s T)) (fun _ _ => law_at g nofun) (fun _ _ _ _ => rfl)
    (fun _ _ => trivial) (fun T T' h => by rw [show ring s T = ring s T' from funext fun _ => h (inner _) id])
    (fun T => (m.mix (Req.key s r) (ring s T)).symm.trans (Equiv.funUnique Unit _).symm) _
    (fun _ _ _ => update_self ..) (fun _ _ _ n => update_of_ne (n ()).symm ..) φ
theorem law_plan (h : Slate ℓ X M → S.z.D) (same : ∀ T T', (∀ b, (∀ h i, b ≠ grindAt h i) → T b = T' b) → h T = h T') :
    mean (fresh g) φ = mean (fresh g) fun T => mean (unif (Plan S)) fun P => φ (setPlan (h T) P T) :=
  mean_write _ (∃ h i, · = grindAt h i) (fun T => grindAt (h T)) (fun _ _ => law_at g nofun) (fun _ _ _ e => by cases e; rfl)
    (fun _ _ => ⟨_, _, rfl⟩) (fun T T' e => by rw [same T T' fun b n => e b fun ⟨h, i, c⟩ => n h i c]) (fun _ => .refl (Plan S)) (fun T P => setPlan (h T) P T)
    (fun _ _ _ => setPlan_at ..) (fun _ _ _ n => setPlan_off fun i => (n i).symm) φ
theorem law_lab (σ t l) : mean (fresh g) φ = mean (fresh g) fun T => mean (unif (Labs S X M)) fun y => φ (setLab σ t l y T) :=
  mean_write _ (fun _ => True) (fun _ k => labelAt σ t k (l k)) (fun _ _ => law_at g nofun)
    (fun _ a b e => by injection e with e; injection e with e; injection e with e; injection e) (fun _ _ => trivial) (fun _ _ _ => rfl)
    (fun _ => .refl (Labs S X M)) (fun T y => setLab σ t l y T) (fun _ _ _ => setLab_at ..) (fun _ _ _ n => setLab_off fun i => (n i).symm) φ
end Vrf.Ring.HideAes
