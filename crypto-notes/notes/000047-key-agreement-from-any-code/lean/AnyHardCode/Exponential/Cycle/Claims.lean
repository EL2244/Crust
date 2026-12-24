import AnyHardCode.Exponential.Cycle.Setting

/-! # Claims about partial maps

`S.claim g D φ` says that some symmetry agrees with the permutation `g` on the names in `D`, and takes `s` to `t` for each
pair `(s, t)` of points in `φ`. For `φ = B.diag`, it fixes the points of `B`. The claim is the line of a coset, or the false line
if no mask does this. So the rules below need no conditions that keep the partial maps consistent. -/

noncomputable section
namespace AnyHardCode
open Complexity Equiv Finset

@[ptime] theorem _root_.Complexity.PTime.diag {α : Type} {e : α → Tree} {P : α → Type} [∀ a, Coded (P a)]
    {B : ∀ a, Finset (P a)} (hB : PTime e B) : PTime e fun a => (B a).diag := by
  classical
  exact .congr (f := fun a => (B a).image fun s => (s, s)) (by polytime) fun _ => map_eq_image ..

namespace Setting
variable {c : ℕ} (S : Setting c)

section
variable (g : Perm S.W) (D : Finset S.W) (φ : Finset (S.P × S.P))

/-- The mask `a` does what the claim says. -/
def Fits (a : S.G) : Prop := (∀ w ∈ D, a • w = g w) ∧ ∀ s t, (s, t) ∈ φ → a • s = t

/-- The claim as one partial map. -/
@[efficient] def pairs : Finset ((S.W ⊕ S.P) × (S.W ⊕ S.P)) :=
  (D.image fun w => (.inl w, .inl (g w))) ∪ φ.image fun p => (.inr p.1, .inr p.2)

/-- The masks that fit, if there are any. -/
@[efficient] def coset : Coset S.G :=
  ⟨fixing S.move S.mover ((S.pairs g D φ).image fun p => p.2), extension S.move (S.pairs g D φ)⟩

/-- There are some. -/
@[efficient] def Possible : Prop := ∀ p ∈ S.pairs g D φ, (S.coset g D φ).rep • p.1 = p.2

open Classical in
/-- Some symmetry agrees with `g` on `D` and extends `φ`. -/
@[efficient] def claim : Line F2 := if S.Possible g D φ then (S.coset g D φ).line S.x else .clear F2

end

variable {g g' g'' : Perm S.W} {D D' D'' : Finset S.W} {φ φ' φ'' : Finset (S.P × S.P)} {Γ Θ : Line F2}

section
variable {S} {a : S.G} {s t : S.P}

theorem fits_iff : S.Fits g D φ a ↔ ∀ p ∈ S.pairs g D φ, a • p.1 = p.2 := by
  simp only [pairs, forall_mem_union, forall_mem_image]
  simp [Fits]

theorem fits_insert : S.Fits g D (insert (s, t) φ) a ↔ S.Fits g D φ a ∧ a • s = t := by grind [Fits]

theorem Fits.possible (h : S.Fits g D φ a) : S.Possible g D φ := S.mover.extension (fits_iff.1 h)

theorem Possible.fits (h : S.Possible g D φ) : S.Fits g D φ (S.coset g D φ).rep := fits_iff.2 h

theorem mem_group_iff : a ∈ (S.coset g D φ).group ↔ ∀ p ∈ S.pairs g D φ, a • p.2 = p.2 :=
  (mem_fixing (move := S.move) (mover := S.mover)).trans forall_mem_image

theorem mem_group : a ∈ (S.coset g D φ).group ↔ (∀ w ∈ D, a • g w = g w) ∧ ∀ s t, (s, t) ∈ φ → a • t = t := by
  simp only [mem_group_iff, pairs, forall_mem_union, forall_mem_image]
  simp

theorem mem_group_insert : a ∈ (S.coset g D (insert (s, t) φ)).group ↔ a ∈ (S.coset g D φ).group ∧ a • t = t := by
  grind [mem_group]

theorem Possible.mem (h : S.Possible g D φ) : a ∈ S.coset g D φ ↔ S.Fits g D φ a := by
  rw [Coset.mem_iff, mem_group_iff, fits_iff]
  exact forall₂_congr fun p hp => by rw [mul_smul, inv_smul_eq_iff.2 (h p hp).symm]

theorem Fits.mem (h : S.Fits g D φ a) : a ∈ S.coset g D φ := h.possible.mem.2 h

theorem Fits.line_eq (h : S.Fits g D φ a) : (S.coset g D φ).line S.x = S.claim g D φ := (ite_eq_left h.possible).symm

end

/-- To reason from a claim, we may assume that it is the line of its coset. -/
@[efficient] def fromClaim (g : Perm S.W) (D : Finset S.W) (φ : Finset (S.P × S.P))
    (d : S.Possible g D φ → ((S.coset g D φ).line S.x ⊢ Θ)) : S.claim g D φ ⊢ Θ :=
  open Classical in
  if h : S.Possible g D φ then (d h).cast (ite_eq_left h).symm rfl else (exFalso Θ).cast (ite_eq_right h).symm rfl

/-- The same for two claims. -/
@[efficient] def fromClaims (g : Perm S.W) (D : Finset S.W) (φ : Finset (S.P × S.P)) (g' : Perm S.W) (D' : Finset S.W)
    (φ' : Finset (S.P × S.P))
    (d : S.Possible g D φ → S.Possible g' D' φ' → ((S.coset g D φ).line S.x ⋏ (S.coset g' D' φ').line S.x ⊢ Θ)) :
    S.claim g D φ ⋏ S.claim g' D' φ' ⊢ Θ :=
  open Classical in
  if h : S.Possible g D φ then
    if h' : S.Possible g' D' φ' then (d h h').cast (congrArg₂ Line.and (ite_eq_left h).symm (ite_eq_left h').symm) rfl
    else right ≫ (exFalso Θ).cast (ite_eq_right h').symm rfl
  else left ≫ (exFalso Θ).cast (ite_eq_right h).symm rfl

/-! ## The symmetries form a group -/

/-- The identity is a symmetry. -/
@[efficient] def trivial (Γ : Line F2) : Γ ⊢ S.claim 1 univ univ.diag :=
  let E := S.coset 1 univ univ.diag
  have fits : S.Fits 1 univ univ.diag 1 := by simp [Fits]
  (trueLiteral Γ E.group S.x (E.rep • S.x) ⟨⟨E.rep, by simpa using Coset.div_mem E.rep_mem fits.mem⟩, rfl⟩).cast rfl fits.line_eq

/-- **Widen:** forget part of what is known. -/
@[efficient] def widen (names : ∀ w ∈ D', w ∈ D ∧ g w = g' w) (points : ∀ s t, (s, t) ∈ φ' → (s, t) ∈ φ := by grind) :
    S.claim g D φ ⊢ S.claim g' D' φ' :=
  have sound {a} (h : S.Fits g D φ a) : S.Fits g' D' φ' a :=
    ⟨fun w hw => (h.1 w (names w hw).1).trans (names w hw).2, fun s t hp => h.2 s t (points s t hp)⟩
  S.fromClaim g D φ fun h =>
    (Coset.widen _ (S.coset g' D' φ') S.x fun _ ha => (sound (h.mem.1 ha)).mem).cast rfl (sound h.fits).line_eq

/-- **Divide:** apply the second symmetry and undo the first. -/
@[efficient] def divide (names : ∀ w ∈ D'', w ∈ D' ∧ g'' w ∈ D ∧ g (g'' w) = g' w)
    (points : ∀ s t, (s, t) ∈ φ'' → ∃ u, (s, u) ∈ φ' ∧ (t, u) ∈ φ) : S.claim g D φ ⋏ S.claim g' D' φ' ⊢ S.claim g'' D'' φ'' :=
  have sound {a b} (h : S.Fits g D φ a) (h' : S.Fits g' D' φ' b) : S.Fits g'' D'' φ'' (a⁻¹ * b) :=
    ⟨fun w hw => by rw [mul_smul, inv_smul_eq_iff, h.1 _ (names w hw).2.1, h'.1 _ (names w hw).1, (names w hw).2.2],
      fun s t hp => (points s t hp).elim fun u hu => by rw [mul_smul, inv_smul_eq_iff, h.2 _ _ hu.2, h'.2 _ _ hu.1]⟩
  S.fromClaims g D φ g' D' φ' fun h h' => (Coset.divide _ _ (S.coset g'' D'' φ'') S.x fun _ ha _ hb =>
    (sound (h.mem.1 ha) (h'.mem.1 hb)).mem).cast rfl (sound h.fits h'.fits).line_eq

/-- **Invert.** -/
@[efficient] def invert (names : ∀ w ∈ D', g' w ∈ D ∧ g (g' w) = w) (points : ∀ s t, (s, t) ∈ φ' → (t, s) ∈ φ := by grind) :
    S.claim g D φ ⊢ S.claim g' D' φ' :=
  both (.refl _) (S.trivial _) ≫ S.divide (by simpa using names) (by simpa using points)

/-- **Multiply:** apply the first symmetry and then the second. -/
@[efficient] def multiply (names : ∀ w ∈ D'', w ∈ D ∧ g w ∈ D' ∧ g' (g w) = g'' w)
    (points : ∀ s t, (s, t) ∈ φ'' → ∃ u, (s, u) ∈ φ ∧ (u, t) ∈ φ') : S.claim g D φ ⋏ S.claim g' D' φ' ⊢ S.claim g'' D'' φ'' :=
  derive first & second =>
    have inverse : S.claim g'.symm (D'.image fun w => g' w) (φ'.image fun p => (p.2, p.1)) :=
      S.invert (by simp) (by simp) ⟮second⟯
    S.divide (fun w hw => by simp [← (names w hw).2.2, (names w hw).1, (names w hw).2.1]) (by simpa using points)
      ⟮inverse, first⟯

/-! ## Extending a symmetry at one more point -/

/-- Some mask of the claim's group leads from `s` to `t`. -/
def InOrbit (g : Perm S.W) (D : Finset S.W) (φ : Finset (S.P × S.P)) (t s : S.P) : Prop :=
  s ∈ MulAction.orbit (S.coset g D φ).group t

instance (t : S.P) : DecidablePred (S.InOrbit g D φ t) := Classical.decPred _

/-- If there is such a mask, then `move` finds one. -/
theorem mem_orbit_iff {S : Setting c} {g D φ} {s t : S.P} : s ∈ MulAction.orbit (S.coset g D φ).group t ↔
    S.move (.inr s) (.inr t) ∈ (S.coset g D φ).group ∧ S.move (.inr s) (.inr t) • s = t := by
  refine MulAction.mem_orbit_symm.trans ⟨?_, fun h => ⟨⟨_, h.1⟩, h.2⟩⟩
  rintro ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨sends, keeps⟩ := S.mover a (.inr s)
  exact ⟨mem_group_iff.2 fun p hp => keeps _ (mem_group_iff.1 ha p hp), Sum.inr.inj sends⟩

efficient InOrbit by
  simp only [mem_orbit_iff, mem_group_iff]
  by_parts

/-- **Refine:** some point goes to `t`. Alice makes an alphabet for each point of the orbit, by moving that point to `t` in Bob's
letter. -/
@[efficient] def extendBack (t : S.P) : S.claim g D φ ⊢ ⋁ s, S.claim g D (insert (s, t) φ) :=
  S.fromClaim g D φ fun possible =>
  let E := S.coset g D φ
  let Orbit := {s // S.InOrbit g D φ t s}
  let piece (v : Orbit) := S.coset g D (insert (E.rep⁻¹ • v.1, t) φ)
  have stays {a} (ha : a ∈ E.group) (v : Orbit) : S.InOrbit g D φ t (a • v.1) :=
    MulAction.mem_orbit_of_mem_orbit (⟨a, ha⟩ : E.group) v.2
  have fits {a v} (ha : a ∈ E.group) (sends : a • v = t) : S.Fits g D (insert (E.rep⁻¹ • v, t) φ) (a * E.rep) :=
    fits_insert.2 ⟨possible.mem.1 (Coset.mul_mem ha E.rep_mem), by simpa [mul_smul]⟩
  refine E.group S.x (E.rep • S.x) (S.coset g D (insert (t, t) φ)).group (fun _ => .any F2 Orbit) (fun _ _ => S.x)
    (fun y v => S.move (.inr v.1) (.inr t) • y) (.any F2 Orbit) (fun v => (piece v).group) (fun _ => S.x)
    (fun v => (piece v).rep • S.x) (fun a v => if h : _ then ⟨a • v.1, h⟩ else v) (fun _ => 1)
    (privacy := fun a ha => by
      have image := stays ha ⟨t, MulAction.mem_orbit_self t⟩
      obtain ⟨mem, back⟩ := mem_orbit_iff.1 image
      refine ⟨Pi.single ⟨a • t, image⟩ 1, by simp, fun v used => ?_⟩
      obtain rfl : v = ⟨a • t, image⟩ := Pi.support_single_subset used
      exact ⟨⟨_, mem_group_insert.2 ⟨mul_mem mem ha, (mul_smul ..).trans back⟩⟩, mul_smul _ a _⟩)
    (shares := fun a ha s c sum => by
      simp only [Gate.shares_any, dite_eq_left (stays ha _)] at sum ⊢
      classical exact ((MulAction.bijective (β := MulAction.orbit E.group t) (⟨a, ha⟩ : E.group)).sum_comp c).trans sum)
    (letters := fun a ha v k hk => by
      obtain ⟨mem, back⟩ := mem_orbit_iff.1 (stays ha v)
      rw [mem_group_insert] at hk
      have new := fits (v := v.1) (mul_mem hk.1 (mul_mem mem ha)) (by rw [mul_smul, mul_smul, back, hk.2])
      exact ⟨⟨⟨k, mem_group_insert.2 hk⟩, by simp⟩, ⟨_, new.mem⟩, by simp [piece, stays ha v, mul_smul]⟩) ≫
  scatter (fun v : Orbit => E.rep⁻¹ • v.1) fun v => .ofEq ((mem_orbit_iff.1 v.2).elim fits).line_eq

/-- **Extending:** `s` goes to some point. -/
@[efficient] def extend (s : S.P) : S.claim g D φ ⊢ ⋁ t, S.claim g D (insert (s, t) φ) :=
  S.invert (g' := g.symm) (D' := D.image fun w => g w) (φ' := φ.image fun p => (p.2, p.1)) (by simp) (by simp) ≫
  S.extendBack s ≫ inGate _ fun _ => S.invert (by simp) (by simp +contextual [or_imp])

end Setting

end AnyHardCode
