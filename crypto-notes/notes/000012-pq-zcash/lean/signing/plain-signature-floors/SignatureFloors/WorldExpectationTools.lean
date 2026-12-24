-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldExperimentDefs
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma ind_and' (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

section cond
variable {Ω β : Type} [Fintype Ω] (L : Law Ω) (F : Ω → β)

omit [Fintype Ω] in
lemma cls_eq {ω ω' : Ω} : cls F ω' = cls F ω ↔ F ω' = F ω :=
  ⟨fun h => by have : ω' ∈ cls F ω := h ▸ rfl
               exact this,
   fun h => by simp [cls, h]⟩

lemma Law.E_classes (g : Ω → ℝ) : L.E g = ∑ b ∈ univ.image F, L.E fun ω => g ω * ind (F ω = b) := by
  rw [← Law.E_sum]; congr 1; funext ω
  rw [sum_eq_single (F ω)]
  · simp [ind]
  · intro b _ hb; rw [ind_neg (Ne.symm hb), mul_zero]
  · simp

lemma Law.E_mono_cls {g h : Ω → ℝ}
    (H : ∀ ω0, (L.E fun ω => g ω * ind (F ω = F ω0)) ≤ L.E fun ω => h ω * ind (F ω = F ω0)) :
    L.E g ≤ L.E h := by
  rw [L.E_classes F g, L.E_classes F h]
  exact sum_le_sum fun b hb => by obtain ⟨ω0, -, rfl⟩ := mem_image.1 hb; exact H ω0

lemma Law.E_pull (ψ g : Ω → ℝ) (hψ : ∀ ω ω', F ω' = F ω → ψ ω' = ψ ω) (ω0 : Ω) :
    (L.E fun ω => ψ ω * g ω * ind (F ω = F ω0)) = ψ ω0 * L.E fun ω => g ω * ind (F ω = F ω0) := by
  rw [← Law.E_mul]; congr 1; funext ω
  by_cases h : F ω = F ω0
  · rw [hψ _ _ h]; ring
  · simp [ind_neg h]

lemma Law.rat_nonneg (b : β) {h1 h2 : Ω → ℝ} (p1 : ∀ ω, 0 ≤ h1 ω) (p2 : ∀ ω, 0 ≤ h2 ω) :
    0 ≤ L.rat F b h1 h2 :=
  div_nonneg (L.E_nonneg fun ω => mul_nonneg (p1 ω) (ind_nonneg _))
    (L.E_nonneg fun ω => mul_nonneg (p2 ω) (ind_nonneg _))

lemma Law.rat_le (b : β) {h1 h2 : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (p2 : ∀ ω, 0 ≤ h2 ω)
    (h : ∀ ω, F ω = b → h1 ω ≤ C * h2 ω) : L.rat F b h1 h2 ≤ C := by
  refine div_le_of_le_mul₀ (L.E_nonneg fun ω => mul_nonneg (p2 ω) (ind_nonneg _)) hC ?_
  rw [← Law.E_mul]
  refine L.E_mono fun ω => ?_
  by_cases hb : F ω = b
  · simpa [ind_pos hb] using h ω hb
  · simp [ind_neg hb]

lemma Law.rat_mul_le (b : β) {h1 h2 : Ω → ℝ} (p1 : ∀ ω, 0 ≤ h1 ω) :
    L.rat F b h1 h2 * (L.E fun ω => h2 ω * ind (F ω = b)) ≤ L.E fun ω => h1 ω * ind (F ω = b) := by
  unfold Law.rat
  by_cases h : (L.E fun ω => h2 ω * ind (F ω = b)) = 0
  · rw [h, mul_zero]; exact L.E_nonneg fun ω => mul_nonneg (p1 ω) (ind_nonneg _)
  · rw [div_mul_cancel₀ _ h]

lemma Law.rat_mul_eq (b : β) {h1 h2 : Ω → ℝ} {C : ℝ} (p1 : ∀ ω, 0 ≤ h1 ω)
    (h : ∀ ω, h1 ω ≤ C * h2 ω) :
    L.rat F b h1 h2 * (L.E fun ω => h2 ω * ind (F ω = b)) = L.E fun ω => h1 ω * ind (F ω = b) := by
  unfold Law.rat
  by_cases h0 : (L.E fun ω => h2 ω * ind (F ω = b)) = 0
  · rw [h0, mul_zero]
    refine le_antisymm (L.E_nonneg fun ω => mul_nonneg (p1 ω) (ind_nonneg _)) ?_
    calc _ ≤ L.E fun ω => C * (h2 ω * ind (F ω = b)) := L.E_mono fun ω => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h ω) (ind_nonneg _)
      _ = 0 := by rw [Law.E_mul, h0, mul_zero]
  · rw [div_mul_cancel₀ _ h0]

/-- E[ψ R h2] ≤ E[ψ h1] for ψ ≥ 0 fixed by F. -/
lemma Law.E_rat_le (ψ h1 h2 : Ω → ℝ) (hψ : ∀ ω ω', F ω' = F ω → ψ ω' = ψ ω) (ψ0 : ∀ ω, 0 ≤ ψ ω)
    (p1 : ∀ ω, 0 ≤ h1 ω) :
    (L.E fun ω => ψ ω * L.rat F (F ω) h1 h2 * h2 ω) ≤ L.E fun ω => ψ ω * h1 ω := by
  refine L.E_mono_cls F fun ω0 => ?_
  rw [L.E_pull F (fun ω => ψ ω * L.rat F (F ω) h1 h2) h2 (fun ω ω' h => by simp only [hψ _ _ h, h]),
    L.E_pull F ψ h1 hψ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.rat_mul_le F _ p1) (ψ0 _)

lemma Law.E_rat_eq (ψ h1 h2 : Ω → ℝ) (hψ : ∀ ω ω', F ω' = F ω → ψ ω' = ψ ω) {C : ℝ}
    (p1 : ∀ ω, 0 ≤ h1 ω) (h : ∀ ω, h1 ω ≤ C * h2 ω) :
    (L.E fun ω => ψ ω * L.rat F (F ω) h1 h2 * h2 ω) = L.E fun ω => ψ ω * h1 ω := by
  have key : ∀ ω0, (L.E fun ω => ψ ω * L.rat F (F ω) h1 h2 * h2 ω * ind (F ω = F ω0))
      = L.E fun ω => ψ ω * h1 ω * ind (F ω = F ω0) := fun ω0 => by
    rw [L.E_pull F (fun ω => ψ ω * L.rat F (F ω) h1 h2) h2 (fun ω ω' h => by simp only [hψ _ _ h, h]),
      L.E_pull F ψ h1 hψ, mul_assoc, L.rat_mul_eq F _ p1 h]
  exact le_antisymm (L.E_mono_cls F fun ω0 => (key ω0).le) (L.E_mono_cls F fun ω0 => (key ω0).ge)

/-- Tower rule. -/
lemma Law.E_post (ψ h : Ω → ℝ) (hψ : ∀ ω ω', F ω' = F ω → ψ ω' = ψ ω) (p1 : ∀ ω, 0 ≤ h ω) :
    (L.E fun ω => ψ ω * L.post F (F ω) h) = L.E fun ω => ψ ω * h ω := by
  have := L.E_rat_eq F ψ h (fun _ => 1) hψ (C := ∑ ω, h ω) p1 fun ω => by
    rw [mul_one]; exact single_le_sum (fun ω _ => p1 ω) (mem_univ ω)
  simpa [Law.post] using this

lemma Law.rat_sum {ι : Type} (s : Finset ι) (b : β) (h1 : ι → Ω → ℝ) (h2 : Ω → ℝ) :
    L.rat F b (fun ω => ∑ i ∈ s, h1 i ω) h2 = ∑ i ∈ s, L.rat F b (h1 i) h2 := by
  simp only [Law.rat, sum_mul, Law.E_sum, sum_div]

lemma Law.rat_mono (b : β) {h1 h1' h2 : Ω → ℝ} (p2 : ∀ ω, 0 ≤ h2 ω)
    (h : ∀ ω, F ω = b → h1 ω ≤ h1' ω) : L.rat F b h1 h2 ≤ L.rat F b h1' h2 := by
  refine div_le_div_of_nonneg_right (L.E_mono fun ω => ?_)
    (L.E_nonneg fun ω => mul_nonneg (p2 ω) (ind_nonneg _))
  by_cases hb : F ω = b
  · simpa [ind_pos hb] using h ω hb
  · simp [ind_neg hb]
end cond

lemma card_small {α : Type} (V : Finset α) : ∀ k : ℕ, (small k V).card ≤ (V.card + 1) ^ k
  | 0 => by
      refine le_trans (card_le_card (t := {∅}) fun U hU => ?_) (by simp)
      simpa [small] using (mem_filter.1 hU).2
  | k + 1 => by
      have h : small (k + 1) V ⊆ small k V ∪ (V ×ˢ small k V).image fun p => insert p.1 p.2 := by
        intro U hU
        simp only [small, mem_filter, mem_powerset, mem_union, mem_image, mem_product] at hU ⊢
        rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp
        · exact Or.inr ⟨(x, U.erase x), ⟨hU.1 hx, (erase_subset _ _).trans hU.1, by
            rw [card_erase_of_mem hx]; omega⟩, insert_erase hx⟩
      have h1 := (card_le_card h).trans (card_union_le _ _)
      have h2 := card_image_le (s := V ×ˢ small k V) (f := fun p => insert p.1 p.2)
      rw [card_product] at h2
      have h3 := Nat.mul_le_mul_left (V.card + 1) (card_small V k)
      rw [pow_succ]; nlinarith

lemma IsPart.card_le {X : Type} {W : Finset X} {τ : Fam X} (h : IsPart W τ) : τ.card ≤ W.card := by
  rw [← h.union, card_biUnion (t := id) (fun U hU U' hU' hne => h.disj U hU U' hU' hne), card_eq_sum_ones]
  exact sum_le_sum fun U hU => card_pos.2 (nonempty_iff_ne_empty.2 fun e => h.ne (by
    have e' : U = ∅ := e
    exact e' ▸ hU))
lemma IsPart.sub {X : Type} {W : Finset X} {τ : Fam X} (h : IsPart W τ) {U} (hU : U ∈ τ) : U ⊆ W :=
  h.union ▸ subset_biUnion_of_mem id hU

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]

namespace Om
variable {pa : Par} (ω : (Om X Y M R0 R pa))
def set (a : pa.Idx) (c : Cell X M R pa.k) : (Om X Y M R0 R pa) := (ω.1, ω.2.1, Function.update ω.2.2 a c)
def setf (g : X → Y) : (Om X Y M R0 R pa) := (ω.1, g, ω.2.2)
@[simp] lemma set_fst (a c) : (ω.set a c).1 = ω.1 := rfl
@[simp] lemma set_f (a c) : (ω.set a c).f = ω.f := rfl
@[simp] lemma set_cell (a c) : (ω.set a c).cell a = c := by simp [set, cell]
lemma set_cell_ne {a b} (h : b ≠ a) (c) : (ω.set a c).cell b = ω.cell b := by simp [set, cell, h]
@[simp] lemma set_set (a c c') : (ω.set a c).set a c' = ω.set a c' := by simp [set]
@[simp] lemma setf_fst (g) : (ω.setf g).1 = ω.1 := rfl
@[simp] lemma setf_f (g) : (ω.setf g).f = g := rfl
@[simp] lemma setf_cell (g a) : (ω.setf g).cell a = ω.cell a := rfl
lemma pool_eq (s j) : ω.pool s j = ω.cell (.inr (s, .inl j)) := rfl
lemma tail_eq (s i) : ω.tail s i = ω.cell (.inr (s, .inr i)) := rfl
lemma tab_eq {ω ω' : (Om X Y M R0 R pa)} {A B : Finset X} :
    ω'.tab B = ω.tab A ↔ B = A ∧ ∀ x ∈ A, ω'.f x = ω.f x := by
  constructor
  · intro h
    have h' := congrFun h
    simp only [tab] at h'
    refine ⟨?_, fun x hx => ?_⟩
    · ext x; have := h' x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp_all
    · have := h' x; by_cases h2 : x ∈ B <;> simp_all
  · rintro ⟨rfl, h⟩; funext x; simp only [tab]; split_ifs with hx
    · rw [h x hx]
    · rfl
end Om

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

omit [Tilt R0 X Y] in
lemma POl_E (wl : Law (R0 × (X → Y))) (F : (Om X Y M R0 R pa) → ℝ) : (sc.POl wl pa).E F = wl.E fun w =>
    (Law.pi fun _ => sc.cellLaw pa.k).E fun c => F (w.1, w.2, c) := by
  simp only [POl, Law.E, Fintype.sum_prod_type, mul_sum, mul_assoc]
lemma PO_E (F : (Om X Y M R0 R pa) → ℝ) : (sc.PO pa).E F = (Tilt.law : Law (R0 × (X → Y))).E fun w =>
    (Law.pi fun _ => sc.cellLaw pa.k).E fun c => F (w.1, w.2, c) := sc.POl_E _ F
lemma PU_E (F : (Om X Y M R0 R pa) → ℝ) : (sc.PU pa).E F = sc.coin0.E fun r => (Law.pi sc.μ).E fun f =>
    (Law.pi fun _ => sc.cellLaw pa.k).E fun c => F (r, f, c) := by
  rw [PU, POl_E, WU, Law.E_prod]
lemma PO_le {D : ℝ} (hD : ∀ w, (Tilt.law : Law (R0 × (X → Y))).p w ≤ D * sc.WU.p w) {F : (Om X Y M R0 R pa) → ℝ}
    (h0 : ∀ ω, 0 ≤ F ω) : (sc.PO pa).E F ≤ D * (sc.PU pa).E F := by
  rw [PO_E, PU, POl_E, Law.E, Law.E, mul_sum]
  exact sum_le_sum fun w _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hD w) (Law.E_nonneg _ fun _ => h0 _)

omit [Tilt R0 X Y] in
lemma cell_E (k : ℕ) (F : Cell X M R k → ℝ) : (sc.cellLaw k).E F =
    sc.rho.E fun ρ => (Law.unif (Fin 3)).E fun ty => (labs X k).E fun l => F (ρ, ty, l) := by
  simp only [cellLaw, Law.E_prod]

/-- Redraw one slot. -/
lemma PO_set (a : pa.Idx) (F : (Om X Y M R0 R pa) → ℝ) :
    (sc.PO pa).E F = (sc.PO pa).E fun ω => (sc.cellLaw pa.k).E fun c => F (ω.set a c) := by
  simp only [PO_E]
  congr 1; funext w
  rw [pi_update _ a, Law.E_comm]; rfl

/-- Redraw the run of one slot. -/
lemma PO_run (a : pa.Idx) (F : (Om X Y M R0 R pa) → ℝ) :
    (sc.PO pa).E F = (sc.PO pa).E fun ω => sc.rho.E fun ρ => F (ω.set a (ρ, (ω.cell a).2)) := by
  rw [sc.PO_set a F, sc.PO_set a fun ω => sc.rho.E fun ρ => F (ω.set a (ρ, (ω.cell a).2))]
  congr 1; funext ω
  simp only [cellLaw, Om.set_set, Om.set_cell]
  rw [Law.E_prod, Law.E_prod]
  simp only [Law.E_const]
  rw [Law.E_comm]

lemma PU_run (a : pa.Idx) (F : (Om X Y M R0 R pa) → ℝ) :
    (sc.PU pa).E F = (sc.PU pa).E fun ω => sc.rho.E fun ρ => F (ω.set a (ρ, (ω.cell a).2)) :=
  letI : Tilt R0 X Y := ⟨sc.WU⟩
  sc.PO_run a F

/-- Palm: a slot of type ty is an unused slot filled with a fresh run and fresh labels. -/
lemma PO_palm (a : pa.Idx) (ty : Fin 3) (F : (Om X Y M R0 R pa) → ℝ) :
    ((sc.PO pa).E fun ω => ind ((ω.cell a).2.1 = ty) * F ω) = (sc.PO pa).E fun ω =>
      ind ((ω.cell a).2.1 = 0) * sc.rho.E fun ρ => (labs X pa.k).E fun l => F (ω.set a (ρ, ty, l)) := by
  have u : ∀ (t0 : Fin 3) (g : Fin 3 → ℝ),
      ((Law.unif (Fin 3)).E fun t => ind (t = t0) * g t) = 1 / 3 * g t0 := by
    intro t0 g
    simp only [Law.E, Law.unif, ind]
    rw [sum_eq_single t0] <;> simp +contextual
  rw [sc.PO_set a, sc.PO_set a fun ω => ind ((ω.cell a).2.1 = 0) * _]
  congr 1; funext ω
  simp only [cell_E, Om.set_set, Om.set_cell, Law.E_mul, Law.E_const, u]

/-- Redraw the oracle outside a stopping set. -/
lemma PU_stop (Dm : (Om X Y M R0 R pa) → Finset X)
    (hD : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ Dm ω, g x = ω.f x) → Dm (ω.setf g) = Dm ω) (F : (Om X Y M R0 R pa) → ℝ) :
    (sc.PU pa).E F = (sc.PU pa).E fun ω => (Law.pi sc.μ).E fun f' =>
      F (ω.setf fun x => if x ∈ Dm ω then ω.f x else f' x) := by
  simp only [PU_E]
  congr 1; funext r
  rw [Law.E_comm, Law.E_comm (Law.pi sc.μ)]
  congr 1; funext c
  exact pi_stop sc.μ (fun f => Dm (r, f, c)) (fun f g h => hD (r, f, c) g h) fun f => F (r, f, c)
end Scheme
end PlainSigFloors
