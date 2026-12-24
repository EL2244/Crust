import Mathlib
import ThreeXors.Background.Circuits.BranchingProgramsBySquaring
import ThreeXors.Background.Circuits.ValuesOfLayeredCircuits

/-! # Multiplicative depth

Definition 12.6, Lemma 12.7 and Lemma 12.9(c). The circuit that is garbled inside the noise needs separate products for
every layer of multiplications, while additions are free. `HasTower f D S` says that f has multiplicative depth D and
width S. Such circuits compose, they convert to and from branching programs, and several of them combine into one
layered circuit (`exists_layered_of_towers`). -/

open scoped Classical

noncomputable section
namespace Pke.Split
open Finset Pke.Keys Pke.BiasedNoise

variable {α β : Type} {W W' : Type}

/-- The polynomials of degree at most 2 in the functions `u w`. -/
def quad (u : W → α → F2) : Submodule F2 (α → F2) := nextNodes (insert 1 (Set.range u)) (insert 1 (Set.range u))

/-- A product of two affine combinations of the `u w` is such a polynomial. -/
theorem mul_mem_quad {u : W → α → F2} {p q : α → F2} (hp : p ∈ affSpan (Set.range u)) (hq : q ∈ affSpan (Set.range u)) :
    p * q ∈ quad u := mul_mem_nextNodes hp hq

/-- So is a single affine combination. -/
theorem mem_quad {u : W → α → F2} {p : α → F2} (hp : p ∈ affSpan (Set.range u)) : p ∈ quad u := by
  have := mul_mem_quad (q := 1) hp (const_mem_affSpan 1)
  rwa [mul_one] at this

/-- Substituting affine combinations for the variables keeps the degree at most 2. -/
theorem comp_mem_quad {u : W → β → F2} {u' : W' → α → F2} {f : α → β}
    (h : ∀ w, (fun x => u w (f x)) ∈ affSpan (Set.range u')) {g : β → F2} (hg : g ∈ quad u) :
    (fun x => g (f x)) ∈ quad u' := by
  have one (p) (hp : p ∈ insert 1 (Set.range u)) : (fun x => p (f x)) ∈ affSpan (Set.range u') := by
    rcases hp with rfl | ⟨w, rfl⟩
    exacts [const_mem_affSpan 1, h w]
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨p, hp, l, hl, rfl⟩ := hx; exact mul_mem_quad (one p hp) (one l hl)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- Such a polynomial has one coefficient for each pair of variables, where `none` stands for the constant 1. -/
theorem exists_coef_of_mem_quad [Fintype W] {u : W → α → F2} {g : α → F2} (hg : g ∈ quad u) :
    ∃ c : Option W → Option W → F2, ∀ x, g x = ∑ a, ∑ b, c a b * (a.elim 1 (u · x) * b.elim 1 (u · x)) := by
  classical
  have one (p) (hp : p ∈ insert 1 (Set.range u)) : ∃ a : Option W, ∀ x, p x = a.elim 1 (u · x) := by
    rcases hp with rfl | ⟨w, rfl⟩
    exacts [⟨none, fun _ => rfl⟩, ⟨some w, fun _ => rfl⟩]
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, l, hl, rfl⟩ := hx
    obtain ⟨a, ha⟩ := one p hp
    obtain ⟨b, hb⟩ := one l hl
    refine ⟨fun a' b' => if a' = a ∧ b' = b then 1 else 0, fun x => ?_⟩
    rw [Fintype.sum_eq_single a fun a' h => by simp [h], Fintype.sum_eq_single b fun b' h => by simp [h]]
    simp [ha, hb]
  | zero => exact ⟨0, fun x => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, fun z => by simp only [Pi.add_apply, hc, hd, add_mul, sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨r • c, fun z => by simp only [Pi.smul_apply, smul_eq_mul, hc, mul_sum, mul_assoc]⟩

variable [Bits α] [Bits β] {D D' S S' : ℕ}

/-- The functions `v e w` form a quadratic circuit (Definition 12.6): those of level 0 are affine in the input, and
those of each further level are polynomials of degree at most 2 in the level before. -/
structure IsQuadraticCircuit (v : ℕ → W → α → F2) : Prop where
  base : ∀ w, IsAffine (v 0 w)
  step : ∀ e w, v (e + 1) w ∈ quad (v e)

/-- The function f has multiplicative depth D and width S: it occurs on the level D of a quadratic circuit with at most
S functions per level. -/
def HasTower (f : α → F2) (D S : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (v : ℕ → W → α → F2) (o : W), Fintype.card W ≤ S ∧ IsQuadraticCircuit v ∧ v D o = f

/-- Each output bit of the map f has multiplicative depth D and width S. -/
def HasTowers (f : α → β) (D S : ℕ) : Prop := ∀ j, HasTower (fun x => bit j (f x)) D S

/-- Depth and width can be increased, by repeating the last level. -/
theorem HasTower.mono {f : α → F2} (h : HasTower f D S) (hD : D ≤ D') (hS : S ≤ S') : HasTower f D' S' := by
  obtain ⟨W, _, v, o, card, hv, e⟩ := h
  refine ⟨W, inferInstance, fun e => v (min e D), o, card.trans hS, ⟨by simpa using hv.base, fun e w => ?_⟩,
    by simp only [min_eq_right hD, e]⟩
  rcases lt_or_ge e D with lt | ge
  · simp only [min_eq_left (Nat.succ_le_of_lt lt), min_eq_left lt.le]
    exact hv.step e w
  · simp only [min_eq_right ge, min_eq_right (ge.trans e.le_succ)]
    exact mem_quad (subset_affSpan ⟨w, rfl⟩)

/-- An affine map on the input side is free. -/
theorem HasTower.comp_affine {g : β → F2} {f : α → β} (h : HasTower g D S) (hf : IsAffine f) :
    HasTower (fun x => g (f x)) D S := by
  obtain ⟨W, _, v, o, card, hv, rfl⟩ := h
  exact ⟨W, inferInstance, fun e w x => v e w (f x), o, card, ⟨fun w => (hv.base w).comp hf,
    fun e w => comp_mem_quad (fun w => subset_affSpan ⟨w, rfl⟩) (hv.step e w)⟩, rfl⟩

/-- Several functions of depth D occur together on the level D of one quadratic circuit, whose width is the sum of their
widths (Lemma 12.7(a)). -/
theorem exists_joint_quadraticCircuit {ι : Type} [Fintype ι] {f : ι → α → F2} (h : ∀ i, HasTower (f i) D S) :
    ∃ (W : Type) (_ : Fintype W) (v : ℕ → W → α → F2) (o : ι → W),
      Fintype.card W ≤ Fintype.card ι * S ∧ IsQuadraticCircuit v ∧ ∀ i, v D (o i) = f i := by
  choose W _ v o card hv e using h
  refine ⟨Σ i, W i, inferInstance, fun e w => v w.1 e w.2, fun i => ⟨i, o i⟩, ?_, ⟨fun w => (hv _).base _,
    fun e w => comp_mem_quad (f := fun x => x) (fun w' => subset_affSpan ⟨⟨w.1, w'⟩, rfl⟩) ((hv _).step e w.2)⟩, e⟩
  rw [Fintype.card_sigma]
  simpa using sum_le_card_nsmul univ _ S fun i _ => card i

/-- Lemma 12.7(b): under composition the depths add, with one level to spare. -/
theorem HasTower.subst {g : β → F2} {f : α → β} (hg : HasTower g D' S') (hf : HasTowers f D S) :
    HasTower (fun x => g (f x)) (D + 1 + D') (len β * S + S') := by
  have := Fintype.ofFinite (Idx β)
  obtain ⟨W, _, v, o, card, hv, e⟩ := exists_joint_quadraticCircuit hf
  obtain ⟨W', _, v', o', card', hv', rfl⟩ := hg
  -- Put the circuit of g beside the joint circuit of the bits of f, delayed by D + 1 levels.
  refine ⟨W ⊕ W', inferInstance, fun e => Sum.elim (v e) fun w x => if e ≤ D then 0 else v' (e - (D + 1)) w (f x),
    .inr o', ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Fintype.card_sum, len, Nat.card_eq_fintype_card]
    omega
  · rintro (w | w)
    · exact hv.base w
    · simpa using IsAffine.const (α := α) (0 : F2)
  · rintro n (w | w)
    · exact comp_mem_quad (f := fun x => x) (fun w' => subset_affSpan ⟨.inl w', rfl⟩) (hv.step n w)
    rcases lt_trichotomy n D with lt | rfl | gt
    · simp only [Sum.elim_inr, Nat.succ_le_of_lt lt, ite_true]
      exact Submodule.zero_mem _
    -- Its level 0 is affine in the bits of f, which are on the level D.
    · simp only [Sum.elim_inr, Nat.not_succ_le_self, ite_false, Nat.sub_self]
      refine mem_quad (comp_mem_affSpan ?_ (hv'.base w ()))
      rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
      exacts [subset_affSpan ⟨.inl (o j), e j⟩, const_mem_affSpan c]
    · have : ¬n + 1 ≤ D := by omega
      simp only [Sum.elim_inr, this, ite_false, show n + 1 - (D + 1) = n - (D + 1) + 1 by omega]
      exact comp_mem_quad (fun w' => subset_affSpan ⟨.inr w', by simp [gt.not_ge]⟩) (hv'.step _ w)
  · have : ¬D + 1 + D' ≤ D := by omega
    simp [this]

/-- Lemma 12.7(c): a branching program of size B ≤ 2^j gives depth j and width (B + 1)², by repeated squaring. -/
theorem HasProg.hasTower {f : α → F2} {B j : ℕ} (h : HasProg f B) (hj : B ≤ 2 ^ j) : HasTower f j ((B + 1) ^ 2) := by
  obtain ⟨a, base, step, last⟩ := exists_squaring h hj
  refine ⟨Fin (B + 1) × Fin (B + 1), inferInstance, fun e w => a e w.1 w.2, (0, .last B), by simp [sq],
    ⟨fun w => base _ _, fun e w => ?_⟩, (funext last).symm⟩
  convert sum_mem fun t (_ : t ∈ univ) => mul_mem_quad (u := fun w : Fin (B + 1) × Fin (B + 1) => a e w.1 w.2)
    (subset_affSpan ⟨(w.1, t), rfl⟩) (subset_affSpan ⟨(t, w.2), rfl⟩) using 1
  funext x
  simp [step]

/-- An affine function has depth 0 and width 1. -/
theorem IsAffine.hasTower {f : α → F2} (h : IsAffine f) : HasTower f 0 1 :=
  ⟨Unit, inferInstance, fun _ _ => f, (), by simp, ⟨fun _ => h, fun _ w => mem_quad (subset_affSpan ⟨w, rfl⟩)⟩, rfl⟩

/-- Lemma 12.7(d): a function of small multiplicative depth has a branching program, whose size grows by a factor 2(S +
1)² + 1 with each level. -/
theorem HasTower.hasProg {f : α → F2} (h : HasTower f D S) : HasProg f ((2 * (S + 1) ^ 2 + 1) ^ D) := by
  obtain ⟨W, _, v, o, card, hv, rfl⟩ := h
  induction D generalizing o with
  | zero => exact (hv.base o).hasProg
  | succ e ih =>
    -- A function of the next level is a sum of at most (S + 1)² products of two functions of this one.
    obtain ⟨c, hc⟩ := exists_coef_of_mem_quad (hv.step e o)
    have pos : 1 ≤ (2 * (S + 1) ^ 2 + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have opt (a : Option W) : HasProg (fun x => a.elim 1 (v e · x)) ((2 * (S + 1) ^ 2 + 1) ^ e) := by
      cases a
      exacts [HasProg.one, ih _]
    have term (p : Option W × Option W) : HasProg (fun x => c p.1 p.2 * (p.1.elim 1 (v e · x) * p.2.elim 1 (v e · x)))
        ((2 * (S + 1) ^ 2 + 1) ^ e + (2 * (S + 1) ^ 2 + 1) ^ e) := by
      rcases F2.eq_zero_or_one (c p.1 p.2) with h | h <;> simp only [h, zero_mul, one_mul]
      exacts [(IsAffine.const (0 : F2)).hasProg.mono (by omega), (opt _).mul (opt _)]
    refine ((HasProg.sum_const univ fun p _ => term p).congr fun x => by rw [hc, Fintype.sum_prod_type]).mono ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_option, pow_succ _ e]
    have := Nat.mul_le_mul (Nat.succ_le_succ card) (Nat.succ_le_succ card)
    generalize (2 * (S + 1) ^ 2 + 1) ^ e = P at *
    have h2 := Nat.mul_le_mul_right (P + P) this
    rw [show P * (2 * (S + 1) ^ 2 + 1) = (S + 1) * (S + 1) * (P + P) + P by ring]
    exact Nat.add_le_add h2 pos

/-- A projection on the output side is free. -/
theorem HasTowers.proj {γ : Type} [Bits γ] {g : β → γ} {f : α → β} (hg : IsProj g) (hf : HasTowers f D S) (h1 : 1 ≤ S) :
    HasTowers (fun x => g (f x)) D S := fun j =>
  comp_mem_of_mem_inputs (S := {w | HasTower w D S}) hf
    (fun c => (IsAffine.hasTower (IsAffine.const c)).mono D.zero_le h1) (hg j)

theorem IsAffine.hasTowers {f : α → β} (h : IsAffine f) (h1 : 1 ≤ S) : HasTowers f D S := fun j =>
  (IsAffine.hasTower fun _ => h j).mono D.zero_le h1

theorem HasTowers.prodMk {γ : Type} [Bits γ] {f : α → β} {g : α → γ} (hf : HasTowers f D S) (hg : HasTowers g D S) :
    HasTowers (fun x => (f x, g x)) D S := fun j => match j with
  | .inl j => hf j
  | .inr j => hg j

/-- Lemma 12.9(c): a map of public bits and inputs that has multiplicative depth D is computed on the level D + 2 of a
layered circuit. The two extra levels load the public bits onto wires and form the affine functions. -/
theorem exists_layered_of_towers {Q I O : Type} [Fintype Q] [Fintype I] [Fintype O] [Nonempty I]
    {φ : (Q → F2) × (I → F2) → O → F2} (h : ∀ o, HasTower (φ · o) D S) :
    ∃ w ≤ Fintype.card Q + Fintype.card I + Fintype.card O * S, ∃ (Γ : Layered Q I (Fin w)) (out : O → Fin w),
      ∀ ρ c o, Γ.val ρ c (D + 2) (out o) = φ (ρ, c) o := by
  classical
  obtain ⟨W, _, v, o, card, hv, e⟩ := exists_joint_quadraticCircuit h
  -- U is a quadratic circuit whose level 0 holds the public bits and the inputs, followed by the joint circuit v.
  let U : ℕ → (Q ⊕ I) ⊕ W → (Q → F2) × (I → F2) → F2
    | 0 => Sum.elim (fun x p => Sum.elim p.1 p.2 x) fun _ _ => 0
    | n + 1 => Sum.elim (fun _ _ => 0) (v n)
  have step (n w) : U (n + 1) w ∈ quad (U n) := by
    rcases w with w | w
    · exact Submodule.zero_mem _
    cases n with
    | zero =>
      refine mem_quad (comp_mem_affSpan (f := fun x => x) ?_ (hv.base w ()))
      rintro _ (⟨j | j, rfl⟩ | ⟨c, rfl⟩)
      exacts [subset_affSpan ⟨.inl (.inl j.1), rfl⟩, subset_affSpan ⟨.inl (.inr j.1), rfl⟩, const_mem_affSpan c]
    | succ n => exact comp_mem_quad (f := fun x => x) (fun w' => subset_affSpan ⟨.inr w', rfl⟩) (hv.step n w)
  choose c hc using fun n w => exists_coef_of_mem_quad (step n w)
  -- The first step of the layered circuit loads that level, and the later steps have the constant coefficients of U.
  let Γ : Layered Q I ((Q ⊕ I) ⊕ W) :=
    { inp w := w.elim (Sum.elim (fun _ => Classical.arbitrary I) id) fun _ => Classical.arbitrary I
      coef
        | 0, .inl (.inl q) => fun a b => if a = none ∧ b = none then .inl q else .inr 0
        | 0, .inl (.inr i) => fun a b => if a = some (.inl (.inr i)) ∧ b = none then .inr 1 else .inr 0
        | 0, .inr _ => fun _ _ => .inr 0
        | n + 1, w => fun a b => .inr (c n w a b) }
  -- So its level n + 1 is the level n of U.
  have val (ρ x n w) : Γ.val ρ x (n + 1) w = U n w (ρ, x) := by
    induction n generalizing w with
    | zero =>
      rcases w with (q | i) | w
      · rw [Layered.val_succ, Fintype.sum_eq_single none fun a ha => by simp [Layered.coefVal, Γ, ha],
          Fintype.sum_eq_single none fun b hb => by simp [Layered.coefVal, Γ, hb]]
        simp [Layered.coefVal, Γ, U]
      · rw [Layered.val_succ, Fintype.sum_eq_single (some (.inl (.inr i))) fun a ha => by simp [Layered.coefVal, Γ, ha],
          Fintype.sum_eq_single none fun b hb => by simp [Layered.coefVal, Γ, hb]]
        simp [Layered.coefVal, Γ, U]
      · simp [Layered.val_succ, Layered.coefVal, Γ, U]
    | succ n ih =>
      rw [Layered.val_succ, hc]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      have opt (a) : Γ.optVal ρ x (n + 1) a = a.elim 1 (U n · (ρ, x)) := by
        cases a
        exacts [rfl, ih _]
      rw [opt, opt]
      rfl
  -- Number the wires.
  let σ := (Fintype.equivFin ((Q ⊕ I) ⊕ W)).symm
  refine ⟨_, by simp only [Fintype.card_sum]; omega, Γ.rename id id σ, fun x => σ.symm (.inr (o x)), fun ρ x y => ?_⟩
  rw [Layered.val_rename, σ.apply_symm_apply]
  exact (val ..).trans (congrFun (e y) _)

end Pke.Split
