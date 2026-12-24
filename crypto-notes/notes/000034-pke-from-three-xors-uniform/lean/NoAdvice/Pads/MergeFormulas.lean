import Mathlib
import ThreeXors.Pads.TwoPartDecomposition.MergingManyPointers

/-! # Formulas for the digest of many pointers

One short digest serves many pointers: a lookup at any of them is a combination of functions of the digest and of
functions that ignore one block. Three XORs states that a digest exists. An algorithm needs its formula, so this file
proves the same identities with the digest and the coefficients written out. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Pke.NormalForm Pke.LocalGenerators Pke.LookupMatrices Finset Function

section
variable {A A' X X' T T' Y M M' C C' D D' : Type} [Fintype T] [Fintype T'] [Fintype C] [Fintype C']
  [Fintype D] [Fintype D']

/-- The digest ζ of the pointers p and the blocks y serves every pointer, with the fixed coefficients c and d. -/
def IsMerge (ζ : (A → X) → (T → Y) → M) (c : C → (A → X) → (T → Y) → F2) (d : T → D → Y → F2) : Prop :=
  ∀ (a : A) (Φ : X → (T → Y) → F2), ∃ (Φ₀ : C → M → (T → Y) → F2) (Φ₁ : T → D → (A → X) → (T → Y) → F2),
    (∀ i r p y y', (∀ j, j ≠ i → y j = y' j) → Φ₁ i r p y = Φ₁ i r p y') ∧
    ∀ p y, Φ (p a) y = (∑ r, c r p y * Φ₀ r (ζ p y) y) + ∑ i, ∑ r, d i r (y i) * Φ₁ i r p y

variable {ζ : (A → X) → (T → Y) → M} {c : C → (A → X) → (T → Y) → F2} {d : T → D → Y → F2}

/-- Fewer and shorter pointers, and a longer digest. -/
theorem IsMerge.pad (h : IsMerge ζ c d) (pointers : (A' → X') → A → X) (put : M → M')
    (reads : ∀ a', ∃ (a : A) (cut : X → X'), ∀ p, cut (pointers p a) = p a') (get : M' → M)
    (back : ∀ v, get (put v) = v) :
    IsMerge (fun p y => put (ζ (pointers p) y)) (fun r p => c r (pointers p)) d := fun a' Φ => by
  obtain ⟨a, cut, read⟩ := reads a'
  obtain ⟨Φ₀, Φ₁, blind, eq⟩ := h a fun x => Φ (cut x)
  exact ⟨fun r v => Φ₀ r (get v), fun i r p => Φ₁ i r (pointers p), fun i r _ => blind i r _,
    fun p y => by simpa only [read, back] using eq (pointers p) y⟩

/-- More coefficients. -/
theorem IsMerge.extend (h : IsMerge ζ c d) (f : C ↪ C') (g : D ↪ D') :
    IsMerge ζ (fun r p y => extend f (fun r => c r p y) (fun _ => 0) r)
      fun i r v => extend g (fun r => d i r v) (fun _ => 0) r := by
  intro a Φ
  obtain ⟨Φ₀, Φ₁, blind, eq⟩ := h a Φ
  refine ⟨fun r v y => Function.extend f (fun r => Φ₀ r v y) 0 r,
    fun i r p y => Function.extend g (fun r => Φ₁ i r p y) 0 r,
    fun i r p y y' same => congrArg (Function.extend g · 0 r) (funext fun r => blind _ _ _ _ _ same), fun p y => ?_⟩
  rw [eq]
  exact congrArg₂ (· + ·) (sum_ext f.injective _ _) (sum_congr rfl fun i _ => sum_ext g.injective _ _)

/-- Other names for the blocks. -/
theorem IsMerge.rename (h : IsMerge ζ c d) (e : T ≃ T') : IsMerge (fun p (y : T' → Y) => ζ p fun t => y (e t))
    (fun r p y => c r p fun t => y (e t)) fun i => d (e.symm i) := by
  intro a Φ
  obtain ⟨Φ₀, Φ₁, blind, eq⟩ := h a fun x y => Φ x fun t => y (e.symm t)
  refine ⟨fun r v y => Φ₀ r v fun t => y (e t), fun i r p y => Φ₁ (e.symm i) r p fun t => y (e t),
    fun i r p y y' h => blind _ _ _ _ _ fun j hj => h _ fun h' => hj (by rw [← h', e.symm_apply_apply]), fun p y => ?_⟩
  have := eq p fun t => y (e t)
  simp only [Equiv.apply_symm_apply] at this
  rw [this]
  refine congrArg _ ((Equiv.sum_comp e.symm fun i => ∑ r, d i r (y (e i)) * Φ₁ i r p fun t => y (e t)).symm.trans ?_)
  simp only [Equiv.apply_symm_apply]

/-- The digests of the first level are the pointers of the second. -/
theorem IsMerge.comp [Fintype A'] {ζ' : (A' → M) → (T' → Y) → M'} {c' : C' → (A' → M) → (T' → Y) → F2}
    {d' : T' → D → Y → F2} (h : IsMerge ζ c d) (h' : IsMerge ζ' c' d') :
    IsMerge
      (fun (p : A' × A → X) (y : T ⊕ T' → Y) =>
        ζ' (fun a' => ζ (fun a => p (a', a)) fun t => y (.inl t)) fun t => y (.inr t))
      (fun (i : A' × C × C') p y => c i.2.1 (fun a => p (i.1, a)) (fun t => y (.inl t)) *
        c' i.2.2 (fun a' => ζ (fun a => p (a', a)) fun t => y (.inl t)) fun t => y (.inr t))
      (Sum.elim d d') := by
  classical
  let l (y : T ⊕ T' → Y) : T → Y := fun t => y (.inl t)
  let r (y : T ⊕ T' → Y) : T' → Y := fun t => y (.inr t)
  let q (p : A' × A → X) (a' : A') : A → X := fun a => p (a', a)
  let z (p : A' × A → X) (y : T ⊕ T' → Y) : A' → M := fun a' => ζ (q p a') (l y)
  rintro ⟨a', a⟩ Φ
  -- We expand Φ at the first level, and then each of its functions of the digest at the second.
  choose Φ₀ Φ₁ blind eq using fun s : T' → Y => h a fun x y => Φ x (Sum.elim y s)
  choose Ψ₀ Ψ₁ blind' eq' using fun (s : T → Y) (i : C) => h' a' fun v y => Φ₀ y i v s
  refine ⟨fun i v y => if i.1 = a' then Ψ₀ (l y) i.2.1 i.2.2 v (r y) else 0,
    Sum.elim (fun i o p y => Φ₁ (r y) i o (q p a') (l y))
      (fun i o p y => ∑ b, c b (q p a') (l y) * Ψ₁ (l y) b i o (z p y) (r y)), ?_, fun p y => ?_⟩
  · rintro (i | i) o p y y' e
    · have : r y = r y' := funext fun t => e _ nofun
      simp only [Sum.elim_inl]
      rw [this]
      exact blind _ _ _ _ _ _ fun j hj => e _ fun h => hj (Sum.inl.inj h)
    · have : l y = l y' := funext fun t => e _ nofun
      have hz : z p y = z p y' := by simp only [z, this]
      simp only [Sum.elim_inr]
      rw [this, hz]
      exact sum_congr rfl fun b _ => congrArg _ (blind' _ _ _ _ _ _ _ fun j hj => e _ fun h => hj (Sum.inr.inj h))
  · have e₁ := eq (r y) (q p a') (l y)
    have e₂ (b) : Φ₀ (r y) b (ζ (q p a') (l y)) (l y) = _ := eq' (l y) b (z p y) (r y)
    have e₃ : Sum.elim (l y) (r y) = y := funext fun t => by cases t <;> rfl
    show _ = (∑ i : A' × C × C', c i.2.1 (q p i.1) (l y) * c' i.2.2 (z p y) (r y) *
      (if i.1 = a' then Ψ₀ (l y) i.2.1 i.2.2 (ζ' (z p y) (r y)) (r y) else 0)) + _
    beta_reduce at e₁ ⊢
    rw [e₃] at e₁
    refine (show Φ (p (a', a)) y = _ from e₁).trans ?_
    have one : (∑ i : A' × C × C', c i.2.1 (q p i.1) (l y) * c' i.2.2 (z p y) (r y) *
        (if i.1 = a' then Ψ₀ (l y) i.2.1 i.2.2 (ζ' (z p y) (r y)) (r y) else 0)) =
        ∑ b, c b (q p a') (l y) * ∑ o, c' o (z p y) (r y) * Ψ₀ (l y) b o (ζ' (z p y) (r y)) (r y) := by
      rw [Fintype.sum_prod_type]
      refine (sum_eq_single a' (fun g _ hg => sum_eq_zero fun _ _ => by simp only [ite_eq_right hg, mul_zero])
        (fun h => absurd (mem_univ a') h)).trans ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun o _ => by rw [ite_eq_left rfl, mul_assoc]
    have two : (∑ i, ∑ o, d' i o (r y i) * ∑ b, c b (q p a') (l y) * Ψ₁ (l y) b i o (z p y) (r y)) =
        ∑ b, c b (q p a') (l y) * ∑ i, ∑ o, d' i o (r y i) * Ψ₁ (l y) b i o (z p y) (r y) := by
      simp only [mul_sum]
      refine (sum_congr rfl fun i _ => sum_comm).trans (sum_comm.trans ?_)
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun o _ => mul_left_comm ..
    rw [one, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine Eq.trans ?_ (congrArg (fun t => _ + (_ + t)) two.symm)
    simp only [e₂, mul_add, sum_add_distrib]
    rw [add_assoc]
    exact congrArg _ (add_comm _ _)

end

/-- One level merges 2^j pointers. -/
theorem exists_level_merge (j : ℕ) :
    ∃ co : V j → V j → Option (Fin j) → F2, ∀ {I J K L L' : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
      {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)} {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)} {ρ : ℕ},
      IsFRef ρ B B' → ∀ (sm : Finset (Finset I)) (sm' : Finset (Finset J)), (∀ E, #E ≤ ρ → E ∈ sm) →
        (∀ E, #E ≤ ρ → E ∈ sm') →
        IsMerge
          (fun (x : V j → I → F2) (y : V j × K → J → F2) => Sum.elim (∑ h, B (x h) fun q => y (h, q.1) q.2)
            fun q : K × Option (Fin j) × L' => (∑ g, ∑ h, co g h q.2.1 • B' (y (g, q.1))
              (if g = h then Sum.elim (x g) 0 else Sum.elim 0 (B (x h) fun q => y (h, q.1) q.2))) q.2.2)
          (fun (r : V j × sm) x _ => monom r.2.1 (x r.1)) fun _ (r : sm') v => monom r.1 v := by
  obtain ⟨co, ev, own, other⟩ := exists_theta j
  refine ⟨co, fun {I J K L L' _ _ _ _ B B' ρ} hB sm sm' hs hs' c Φ => ?_⟩
  classical
  -- For the pointer c, the contributions w and w' of the other pointers act as the masks of its referee.
  let ug (y : V j × K → J → F2) (g : V j) : K × J → F2 := fun q => y (g, q.1) q.2
  let arg (x : V j → I → F2) (y : V j × K → J → F2) (g h : V j) : I ⊕ L → F2 :=
    if g = h then Sum.elim (x g) 0 else Sum.elim 0 (B (x h) (ug y h))
  let β (x : V j → I → F2) (y : V j × K → J → F2) (g h : V j) (i : K) : L' → F2 := B' (y (g, i)) (arg x y g h)
  let Z (x : V j → I → F2) (y : V j × K → J → F2) (i : K) (o : Option (Fin j)) : L' → F2 :=
    ∑ g, ∑ h, co g h o • β x y g h i
  let w (x : V j → I → F2) (y : V j × K → J → F2) : L → F2 := ∑ h ∈ univ.erase c, B (x h) (ug y h)
  let w' (x : V j → I → F2) (y : V j × K → J → F2) (i : K) : L' → F2 :=
    ∑ g ∈ univ.erase c, ∑ h ∈ univ.erase c, (∑ o, ev c o * co g h o) • β x y g h i
  let s (y : V j × K → J → F2) : V j × K → J → F2 := fun q => if q.1 = c then 0 else y q
  choose Φ₀ Φ₁ z₀ z₁ eq using
    fun s : V j × K → J → F2 => hB fun t u => Φ t fun q => if q.1 = c then fun r => u (q.2, r) else s q
  refine ⟨fun r v y => if r.1 = c
      then Φ₀ (s y) r.2.1 (ug y c) (fun l => v (.inl l)) fun i => ∑ o, ev c o • fun l => v (.inr (i, o, l)) else 0,
    fun q r x y => if q.1 = c
      then Φ₁ (s y) q.2 r.1 (x c) (w x y) (w' x y) fun p => if p.1 = q.2 then 0 else ug y c p else 0,
    ?_, fun x y => ?_⟩
  · rintro ⟨g, i⟩ r x y y' e
    by_cases hg : g = c
    · subst hg
      have off (h : V j) (hh : h ≠ g) (i' : K) : y (h, i') = y' (h, i') := e _ fun q => hh (Prod.mk.inj q).1
      have hu (h : V j) (hh : h ≠ g) : ug y h = ug y' h := funext fun q => by simp only [ug, off h hh]
      have e₁ : s y = s y' := funext fun q => by
        by_cases hq : q.1 = g
        · simp only [s, ite_eq_left hq]
        · simp only [s, ite_eq_right hq]; exact off q.1 hq q.2
      have e₂ : w x y = w x y' := sum_congr rfl fun h hh => by rw [hu h (ne_of_mem_erase hh)]
      have e₃ : w' x y = w' x y' := funext fun i' => sum_congr rfl fun g' hg' => sum_congr rfl fun h hh => by
        simp only [β, arg, off g' (ne_of_mem_erase hg'), hu h (ne_of_mem_erase hh)]
      have e₄ : (fun p : K × J => if p.1 = i then 0 else ug y g p) = fun p => if p.1 = i then 0 else ug y' g p := by
        funext p
        by_cases hp : p.1 = i
        · simp only [ite_eq_left hp]
        · simp only [ite_eq_right hp, ug]; rw [e _ fun q => hp (Prod.mk.inj q).2]
      simp only [ite_true, e₁, e₂, e₃, e₄]
    · simp only [ite_eq_right hg]
  · have e := eq (s y) (x c) (ug y c) (w x y) (w' x y)
    have e₁ : (fun q : V j × K => if q.1 = c then fun r => ug y c (q.2, r) else s y q) = y := funext fun q => by
      by_cases hq : q.1 = c
      · rw [ite_eq_left hq]; obtain ⟨g, i⟩ := q; cases hq; rfl
      · simp only [s, ite_eq_right hq]
    have e₂ : w x y + B (x c) (ug y c) = ∑ h, B (x h) (ug y h) := sum_erase_add _ _ (mem_univ c)
    have e₄ : ∑ h, arg x y c h = Sum.elim (x c) (w x y) := by
      rw [← sum_erase_add _ _ (mem_univ c)]
      have : ∑ h ∈ univ.erase c, arg x y c h = ∑ h ∈ univ.erase c, (Sum.elim 0 (B (x h) (ug y h)) : I ⊕ L → F2) :=
        sum_congr rfl fun h hh => ite_eq_right (ne_of_mem_erase hh).symm
      rw [this]
      funext q
      cases q <;> simp [arg, w, Finset.sum_apply]
    have e₃ (i : K) : w' x y i + B' (fun r => ug y c (i, r)) (Sum.elim (x c) (w x y)) = ∑ o, ev c o • Z x y i o := by
      have a : ∑ o, ev c o • Z x y i o = ∑ g, ∑ h, (∑ o, ev c o * co g h o) • β x y g h i := by
        simp only [Z, smul_sum, sum_smul, smul_smul]
        rw [sum_comm]
        exact sum_congr rfl fun g _ => sum_comm
      rw [a, ← sum_erase_add _ _ (mem_univ c)]
      refine congrArg₂ (· + ·) (sum_congr rfl fun g hg => ?_) ?_
      · rw [← sum_erase_add _ _ (mem_univ c), other c g (ne_of_mem_erase hg), zero_smul, add_zero]
      · simp only [own, one_smul, β]
        rw [← map_sum, e₄]
    beta_reduce at e ⊢
    rw [e₁, e₂, funext e₃] at e
    rw [e]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Fintype.sum_prod_type]
      refine ((sum_eq_single c (fun g _ hg => sum_eq_zero fun r _ => by simp only [ite_eq_right hg, mul_zero])
        (fun h => absurd (mem_univ c) h)).trans ?_).symm
      refine (sum_congr rfl fun r _ => by rw [ite_eq_left rfl]).trans ?_
      exact sum_small hs
        (fun E => monom E (x c) * Φ₀ (s y) E (ug y c) (∑ h, B (x h) (ug y h)) fun i => ∑ o, ev c o • Z x y i o)
        fun E hE => by rw [z₀ _ E hE]; exact mul_zero _
    · rw [Fintype.sum_prod_type]
      refine ((sum_eq_single c
        (fun g _ hg => sum_eq_zero fun i _ => sum_eq_zero fun r _ => by simp only [ite_eq_right hg, mul_zero])
        (fun h => absurd (mem_univ c) h)).trans ?_).symm
      refine sum_congr rfl fun i _ => (sum_congr rfl fun r _ => by rw [ite_eq_left rfl]).trans ?_
      exact sum_small hs'
        (fun E => monom E (y (c, i)) * Φ₁ (s y) i E (x c) (w x y) (w' x y) fun p => if p.1 = i then 0 else ug y c p)
        fun E hE => by rw [z₁ _ i E hE]; exact mul_zero _

end NoAdvice
