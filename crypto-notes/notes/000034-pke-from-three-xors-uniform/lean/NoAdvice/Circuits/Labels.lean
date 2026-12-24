import NoAdvice.Method.FastTime
import NoAdvice.Circuits.GarbledHint
import NoAdvice.Circuits.Shallow

/-! # A hard hint problem with shallow labels

The labels of the given hint problem are cut to the length of a key of the weak function f, and its circuit is garbled
with f. Every bit of a new label is then one garbled bit, chosen by two hidden bits, plus two values of f. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif
open Pke.Garble (UNet uNet_net)
open Pke.WeakPrfs (openRows' decAll Help)

theorem spread_id {I M : Type} [Fintype I] [AddCommMonoid M] (x : I → M) : spread (fun i => i) x = x :=
  funext (spread_apply Function.injective_id x)

/-- Two affine factors pick out the two calls of one row. -/
theorem sum_call (c c' : F2) (g : Call → F2) :
    ∑ t : Call, (c + t.1.1 + 1) * (c' + t.1.2 + 1) * g t = g ((c, c'), 0) + g ((c, c'), 1) := by
  have two : (1 + 1 : F2) = 0 := rfl
  rcases F2.eq_zero_or_one c with rfl | rfl <;> rcases F2.eq_zero_or_one c' with rfl | rfl <;>
    simp only [Fintype.sum_prod_type, F2.sum_univ, two, zero_add, add_zero, zero_mul, mul_zero, one_mul]

/-- The positions of the bits of all garbled rows, each followed by the bits of its two evaluation points. -/
abbrev RowBit (Γ : Type) (κ π : ℕ) : Type := Row Γ × Option (Fin κ) × Fin κ × Option (F2 × Fin π)

/-- The evaluation points and the rows, as one string of bits. -/
def writeRows {Γ : Type} {κ π : ℕ} (p : (Row Γ → Help κ π × Help κ π) × (Row Γ → Labels κ)) (q : RowBit Γ κ π) : F2 :=
  q.2.2.2.elim (p.2 q.1 q.2.1 q.2.2.1) fun h =>
    if h.1 = 0 then (p.1 q.1).1 q.2.1 q.2.2.1 h.2 else (p.1 q.1).2 q.2.1 q.2.2.1 h.2

/-- The inverse of `writeRows`. -/
def readRows {Γ : Type} {κ π : ℕ} (s : RowBit Γ κ π → F2) : (Row Γ → Help κ π × Help κ π) × (Row Γ → Labels κ) :=
  (fun τ => (fun o j l => s (τ, o, j, some (0, l)), fun o j l => s (τ, o, j, some (1, l))),
    fun τ o j => s (τ, o, j, none))

variable {α : Type} {e : α → Unif.Tree} {κ π y m : α → ℕ} {f : ∀ a, V (κ a) → V (π a) → F2}

/-- A computed circuit, as a computed net. -/
theorem exists_net_of_uCirc {R I O : α → Type} [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] [∀ a, Nontrivial (I a)] [∀ a, Coded (O a)] [∀ a, Fintype (O a)] {s : α → ℕ}
    {g : ∀ a, (R a → F2) × (I a → F2) → O a → F2} (h : UCirc e g s) (hI : Unif.Listed e I) :
    ∃ (t : α → ℕ) (N : ∀ a, Net (R a) (I a) (R a ⊕ Fin (t a) ⊕ O a) (O a)), PTime e t ∧ UNet e N ∧
      ∀ a, t a ≤ s a ∧ (N a).Computes fun ρ c => g a (ρ, c) := by
  classical
  obtain ⟨t, C, hC, run⟩ := h
  obtain ⟨i, hi, ne⟩ := PDec.exists_ptime (p := fun a (i : I a × I a) => i.1 ≠ i.2) (hI.prod hI) (by ptime)
    fun a => let ⟨i, j, ne⟩ := exists_pair_ne (I a); ⟨(i, j), ne⟩
  let C' (a) : Gates (R a ⊕ I a) (O a) (t a) := (C a).rename (Sum.map (·.1) (·.1)) position
  have h := hC.rename (ι' := fun a => R a ⊕ I a) (φ := fun _ => Sum.map (·.1) (·.1))
    (show PTime (ext e fun a => (Σ _ : R a, Unit) ⊕ Σ _ : I a, Unit) fun p => Sum.map (·.1) (·.1) p.2 by
      unfold Sum.map Function.comp; ptime)
  have hC' : UGates e C' := ⟨h.size, h.op, h.left, h.right, h.out⟪fun q => ⟨q.1, position q.2⟩⟫⟩
  refine ⟨t, fun a => (C' a).net (i a).1 (i a).2, hC.size, uNet_net hC' hi.fst hi.snd, fun a => ⟨(run a).1, ?_⟩⟩
  convert (C' a).computes_net _ _ (ne a) using 3 with ρ c
  rw [Gates.run_rename]
  exact funext fun q => (congrFun ((run a).2 (ρ, c)) ⟨q, ()⟩).symm.trans
    (congrArg ((C a).run · _) (funext fun i => by cases i <;> rfl))

/-- Every bit that is decrypted from an active row is shallow. -/
theorem shallow_openRows {R I Γ : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)] [∀ a, Coded (Γ a)]
    [∀ a, Fintype (Γ a)] {N : ∀ a, Net (R a) (I a) (Γ a) (I a × Option (Fin (κ a)))} (hN : UNet e N)
    (hΓ : Unif.Listed e Γ) (hκ : PTime e κ) (hπ : PTime e π) :
    Shallow (ext e fun a => (Γ a × Option (Fin (κ a))) × Fin (κ a)) (fun o => f o.1)
      fun o (s : (RowBit (Γ o.1) (κ o.1) (π o.1) → F2) × (Γ o.1 × Option (Fin (κ o.1)) → F2)) =>
        openRows' (N o.1) (decAll (f o.1)) (readRows s.1, s.2) o.2.1 o.2.2 := by
  obtain ⟨left, right, -, out⟩ := hN
  have hplace : PTime (ext (ext e fun a => I a ⊕ Γ a) fun u => Option (Fin (κ u.1)))
      fun q => place (N q.1.1) q.1.2 q.2 := by
    unfold place
    ptime
  refine ⟨fun o t s i =>
      if i = 0 then s.2 (place (N o.1) ((N o.1).left o.2.1.1) none) + t.1.1 + 1
      else if i = 1 then s.2 (place (N o.1) ((N o.1).right o.2.1.1) none) + t.1.2 + 1
      else if t.2 = 0 then s.1 ((o.2.1.1, t.1), o.2.1.2, o.2.2, none) else 0,
    fun o t s =>
      (fun j => s.2 (place (N o.1) (if t.2 = 0 then (N o.1).left o.2.1.1 else (N o.1).right o.2.1.1) (some j)),
        fun l => s.1 ((o.2.1.1, t.1), o.2.1.2, o.2.2, some (t.2, l))), by ptime, by ptime, fun o s => ?_⟩
  refine Eq.trans ?_ (sum_call _ _ _).symm
  exact congrArg (HAdd.hAdd (α := F2) (β := F2) _) (zero_add _).symm

variable [HasInput α]

/-- There is a hint problem that is hard on average, has at most M public and M hidden bits, and whose labels are keys
of f with shallow bits. -/
def HasLabels (e : α → Unif.Tree) (f : ∀ a, V (κ a) → V (π a) → F2) (M : α → ℕ) : Prop :=
  ∃ (Q I : α → Type) (_ : ∀ a, Coded (Q a)) (_ : ∀ a, Fintype (Q a)) (_ : ∀ a, Coded (I a)) (_ : ∀ a, Fintype (I a))
    (φ : ∀ a, (Q a → F2) × (I a → F2) → I a → V (κ a)) (v₀ : ∀ a, I a), Unif.Listed e Q ∧ Unif.Listed e I ∧ PTime e v₀ ∧
    (∀ a, Fintype.card (Q a) ≤ M a ∧ Fintype.card (I a) ≤ M a) ∧
    Shallow (ext e fun a => I a × Fin (κ a)) (fun o => f o.1) (fun o s => φ o.1 s o.2.1 o.2.2) ∧ HardOnAverage e φ v₀

/-- A hard hint problem with labels of κ bits, together with a small net that outputs its hidden bits and labels. -/
theorem HasHint.exists_net (hint : HasHint e y) (hκ : PTime e κ) (small : ∀ a, 1 ≤ y a ∧ κ a ≤ 2 ^ y a) :
    ∃ (R I Γ : α → Type) (_ : ∀ a, Coded (R a)) (_ : ∀ a, Fintype (R a)) (_ : ∀ a, Coded (I a))
      (_ : ∀ a, Fintype (I a)) (_ : ∀ a, Coded (Γ a)) (_ : ∀ a, Fintype (Γ a))
      (φ : ∀ a, (R a → F2) × (I a → F2) → I a → V (κ a)) (i₀ : ∀ a, I a)
      (N : ∀ a, Net (R a) (I a) (Γ a) (I a × Option (Fin (κ a)))),
      Unif.Listed e I ∧ Unif.Listed e Γ ∧ PTime e i₀ ∧ UNet e N ∧
      PTime (ext e fun a => (R a → F2) × (I a → F2)) (fun s => φ s.1 s.2) ∧ (∀ a, Fintype.card (Γ a) ≤ (2 ^ y a) ^ 13) ∧
      (∀ a, (N a).Computes fun g x q => q.2.elim (x q.1) (φ a (g, x) q.1)) ∧ HardOnAverage e φ i₀ := by
  classical
  obtain ⟨R, I, _, _, _, _, _, φ₀, i₀, hR, hI, hi, few, circ, hard⟩ := hint
  let φ (a s i) : V (κ a) := fun j => φ₀ a s i (j.castLE (small a).2)
  have cut : UCirc e φ _ := UProj.comp_circ
    (g := fun a (L : I a → V (2 ^ y a)) i (j : Fin (κ a)) => L i (j.castLE (small a).2)) (by ptime) circ
  replace hard : HardOnAverage e φ i₀ := hard.rename φ (fun _ ρ => ρ) (fun _ i => i) (fun _ i => i)
    (fun a L j => L (j.castLE (small a).2)) (fun _ _ => rfl) (fun a => law_restrict (Fin.castLE_injective _))
    (fun _ _ _ => by rw [spread_id, spread_id]) hi (by ptime) (by ptime)
  clear_value φ
  have hidden := UProj.uCirc (e := e) (s := fun _ => 0) (f := fun a (s : (R a → F2) × (I a → F2)) => s.2) (by ptime)
  obtain ⟨t, N, ht, hN, computes⟩ := exists_net_of_uCirc (UProj.comp_circ
    (g := fun a (p : (I a → F2) × (I a → V (κ a))) (q : I a × Option (Fin (κ a))) =>
      q.2.elim (p.1 q.1) fun j => p.2 q.1 j) (by ptime) (hidden.prodMk cut)) hI
  refine ⟨R, I, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, φ, i₀, N,
    hI, by ptime, hi, hN, cut.ptime (by ptime) (by ptime), fun a => ?_, fun a => (computes a).2, hard⟩
  have two : 2 ≤ 2 ^ y a := Nat.pow_le_pow_right two_pos (small a).1
  have key := (small a).2
  obtain ⟨h₁, h₂, h₃⟩ :
      Fintype.card (R a) ≤ (2 ^ y a) ^ 8 ∧ Fintype.card (I a) ≤ (2 ^ y a) ^ 8 ∧ t a ≤ (2 ^ y a) ^ 8 := by
    have := few a
    have := (computes a).1
    rw [← pow_mul, mul_comm]
    omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  generalize 2 ^ y a = Y at two key h₁ h₂ h₃ ⊢
  monomial_bound two

/-- **Shallow labels** (the second part of Proposition 17.3 of the paper). A hard hint problem and a secure function f
with enough evaluation points give a hard hint problem whose labels are shallow keys of f. -/
theorem hasLabels (hint : HasHint e y) (secure : SecureFunction e (fun a => V (m a)) f)
    (hf : PTime (ext e fun a => V (κ a) × V (π a)) fun p => f p.1 p.2.1 p.2.2) (hκ : PTime e κ) (hπ : PTime e π)
    (cube : Unif.Listed e fun a => V (m a)) (small : ∀ a, 1 ≤ y a ∧ κ a ≤ 2 ^ y a ∧ π a ≤ 2 ^ y a ∧ 24 * y a ≤ m a) :
    HasLabels e f fun a => 2 ^ (24 * y a) := by
  classical
  obtain ⟨R, I, Γ, _, _, _, _, _, _, φ, i₀, N, hI, hΓ, hi, hN, hφ, gates, computes, hard⟩ :=
    hint.exists_net hκ fun a => ⟨(small a).1, (small a).2.1⟩
  have sizes (a) : Fintype.card (((Row (Γ a) × F2) × Option (Fin (κ a))) × Fin (κ a)) ≤ 2 ^ (24 * y a) ∧
      Fintype.card (RowBit (Γ a) (κ a) (π a)) ≤ 2 ^ (24 * y a) ∧
      Fintype.card (Γ a × Option (Fin (κ a))) ≤ 2 ^ (24 * y a) := by
    have two : 2 ≤ 2 ^ y a := Nat.pow_le_pow_right two_pos (small a).1
    obtain ⟨-, key, point, -⟩ := small a
    have size := gates a
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ZMod.card, mul_comm 24, pow_mul]
    generalize 2 ^ y a = Y at two key point size ⊢
    refine ⟨?_, ?_, ?_⟩ <;> monomial_bound two
  -- A key has one evaluation point for each side of each row and each bit that the row encrypts.
  obtain ⟨Ω, _, _, _, P, hΩ, hP, -, hides⟩ := secure.fewer
    (A' := fun a => ((Row (Γ a) × F2) × Option (Fin (κ a))) × Fin (κ a)) cube (by ptime) fun a => by
      rw [Nat.card_eq_fintype_card]
      exact (sizes a).1.trans (by simpa using Nat.pow_le_pow_right two_pos (small a).2.2.2)
  have regroup (a) : (law fun (u : ((Row (Γ a) × F2) × Option (Fin (κ a))) × Fin (κ a) → F2) q o j => u ((q, o), j)) =
      unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun z i => z i.1.1 i.1.2 i.2, fun _ => rfl, fun _ => rfl⟩)
  have garbled := hard.garbled (fun a => decAll (f a)) (fun a (k : Ω a × V (κ a)) q o j => P a k.1 k.2 ((q, o), j))
    ((hides.map fun _ z => (fun q o j => z.1 ((q, o), j), fun q o j => z.2 ((q, o), j))).congr (fun _ => rfl)
      fun a => (law_comp_snd (fun _ : Ω a × V (κ a) => regroup a) _).symm) hN hΓ hκ hΩ
    (.lam (by ptime) (.lam (by ptime) hf⟪fun j => ⟨j.1.1.1.1, j.1.1.1.2, j.1.1.2 j.1.2 j.2⟩⟫)) (by ptime)
    computes hI hi hφ
  have first : PTime e fun a => place (N a) (.inl (i₀ a)) none := by
    have := hN.out
    unfold place
    ptime
  exact ⟨fun a => RowBit (Γ a) (κ a) (π a), fun a => Γ a × Option (Fin (κ a)), inferInstance, inferInstance,
    inferInstance, inferInstance, fun a s => openRows' (N a) (decAll (f a)) (readRows s.1, s.2), _, by ptime, by ptime,
    first, fun a => (sizes a).2, shallow_openRows hN hΓ hκ hπ,
    garbled.rename _ (fun _ => writeRows) (fun _ i => i) (fun _ i => i) (fun _ L => L) (fun _ _ => rfl)
      (fun _ => law_id) (fun _ _ _ => by rw [spread_id, spread_id]; rfl) first (by ptime) (by ptime)
      (by unfold writeRows; ptime)⟩

end NoAdvice
