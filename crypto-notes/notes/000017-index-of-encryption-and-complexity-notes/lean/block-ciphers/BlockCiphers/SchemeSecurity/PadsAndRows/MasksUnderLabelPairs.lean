import ThreeXors.IndependentFactors.ShallowCircuit.MaskUnderTwoLabels

/-! A mask under two labels (`pairPad`) is the sum of two values of a pseudorandom function keyed by them. The masks
that the hidden bits do not select are indistinguishable from uniform (`pairPad_indist`). The selected mask has a
small branching program, and each bit of a mask has a small circuit in the labels. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

variable {I J Y K A : Type}

/-- If the tables of the labels off `c` are replaced by uniform tables, the pads for the other bits are uniform. -/
private theorem law_pairPad_tables [Finite I] [Finite J] [Finite Y] [Finite A] (pair : J → I × I)
    {ad : J → ((F2 × F2) × F2) × Y → A} (inj : Function.Injective fun p : J × _ => ad p.1 p.2) (τ : I → A → F2)
    (c : I → F2) :
    (law fun T : I → A → F2 => pairPad id pair ad (plant₂ τ c fun v _ => T v)) =
      law fun (u : J → F2 × F2 → Y → F2) j b =>
        if b = (c (pair j).1, c (pair j).2) then pairPad id pair ad (fun v _ => τ v) j b else u j b := by
  let base := pairPad id pair ad (plant₂ τ c 0)
  let φ : (I → A → F2) →+ J → F2 × F2 → Y → F2 :=
    .mk' (fun T => pairPad id pair ad (plant₂ 0 c fun v _ => T v)) fun T T' => by
      funext j b y
      simp only [pairPad, plant₂, id, Pi.add_apply]
      split_ifs <;> simp [add_add_add_comm]
  let ψ : (J → F2 × F2 → Y → F2) →+ J → F2 × F2 → Y → F2 :=
    .mk' (fun u j b => if b = (c (pair j).1, c (pair j).2) then 0 else u j b) fun u u' => by
      funext j b
      simp only [Pi.add_apply]
      split_ifs <;> simp
  have range : φ.range = ψ.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨T, rfl⟩
      refine ⟨φ T, funext₂ fun j b => ite_eq_right_iff.2 ?_⟩
      rintro rfl
      funext y
      simp [φ, pairPad, plant₂]
    · -- write the value at the argument of the first idle summand
      rintro _ ⟨u, rfl⟩
      let g (p : J × ((F2 × F2) × F2) × Y) : F2 :=
        if p.2.1.2 = if p.2.1.1.1 = c (pair p.1).1 then 1 else 0 then u p.1 p.2.1.1 p.2.2 else 0
      have read (j q) : Function.extend (fun p : J × _ => ad p.1 p.2) g 0 (ad j q) = g (j, q) :=
        inj.extend_apply g 0 (j, q)
      refine ⟨fun _ => Function.extend (fun p : J × _ => ad p.1 p.2) g 0, ?_⟩
      funext j b y
      by_cases h₁ : b.1 = c (pair j).1 <;> by_cases h₂ : b.2 = c (pair j).2 <;>
        simp [φ, ψ, pairPad, plant₂, read, g, h₁, h₂, Prod.ext_iff]
  calc _ = law fun T => base + φ T := law_congr fun T => by
        funext j b y
        simp only [base, φ, pairPad, plant₂, id, Pi.add_apply, AddMonoidHom.mk'_apply]
        split_ifs <;> simp [add_comm]
    _ = law fun u => base + ψ u := law_comp_congr (law_eq_of_range_eq φ ψ range) (base + ·)
    _ = _ := by
        refine (law_congr fun u => funext₂ fun j b => ?_).trans (law_comp (law_add_left base) _)
        by_cases h : b = (c (pair j).1, c (pair j).2)
        · funext y
          simp [base, ψ, pairPad, plant₂, h]
        · simp [ψ, h]

/-- The pads for bits different from those of `c` are indistinguishable from uniform. -/
theorem pairPad_indist [Fintype I] [Finite J] [Finite Y] [Finite K] [Nonempty K] [Finite A] {G : K → A → F2}
    {s s' : ℕ} {ε : ℝ} (secure : Pseudorandom s ε G) (hs : 3 * s' + 1 ≤ s) (pair : J → I × I)
    {ad : J → ((F2 × F2) × F2) × Y → A} (inj : Function.Injective fun p : J × _ => ad p.1 p.2) (κ : I → K)
    (c : I → F2) :
    (law fun U => pairPad G pair ad (plant₂ κ c U)) ≈[s', Fintype.card I * ε] law fun (u : J → F2 × F2 → Y → F2) j b =>
      if b = (c (pair j).1, c (pair j).2) then pairPad G pair ad (fun v _ => κ v) j b else u j b := by
  let Φ (T : I → A → F2) := pairPad id pair ad (plant₂ (fun v => G (κ v)) c fun v _ => T v)
  have read (v b z) : IsProj fun T : I → A → F2 => plant₂ (fun v => G (κ v)) c (fun v _ => T v) v b z := by fun_prop
  have circ : LocalCirc Φ 1 := .pi fun j => .pi fun b => .pi fun y =>
    localCirc_F2.2 (IsProj.op (· + ·) (read _ _ _) (read _ _ _))
  have replaced := replace_keys (fun _ : I => secure) (s' := s') circ (by omega)
  rw [law_pairPad_tables pair inj, ← law_comp (law_pi_unif fun v => law_apply (K := fun _ => K) (c v + 1))] at replaced
  have real (U : I → F2 → K) : pairPad G pair ad (plant₂ κ c U) = Φ fun v => G (U v (c v + 1)) := by
    funext j b y
    rw [← plant₂_idle κ]
    simp only [Φ, pairPad, apply_plant₂ G, id]
  rwa [law_congr real]

variable {R : Type} [Bits R] [Finite I] [Bits Y] {lam a B B' y : ℕ} {G : V lam → V a → F2}
  {ad : J → ((F2 × F2) × F2) × Y → V a}

/-- A small program computes the pad for the bits of `c`. -/
theorem hasProg_pairPad {φ : R × (I → F2) → I → V lam} (hφ : HasProgs φ B')
    (hG : HasProg (fun p : V lam × V a => G p.1 p.2) B) (hy : lam + a + B + B' + 2 ≤ y) (pair : J → I × I)
    (had : ∀ j, IsProj (ad j)) (j : J) :
    HasProg (fun p : (R × Y) × (I → F2) =>
      pairPad G pair ad (fun v _ => φ (p.1.1, p.2) v) j (p.2 (pair j).1, p.2 (pair j).2) p.1.2) (y ^ 3) := by
  have key (v : I) : HasProgs (fun p : (R × Y) × (I → F2) => φ (p.1.1, p.2) v) (B' + 1) :=
    (IsProj.apply v).comp_progs ((hφ.mono B'.le_succ).comp_affine (by fun_prop)) (by omega)
  have arg (σ : F2) :
      HasProgs (fun p : (R × Y) × (I → F2) => ad j (((p.2 (pair j).1, p.2 (pair j).2), σ), p.1.2)) (B' + 1) :=
    ((had j).comp (by fun_prop)).isAffine.hasProgs.mono (by omega)
  refine ((hG.subst ((key _).prodMk (arg 0))).add (hG.subst ((key _).prodMk (arg 1)))).mono ?_
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
  generalize lam + a = m at hy
  calc _ ≤ (B + m + 1) ^ 2 * (B' + 1) := by nlinarith [Nat.zero_le (B * B'), Nat.zero_le (m * B')]
    _ ≤ y ^ 2 * y := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)

omit [Bits Y] in
/-- Each bit of a pad, as a function of the labels, is computed by a small circuit. -/
theorem hasCirc_pairPad (hG : HasProg (fun p : V lam × V a => G p.1 p.2) B) (hy : lam + a + B + 2 ≤ y)
    (pair : J → I × I) (j : J) (b : F2 × F2) (z : Y) : HasCirc (fun L => pairPad G pair ad L j b z) (y ^ 4) := by
  have one (v β x) : HasCirc (fun L : I → F2 → V lam => G (L v β) x) _ :=
    hG.hasCirc.comp_proj (f := fun L : I → F2 → V lam => (L v β, x)) (by fun_prop)
  refine ((one ..).op (· + ·) (one ..)).mono ?_
  simp only [len_prod, len_fun, len_F2, Fintype.card_fin, mul_one]
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have : (B + 1) ^ 2 * (lam + a + 3) ≤ z ^ 2 * (z + 2) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  nlinarith [Nat.zero_le (z ^ 4), Nat.zero_le (z ^ 3), Nat.zero_le (z ^ 2)]

end Pke.Keys
