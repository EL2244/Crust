import BlockCiphers.SchemeSecurity.HintProblem.DealerHidesKeys
import BlockCiphers.ShortWitnesses.Summation.FieldSizesAlongStages
import BlockCiphers.ShortWitnesses.Summation.MultilinearGrid
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! The dealer's shares and keys form a `Block`: the keys look uniform if the claimed sum is right, and otherwise
those of one word's literals decode from the shares. A generator with helpers and a randomized encoding (`Gen'`)
gives small blocks (`blockStatement'`). Further inequalities choose the number of stages and bound their sizes. -/

open scoped Classical

section
noncomputable section

namespace Pke.Kdm

variable {α : Type} [Bits α] {f : α → F2} {E : ℕ}

theorem HasEnc.nonempty_encoding (h : HasEnc f E) : Nonempty (Encoding f E) := by
  obtain ⟨r, hr, o, ho, Ψ, dec, deg, circ, correct, hide⟩ := h
  let coins (ρ : Fin E → F2) : Fin r → F2 := fun i => ρ (i.castLE hr)
  let enc (p : α × (Fin E → F2)) : Fin E → F2 := resize o E (Ψ (p.1, coins p.2))
  have swap (x x' : α) : ∃ e : Equiv.Perm (Fin E → F2), f x = f x' → ∀ ρ, enc (x', e ρ) = enc (x, ρ) := by
    by_cases e : f x = f x'
    · have same (x : α) := law_comp (law_restrict (Fin.castLE_injective hr)) fun ρ => resize o E (Ψ (x, ρ))
      exact (exists_perm_of_law_eq
        ((same x).trans ((law_comp_congr (hide x x' e) (resize o E)).trans (same x').symm))).imp fun _ h _ => h
    · exact ⟨1, fun e' => absurd e' e⟩
  choose swap hswap using swap
  refine ⟨enc, fun v => dec (resize E o v), swap, fun e => ?_, circ.comp_proj isProj_resize, fun p => ?_,
    fun x x' ρ e => hswap x x' e ρ⟩
  · have hcoins : IsAffine fun p : α × (Fin E → F2) => (p.1, coins p.2) := by fun_prop
    have hbit : DegLE (fun v => resize o E v e) 1 := degLE_one_iff.2 ((IsProj.apply e).comp isProj_resize).isAffine
    have hΨ (j : Fin o) : DegLE (fun p : α × (Fin E → F2) => Ψ (p.1, coins p.2) j) 3 := (deg j).comp_affine hcoins
    simpa only [one_mul] using hbit.comp (f := fun p : α × (Fin E → F2) => Ψ (p.1, coins p.2)) fun j => hΨ j.1
  · simp only [enc, resize_resize ho, correct]

end Pke.Kdm
end
end

section
noncomputable section

namespace Pke.Kdm

variable {P R : Type} [AddCommGroup R] [Bits R] [LinearBits R]

/-- The key bits assembled into strings. -/
noncomputable def readKeys (V : P × Idx R → F2) (q : P) : R := ofBits R id fun k => V (q, k)

variable [Finite P]

theorem law_readKeys [Finite R] : law (readKeys (P := P) (R := R)) = unif _ :=
  (law_equiv (Equiv.curry ..) fun V q => ofBits R id (V q)).trans
    (law_pi_unif fun _ => law_ofBits Function.injective_id)

@[fun_prop] theorem isProj_readKeys : IsProj (readKeys (P := P) (R := R)) :=
  .pi fun q => (isProj_ofBits id).comp (by fun_prop)

end Pke.Kdm
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm
section Assembly
variable {lam E s : ℕ} {ε : ℝ} {D : Type} [Fintype D]

/-- Rearranges shares and keys into the format of a block. -/
noncomputable def reshape' {C P B U : Type}
    (p : (C → (P × Idx (Key lam × Key lam)) × B → U → F2) × (P × Idx (Key lam × Key lam) → F2)) :
    (C → P × Idx (Key lam × Key lam) × B → U → F2) × (P → Key lam × Key lam) :=
  (fun c i => p.1 c ((i.1, i.2.1), i.2.2), readKeys p.2)

theorem isProj_reshape' {C P B U : Type} [Finite C] [Finite P] [Finite B] [Finite U] :
    IsProj (reshape' (lam := lam) (C := C) (P := P) (B := B) (U := U)) :=
  by unfold reshape'; fun_prop

noncomputable def block' (g : Grid D) (sh : g.Sharing D) {π : ℕ} {Ω : Type} [Finite Ω] [Nonempty Ω]
    (f : Key lam → V π → F2) (P : Ω → Key lam → (g.Lt × F2) × Idx (Key lam × Key lam) → V π)
    (code : Encoding (fun p : (F2 × V π) × Key lam => p.1.1 + f p.2 p.1.2) E)
    (lin : ∀ σ c, ∃ (L : (g.Word → F2) →ₗ[F2] g.U → F2) (k : g.U → F2), ∀ Ψ, sh.deal σ Ψ c = L Ψ + k)
    (h : (law fun p : Ω × Key lam => (P p.1 p.2, fun a => f p.2 (P p.1 p.2 a))) ≈[s + (2 * s + 1) * ((π + 2) ^ 3 * 5), ε]
      law fun p : (Ω × Key lam) × (_ → F2) => (P p.1.1 p.1.2, p.2)) (small : 1 / 2 ^ lam ≤ ε)
    (long : 3 * lam ≤ Fintype.card g.Lt) : Block lam D s ε :=
  let S : HDealer lam E D := { g, sh, π, Ω, f, P, code, B := _ }
  { Θ := g.Θ, Lt := g.Lt, En := Idx (Key lam × Key lam) × Fin E, U := g.U, Ω := S.Coins, Fs := g.Fs
    restr := g.restr
    basic := g.basic
    dec q y := ofBits _ id fun k => code.dec fun e => y (k, e)
    pt ω := g.own ω.X
    N ω d c b i := ω.N d c b ((i.1, i.2.1), i.2.2)
    V ω := readKeys (ω.keys ω.y₀.2)
    restr_affine := g.restr_affine
    right β := by
      obtain ⟨Ξ, _, _, N', hide⟩ := HDealer.hide_first (S := S) lin le_rfl h le_rfl small long
      have real := S.law_real (∑ j, β j) β
      rw [CharTwo.add_self_eq_zero] at real
      refine ⟨Ξ, ‹_›, ‹_›, fun ξ c i => N' ξ c ((i.1, i.2.1), i.2.2), ?_⟩
      have := (real ▸ hide).map_proj isProj_reshape'
      rw [← law_comp (law_pair_unif law_id fun _ => law_readKeys)]
      exact this
    wrong β := by
      obtain ⟨Ξ, _, _, z, N', hide⟩ := HDealer.hide_second (S := S) lin le_rfl h le_rfl
      have real := S.law_real (1 + ∑ j, β j) β
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at real
      refine ⟨Ξ, ‹_›, ‹_›, z, fun ξ c i => N' ξ c ((i.1, i.2.1), i.2.2), ?_⟩
      have := (real ▸ hide).map_proj isProj_reshape'
      rw [← law_comp (law_pair_unif law_id fun _ => law_readKeys)]
      rw [law_map, law_map] at this
      convert this using 2
      · rfl
      refine funext fun p => Prod.ext rfl (funext fun q => ?_)
      dsimp only [reshape', readKeys]
      split_ifs <;> rfl }

end Assembly

structure Gen' (lam s : ℕ) (ε : ℝ) (E : ℕ) : Prop where
  pads : ∃ (π : ℕ) (f : Key lam → V π → F2), WeakPrfs.Helped (Fin (lam ^ 4)) f (s + (2 * s + 1) * ((π + 2) ^ 3 * 5)) ε ∧
    HasEnc (fun p : (F2 × V π) × Key lam => p.1.1 + f p.2 p.1.2) E
  small : 1 / 2 ^ lam ≤ ε
  large : 24 ≤ lam
  one_le : 1 ≤ E

theorem blockStatement' : ∃ c, ∀ {lam s E : ℕ} {ε : ℝ}, Gen' lam s ε E → ∀ m ν, m = Nat.clog 2 (3 * lam) →
    1 ≤ ν → ν ≤ lam → ∀ (D : Type) [Fintype D] [Nonempty D], Fintype.card D ≤ 2 ^ (m * ν) →
      ∃ B : Block lam D s ε,
        B.Small (m * 2 ^ m * 2 ^ ((m - 1) * ν)) (2 ^ (2 * ν + 1)) (12 * lam ^ 3 * E) (2 ^ (c * m * ν) * (lam * E) ^ c) := by
  refine ⟨30, fun {lam s E ε} gen m ν hm pos le D _ _ card => ?_⟩
  have large := gen.large
  have low : 3 * lam ≤ 2 ^ m := hm ▸ Nat.le_pow_clog one_lt_two _
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2 (hm ▸ Nat.clog_pos one_lt_two (by omega))
  have high : 2 ^ (n + 1) ≤ 6 * lam := by
    have := Nat.pow_pred_clog_lt_self one_lt_two (x := 3 * lam) (by omega)
    rw [← hm, Nat.pred_succ] at this
    omega
  obtain ⟨g, hΘ, hFs, hLt, hU, hbasic⟩ := exists_grid pos D card
  obtain ⟨sh, lin⟩ := g.nonempty_sharing' D
  have hLt' : Fintype.card g.Lt ≤ 6 * lam ^ 2 := by
    rw [hLt, sq, ← mul_assoc]
    exact Nat.mul_le_mul high le
  have bits : Fintype.card (Idx (Key lam × Key lam)) = 2 * lam := by simp [card_idx, two_mul]
  obtain ⟨place⟩ : Nonempty ((g.Lt × F2) × Idx (Key lam × Key lam) ↪ Fin (lam ^ 4)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_prod, bits, ZMod.card, Fintype.card_fin]
    calc _ ≤ 6 * lam ^ 2 * 2 * (2 * lam) := by gcongr
      _ = 24 * lam ^ 3 := by ring
      _ ≤ lam * lam ^ 3 := by gcongr
      _ = lam ^ 4 := by ring
  obtain ⟨π, f, help, enc⟩ := gen.pads
  obtain ⟨Ω, _, _, P, -, sec⟩ := help.restrict place.injective
  let code := enc.nonempty_encoding.some
  have hE := gen.one_le
  have long : 3 * lam ≤ Fintype.card g.Lt := hLt ▸ low.trans (Nat.le_mul_of_pos_right _ pos)
  have one (k : ℕ) : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have key : 24 ≤ lam * E := large.trans (Nat.le_mul_of_pos_right _ hE)
  have hlam : lam ≤ lam * E := Nat.le_mul_of_pos_right _ hE
  refine ⟨block' g sh f P code lin sec gen.small long,
    hΘ.le, by rw [← hFs]; rfl, ?_, ?_, ?_, ?_, fun q => ?_⟩
  · change Fintype.card g.Lt * Fintype.card (Idx (Key lam × Key lam) × Fin E) ≤ _
    rw [Fintype.card_prod, bits, Fintype.card_fin]
    calc _ ≤ 6 * lam ^ 2 * (2 * lam * E) := by gcongr
      _ = _ := by ring
  · calc Fintype.card g.Lt ≤ 6 * lam ^ 2 * 1 * 1 := by simpa using hLt'
      _ ≤ 6 * lam ^ 2 * (2 * lam) * E := by gcongr; omega
      _ = _ := by ring
  · change 2 * (12 * lam ^ 3 * E + 1) * (Fintype.card g.U + 1) * (lam + 1) ≤ _
    have enc : 12 * lam ^ 3 * E + 1 ≤ (lam * E) ^ 4 :=
      calc _ ≤ 12 * (lam * E) ^ 2 * (lam * E) + (lam * E) ^ 3 := by
            rw [pow_succ lam, ← mul_assoc, mul_assoc _ lam]
            gcongr
            exact Nat.one_le_pow _ _ (by omega)
        _ = 13 * (lam * E) ^ 3 := by ring
        _ ≤ lam * E * (lam * E) ^ 3 := by gcongr; omega
        _ = _ := by ring
    calc _ ≤ 2 * (lam * E) ^ 4 * (2 * 2 ^ (20 * ((n + 1) * ν))) * (2 * (lam * E)) := by
          have := one (20 * ((n + 1) * ν))
          gcongr <;> omega
      _ = 2 ^ (20 * ((n + 1) * ν)) * (8 * (lam * E) ^ 5) := by ring
      _ ≤ 2 ^ (30 * ((n + 1) * ν)) * (lam * E * (lam * E) ^ 29) := by gcongr <;> omega
      _ = _ := by ring
  · exact hbasic.mono (mul_assoc 30 _ ν ▸ Nat.le_mul_of_pos_right _ (by positivity))
  · have := (isProj_ofBits (R := Key lam × Key lam) id).comp_circ (HasCirc.pi_const fun k : Idx (Key lam × Key lam) =>
      code.dec_circ.comp_proj (f := fun (y : Idx (Key lam × Key lam) × Fin E → F2) e => y (k, e))
        (by fun_prop))
    refine this.mono ?_
    calc _ = 1 * (2 * (lam * E) ^ 1) := by rw [bits]; ring
      _ ≤ 2 ^ (30 * (n + 1) * ν) * (lam * E * (lam * E) ^ 29) := by gcongr <;> first | exact one _ | omega
      _ = _ := by ring

section
open Finset
/-- The number m L of stages is positive, and that many stages reduce ρ / m to 4 m. -/
theorem clog_spec' {m ρ : ℕ} (hm : 1 ≤ m) (hρ : m ^ 2 ≤ ρ) :
    1 ≤ m * Nat.clog 2 (ρ / m ^ 2 + 1) ∧ ρ / m ≤ m * 2 ^ Nat.clog 2 (ρ / m ^ 2 + 1) := by
  have pos : 0 < ρ / m ^ 2 := Nat.div_pos hρ (by positivity)
  refine ⟨Nat.mul_pos hm (Nat.clog_pos one_lt_two (by omega)), (Nat.lt_mul_div_succ (ρ / m) hm).le.trans ?_⟩
  rw [Nat.div_div_eq_div_mul, ← sq]
  exact Nat.mul_le_mul_left m (Nat.le_pow_clog one_lt_two _)

/-- Size bounds for k + 1 stages, where m ≤ 2 l, e ≤ 2 ^ (4 l), k l ≤ δ and 2 δ ≤ ρ. -/
theorem stage_sizes' {m ν₀ k l e δ ρ : ℕ} (hm : 1 ≤ m) (h₀ : 2 * m ≤ ν₀) (hk : 1 ≤ k) (hρ : m * ν₀ = ρ)
    (hml : m ≤ 2 * l) (he : e ≤ 2 ^ (4 * l)) (hkl : k * l ≤ δ) (hδ : 2 * δ ≤ ρ) :
    e ^ (k + 1) ≤ 2 ^ (8 * δ) ∧ ∏ j ∈ range (k + 1), e * 2 ^ (2 * nu m ν₀ j + 1) ≤ (2 ^ ρ) ^ 25 ∧
      ∑ j ∈ range (k + 1), 2 ^ (m * nu m ν₀ (j + 1)) ≤ (2 ^ ρ) ^ 3 := by
  have hmk : m * k ≤ ρ := by nlinarith
  have power : e ^ (k + 1) ≤ 2 ^ (8 * δ) :=
    (pow_le_pow_mul he _).trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have sum : ∑ j ∈ range (k + 1), (2 * nu m ν₀ j + 1) ≤ 21 * ρ :=
    calc _ ≤ ∑ j ∈ range (k + 1), 3 * nu m ν₀ j := sum_le_sum fun j _ => by have := le_nu hm h₀ j; omega
      _ ≤ 3 * (m * ν₀ + 3 * m * (k + 1)) := by rw [← mul_sum]; exact Nat.mul_le_mul_left 3 (sum_nu_le hm h₀ _)
      _ ≤ _ := by nlinarith
  refine ⟨power, ?_, ?_⟩
  · rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, ← pow_mul]
    exact (mul_le_pow_add power le_rfl).trans (Nat.pow_le_pow_right two_pos (by omega))
  · have each (j) : 2 ^ (m * nu m ν₀ (j + 1)) ≤ 2 ^ ρ :=
      Nat.pow_le_pow_right two_pos (hρ ▸ Nat.mul_le_mul_left m (nu_antitone hm h₀ (j + 1).zero_le))
    refine (sum_le_card_nsmul _ _ _ fun j _ => each j).trans ?_
    rw [card_range, smul_eq_mul, ← pow_mul]
    exact (mul_le_pow_add Nat.lt_two_pow_self.le le_rfl).trans (Nat.pow_le_pow_right two_pos (by nlinarith))

/-- For encodings of e bits, take ν₀ = ρ / m and k = m clog 2 (ρ / m ^ 2 + 1). -/
theorem exists_params' {lam E h ρ m e : ℕ} (hlam : 24 ≤ lam) (hE : 1 ≤ E) (def_m : m = Nat.clog 2 (3 * lam))
    (def_e : e = 12 * lam ^ 3 * E) (dvd : m ∣ ρ) (hδ : 2 * delta lam E h ρ ≤ ρ) :
    ∃ ν₀ k, 1 ≤ m ∧ 2 * m ≤ ν₀ ∧ m * ν₀ = ρ ∧ 2 ≤ e ∧
      e ^ k * 2 ^ (m * nu m ν₀ (k + 1)) ≤ 2 ^ (12 * delta lam E h ρ) ∧
      ∏ j ∈ range (k + 1), e * 2 ^ (2 * nu m ν₀ j + 1) ≤ (2 ^ ρ) ^ 25 ∧
      ∑ j ∈ range (k + 1), 2 ^ (m * nu m ν₀ (j + 1)) ≤ (2 ^ ρ) ^ 3 := by
  have parts : m * Nat.clog 2 (ρ / m ^ 2 + 1) * Nat.clog 2 (lam * E) + m ^ 2 ≤ delta lam E h ρ :=
    def_m ▸ (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hl : lam * E ≤ 2 ^ Nat.clog 2 (lam * E) := Nat.le_pow_clog one_lt_two _
  generalize delta lam E h ρ = δ at *
  generalize Nat.clog 2 (lam * E) = l at *
  have lam_le : lam ≤ 2 ^ l := (Nat.le_mul_of_pos_right lam hE).trans hl
  have hm : 1 ≤ m := def_m ▸ Nat.clog_pos one_lt_two (by omega)
  have hml : m ≤ 2 * l := by
    rw [def_m, two_mul]
    exact Nat.clog_le_of_le_pow (mul_le_pow_add (by omega) lam_le)
  have he : e ≤ 2 ^ (4 * l) := by
    rw [show e = 12 * lam ^ 2 * (lam * E) by rw [def_e]; ring, show 4 * l = l + l * 2 + l by ring]
    exact mul_le_pow_add (mul_le_pow_add (by omega) (pow_le_pow_mul lam_le 2)) hl
  have he₂ : 2 ≤ e := by
    have : 0 < lam ^ 3 * E := by positivity
    rw [def_e, mul_assoc]
    omega
  have h₀ : 2 * m ≤ ρ / m := (Nat.le_div_iff_mul_le hm).2 (by rw [mul_assoc, ← sq]; omega)
  have hν := Nat.mul_div_cancel' dvd
  obtain ⟨hk, hL⟩ := clog_spec' hm (ρ := ρ) (by omega)
  obtain ⟨power, prod, sum⟩ := stage_sizes' hm h₀ hk hν hml he (le_of_add_le_left parts) hδ
  refine ⟨_, _, hm, h₀, hν, he₂, ?_, prod, sum⟩
  -- the number of positions of the last stage is at most 2 ^ (4 m ^ 2)
  have last := Nat.mul_le_mul_left m (nu_le hm h₀ hL (Nat.le_add_right _ 1))
  rw [mul_left_comm, ← sq] at last
  exact (mul_le_pow_add ((Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans power) le_rfl).trans
    (Nat.pow_le_pow_right two_pos (by omega))

end
theorem sq_le_two_pow_succ' (x : ℕ) : x ^ 2 ≤ 2 ^ (x + 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have := x.lt_two_pow_self
    rw [pow_succ 2] at ih ⊢
    rw [pow_succ 2]
    nlinarith

/-- What follows from the bound on the number of variables. -/
theorem step_budget' {c v lam E h ρ : ℕ} (hc : 4 ≤ c) (hv : c * v * delta lam E h ρ ≤ ρ ^ 2) (hh : 1 ≤ h)
    (hρ : 1 ≤ ρ) (hρv : ρ ≤ v) (dvd : Nat.clog 2 (3 * lam) ∣ ρ) :
    v / ρ * (c * delta lam E h ρ) ≤ ρ ∧ 2 * v ≤ 2 ^ ρ ∧ 2 ^ h ≤ 2 ^ ρ ∧ lam ≤ 2 ^ ρ := by
  have hδ : h ≤ delta lam E h ρ := (Nat.le_self_pow two_ne_zero h).trans (Nat.le_add_left _ _)
  generalize delta lam E h ρ = δ at hv hδ
  have budget : v / ρ * (c * δ) ≤ ρ := Nat.le_of_mul_le_mul_right (c := ρ) (by
    calc v / ρ * (c * δ) * ρ = c * (v / ρ * ρ) * δ := by ring
      _ ≤ c * v * δ := by gcongr; exact Nat.div_mul_le_self v ρ
      _ ≤ ρ * ρ := hv.trans_eq (sq ρ)) hρ
  refine ⟨budget, ?_, Nat.pow_le_pow_right two_pos ?_, ?_⟩
  · have : 4 * v * 1 ≤ c * v * δ := by gcongr; omega
    have := sq_le_two_pow_succ' ρ
    omega
  · exact hδ.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.div_pos hρv hρ)).trans budget))
  · have := (Nat.le_pow_clog one_lt_two (3 * lam)).trans (Nat.pow_le_pow_right two_pos (Nat.le_of_dvd hρ dvd))
    omega

end Pke.Kdm
