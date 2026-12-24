import ThreeXors.IndependentFactors.QuadraticGenerator.IdentityOfReduction
import ThreeXors.IndependentFactors.QuadraticGenerator.ViewLooksUniform
import Foundations.Math.Sizes
import Foundations.Prob.Predict

/-! # A distinguisher solves the hint problem

The proof of Theorem 21.22 (`good_setting_is_secure`). The reduction guesses the hidden bit. By Lemmas 21.24 and 21.25,
its table looks like the generator if the guess is right and like a uniform table if it is wrong. So a distinguisher
tells whether the guess was right. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

namespace Quad
variable {X V Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx] {T : Setting X V Cm Jx}
  {Z n s s' : ℕ} {ε η : ℝ}

variable (T) in
/-- The tables of the generator that the reduction draws directly: Y₀ and the cofactors. -/
private abbrev Words : Type := T.U × ∀ l, T.Ξ l

variable (T) in
/-- The distribution of Ψ on a uniform view. It is that of the generator for `b = 0` and uniform for `b = 1`. -/
private noncomputable def ideal (b : F2) : Law (Table X) :=
  law fun p : T.views × Words T => Setting.output b p.2.1 (fun l => p.2.2 l) (p.1 : T.View)

variable (T) in
/-- The number N of hybrids in Lemma 21.25. -/
private noncomputable def steps : ℕ :=
  3 * Fintype.card T.share.J + 1 + Fintype.card (Cell V Cm Jx) + Fintype.card (Cell V Cm Jx × Wire V Cm Jx)

/-- If the program is well formed and its inactive tables are uniform, then the table for the guess `b` looks like
`ideal` at the sum of `b` and the hidden bit. The uniform Y₀ and cofactors absorb the translation in Lemma 21.24. -/
private theorem indist_table (m : Print T s ε) (good : T.Good) {κ c val out} (runs : Runs T.w.item m.rank κ c val out)
    (hs : s' + len (Table X) * ((len T.View + 1) ^ 2 * 4) ≤ s) (b : F2) :
    (law fun p : (∀ i, F2 × F2 → Bl (T.w.item i)) × m.Coins × Words T =>
      m.table b p.2.2.1 (fun l => p.2.2.2 l) p.2.1 (κ, plantPair (·.1) c out fun i b => p.1 i b)) ≈[s', steps T * ε]
      ideal T (c m.v₀ + b) := by
  let z (E : ∀ i, F2 × F2 → Bl (T.w.item i)) : Input X V Cm Jx := (κ, plantPair (·.1) c out fun i b => E i b)
  -- By Lemma 21.24 the table is Ψ of the view, with Y₀ and the cofactors translated by `r` and `ζ`.
  choose r ζ eq using fun p : m.Coins × ∀ i, F2 × F2 → Bl (T.w.item i) =>
    m.identity good runs p.1 (E := plantPair (·.1) c out fun i b => p.2 i b) (fun i b => by
      unfold plantPair
      split_ifs
      exacts [runs.out_mem i, (p.2 i b).2]) fun i => ite_eq_left rfl
  let Φ (w : Words T) := Setting.output (c m.v₀ + b) w.1 fun l => w.2 l
  -- By Lemma 21.25 the view can be replaced by a uniform one.
  have near : (law fun p : (m.Coins × ∀ i, F2 × F2 → Bl (T.w.item i)) × Words T => Φ p.2 (m.view val p.1.1 (z p.1.2)))
      ≈[s', steps T * ε] ideal T (c m.v₀ + b) := by
    refine Indist.law_prod' fun w => ?_
    simpa only [steps, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, unifOn, law_map] using
      (m.indist_view good runs).map (f := Φ w) (hasCirc_of_degLE (Setting.degLE_output _ _ _)) hs
  -- The translation does not change the distribution.
  rw [← law_comp_snd fun p => law_add_right (r p, ζ p)] at near
  rw [law_left_comm, ← law_equiv (Equiv.prodAssoc ..)]
  simp only [Φ, ← eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, z] at near
  simpa only [Equiv.prodAssoc_apply] using near

/-- If the hint problem is hard, then the two ideal distributions are indistinguishable: a distinguisher would test a
guess for the hidden bit. -/
private theorem indist_ideal {R P : Type} [Bits R] [Bits P] [Finite P] [Nonempty P] {φ : R × (V → F2) → V → P}
    (m : Print T s ε) (good : T.Good) (carried : Carried φ T.w.item m.rank Z s ε) (hard : ¬Solved φ m.v₀ s η)
    (view : len (Table X) * ((len T.View + 1) ^ 2 * 4) ≤ n)
    (input : len (Table X) * (len (Input X V Cm Jx) + 1) + Z + 1 ≤ n) (hs : s' + n ≤ s) :
    ideal T 0 ≈[s', 2 * (η + (ε + steps T * ε))] ideal T 1 := by
  intro test circ
  obtain ⟨Ω, _, _, make, small, h⟩ := carried
  -- The bit `ς` says which answer of the distinguisher speaks for a right guess.
  obtain ⟨ς, predict⟩ := exists_predict (Ω := (Ω × (V → F2 → P)) × m.Coins × Words T) fun b => (ideal T b).map test
  let y (b : F2) (k : m.Coins × Words T) := m.table b k.2.1 (fun l => k.2.2 l) k.1
  have affine (b k) : HasCirc (y b k) _ := (m.isAffine_table b k.2.1 (fun l => k.2.2 l) k.1).hasCirc
  -- The solver makes a guess `b`, runs the distinguisher on its table, and keeps or flips the guess.
  refine not_lt.1 fun gap => hard ⟨F2 × Ω × m.Coins × Words T, inferInstance, inferInstance,
    fun (b, ω, k) u => test (y b k (make ω u)) + (b + ς), fun (b, ω, k) => ?_, fun ρ c => ?_⟩
  · exact ((circ.comp ((affine b k).comp (small ω))).op (· + ·) ((IsProj.const _).hasCirc (s := 0))).mono (by omega)
  obtain ⟨Ξ, _, _, κ, val, live, runs, close⟩ := h ρ c
  -- Make the inactive selection tables uniform and fix the program. The table then looks like an ideal one.
  have near (b : F2) : (law fun p : (Ω × (V → F2 → P)) × m.Coins × Words T =>
      y b p.2 (make p.1.1 (ρ, plant₂ (φ (ρ, c)) c p.1.2))) ≈[s', ε + steps T * ε] ideal T (c m.v₀ + b) := by
    have pass := Indist.law_prod' (s := s')
      (X := fun p : (Ω × (V → F2 → P)) × m.Coins × Words T => y b p.2 (make p.1.1 (ρ, plant₂ (φ (ρ, c)) c p.1.2)))
      (Y := fun p : (Ξ × ∀ i, F2 × F2 → Bl (T.w.item i)) × m.Coins × Words T =>
        y b p.2 (κ p.1.1, plantPair (·.1) c (live p.1.1) fun i b => p.1.2 i b))
      fun k => close.map (affine b k) (by omega)
    refine pass.trans ?_
    rw [← law_equiv (Equiv.prodAssoc ..).symm, law_prod, ← (unif Ξ).bind_const (ideal ..)]
    exact Indist.bind _ fun ξ => indist_table m good (runs ξ) (by omega) b
  -- So a large advantage of the distinguisher would solve the hint problem.
  have found := predict (c m.v₀) _ _ fun b => (near b).map (s' := 0) circ (Nat.zero_add s').le
  let e : (F2 × Ω × m.Coins × Words T) × (V → F2 → P) ≃ F2 × (Ω × (V → F2 → P)) × m.Coins × Words T :=
    ⟨fun ((b, ω, k), u) => (b, (ω, u), k), fun (b, (ω, u), k) => ((b, ω, k), u), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective e.bijective, abs_sub_comm] at found
  exact le_trans (by simp only [Law.pr_map]; linarith) found

end Quad

open Quad in
/-- Theorem 21.22. The two ideal distributions are those of the generator and of a uniform table, and all sizes and
losses of the reduction are at most Z²⁰. -/
theorem good_setting_is_secure : GoodSettingIsSecure := by
  refine ⟨20, fun {X V Cm Jx R P} _ _ _ _ _ _ _ _ _ _ T φ v₀ Z s s' ε good ⟨ν⟩ ⟨μ⟩ ⟨χ⟩ ⟨σ⟩ carries hard size hs => ?_⟩
  obtain ⟨rank, carried⟩ := carried_of_carriesAll carries T.w.item
  have : Nonempty V := ⟨v₀⟩
  -- All index sets have at most `Z` elements.
  have debts : Fintype.card (Cell V Cm Jx × Wire V Cm Jx) ≤ Fintype.card (Cell V Cm Jx × Wire V Cm Jx × Cm) :=
    Fintype.card_le_of_surjective (fun d => (d.1, d.2.1)) fun d => ⟨(d.1, d.2, Classical.arbitrary Cm), rfl⟩
  have cells : Fintype.card (Cell V Cm Jx) ≤ Fintype.card (Cell V Cm Jx × Wire V Cm Jx) :=
    Fintype.card_le_of_surjective _ Prod.fst_surjective
  have wires : Fintype.card (Wire V Cm Jx) ≤ Fintype.card (Cell V Cm Jx × Wire V Cm Jx) :=
    Fintype.card_le_of_surjective _ Prod.snd_surjective
  have letters : Fintype.card T.share.L ≤ Fintype.card T.Letter :=
    Fintype.card_le_of_injective (fun l => .inr (.inr (.inl l))) fun _ _ h => by simpa using h
  have points : len (Table X) = 2 ^ Fintype.card X := by simp [len_fun]
  rw [Setting.count, ← points] at size
  have two : 2 ≤ Z := by omega
  have table : len (Table X) ≤ Z := by omega
  have parts : Fintype.card T.share.L + Fintype.card (Σ o, T.copy.Post o) + (Fintype.card (Cell V Cm Jx) +
      Fintype.card (Σ κ, T.opening.Post κ) + Fintype.card (Σ d, T.norm.Post d)) ≤ Z := by omega
  -- So the view and the input of the reduction have polynomial length.
  have view : len T.View ≤ Z ^ 2 := by
    have posts {I : Type} [Fintype I] (b : Board X I) (o) :
        len (b.Post o → Table X) = Fintype.card (b.Post o) * len (Table X) := len_fun
    simp only [len_prod, len_fun (ι := T.share.L), len_pi (α := fun o => Board.Post _ o → Table X),
      len_pi (ι := Cell V Cm Jx), posts, Finset.sum_add_distrib, ← Finset.sum_mul, ← Fintype.card_sigma,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.add_mul, sq]
    exact Nat.mul_le_mul parts table
  have input : len (Input X V Cm Jx) ≤ Z ^ 6 := by
    have gates : Fintype.card (Gate V Cm Jx) ≤ Z := (Fintype.card_le_of_embedding .inr).trans (wires.trans (by omega))
    have items : Fintype.card (Quad.Item V Cm) ≤ Z :=
      (Fintype.card_le_of_embedding (.trans .inl .some)).trans (cells.trans (by omega))
    have form : len (Form X (Wire V Cm Jx)) ≤ Z ^ 2 := by
      have : Fintype.card (Option (Wire V Cm Jx)) ≤ Z := by rw [Fintype.card_option]; omega
      rw [len_fun]
      monomial_bound two
    simp only [len_prod, len_fun (ι := Gate V Cm Jx), len_fun (ι := Quad.Item V Cm), len_fun (ι := Fin 2),
      len_fun (ι := F2 × F2), Fintype.card_fin, Fintype.card_prod F2, ZMod.card]
    monomial_bound two
  -- The generator and a uniform table are the two ideal distributions.
  have near := indist_ideal ⟨ν, μ, σ, χ, rank, v₀, Classical.arbitrary Cm⟩ good carried hard (n := Z ^ 20)
    (by monomial_bound two) (by monomial_bound two) hs
  rw [ideal, ideal, Setting.law_output_zero, Setting.law_output_one] at near
  refine near.mono le_rfl ?_
  -- It remains to bound the number of hybrids.
  have loss : 4 + 2 * steps T ≤ Z ^ 20 := by
    have : steps T ≤ 5 * Z := by unfold steps; omega
    monomial_bound two
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 loss) (ν.hides none).nonneg
  push_cast at this
  linarith

end Pke.IndependentFactors
