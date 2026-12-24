import BlockCiphers.SumsOfProducts.NormalForm.NormalFormTheorem
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.AllLevelsOfMerging
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.BitsAndFieldElements
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.ChoiceOfMergingParameters
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.NumberOfLevels
import Foundations.PolyTime.Circuit.Advice

/-! A function of class W on `n` bits and polynomially many further bits has a number-on-the-forehead form for
polylogarithmically many players with disjoint blocks, with `2^(n^(1-Ω(1)))` terms and circuits of size `2^(3n)`
(`foreheadStatement`). Each product in its normal form (`nfStatement`) is treated as a product of units and merged.
-/

open scoped Classical

section
noncomputable section

namespace Pke.Keys.Forehead

/-- The number-on-the-forehead form for a polylogarithmic number of players. -/
def ForeheadStatement : Prop :=
  ∀ r A : ℕ, ∃ a c n₀ : ℕ, 0 < a ∧ 0 < c ∧ ∀ n ≥ n₀, ∀ (X : Type) [Fintype X], Fintype.card X = n →
    ∀ (P : Type) [Fintype P], Nat.clog 2 n ^ a ≤ Fintype.card P →
      ∀ B : P → Finset X, Pairwise (Function.onFun Disjoint B) → ∀ Λ : ℕ, n ^ (c - 1) ≤ Λ ^ c →
        ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ n ^ A → ∀ f : (X → F2) × (Y → F2) → F2,
          InW f r (n ^ A) (Nat.nthRoot 10 n) → HasForm (fun y x => f (x, y)) B (Fin Λ → F2) (2 ^ (3 * n))

end Pke.Keys.Forehead
end
end

section
noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise
open Filter

theorem exists_groups_scale : ∀ᶠ ℓ : ℕ in atTop, ∀ m h V : ℕ, 2 ≤ m → m ≤ 2 ^ ℓ → m ^ h ≤ 2 ^ ℓ → 1 ≤ V →
    (ℓ ^ 11) ^ h * V ≤ 2 ^ ℓ → ∀ (K Y Ω P : Type) [Field K] [Fintype K] [CharP K 2] [Fintype P],
      Fintype.card K = 2 ^ (12 * ℓ) → 2 + h * (m * ℓ ^ 4) ≤ Fintype.card P →
        ∀ (μ : Gauge K Y (Ω → K)) (C : P → Subalgebra K (Ω → K)), ∃ G : (Fin h → Fin m) → Finset P,
          Red (∏ σ, unit μ C Set.univ (G σ) V) (∏ v, μ.atom (C v).toSubmodule)
            (2 * m ^ h * ℓ ^ 10 + m * ℓ ^ (11 * h + 7) * V) (4 ^ ℓ) := by
  filter_upwards [params_valid, params_cost] with ℓ valid cost m h V hm hm' hh hV hV' K Y Ω P _ _ _ _ hK hP μ C
  classical
  obtain ⟨hg, hc, hσ⟩ := cost m h V hm hm' hh
  obtain ⟨G, -, red⟩ := exists_groups μ (valid m hm hm') hK C h hg hh hV hV' Finset.univ hP
  rw [Finset.coe_univ] at red
  exact ⟨G, red.mono hc hσ⟩

end Pke.Keys.Forehead
end
end

section
noncomputable section

namespace Pke.NormalForm

open Pke.Unif

theorem nfStatement : NfStatement := by
  intro r A
  obtain ⟨c, t₀, hc, h⟩ := UNormalForm.uNfStatement.{0} r A
  refine ⟨c, t₀, hc, fun t ht X _ lower upper => ?_⟩
  let _ := Coded.ofFinite X
  obtain ⟨s, -, hs, d, -, hd⟩ := h (fun _ : Unit => .nil) (fun _ => t) (fun _ => X) (.const _) (.const _) (.const _)
    fun _ => ⟨ht, lower, upper⟩
  refine ⟨s (), hs (), d (), fun Y _ hY f hf => ?_⟩
  let _ := Coded.ofFinite Y
  obtain ⟨e, he⟩ := exists_uW (f := fun _ : Unit => f) fun _ => hf
  obtain ⟨χ, hχ, eq⟩ := hd e id (.const _) (fun _ => Y) (fun _ => hY) _ he
  exact ⟨χ (), fun ν j => hχ.hasProg ⟨(), ν, j⟩, eq ()⟩

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.Keys.Forehead

open Filter
open scoped Pointwise

/-- An identity for units indexed by `J` is applied to a product of at most `|J|` tables on linear windows. -/
theorem hasForm_prod_window {lam : ℕ} (K : BinField lam) {X Y P J : Type} [Fintype X] [DecidableEq X] [Bits Y]
    [Fintype P] [Nonempty P] [Fintype J] {B : P → Finset X} (hB : Pairwise (Function.onFun Disjoint B))
    {G : J → Finset P} {t s V c σ : ℕ} (ht : t ≤ Fintype.card J) (hs : s ≤ V)
    (red : Red (∏ j, unit (circGauge K Y (X → F2)) (fun v => blind K (B v)) Set.univ (G j) V)
      (∏ v, (circGauge K Y (X → F2)).atom (blind K (B v)).toSubmodule) c σ)
    (U : Fin t → (X → F2) →ₗ[F2] (Fin s → F2)) {χ : Fin t → (Fin s → F2) × Y → F2}
    (hχ : ∀ j, HasCirc (fun y x => χ j (U j x, y)) (opSize lam (Fintype.card (X → F2)))) :
    HasForm (fun y x => ∏ j, χ j (U j x, y)) B (Fin (c + lam * Fintype.card P) → F2)
      ((Fintype.card J + σ + 1) * opSize lam (Fintype.card (X → F2))) := by
  obtain ⟨e⟩ : Nonempty (Fin t ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa using ht)
  -- each of the other units is one
  let U' := Function.extend e U 0
  let χ' := Function.extend e χ 1
  have hχ' (j : J) : HasCirc (fun y x => χ' j (U' j x, y)) (opSize lam (Fintype.card (X → F2))) := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa only [U', χ', e.injective.extend_apply] using hχ i
    · simp only [χ', Function.extend_apply' _ _ _ hj]
      exact (IsProj.const 1).hasCirc
  have eq (x y) : ∏ j, χ j (U j x, y) = ∏ j, χ' j (U' j x, y) :=
    Finset.prod_of_injOn e e.injective.injOn (by simp)
      (fun j _ hj => by simp only [χ', Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ⟨i, by simp, hi⟩, Pi.one_apply])
      fun i _ => by simp only [U', χ', e.injective.extend_apply]
  refine hasForm_of_red K red ?_
  convert Set.finsetProd_mem_finsetProd _ _ _ fun j _ => window_mem_unit K hB hs (U' j) (hχ' j) (G j) using 1
  refine Prod.ext ?_ ?_
  · funext y x
    simp [Prod.fst_prod, eq]
  · simp [Prod.snd_prod, ← ofAdd_nsmul]

theorem foreheadStatement : ForeheadStatement := by
  intro r A
  obtain ⟨e, t₀, he, nf⟩ := NormalForm.nfStatement r (11 * (A + 1))
  have large : Tendsto (Nat.clog 2) atTop atTop := tendsto_atTop_atTop.2 fun b =>
    ⟨2 ^ b, fun n hn => (Nat.clog_pow 2 b one_lt_two).ge.trans (Nat.clog_mono_right 2 hn)⟩
  have scale : ∀ᶠ n : ℕ in atTop, n ≤ Nat.nthRoot 10 n ^ 11 := by growth
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| (large.eventually exists_groups_scale).and <| (exists_height he).and <|
    (size_le A).and <| scale.and <| (eventually_ge_atTop (t₀ ^ 10)).and (eventually_ge_atTop 2)
  refine ⟨22 * e + 6, 21 * e, n₀, by omega, by omega, fun n hn X _ hX P _ hP B hB Λ hΛ Y _ hY f hf => ?_⟩
  classical
  obtain ⟨merge, ⟨hm, hm', h, ht, hh, players, count⟩, ⟨table, size⟩, scale, hn₀, hn₂⟩ := hn₀ n hn
  set t := Nat.nthRoot 10 n
  set ℓ := Nat.clog 2 n
  have hℓ : 0 < ℓ := Nat.clog_pos one_lt_two hn₂
  have htn : t ≤ n := (Nat.le_self_pow (by decide) t).trans (Nat.pow_nthRoot_le (.inl (by decide)))
  have hnt : n ^ (A + 1) ≤ t ^ (11 * (A + 1)) := (Nat.pow_le_pow_left scale _).trans_eq (pow_mul ..).symm
  have hA : n ^ A ≤ t ^ (11 * (A + 1)) := (Nat.pow_le_pow_right (by omega) A.le_succ).trans hnt
  obtain ⟨s, hs, d, hd⟩ := nf t ((Nat.le_nthRoot_iff (by decide)).2 hn₀) X (hX ▸ htn)
    (hX ▸ (Nat.le_self_pow A.succ_ne_zero n).trans hnt)
  obtain ⟨χ, hχ, eq⟩ := hd Y (hY.trans hA) f (hf.mono le_rfl hA le_rfl)
  rw [hX] at hs
  obtain ⟨hV, count⟩ := count s hs
  -- we use just `ℓ ^ a` of the players
  obtain ⟨u⟩ : Nonempty (Fin (ℓ ^ (22 * e + 6)) ↪ P) := Function.Embedding.nonempty_of_card_le (by simpa using hP)
  have : Nonempty (Fin (ℓ ^ (22 * e + 6))) := ⟨⟨0, Nat.pow_pos hℓ⟩⟩
  obtain ⟨K⟩ := exists_binField (h := 12 * ℓ) (by omega)
  obtain ⟨G, red⟩ := merge _ h _ hm hm' hh (le_max_right s 1) hV K (Y → F2) (X → F2) _ K.card (by simpa using players)
    (circGauge K _ _) fun v => blind K (B (u v))
  have points : Fintype.card (X → F2) = 2 ^ n := by simp [hX]
  have form (ν) := hasForm_prod_window K (hB.comp_of_injective u.injective) (by simpa using ht) (le_max_left s 1) red
    d.window (χ := χ ν) fun j => by
      refine (HasCirc.pi_const fun x => ((hχ ν j).comp_affine (f := fun y => (d.window j x, y))
        (by fun_prop)).hasCirc).mono ?_
      rw [points]
      refine le_trans ?_ table
      simp only [len_fun, len_F2, mul_one]
      gcongr
      omega
  refine HasForm.extend u (((HasForm.sum form).pad ?_).mono ?_ |>.congr ?_)
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add 2]
    exact Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_iff_left (n := 21 * e) (by omega)).1 (count.trans hΛ))
  · refine le_trans ?_ size
    simp only [points, opSize, Fintype.card_fun, Fintype.card_fin]
    gcongr
  · exact funext₂ fun y x => by simp [eq]

end Pke.Keys.Forehead
