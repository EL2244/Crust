import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.IngredientsOfMasks
import ThreeXors.Pads.TwoPartDecomposition.LinearMapsForMasks

/-! # Decoding across sample sets

The map of Lemma 17.10 applies one short exposing map to many sample sets (`onTiles`). Each of them shows the referee a
linear form in `t` times a monomial in `u`, up to an error of lower degree. These forms make up an error-correcting
code, and decoding it cancels every term with few errors (`decode`). -/

noncomputable section
namespace Pke.LookupMatrices
open Finset Pke.NormalForm Classical

/-- A preimage under `e`, if there is one. -/
def inv {I M : Type} (e : I → M) (m : M) : Option I := if h : ∃ i, e i = m then some h.choose else none

theorem inv_iff {I M : Type} {e : I → M} (he : Function.Injective e) {m : M} {i : I} : inv e m = some i ↔ e i = m := by
  unfold inv
  split_ifs with h
  · exact ⟨fun q => Option.some.inj q ▸ h.choose_spec, fun q => congrArg some (he (h.choose_spec.trans q.symm))⟩
  · exact ⟨nofun, fun q => absurd ⟨i, q⟩ h⟩

/-- The positions that a sample set contains. -/
def imO {P J : Type} [Fintype J] (o : P → Option J) : Finset J := univ.filter fun j => ∃ p, o p = some j

/-- A monomial inside a sample set is a monomial, of the same degree, in the string read at that sample set. -/
theorem lift {P J : Type} [Fintype J] (o : P → Option J) (U : Finset J) (h : U ⊆ imO o) :
    ∃ Q : Finset P, #Q = #U ∧ ∀ u, monom Q (pull o u) = monom U u := by
  choose pos hpos using fun j : U => (mem_filter.1 (h j.2)).2
  have inj : Function.Injective pos := fun a b q => Subtype.ext (Option.some.inj ((hpos a).symm.trans (q ▸ hpos b)))
  refine ⟨U.attach.map ⟨pos, inj⟩, by rw [card_map, card_attach], fun u => ?_⟩
  unfold monom
  rw [prod_map, ← prod_attach U u]
  exact prod_congr rfl fun j _ => by rw [pull_apply]; show (o (pos j)).elim 0 u = _; rw [hpos]; rfl

end Pke.LookupMatrices
end

noncomputable section
namespace Pke.Halving.Long
open Finset Pke.NormalForm Pke.LookupMatrices Classical

/-- The decoding in the proof of Lemma 17.10. The monomial in `u` has pieces `Q k` of degree `γ`, each in a sample set
`tile k`. On the kernel of the parity check `H`, the forms `c k` are a code of distance above `2 e` for the bits of `t`
in `T`. Then the product of the two monomials is visible up to terms that have lost `e + 1` in degree, with coefficients
of degree `ρ` in `t` that test the value of `H`. -/
theorem decode {I J L P P' L₀ N κ : Type} [Fintype I] [Fintype J] [Fintype P] [Fintype P'] [Fintype κ] {γ r e ρ s : ℕ}
    {B₀ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L₀ → F2)} (mask : IsMask γ B₀) (hγ : 1 ≤ γ) (oI : N → P → Option I)
    (oJ : N → P' → Option J) (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)) (f : N → L₀ → L)
    (hB : ∀ t u i l, B t u (f i l) = B₀ (pull (oI i) t) (pull (oJ i) u) l) (T : Finset I) (S : Finset J)
    (H : (I → F2) →ₗ[F2] (Fin ρ → F2)) (tile : κ → N) (Q : κ → Finset P') (hQ : ∀ k, #(Q k) = γ) (R : (J → F2) → F2)
    (hR : DegLE R r) (hS : ∀ u, monom S u = (∏ k, monom (Q k) (pull (oJ (tile k)) u)) * R u)
    (hr : r + Fintype.card κ * γ ≤ s) (c : κ → P → F2)
    (code : ∀ t, H (res T t) = 0 → res T t ≠ 0 →
      2 * e < #(univ.filter fun k => ¬∑ p, c k p * pull (oI (tile k)) (res T t) p = 0)) :
    ∃ V : Finset I → (J → F2) → (L → F2) → F2, (∀ E, ρ < #E → V E = 0) ∧
      ∀ t w, DegLE (fun u => (∑ E, monom E t * V E u (w + B t u)) + monom T t * monom S u) (s - (e + 1)) := by
  -- The codeword y t consists of linear forms in the bits of T, each inside one sample set.
  let ℓ (k : κ) : (P → F2) →ₗ[F2] F2 := dotForm fun p => if ∃ i ∈ T, oI (tile k) p = some i then c k p else 0
  let y (t : I → F2) (k : κ) : F2 := ∑ p, c k p * pull (oI (tile k)) (res T t) p
  have hℓ (k t) : ℓ k (pull (oI (tile k)) t) = y t k := sum_congr rfl fun p _ => by
    rw [pull_apply, pull_apply]
    cases h : oI (tile k) p with
    | none => simp
    | some i =>
      rw [Option.elim_some, Option.elim_some, res_apply]
      beta_reduce
      by_cases hi : i ∈ T
      · rw [ite_eq_left hi, ite_eq_left (show ∃ i ∈ T, oI (tile k) p = some i from ⟨i, hi, h⟩)]
      · rw [ite_eq_right hi,
          ite_eq_right (show ¬∃ i ∈ T, oI (tile k) p = some i from
            fun ⟨i', a, b⟩ => hi (Option.some.inj (b.symm.trans h) ▸ a)), zero_mul, mul_zero]
  have yadd (t t' k) : y (t + t') k = y t k + y t' k := by
    simp only [y, map_add, Pi.add_apply, mul_add, sum_add_distrib]
  -- Given the parity check, a word within distance e of a codeword determines the monomial in t. This is the decoder Φ.
  have uniq (t t' : I → F2) (z : κ → F2) (hH : H (res T t) = H (res T t')) (a : #(univ.filter fun k => y t k ≠ z k) ≤ e)
      (b : #(univ.filter fun k => y t' k ≠ z k) ≤ e) : monom T t = monom T t' := by
    by_cases h0 : res T (t + t') = 0
    · refine prod_congr rfl fun i hi => ?_
      have := congrFun h0 i
      rw [res_apply, ite_eq_left hi, Pi.add_apply, Pi.zero_apply] at this
      revert this; generalize t i = a; generalize t' i = b; revert a b; decide
    · have hz : H (res T (t + t')) = 0 := by
        rw [map_add, map_add, hH]; funext j; exact CharTwo.add_self_eq_zero _
      have big := code _ hz h0
      have sub : (univ.filter fun k => ¬y (t + t') k = 0) ⊆
          (univ.filter fun k => y t k ≠ z k) ∪ univ.filter fun k => y t' k ≠ z k := fun k hk => by
        have n := (mem_filter.1 hk).2
        rw [yadd] at n
        by_contra no
        rw [mem_union, mem_filter, mem_filter] at no
        have a1 : y t k = z k := by_contra fun x => no (.inl ⟨mem_univ _, x⟩)
        have a2 : y t' k = z k := by_contra fun x => no (.inr ⟨mem_univ _, x⟩)
        exact n (by rw [a1, a2]; exact CharTwo.add_self_eq_zero _)
      have := (card_le_card sub).trans (card_union_le _ _)
      have big' : 2 * e < #(univ.filter fun k => ¬y (t + t') k = 0) := big
      omega
  let Φ (h : Fin ρ → F2) (z : κ → F2) : F2 :=
    if ex : ∃ t, H (res T t) = h ∧ #(univ.filter fun k => y t k ≠ z k) ≤ e then monom T ex.choose else 0
  have hΦ (t : I → F2) (z : κ → F2) (a : #(univ.filter fun k => y t k ≠ z k) ≤ e) : Φ (H (res T t)) z = monom T t := by
    have ex : ∃ t', H (res T t') = H (res T t) ∧ #(univ.filter fun k => y t' k ≠ z k) ≤ e := ⟨t, rfl, a⟩
    simp only [Φ, dite_eq_left ex]
    exact uniq _ _ z ex.choose_spec.1 ex.choose_spec.2 a
  -- The referee decodes the values V that the short maps expose, once for each value h of the parity check. The
  -- coefficients of low degree in t select the right h.
  choose co co0 coe using fun h => exists_coeff_of_linear_equations (H ∘ₗ res T) h
  choose V hV using fun k => mask (ℓ k) (Q k) (hQ k).ge
  let α (u : J → F2) (k : κ) : F2 := monom (Q k) (pull (oJ (tile k)) u)
  let G (h : Fin ρ → F2) (u : J → F2) (ζ : L → F2) : F2 :=
    (∑ z, Φ h z * ∏ k, (V k (pull (oJ (tile k)) u) (fun l => ζ (f (tile k) l)) + α u k * (z k + 1))) * R u
  refine ⟨fun E u ζ => ∑ h, co h E * G h u ζ, fun E hE => funext fun u => funext fun ζ => sum_eq_zero fun h _ => by
    rw [co0 h E hE, zero_mul], fun t w => ?_⟩
  obtain ⟨ψ, hψ⟩ := decoder_identity (Φ (H (res T t))) (y t) (monom T t) (hΦ t)
  -- The error v k in an exposed value has a degree below γ.
  let v (k : κ) (u : J → F2) : F2 := V k (pull (oJ (tile k)) u) (fun l => (w + B t u) (f (tile k) l)) + y t k * α u k
  have pd (k : κ) {g : (P' → F2) → F2} {d : ℕ} (hg : DegLE g d) :
      DegLE (fun u : J → F2 => g (pull (oJ (tile k)) u)) d := by
    simpa using hg.comp (e := 1) fun j => degLE_pi.1 (degLE_linearMap (pull (oJ (tile k)))) j.1
  have hv (k) : DegLE (v k) (γ - 1) := by
    refine (pd k (hQ k ▸ hV k (pull (oI (tile k)) t) fun l => w (f (tile k) l))).congr fun u => ?_
    simp only [v, α, hℓ]
    congr 2
    exact funext fun l => by rw [Pi.add_apply, Pi.add_apply, hB]
  have hVv (k u) : V k (pull (oJ (tile k)) u) (fun l => (w + B t u) (f (tile k) l)) = α u k * y t k + v k u := by
    simp only [v]
    rw [mul_comm, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  -- By the decoder identity, only terms with more than e errors remain.
  have heq (u) : (∑ E, monom E t * ∑ h, co h E * G h u (w + B t u)) + monom T t * monom S u =
      ∑ A ∈ univ.filter fun A : Finset κ => e < #A, ψ A * ((∏ k ∈ A, v k u) * (∏ k ∈ Aᶜ, α u k) * R u) := by
    have e1 : (∑ E, monom E t * ∑ h, co h E * G h u (w + B t u)) = G (H (res T t)) u (w + B t u) := by
      simp only [mul_sum]
      rw [sum_comm]
      have : ∀ h, ∑ E, monom E t * (co h E * G h u (w + B t u)) =
          (if H (res T t) = h then 1 else 0) * G h u (w + B t u) := fun h => by
        rw [show (if H (res T t) = h then (1 : F2) else 0) = _ from coe h t, sum_mul]
        exact sum_congr rfl fun E _ => by ring
      rw [sum_congr rfl fun h _ => this h, sum_eq_single (H (res T t)) (fun h _ n => by rw [ite_eq_right n.symm, zero_mul])
        (fun h => absurd (mem_univ _) h), ite_eq_left rfl, one_mul]
    rw [e1, hS]
    simp only [G, hVv]
    rw [hψ (α u) fun k => v k u, add_mul, sum_mul, add_right_comm, mul_comm (monom T t), mul_right_comm,
      CharTwo.add_self_eq_zero, zero_add]
    exact sum_congr rfl fun A _ => by ring
  -- Each error lowers the degree by one.
  refine (DegLE.sum _ fun A hA => ?_).congr heq
  have hdeg := (DegLE.const (d := 0) (ψ A)).mul (((DegLE.prod A fun k _ => hv k).mul
    (DegLE.prod Aᶜ (d := fun _ => γ) fun k _ => pd k (degLE_monom (hQ k).le))).mul hR)
  refine hdeg.mono ?_
  have hc := card_add_card_compl A
  have hA' := (mem_filter.1 hA).2
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' hγ
  simp only [sum_const, smul_eq_mul, Nat.add_sub_cancel, zero_add]
  rw [← hc, add_mul, mul_add (#A), mul_one] at hr
  omega

/-- Applies the short map `B₀` to the two strings read at each pair of sample sets `oI i`, `oJ i`, and arranges the
outputs according to `o`. -/
def onTiles {I J L P P' L₀ N : Type} (B₀ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L₀ → F2)) (oI : N → P → Option I)
    (oJ : N → P' → Option J) (o : L → Option (N × L₀)) : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2) where
  toFun t :=
    { toFun := fun u => pull o fun q => B₀ (pull (oI q.1) t) (pull (oJ q.1) u) q.2
      map_add' := fun u u' => by rw [← map_add]; exact congrArg _ (funext fun q => by simp only [map_add, Pi.add_apply])
      map_smul' := fun a u => by
        rw [RingHom.id_apply, ← map_smul]; exact congrArg _ (funext fun q => by simp only [map_smul, Pi.smul_apply]) }
  map_add' t t' := LinearMap.ext fun u => by
    show pull o _ = pull o _ + pull o _
    rw [← map_add]; exact congrArg _ (funext fun q => by simp only [map_add, LinearMap.add_apply, Pi.add_apply])
  map_smul' a t := LinearMap.ext fun u => by
    show pull o _ = a • pull o _
    rw [← map_smul]; exact congrArg _ (funext fun q => by simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply])

/-- Lemma 17.9 for any set `J` of at most `card P * W` positions. -/
theorem exists_sample_sets (Ti : Halving.SampleSetsExist) (P J : Type) [Fintype P] [Fintype J] {l W : ℕ} (hl : 128 ≤ l)
    (hP : 4 ^ l ≤ Fintype.card P) (hW : 8 ≤ W) (hJ : Fintype.card J ≤ Fintype.card P * W) :
    ∃ o : Fin (128 * l * W) → P → Option J, ∀ Z : Finset J,
      Fintype.card P * W ≤ 2 ^ (l + 1) * #Z →
      8 * #(univ.filter fun i => #(imO (o i) ∩ Z) * (32 * W) < #Z) ≤ 128 * l * W := by
  obtain ⟨ω, h⟩ := Ti P l W hl hP hW
  obtain ⟨e⟩ : Nonempty (J ↪ P × Fin W) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hJ)
  refine ⟨fun i p => inv e (p, ω i p), fun Z hZ => ?_⟩
  have a := h (Z.map e) (by rwa [card_map])
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩)) a
  rw [card_map]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (mem_filter.1 hi).2
  refine le_trans (card_le_card_of_injOn (fun p => (p, ω i p)) (fun p hp => ?_) fun p _ p' _ q => congrArg Prod.fst q)
    (card_map e).le
  obtain ⟨j, hj, q⟩ := mem_map.1 (mem_filter.1 (mem_coe.1 hp)).2
  exact mem_coe.2
    (mem_map.2 ⟨j, mem_inter.2 ⟨(@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, p, (inv_iff e.injective).2 q⟩, hj⟩, q⟩)

/-- The choice of the number `a` of pieces for each of `N` sample sets: together they take between a quarter and a half
of a monomial of degree `s`. -/
theorem nums {s N γ a : ℕ} (p : 0 < 2 * N * γ) (ha : a = s / (2 * N * γ)) (one : 2 * N * γ ≤ s) :
    2 * (N * (a * γ)) ≤ s ∧ s ≤ 4 * (γ * (N * a)) := by
  have a1 : a * (2 * N * γ) ≤ s := ha ▸ Nat.div_mul_le_self _ _
  have a0 : 1 ≤ a := ha ▸ (Nat.le_div_iff_mul_le p).2 (by omega)
  have a2 : s < 2 * N * γ * (a + 1) := ha ▸ Nat.lt_mul_div_succ _ p
  refine ⟨(le_of_eq (by ring)).trans a1, ?_⟩
  calc _ ≤ 2 * N * γ * (2 * a) := a2.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end Pke.Halving.Long
