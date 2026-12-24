import MinRankToLPN.Garbling.Gate
import MinRankToLPN.Garbling.Wires

/-!
# One noise term for a layer (Section 12.3, and Step 4 of Section 12.4)

If the wires of low degree are uniform, one block of pads makes the next layer of wires uniform, at the price of `H` more products in
the noise. The degree doubles in `g + 1` layers, so a huge degree takes few layers.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Finset Wires Gate

/-- What some layers contribute: additional public vectors, a polynomial, and the noise that they leave on each input. -/
structure Layers (V ι : Type) (M : ℕ) where
  extra : ι → V
  sum : Str M → V
  noise : Str M → V

variable (K : Type) [Field K] [Finite K] [Algebra F2 K] (D m M : ℕ) (𝒟 : Tests) (ε : ℝ)

/-- There are `n` layers, with `k` public vectors and the noise rate `η` each, that spread uniformity from the degree `low` to the degree
`high`. -/
def HasLayers (k : ℕ) (η : ℝ) (n low high : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (μ : Law (Layers (Word K D m) ι M)), Fintype.card ι ≤ n * k ∧
    (∀ G ∈ μ.support, DegLE G.sum high ∧ ∀ x, G.sum x + G.noise x ∈ Submodule.span K (Set.range G.extra)) ∧
    (∀ x ω, (μ.pr fun G => G.noise x ω ≠ 0) ≤ n * η) ∧
    ∀ x, 𝒟.Near (n * ε) (μ.bind fun G => (randomPoly M _ low).map fun U => (G.noise x, G.extra, G.sum + U))
      (μ.bind fun G => (unif _).bind fun θ => (randomPoly M _ high).map fun U => (G.noise x, θ, U))

variable {K D m M 𝒟 ε} {k n n' low mid high g H J : ℕ} {η : ℝ}

theorem HasLayers.zero : HasLayers K D m M 𝒟 ε k η 0 low low :=
  ⟨Fin 0, inferInstance, law fun θ => ⟨θ, 0, 0⟩, by simp, fun G hG => by
    obtain ⟨θ, rfl⟩ := mem_support_law.1 hG
    exact ⟨DegLE.const 0, by simp⟩, by simp, fun x => .of_eq (by simp) (Law.ext' fun φ => by simp)⟩

theorem HasLayers.trans (lower : HasLayers K D m M 𝒟 ε k η n low mid) (upper : HasLayers K D m M 𝒟 ε k η n' mid high)
    (le : mid ≤ high) : HasLayers K D m M 𝒟 ε k η (n + n') low high := by
  obtain ⟨ι, _, μ, card, valid, sparse, near⟩ := lower
  obtain ⟨ι', _, μ', card', valid', sparse', near'⟩ := upper
  refine ⟨ι ⊕ ι', inferInstance, μ.bind fun G => μ'.map fun G' => ⟨Sum.elim G.extra G'.extra, G.sum + G'.sum, G.noise + G'.noise⟩,
    by rw [Fintype.card_sum, add_mul]; omega, ?_, fun x ω => ?_, fun x => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨G, hG, G', hG', rfl⟩
    refine ⟨((valid G hG).1.mono le).add (valid' G' hG').1, fun x => ?_⟩
    simp only [Pi.add_apply]
    rw [add_add_add_comm]
    refine add_mem (Submodule.span_mono ?_ ((valid G hG).2 x)) (Submodule.span_mono ?_ ((valid' G' hG').2 x)) <;> rintro _ ⟨i, rfl⟩
    exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]
  · have := (μ.prod μ').pr_le_add (E := fun p => p.1.noise x ω + p.2.noise x ω ≠ 0) (F := fun p => p.1.noise x ω ≠ 0)
      (G := fun p => p.2.noise x ω ≠ 0) fun p ne => by contrapose! ne; rw [ne.1, ne.2, add_zero]
    rw [Nat.cast_add, add_mul]
    have left := sparse x ω
    have right := sparse' x ω
    rw [← μ.prod_map_fst μ'] at left
    rw [← μ.prod_map_snd μ'] at right
    exact this.trans (add_le_add left right)
  · have first := (near x).process' μ' fun v G' => (v.1 + G'.noise x, Sum.elim v.2.1 G'.extra, G'.sum + v.2.2)
    have second := (near' x).process (μ.prod (unif (ι → Word K D m))) fun p v => (p.1.noise x + v.1, Sum.elim p.2 v.2.1, v.2.2)
    rw [Nat.cast_add, add_mul]
    refine (first.congr ?_ ?_).trans (second.congr rfl ?_) <;> refine Law.ext' fun φ => ?_
    · simp only [Law.ex_bind, Law.ex_map, Law.ex_comm _ μ', Pi.add_apply, add_assoc, add_left_comm]
    · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm _ μ']
    · rw [unif_fun (ι ⊕ ι'), Law.iid, Law.pi_sumElim, ← unif_pi, ← unif_pi]
      simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm _ μ', Pi.add_apply]

/-- **One layer.** The pad `B j` goes on the wire `∏ u, μ u (j u)`, where `μ u` lists the monomials of degree `d u`. -/
theorem HasBlock.layer (block : HasBlock K D m 𝒟 ε g H J k) (d : Fin (g + 1) → ℕ) (fits : ∀ u, (M + 1) ^ d u ≤ J)
    (le : low ≤ ∑ u, d u) (lower : ∀ u, ∑ v, d v ≤ low + d u) : HasLayers K D m M 𝒟 ε k (H / 2 ^ g) 1 low (∑ u, d u) := by
  obtain ⟨pads, near, products⟩ := block
  choose! α bits cancel using products
  obtain ⟨μ, degree, all⟩ := exists_lists d fits
  let place : ((Fin (g + 1) → Fin J) → Word K D m) →+ Str M → Word K D m :=
    .mk' (fun B x => codeword B fun j => ∏ u, μ u (j u) x) fun B B' => funext fun x => codeword_add_left B B' _
  have placed (B) : DegLE (place B) (∑ u, d u) :=
    DegLE.sum univ fun (j : Fin (g + 1) → Fin J) _ => degLE_smul (DegLE.prod univ fun u _ => degree u (j u)) (B j)
  have uniform : law place = randomPoly M _ (∑ u, d u) := law_eq_randomPoly place placed fun S v hS =>
    (all S hS).elim fun j hj => ⟨Pi.single j v, funext fun x => by simp [place, codeword, Pi.single_apply, hj]⟩
  -- The factors of the placed noise, as polynomials, and the noise after uniform terms have been added to them.
  let a Θ B h u (x : Str M) : Word K D m := ∑ j, μ u j x • α Θ B h u j
  let e Θ B (φ : Fin H → Factors K D m g) (x : Str M) := ∑ h, ∏ u, (a Θ B h u x + factor (φ h) u)
  let rest Θ B φ (x : Str M) := e Θ B φ x + ∑ h, ∏ u, a Θ B h u x
  have low_rest (Θ B φ) : DegLE (rest Θ B φ) low :=
    (DegLE.sum univ fun h _ => degLE_difference (a := a Θ B h)
      (fun u => DegLE.sum univ fun j _ => degLE_smul (degree u j) (α Θ B h u j)) lower (factor (φ h))).congr
      fun x => sum_add_distrib.symm
  have fresh (Θ B) (mem : (Θ, B) ∈ pads.support) (x) : (law fun φ => e Θ B φ x) = law (noise (g := g) (H := H)) := by
    have (h : Fin H) : ∃ c, factor c = fun u => a Θ B h u x := exists_factor_eq fun u hu ω => by
      simp only [a, Finset.sum_apply, Pi.smul_apply]
      exact .sum_smul _ fun j => bits Θ B mem h u hu j ω
    choose c hc using this
    exact (law_congr fun φ => by simp only [e, noise, Pi.add_apply, map_add, hc]).trans (law_comp (law_add_left c) noise)
  refine ⟨Fin k, inferInstance, pads.bind fun p => law fun φ => ⟨p.1, place p.2 + rest p.1 p.2 φ, e p.1 p.2 φ⟩, by simp, ?_,
    fun x ω => ?_, fun x => ?_⟩
  · simp only [Law.mem_support_bind, mem_support_law]
    rintro _ ⟨⟨Θ, B⟩, mem, φ, rfl⟩
    refine ⟨(placed B).add ((low_rest Θ B φ).mono le), fun x => ?_⟩
    have expand : place B x + (e Θ B φ x + ∑ h, ∏ u, a Θ B h u x) + e Θ B φ x =
        ∑ j : Fin (g + 1) → Fin J, (∏ u, μ u (j u) x) • (B j + ∑ h, ∏ u, α Θ B h u (j u)) := by
      rw [add_assoc, add_add_cancel_middle]
      simp only [a, prod_univ_sum, Fintype.piFinset_univ, prod_smul, smul_add, sum_add_distrib, smul_sum]
      exact congrArg _ sum_comm
    exact Set.mem_of_eq_of_mem expand (Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ (cancel Θ B mem j))
  · rw [Nat.cast_one, one_mul, Law.pr_bind]
    exact pads.ex_le_const_support fun p mem =>
      (congrArg (·.pr fun e => e ω ≠ 0) (fresh p.1 p.2 mem x)).trans_le (pr_noise_ne_zero ω)
  · rw [Nat.cast_one, one_mul, Law.bind_bind, Law.bind_bind]
    refine (near.process' ((law (noise (K := K) (D := D) (m := m) (g := g) (H := H))).prod (randomPoly M (Word K D m) low))
      fun p c => (c.1, p.1, place p.2 + c.2)).congr (pads.bind_congr_support fun p mem => ?_) ?_
    · -- The wires of low degree hide the rest.
      rw [← fresh p.1 p.2 mem x]
      refine Law.ext' fun ψ => Law.ex_congr (unif _) fun φ => ?_
      simpa [add_assoc] using (ex_add_randomPoly (low_rest p.1 p.2 φ) fun U => ψ (e p.1 p.2 φ x, p.1, place p.2 + U)).symm
    · -- Uniform pads give a uniform polynomial.
      let view (e : Word K D m) := (unif (Fin k → Word K D m)).bind fun θ => (randomPoly M (Word K D m) (∑ u, d u)).map fun U => (e, θ, U)
      refine Eq.trans ?_ (pads.bind_congr_support fun p mem => congrArg (·.bind view) (fresh p.1 p.2 mem x).symm)
      refine Law.ext' fun ψ => ?_
      simp only [view, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_const]
      refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun e => ?_)
      rw [ex_unif_pair]
      refine Law.ex_congr _ fun θ => ?_
      refine (Law.ex_comm _ _ _).trans ((Law.ex_congr_support _ fun U hU => ?_).trans (Law.ex_const _ _))
      rw [← ex_add_randomPoly ((degLE_of_mem_support hU).mono le), ← uniform]
      simp only [ex_law, add_comm]

/-- In `g + 1` layers the degree doubles, one factor at a time. -/
theorem HasBlock.double (block : HasBlock K D m 𝒟 ε g H J k) (fits : (M + 1) ^ (2 * n) ≤ J) :
    ∀ i ≤ g + 1, HasLayers K D m M 𝒟 ε k (H / 2 ^ g) i ((g + 1) * n) ((g + 1) * n + i * n)
  | 0, _ => by simpa using .zero
  | i + 1, hi => by
    obtain ⟨T, -, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (g + 1)))) (n := i + 1) (by simpa using hi)
    have total : ∑ u, (n + if u ∈ T then n else 0) = (g + 1) * n + (i + 1) * n := by simp [sum_add_distrib, card]
    have le : (g + 1) * n + i * n ≤ (g + 1) * n + (i + 1) * n := by nlinarith
    refine (block.double fits i (by omega)).trans (total ▸ block.layer _ (fun u => ?_) (total ▸ le) fun u => ?_) le
    · exact (Nat.pow_le_pow_right M.succ_pos (by split_ifs <;> omega)).trans fits
    · rw [total, add_one_mul i]
      omega

/-- **The layers.** Their number grows only with the logarithm of the degree. -/
theorem HasBlock.layers (block : HasBlock K D m 𝒟 ε g H J k) :
    ∀ j, (M + 1) ^ 2 ^ j ≤ J → HasLayers K D m M 𝒟 ε k (H / 2 ^ g) ((g + 1) * j) (g + 1) ((g + 1) * 2 ^ j)
  | 0, _ => by simpa using .zero
  | j + 1, fits => by
    rw [pow_succ'] at fits ⊢
    rw [two_mul, mul_add, mul_add, mul_one]
    exact (block.layers j ((Nat.pow_le_pow_right M.succ_pos (by omega)).trans fits)).trans (block.double fits _ le_rfl)
      (Nat.le_add_right _ _)

end MinRankToLPN
