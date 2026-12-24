import MinRankToLPN.Garbling.Circuit

/-!
# Random equations (Proposition 12.1)

The garbled circuit is computed from a commitment to one bit. If the bit is 0, it looks like a noisy codeword with uniform public
vectors and sparse noise. If the bit is 1, it looks uniform. Since the commitment hides the bit, that noisy codeword is pseudorandom.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank Finset Wires

variable {K ι : Type} [Field K] [Fintype ι] {D m : ℕ}

namespace Garbled

open Classical in
theorem outliers_add_le (w : ℕ) (e e' : Word K D m) : outliers w (e + e') ≤ outliers w e + #{ω | e' ω ≠ 0} := by
  obtain ⟨Λ, small, count⟩ : outliers w e ∈ _ := Nat.sInf_mem ⟨_, ⊥, by simp, rfl⟩
  have le : outliers w (e + e') ≤ Nat.card {ω // (e + e') ω ∉ Λ} := Nat.sInf_le ⟨Λ, small, rfl⟩
  refine le.trans ?_
  simp only [← count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (card_le_card fun ω => ?_).trans (card_union_le _ _)
  by_cases zero : e' ω = 0 <;> simp [zero]

variable [Finite K]

/-- Add a uniform codeword to the last vector. -/
def addCodeword (p : (ι → Word K D m) × Word K D m) : Law ((ι → Word K D m) × Word K D m) :=
  law fun s : ι → K => (p.1, ∑ j, s j • p.1 j + p.2)

theorem noisyCodeword_eq (ν : Law (Word K D m)) :
    noisyCodeword ι ν = (ν.bind fun e => law fun Θ => (Θ, e)).bind addCodeword := Law.ext' fun φ => by
  simp only [noisyCodeword, addCodeword, Law.ex_bind, ex_law, Law.ex_comm (unif (ι → K))]

theorem noisyCodeword_unif : noisyCodeword ι (unif (Word K D m)) = unif _ := Law.ext' fun φ => by
  simp only [noisyCodeword, Law.ex_bind, ex_law, Law.ex_comm (unif (Word K D m)), ex_unif_pair]
  refine Eq.trans ?_ ((unif (ι → K)).ex_const _)
  exact Law.ex_congr _ fun s => Law.ex_congr _ fun Θ => ex_unif_comp (law_add_left _) fun y => φ (Θ, y)

/-- Afterwards the last vector matters only up to a codeword. -/
theorem addCodeword_congr {Θ : ι → Word K D m} {y y' : Word K D m} (h : y - y' ∈ Submodule.span K (Set.range Θ)) :
    addCodeword (Θ, y) = addCodeword (Θ, y') := by
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
  refine (law_congr fun s => ?_).trans (law_comp (law_add_right t) _)
  simp only [Pi.add_apply, add_smul, sum_add_distrib, ht, add_assoc, sub_add_cancel]

/-- The vector of the constant wire may be exchanged for the weighted sum, and that for the noise. -/
theorem addCodeword_constant_wire [Algebra F2 K] {M d : ℕ} {F : Str M → Word K D m} (degree : DegLE F d) {x : Str M} {e : Word K D m}
    {Θ : ι → Word K D m} (h : F x + e ∈ Submodule.span K (Set.range Θ)) :
    addCodeword (Sum.elim (vectors d F) Θ, F 0) = addCodeword (Sum.elim (vectors d F) Θ, e) := by
  refine addCodeword_congr ?_
  have : F 0 - e = ∑ S : Wire M d, monom S.1 x • vectors d F S + (F x + e) := by
    rw [eq_weighted_sum degree x]
    cancel_pairs
  rw [this]
  refine add_mem (Submodule.sum_mem _ fun S _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨.inl S, rfl⟩))
    (Submodule.span_mono ?_ h)
  rintro _ ⟨i, rfl⟩
  exact ⟨.inr i, rfl⟩

end Garbled

open Garbled in
/-- **Proposition 12.1,** from its three parts. -/
theorem garbling [Finite K] [Algebra F2 K] {𝒟 : Tests} {ε η η' : ℝ} {M k k' n d w low high : ℕ} (labels : HasLabels 𝒟 ε d M k)
    (inputs : HasInputPads K D m 𝒟 ε low M k w η) (layers : HasLayers K D m M 𝒟 ε k' η' n low high) (le : d + low ≤ high) :
    HasRandomEquations K D m 𝒟 ((2 * n + 5) * ε) ((M + 1) ^ high + n * k') w (η + n * η') := by
  classical
  obtain ⟨commit, decrypts, conceals, hides⟩ := labels
  obtain ⟨inputs, shape, sparse, pads⟩ := inputs
  obtain ⟨ι, _, layers, card, valid, sparse', spreads⟩ := layers
  let noise (τ : F2) := (unif (Str M)).bind fun x => (unif (Word K D m)).bind fun z => inputs.bind fun P => layers.map fun G =>
    P.opened x x + τ • z + G.noise x
  let output (τ : F2) := (unif (Str M)).bind fun x => (unif (Word K D m)).bind fun z => inputs.bind fun P =>
    (commit x τ).bind fun c => layers.bind fun G => addCodeword (Sum.elim (vectors high (circuit P G z c)) G.extra, circuit P G z c 0)
  -- For either bit, the output looks like a noisy codeword with uniform public vectors.
  have looks (τ : F2) : 𝒟.Near (ε + ε + n * ε) (output τ) (noisyCodeword _ (noise τ)) := by
    simp only [noisyCodeword_eq, noise, Law.bind_bind (unif _)]
    refine .bind (unif (Str M)) fun x _ => .bind (unif (Word K D m)) fun z _ => ?_
    refine ((vectors_look_uniform (conceals x τ) (pads x) (spreads x) z (τ • z)).process' (unif (Wire M high ⊕ ι → K))
      fun p s => (p.1, ∑ j, s j • p.1 j + p.2)).congr ?_ rfl
    simp only [Law.bind_bind, Law.map_bind]
    refine inputs.bind_congr_support fun P hP => (commit x τ).bind_congr_support fun c hc => layers.bind_congr_support fun G hG => ?_
    obtain ⟨hΔ, ht, bit, correct⟩ := decrypts x τ c.1 c.2 hc
    refine (addCodeword_constant_wire (x := x)
      (degLE_circuit z (shape P hP).1 (fun ℓ j => ((shape P hP).2 ℓ j).1) hΔ ht (valid G hG).1 le) ?_).symm
    rw [circuit_apply G z (fun ℓ j => ((shape P hP).2 ℓ j).2 x) correct, bit, add_add_add_comm, ZModModule.add_self, zero_add]
    exact (valid G hG).2 x
  -- The output hides the bit.
  have same : 𝒟.Near ε (output 0) (output 1) := by
    refine (hides.process' ((unif (Word K D m)).prod (inputs.prod (layers.prod (unif (Wire M high ⊕ ι → K)))))
      (fun c r => (Sum.elim (vectors high (circuit r.2.1 r.2.2.1 r.1 c)) r.2.2.1.extra,
        ∑ j, r.2.2.2 j • Sum.elim (vectors high (circuit r.2.1 r.2.2.1 r.1 c)) r.2.2.1.extra j + circuit r.2.1 r.2.2.1 r.1 c 0))
      fun r => ?_).congr (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)
    · have : Affine (circuit r.2.1 r.2.2.1 r.1) := ((AffineIn.const _).add (affine_committed r.2.1.vectors r.1)).add (.const _)
      affine
    all_goals simp only [output, addCodeword, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, Law.ex_comm (commit _ _)]
  -- With the bit 1 the noise is uniform.
  have drowned : noise 1 = unif _ := Law.ext' fun φ => by
    have (a b : Word K D m) : ((unif (Word K D m)).ex fun z => φ (a + z + b)) = (unif _).ex φ := by
      simpa only [add_right_comm] using ex_unif_comp (law_add_left (a + b)) φ
    simp only [noise, Law.ex_bind, Law.ex_map, one_smul, Law.ex_comm (unif (Word K D m)), this, Law.ex_const]
  refine ⟨Wire M high ⊕ ι, inferInstance, noise 0, by simpa using Nat.add_le_add card_wire_le card, ?_,
    ((((looks 0).symm.trans same).trans (looks 1)).congr rfl (by rw [drowned, noisyCodeword_unif])).mono (by linarith)⟩
  -- With the bit 0 it is sparse.
  simp only [noise, Law.ex_bind, Law.ex_map, zero_smul, add_zero, Law.ex_const]
  refine Law.ex_le_const _ fun x => ?_
  have few : (layers.ex fun G => (#{ω | G.noise x ω ≠ 0} : ℝ)) ≤ D * (n * η') :=
    (Law.ex_card_filter _ _ _).trans_le ((sum_le_sum fun ω _ => sparse' x ω).trans (by simp))
  refine (inputs.ex_mono fun P => layers.ex_mono fun G => Nat.cast_le.2 (outliers_add_le w _ _)).trans ?_
  simp only [Nat.cast_add, Law.ex_add, Law.ex_const]
  linarith [sparse x]

end MinRankToLPN
