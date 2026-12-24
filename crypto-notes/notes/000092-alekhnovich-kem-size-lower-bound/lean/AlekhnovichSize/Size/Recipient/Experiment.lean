import AlekhnovichSize.Size.Noise
import AlekhnovichSize.Size.Weights
import AlekhnovichSize.Background.Systematic

/-!
# Running the parties is an efficient test

Take any values of the recipient's vectors `e`, the noise `Z`, the matrix `A` and the sender's syndromes `a`, whether or not
they come from a real execution. They determine the sender's table by (A.1). So one can run both parties on them and see
whether they agree on the key. This experiment is a circuit of polynomial size. The paper writes `Γ` for the probability that
it accepts.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Finset Matrix

section
variable {X : Type} [Bits X] {m s : ℕ} {f g : X → Str m}

private theorem few_outputs (h : HasCirc f s) : ∃ W : Finset (X → F2), #W ≤ len X + 2 + s ∧ ∀ j, (f · j) ∈ W := by
  classical
  have := Fintype.ofFinite (Idx X)
  obtain ⟨k, le, S, gates, out⟩ := h
  obtain ⟨w, sub, -⟩ := gates.exists_seq
  refine ⟨univ.image (wire (α := X)) ∪ (range k).image w, (card_union_le ..).trans (add_le_add ?_ ?_), fun j => ?_⟩
  · exact card_image_le.trans (by simp [len])
  · exact card_image_le.trans (by simpa using le)
  rcases sub (out ⟨j, ()⟩) with input | ⟨i, lt, eq⟩
  · obtain ⟨v, eq⟩ := mem_inputs_iff.1 input
    exact mem_union_left _ (mem_image.2 ⟨v, mem_univ v, eq⟩)
  · exact mem_union_right _ (mem_image.2 ⟨i, mem_range.2 lt, eq⟩)

/-- The outputs of two small circuits can be compared cheaply however long they are, since they repeat a few wires. -/
private theorem hasCirc_same (hf : HasCirc f s) (hg : HasCirc g s) :
    HasCirc (fun x => if f x = g x then (1 : F2) else 0) (2 * s + 2 * (len X + 2 + s) ^ 2) := by
  classical
  obtain ⟨V, smallV, hV⟩ := few_outputs hf
  obtain ⟨W, smallW, hW⟩ := few_outputs hg
  let pairs := univ.image fun j => ((f · j), (g · j))
  have few : #pairs ≤ (len X + 2 + s) ^ 2 :=
    (card_le_card (image_subset_iff.2 fun j _ => mem_product.2 ⟨hV j, hW j⟩)).trans (by rw [card_product, sq]; gcongr)
  choose place _ hplace using fun p : pairs => mem_image.1 p.2
  have select : IsProj fun (y : Str m) p => y (place p) := IsProj.pi fun p => IsProj.apply _
  refine (((select.comp_circ hf).eqTest (select.comp_circ hg)).mono (by simp; omega)).congr fun x => if_congr ?_ rfl rfl
  refine ⟨fun eq => by rw [eq], fun eq => funext fun j => ?_⟩
  let p : pairs := ⟨_, mem_image_of_mem _ (mem_univ j)⟩
  exact (congrArg (·.1 x) (hplace p)).symm.trans ((congrFun eq p).trans (congrArg (·.2 x) (hplace p)))

end

/-- The values `((e, Z), A, a)` on which the experiment is run. -/
abbrev Exchange.Outcome (P : Exchange) := ((Fin P.ℓA → Str P.n) × P.Table) × P.Setup × (Fin P.ℓB → Str P.kB)

theorem Exchange.Admissible.le_n {P : Exchange} (h : P.Admissible) : P.ℓA ≤ P.n ∧ P.ℓB ≤ P.n ∧ P.kA ≤ P.n ∧ P.kB ≤ P.n := by
  have := h.vectors
  unfold Exchange.n
  omega

namespace AlekhnovichKEM
variable {P : Exchange} (K : AlekhnovichKEM P) {lam c N : ℕ} {ε : ℝ}

/-- Run the sender on the table that (A.1) gives, run the recipient, and accept if they obtain the same key. -/
def experiment : Randomized P.Outcome F2 :=
  K.encaps.bind fun encaps => K.decaps.map fun decaps ((e, Z), A, a) =>
    let (hint, key) := encaps (P.noisyBits e a + Z)
    if decaps (A, e, a, hint) = key then 1 else 0

/-- The paper's `Γ`. -/
def agreement (o : P.Outcome) : ℝ := K.experiment.pr (· o = 1)

/-- The paper's `Γ₀`: how often the parties agree, given `(e, Z)`, when the sender's syndromes are swapped for random
strings. -/
def blindAgreement (z : (Fin P.ℓA → Str P.n) × P.Table) : ℝ := (unif _).ex fun p => K.agreement (z, p)

theorem agreement_eq (e Z A a) : K.agreement ((e, Z), A, a) = K.encaps.ex fun encaps => K.decaps.pr fun decaps =>
    decaps (A, e, a, (encaps (P.noisyBits e a + Z)).1) = (encaps (P.noisyBits e a + Z)).2 := by
  simp [agreement, experiment]

theorem blindAgreement_nonneg (z) : 0 ≤ K.blindAgreement z := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

/-- In a real execution, `E Γ = 1 - δ`. -/
theorem ex_agreement : (P.recipientErrors.ex fun e => P.senderErrors.ex fun f => (unif _).ex fun A =>
    K.agreement ((e, P.noise e f), A, P.syndromes A f)) = 1 - K.failure := by
  simp only [failure, agreement_eq, P.sharedBits_eq, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const, sub_sub_cancel,
    Law.ex_comm (unif P.Setup) P.recipientErrors, Law.ex_comm (unif P.Setup) P.senderErrors]

/-- The number `N` bounds the length of the vectors and the size of the experiment, and is large enough to absorb constants. -/
structure Fits (N : ℕ) : Prop where
  admissible : P.Admissible
  large : 1000 ≤ N
  length : P.n ≤ N
  gates : HasGates K.experiment N

variable {K}

/-- The experiment has polynomial size. -/
theorem Achieves.fits (h : K.Achieves lam c) (large : 1000 ≤ lam) : K.Fits (lam ^ (10 * c + 1)) := by
  refine ⟨h.admissible, large.trans (Nat.le_self_pow (by omega) _), h.length.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun D mem => ?_⟩
  obtain ⟨encaps, hE, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨decaps, hD, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨ℓA, ℓB, kA, kB⟩ := h.admissible.le_n
  have card {a : ℕ} (le : a ≤ P.n) : Fintype.card (Fin a) ≤ P.n := by simpa using le
  have o : Steps P.n (lam ^ c) 0 fun o : P.Outcome => o := .wiring .id
  have table : Steps P.n (lam ^ c) 4 fun o : P.Outcome => P.noisyBits o.1.1 o.2.2 + o.1.2 :=
    ((o.fst.fst.of.submatrix (r := id) (c := Fin.natAdd P.kA)).mulVecEach o.snd.snd (card ℓA) (card kB) (card ℓB)).of.addMatrix
      o.fst.snd.of (card ℓB) (card ℓA)
  have sender := table.call (h.encapsGates _ hE) le_rfl
  have recipient := (o.snd.fst.pair (o.fst.fst.pair (o.snd.snd.pair sender.fst))).call (h.decapsGates _ hD) le_rfl
  refine (hasCirc_same (recipient.le (l := 6) le_rfl) (sender.snd.le (l := 6) (by decide))).mono ?_
  have input : len P.Outcome ≤ 4 * (P.n * P.n) := by
    show len (((Fin P.ℓA → Str P.n) × P.Table) × (Fin P.kA → Str P.kB) × (Fin P.ℓB → Str P.kB)) ≤ _
    simp
    linarith [Nat.mul_le_mul_right P.n ℓA, Nat.mul_le_mul ℓB ℓA, Nat.mul_le_mul kA kB, Nat.mul_le_mul ℓB kB]
  rw [show lam ^ (10 * c + 1) = lam * ((lam ^ c) ^ 5) ^ 2 by ring]
  have h₁ : P.n ^ 5 ≤ (lam ^ c) ^ 5 := Nat.pow_le_pow_left h.length 5
  have h₂ : lam ^ c ≤ (lam ^ c) ^ 5 := Nat.le_self_pow (by omega) _
  have h₃ : P.n * P.n ≤ P.n ^ 5 := sq P.n ▸ Nat.pow_le_pow_right h.admissible.n_pos (by omega)
  have h₄ := h.admissible.n_pos.trans_le h.length
  generalize (lam ^ c) ^ 5 = M at h₁ h₂
  calc _ ≤ 2 * (12 * M) + 2 * (18 * M) ^ 2 := by gcongr 2 * ?_ + 2 * ?_ ^ 2 <;> omega
    _ ≤ 1000 * M ^ 2 := by linarith [Nat.le_self_pow two_ne_zero M]
    _ ≤ _ := by gcongr

/-- If the syndromes for a uniform matrix look like random strings, then the parties agree about as often when the sender's
syndromes are swapped for random strings. Along the way, the law of `(e, Z)` may change to `ζ`. -/
theorem Fits.agreement_le (fits : K.Fits N) {Ω : Type} {ρ : Law Ω} {z : Ω → (Fin P.ℓA → Str P.n) × P.Table}
    {f : Ω → Fin P.ℓB → Str P.n} {ζ : Law ((Fin P.ℓA → Str P.n) × P.Table)}
    (h : (ρ.bind fun ω => law fun H : Matrix (Fin P.kB) (Fin P.n) F2 => (z ω, H, fun j => H *ᵥ f ω j))
      ≈[200 * N ^ 5, ε] ζ.prod (unif _)) :
    (ρ.ex fun ω => (unif _).ex fun A => K.agreement (z ω, A, P.syndromes A (f ω))) ≤ ζ.ex K.blindAgreement + 4 * ε := by
  have size : 100 * (P.n ^ 5 + N) ≤ 200 * N ^ 5 := by
    linarith [Nat.pow_le_pow_left fits.length 5, Nat.le_self_pow (n := 5) (by omega) N]
  have systematic := (indist_systematic finSumFinEquiv (h.mono size le_rfl) fits.admissible.n_pos
    (by simpa using fits.admissible.le_n.2.1)).map_proj (f := fun o => (o.1, o.2.1ᵀ, o.2.2)) (by fun_prop)
  have test := K.experiment.ex_mono_support fun D hD =>
    sub_le_iff_le_add'.1 (abs_le.1 (systematic D (fits.gates D hD))).2
  have swap (μ : Law P.Outcome) : (K.experiment.ex fun D => μ.pr (D · = 1)) = μ.ex K.agreement := Law.ex_comm ..
  rw [Law.ex_add, Law.ex_const, swap, swap] at test
  have transposed : (law fun M : Matrix (Fin P.kB) (Fin P.kA) F2 => Mᵀ) = unif P.Setup :=
    Noise.law_additive transpose_add fun A => ⟨Aᵀ, rfl⟩
  unfold blindAgreement
  simp only [Law.ex_map, Law.ex_prod, ex_unif_pair, ← ex_unif_comp transposed] at test ⊢
  exact test

/-- Room for the hybrid argument over the sender's vectors. -/
theorem Fits.hybrid_size (fits : K.Fits N) : 200 * N ^ 5 + Fintype.card (Fin P.ℓB) * (2 * N * N) ≤ N ^ 6 := by
  have few : Fintype.card (Fin P.ℓB) ≤ N := by simpa using fits.admissible.le_n.2.1.trans fits.length
  have large := fits.large
  calc _ ≤ 200 * N ^ 5 + N * (2 * N * N) := by gcongr
    _ ≤ 1000 * N ^ 5 := by linarith [Nat.pow_le_pow_right (n := N) (by omega) (show 3 ≤ 5 by omega), Nat.zero_le (N ^ 5)]
    _ ≤ N * N ^ 5 := by gcongr
    _ = _ := by ring

/-- The loss in that hybrid argument. -/
theorem Fits.hybrid_loss (fits : K.Fits N) : Fintype.card (Fin P.ℓB) * (1 / (N ^ 6 : ℕ) : ℝ) ≤ 1 / 1000 := by
  have large := fits.large
  have : Fintype.card (Fin P.ℓB) * 1000 ≤ N ^ 6 := (Nat.mul_le_mul (by simpa using fits.admissible.le_n.2.1.trans fits.length)
    large).trans ((sq N).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [mul_one_div, div_le_div_iff₀ (by exact_mod_cast Nat.pow_pos (by omega)) (by norm_num), one_mul]
  exact_mod_cast this

end AlekhnovichKEM
end AlekhnovichSize
