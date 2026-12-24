import ThreeXors.Background.Library
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! # One round is pseudorandom

A round starts from rows of a lookup matrix, which share a public string, and adds to each entry a few entries of an
inner table, with coefficients and addresses that the pointers and the row determine (`roundOutput`). The result is
pseudorandom if the rows and the inner table are. The other lemmas bound the errors and the sizes of a round, and sort
the terms of an entry into its two parts.

This belongs to step 4 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Classical

/-- Rows with independent secrets may share one public string. In the hybrid argument the reduction computes the other
rows from that string. -/
theorem rows_pseudorandom_with_shared_string {W Ω β ι : Type} [Bits W] [Finite W] [Nonempty W] [Finite Ω] [Nonempty Ω]
    [Bits β] [Finite β] [Nonempty β] [Fintype ι] (G : W → Ω → β) {s s' c : ℕ} {ε : ℝ}
    (h : Pseudorandom s ε fun ω : W × Ω => (ω.1, G ω.1 ω.2)) (hc : ∀ ω, HasCirc (fun w => G w ω) c)
    (hs : s' + Fintype.card ι * c ≤ s) :
    Pseudorandom s' (Fintype.card ι * ε) fun ω : W × (ι → Ω) => (ω.1, fun i => G ω.1 (ω.2 i)) :=
  Indist.sharedKey_circ (key := fun p : W => p) (X := fun _ : ι => G) (Y := fun _ _ (a : β) => a) (fun _ => h)
    (fun _ => hc) (fun _ _ => (IsProj.const _).hasCirc) hs

/-- An entry of the rows t, plus a linear combination of entries of the inner table u. The pointers of the address,
together with the row, determine the coefficients `wt` and the inner addresses `ad`. -/
def roundOutput {W A Rw A' Ptr I I' : Type} [Fintype I] [Fintype I'] (ptr : W → I → A → Ptr)
    (wt : I × I' → Ptr → Rw → F2) (ad : I × I' → Ptr → Rw → A') (w : W) (t : Rw → A → F2) (u : A' → F2) : A × Rw → F2 :=
  fun p => t p.2 p.1 + ∑ i, wt i (ptr w i.1 p.1) p.2 * u (ad i (ptr w i.1 p.1) p.2)

/-- If the rows are uniform, then so is the output. -/
theorem roundOutput_uniform {W A Rw A' Ptr I I' : Type} [Finite W] [Nonempty W] [Finite A] [Finite Rw] [Finite A']
    [Fintype I] [Fintype I'] (ptr : W → I → A → Ptr) (wt : I × I' → Ptr → Rw → F2) (ad : I × I' → Ptr → Rw → A') :
    (law fun ω : (W × (Rw → A → F2)) × (A' → F2) => roundOutput ptr wt ad ω.1.1 ω.1.2 ω.2) = unif (A × Rw → F2) := by
  have l0 : (law fun (t : Rw → A → F2) (p : A × Rw) => t p.2 p.1) = unif (A × Rw → F2) :=
    law_bijective (Equiv.bijective
      ⟨fun (t : Rw → A → F2) (p : A × Rw) => t p.2 p.1, fun g r a => g (a, r), fun _ => rfl, fun _ => rfl⟩)
  have e0 (c : A × Rw → F2) : (law fun (t : Rw → A → F2) (p : A × Rw) => t p.2 p.1 + c p) = unif (A × Rw → F2) := by
    have a := law_comp l0 fun g : A × Rw → F2 => g + c
    rw [law_add_right] at a
    exact a
  have e (u : A' → F2) : (law fun q : W × (Rw → A → F2) => roundOutput ptr wt ad q.1 q.2 u) = unif (A × Rw → F2) :=
    law_prod_const (X := fun q : W × (Rw → A → F2) => roundOutput ptr wt ad q.1 q.2 u) fun w =>
      e0 fun p => ∑ i, wt i (ptr w i.1 p.1) p.2 * u (ad i (ptr w i.1 p.1) p.2)
  refine (law_equiv (Equiv.prodComm (A' → F2) (W × (Rw → A → F2))) _).symm.trans ?_
  exact law_prod_const (X := fun ω : (A' → F2) × (W × (Rw → A → F2)) => roundOutput ptr wt ad ω.2.1 ω.2.2 ω.1) e

/-- The output of a round is pseudorandom. Its inner table is the pseudorandom table F' plus any function `Vv` of the
rows' secrets. First replace F' by a uniform table, which hides `Vv`, and then replace the rows. -/
theorem roundOutput_pseudorandom {W Y A Rw A' Ω' Ptr I I' : Type} [Bits W] [Finite W] [Nonempty W] [Finite Y]
    [Nonempty Y] [Fintype A] [Fintype Rw] [Finite A'] [Finite Ω'] [Nonempty Ω'] [Bits Ptr] [Fintype I] [Fintype I']
    {s s₁ c tb : ℕ} {ε ε₁ : ℝ} {ptr : W → I → A → Ptr} {T : W → Y → A → F2} (cp : HasCirc ptr c)
    (cT : ∀ y, HasCirc (fun w => T w y) c) (hT : Pseudorandom s₁ ε₁ fun ω : W × Y => (ω.1, T ω.1 ω.2))
    (tab : ∀ g : Ptr → F2, HasCirc g tb) (t1 : 1 ≤ tb) (wt : I × I' → Ptr → Rw → F2) (ad : I × I' → Ptr → Rw → A')
    (Vv : (Rw → Y) → A' → F2) {F' : Ω' → A' → F2} (hF : Pseudorandom s₁ ε F')
    (h : s + (c + Fintype.card (A × Rw) * (Fintype.card (I × I') * (tb + 1) + 1)) + Fintype.card Rw * c ≤ s₁) :
    Pseudorandom s (ε + Fintype.card Rw * ε₁) fun ω : (W × (Rw → Y)) × Ω' =>
      roundOutput ptr wt ad ω.1.1 (fun r => T ω.1.1 (ω.1.2 r)) (Vv ω.1.2 + F' ω.2) := by
  -- For fixed rows, the output has a small circuit in the inner table. So that table can be replaced by a uniform one.
  have c1 (w : W) (t : Rw → A → F2) :
      HasCirc (roundOutput ptr wt ad w t) (Fintype.card (A × Rw) * (Fintype.card (I × I') * (tb + 1) + 1)) := by
    refine HasCirc.pi_const (δ := fun _ : A × Rw => F2) (f := roundOutput ptr wt ad w t) fun p => ?_
    have a : HasCirc (fun u : A' → F2 => ∑ i, wt i (ptr w i.1 p.1) p.2 * u (ad i (ptr w i.1 p.1) p.2)) _ :=
      HasCirc.sum (s := tb) univ (f := fun i (u : A' → F2) => wt i (ptr w i.1 p.1) p.2 * u (ad i (ptr w i.1 p.1) p.2))
        fun i _ =>
        (HasCirc.op (· * ·) ((IsProj.const (α := A' → F2) (wt i (ptr w i.1 p.1) p.2)).hasCirc (s := 0))
          (IsProj.hasCirc (s := 0) (f := fun u : A' → F2 => u (ad i (ptr w i.1 p.1) p.2)) (by fun_prop))).mono
          (by omega)
    have b := HasCirc.op (· + ·) ((IsProj.const (α := A' → F2) (t p.2 p.1)).hasCirc (s := 0)) a
    exact b.mono (le_of_eq (by simp))
  have st1 : (law fun ω : (W × (Rw → Y)) × Ω' =>
        roundOutput ptr wt ad ω.1.1 (fun r => T ω.1.1 (ω.1.2 r)) (Vv ω.1.2 + F' ω.2)) ≈[s, ε]
      law fun ω : (W × (Rw → Y)) × (A' → F2) => roundOutput ptr wt ad ω.1.1 (fun r => T ω.1.1 (ω.1.2 r)) ω.2 :=
    Indist.law_prod fun ξ => (hF.const_add (Vv ξ.2)).coins_circ (X := roundOutput ptr wt ad ξ.1 fun r => T ξ.1 (ξ.2 r))
      (c1 _ _) (by omega)
  -- For a fixed inner table, the output has a small circuit in the public string and the rows.
  have c2 (u : A' → F2) : HasCirc (fun q : W × (Rw → A → F2) => roundOutput ptr wt ad q.1 q.2 u)
      (c + Fintype.card (A × Rw) * (Fintype.card (I × I') * (tb + 1) + 1)) := by
    have g : HasCirc (fun (z : (W × (Rw → A → F2)) × (I → A → Ptr)) (p : A × Rw) =>
        z.1.2 p.2 p.1 + ∑ i, wt i (z.2 i.1 p.1) p.2 * u (ad i (z.2 i.1 p.1) p.2))
        (Fintype.card (A × Rw) * (Fintype.card (I × I') * (tb + 1) + 1)) := by
      refine HasCirc.pi_const (δ := fun _ : A × Rw => F2) fun p => ?_
      have a : HasCirc
          (fun z : (W × (Rw → A → F2)) × (I → A → Ptr) => ∑ i, wt i (z.2 i.1 p.1) p.2 * u (ad i (z.2 i.1 p.1) p.2)) _ :=
        HasCirc.sum (s := tb) univ
          (f := fun i (z : (W × (Rw → A → F2)) × (I → A → Ptr)) =>
             wt i (z.2 i.1 p.1) p.2 * u (ad i (z.2 i.1 p.1) p.2)) fun i _ =>
          (tab fun v => wt i v p.2 * u (ad i v p.2)).comp_proj
            (f := fun z : (W × (Rw → A → F2)) × (I → A → Ptr) => z.2 i.1 p.1) (by fun_prop)
      have b := HasCirc.op (· + ·) (IsProj.hasCirc (s := 0)
        (f := fun z : (W × (Rw → A → F2)) × (I → A → Ptr) => z.1.2 p.2 p.1) (by fun_prop)) a
      exact b.mono (le_of_eq (by simp))
    exact HasCirc.share (cp.comp_proj (f := fun q : W × (Rw → A → F2) => q.1) (by fun_prop)) g
  -- So the rows can be replaced by uniform ones, and then the output is uniform.
  have rows := rows_pseudorandom_with_shared_string (ι := Rw) T hT cT h
  have st2 : (law fun ω : (W × (Rw → Y)) × (A' → F2) => roundOutput ptr wt ad ω.1.1 (fun r => T ω.1.1 (ω.1.2 r)) ω.2)
        ≈[s, Fintype.card Rw * ε₁]
      law fun ω : (W × (Rw → A → F2)) × (A' → F2) => roundOutput ptr wt ad ω.1.1 ω.1.2 ω.2 :=
    Indist.law_prod' fun u => rows.coins_circ (X := fun q => roundOutput ptr wt ad q.1 q.2 u) (c2 u) le_rfl
  have st3 := roundOutput_uniform ptr wt ad
  exact ((st1.trans st2).trans (Indist.of_eq st3)).mono le_rfl (add_zero _).le

/-- The union bound for one entry: its own row errs, or one of the inner entries that it reads does. -/
theorem ra_err {Y S R R' I : Type} [Finite Y] [Nonempty Y] [Finite S] [Nonempty S] [Finite R] [Finite R'] [Fintype I]
    {E₁ : Y → Prop} {E₂ : I → S → Prop} {a b : ℝ} (r : R) (r' : R') (h₁ : (unif Y).pr E₁ ≤ a)
    (h₂ : ∀ i, (unif S).pr (E₂ i) ≤ b) :
    ((unif ((R → Y) × (R' → S))).pr fun ω => E₁ (ω.1 r) ∨ ∃ i, E₂ i (ω.2 r')) ≤ a + Fintype.card I * b := by
  refine (Law.pr_or_le _ _ _).trans (add_le_add ?_ (Law.pr_exists_le_card_mul_const _ fun i => ?_))
  · rw [← law_apply (K := fun _ : R => Y) r, pr_law] at h₁
    exact (pr_unif_fst fun ξ : R → Y => E₁ (ξ r)).trans_le h₁
  · have := h₂ i
    rw [← law_apply (K := fun _ : R' => S) r', pr_law] at this
    exact (pr_unif_snd fun ξ : R' → S => E₂ i (ξ r')).trans_le this

/-- The reductions of one round add at most 2^(4B) gates. -/
theorem round_reduction_size_le {s s₁ B c P R ν tb : ℕ} (h8 : 8 ≤ B) (hc : c ≤ 2 ^ B) (hR : R ≤ 2 ^ B) (hP : P ≤ 2 ^ B)
    (hν : P * ν ≤ 2 ^ B) (ht : P * (ν * tb) ≤ 2 ^ B * 2 ^ B) (hs : s + 2 ^ (4 * B) ≤ s₁) :
    s + (c + P * (ν * (tb + 1) + 1)) + R * c ≤ s₁ := by
  have x : 2 ^ 8 ≤ 2 ^ B := Nat.pow_le_pow_right two_pos h8
  have e : 2 ^ (4 * B) = 2 ^ B * 2 ^ B * (2 ^ B * 2 ^ B) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e] at hs
  generalize 2 ^ B = X at *
  have a : R * c ≤ X * X := Nat.mul_le_mul hR hc
  have b : P * (ν * (tb + 1) + 1) = P * (ν * tb) + P * ν + P := by ring
  have d : X ≤ X * X := Nat.le_mul_self X
  have f : X * X * 8 ≤ X * X * (X * X) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The error of the row and those of 2^(q + A) inner entries have total probability at most 2^-z. -/
theorem round_errors_le {z q A : ℕ} :
    (1 : ℝ) / 2 ^ (z + 1) + ((2 ^ q * 2 ^ A : ℕ) : ℝ) * (1 / 2 ^ (z + q + A + 1)) ≤ 1 / 2 ^ z := by
  refine le_of_eq ?_
  push_cast
  rw [pow_succ, pow_succ, pow_add, pow_add]; field_simp; ring

/-- A block of f bits can be padded to a greater length and recovered. -/
theorem exists_block_padding {f lam : ℕ} (h : f ≤ lam) :
    ∃ (pad : V f → V lam) (cut : V lam → V f), ∀ v, cut (pad v) = v :=
  ⟨fun v j => if h : j.1 < f then v ⟨j.1, h⟩ else 0, fun v j => v ⟨j.1, by have := j.2; omega⟩,
    fun v => funext fun j => dite_eq_left j.2⟩

/-- The algebra of a round. The terms v cancel the referee's part of the entry t. This leaves the products a of the new
players, the products b of the inner table's players, and one product for each of the inner referee's factors d. -/
theorem round_entry_in_two_parts {I I' R J J₁ J₂ : Type} [Fintype I] [Fintype I'] [Fintype R] [Fintype J] [Fintype J₁]
    [Fintype J₂] {t : F2} {e v f : I → I' → F2} {w : I → R → I' → F2} {a : I → R → J → F2} {b : I → I' → J₁ → F2}
    {c : I → I' → J₂ → F2} {d : J₂ → F2} (ht : t = ∑ i, ∑ r, ((∑ k, e i k * w i r k) + ∑ j, a i r j))
    (hv : ∀ i k, v i k = ∑ r, w i r k) (hf : ∀ i k, f i k = ∑ j, b i k j + ∑ j, c i k j * d j) :
    t + ∑ i, ∑ k, e i k * (v i k + f i k) =
      ((∑ i, ∑ r, ∑ j, a i r j) + ∑ i, ∑ k, ∑ j, e i k * b i k j) + ∑ j, (∑ i, ∑ k, e i k * c i k j) * d j := by
  have e1 : ∑ j, (∑ i, ∑ k, e i k * c i k j) * d j = ∑ i, ∑ k, ∑ j, e i k * (c i k j * d j) := by
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have e2 : ∑ i, ∑ r, ∑ k, e i k * w i r k = ∑ i, ∑ k, ∑ r, e i k * w i r k := sum_congr rfl fun i _ => sum_comm
  rw [e1]
  simp only [ht, hv, hf, sum_add_distrib, mul_add, mul_sum]
  rw [e2]
  generalize (∑ i, ∑ k, ∑ r, e i k * w i r k) = x, (∑ i, ∑ r, ∑ j, a i r j) = y, (∑ i, ∑ k, ∑ j, e i k * b i k j) = u,
    (∑ i, ∑ k, ∑ j, e i k * (c i k j * d j)) = s
  revert x y u s; decide

/-- One player's factor can absorb the coefficient of a product. -/
theorem prod_absorb_coefficient {L : Type} [Fintype L] (l₀ : L) (e : F2) (g : L → F2) :
    ∏ l, ((if l = l₀ then e else 1) * g l) = e * ∏ l, g l := by
  rw [prod_mul_distrib, Finset.prod_eq_single_of_mem l₀ (mem_univ _) fun l _ ne => ite_eq_right ne, ite_eq_left rfl]

end NoisyParity
