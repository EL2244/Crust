import Homomorphic.Security.Prediction
import Shared.Cryptography.OneWay.XorLemma

/-!
# A table hides its message (Proposition 9.3)

A bit of the message is masked by the sum of one label from each block. Each label is somewhat hard to predict from all the other
samples, so by Yao's XOR lemma the sum looks uniform. The message can therefore be changed one bit at a time. (The paper replaces
the labels by uniform bits, one at a time.)
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset Function Real Shared

/-- A table for the message `z`, under a uniform key that is not revealed. -/
def sealed (D : Shape) {ι : Type} [Fintype ι] (z : ι → F2) : Law (Table D ι) := (unif (Key D)).bind fun s => table s z

/-- To circuits of size `S`, all tables of this shape look alike, if their messages have at most `m / 2` bits. -/
def Shape.Hides (D : Shape) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι], 2 * Fintype.card ι ≤ D.m → ∀ z z' : ι → F2, sealed D z ≈[S, ε] sealed D z'

/-- With `m / 2` samples that vote, the votes of Lemma 9.1 fail with probability at most `(1 - σ) / 5`. -/
def Shape.EnoughVotes (D : Shape) (σ : ℝ) : Prop := D.n * exp (-((D.m / 2 : ℕ) * (D.k / D.n / 40))) ≤ (1 - σ) / 5

/-- The blocks are independent. -/
theorem sealed_eq (D : Shape) {ι : Type} [Fintype ι] (z : ι → F2) :
    sealed D z = (((unif (Str D.n)).bind fun s => (sample D.k D.η s).iid (Fin D.m ⊕ ι)).iid (Fin D.M)).map (assemble z) := by
  have blocks : (law fun (s : Key D) j q => s (j, q)) = (unif (Str D.n)).iid (Fin D.M) :=
    (law_bijective (Equiv.curry _ _ _).bijective).trans (unif_fun _ _)
  rw [Law.iid, Law.pi_bind, ← Law.iid, ← blocks]
  rfl

theorem exists_size_assemble : ∃ p, PolyBounded p ∧ ∀ (D : Shape) (ι : Type) [Fintype ι] (S : ℕ),
    D.k ≤ S → D.n ≤ S → D.M ≤ S → D.m ≤ S → Fintype.card ι ≤ S →
      HasCirc (fun x : (ι → F2) × Samples D ι => assemble x.1 x.2) (p S) := by
  obtain ⟨p, poly, write⟩ := exists_circuit_size (fun a (v : Str a.2) => sparse a.1 v) (by ptime)
  refine ⟨fun S => S * (S * p S) + S * (S * p S + (S + 1)), by fun_prop, fun D ι _ S hk hn hM hm hι => ?_⟩
  have row (j i) : HasCirc (fun x : (ι → F2) × Samples D ι => sparse D.k (x.2 j i).1) (p S) :=
    (write D.k D.n S hk hn).comp_proj (f := fun x : (ι → F2) × Samples D ι => (x.2 j i).1) (by fun_prop)
  have label (j i) : HasCirc (fun x : (ι → F2) × Samples D ι => (x.2 j i).2) 0 := IsProj.hasCirc (by fun_prop)
  have message (i) : HasCirc (fun x : (ι → F2) × Samples D ι => x.1 i) 0 := IsProj.hasCirc (by fun_prop)
  refine (HasCirc.prodMk (.pi_const fun j => .pi_const fun i => (row j (.inl i)).prodMk (label j (.inl i)))
    (.pi_const fun i => .prodMk (.pi_const fun j => row j (.inr i)) ((message i).add (.sum univ fun j _ => label j (.inr i))))).mono ?_
  simp only [Fintype.card_fin, card_fin, len_F2, add_zero, zero_add, mul_one]
  gcongr

/-- **Proposition 9.3.** If circuits of a polynomially larger size recover the secret from `2 m` samples with probability at most
`σ`, then tables hide their messages, with the advantage `m (ρ ^ M + 1 / S)` for `ρ = 1 - 2 (1 - σ) / 5`. -/
theorem tables_hide : ∃ p, PolyBounded p ∧ ∀ (D : Shape) (S : ℕ) (σ : ℝ), D.Valid → D.n ≤ S → D.M ≤ S → D.m ≤ S → 0 ≤ σ →
    D.EnoughVotes σ → HardToRecover D.k D.n (2 * D.m) D.η (p S) σ →
      D.Hides S (D.m * ((1 - 2 * ((1 - σ) / 5)) ^ D.M + 1 / S)) := by
  obtain ⟨p₁, poly₁, predict⟩ := label_unpredictable
  obtain ⟨p₂, poly₂, build⟩ := exists_size_assemble
  let size (S : ℕ) := ((S * S) ^ 2 * (S + (p₂ S + 1) + 1) + ((S * S) ^ 2 + 2) ^ 3) + S
  refine ⟨fun S => p₁ (size S), poly₁.comp (by fun_prop), fun D S σ valid hn hM hm nonneg votes hard ι _ short z z' => ?_⟩
  classical
  have wide := valid.wide
  have pos : 0 < S := by have := valid.three_le; omega
  set ε : ℝ := (1 - 2 * ((1 - σ) / 5)) ^ D.M + 1 / S
  have change (z : ι → F2) (i : ι) (b b' : F2) : sealed D (update z i b) ≈[S, ε] sealed D (update z i b') := by
    let μ := xorOfCopies (erasedLabel D.k D.n D.η (.inr i : Fin D.m ⊕ ι)) D.M
    -- Steps 1 and 2: the mask of the entry `i` looks uniform.
    have mask : PseudorandomGiven μ (S + (p₂ S + 1)) (ε / 2) := by
      have one := predict (S := size S) (.inr i : Fin D.m ⊕ ι) valid.three_le wide valid.quiet (hn.trans (Nat.le_add_left _ _))
        ((by omega : D.m / 2 ≤ S).trans (Nat.le_add_left _ _)) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) votes hard
      refine ((one.mono (Nat.le_add_right _ _) le_rfl).xor (Nat.mul_pos pos pos) (le_trans (by positivity) votes)
        D.M).pseudorandomGiven.mono le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) zero_le_two)
      rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.mul_pos pos pos)) (Nat.cast_pos.2 pos), one_mul]
      exact_mod_cast Nat.mul_le_mul_right S hM
    -- Step 3: a small circuit builds the table from the mask and the other samples.
    let finish (b : F2) (y : Samples D ι × F2) : Table D ι := assemble (update z i (b + y.2)) y.1
    have circ (b) : HasCirc (finish b) (p₂ S + 1) :=
      ((IsProj.op (· + ·) (.const b) IsProj.id.snd).share ((build D ι S (by omega) hn hM hm (by omega)).comp_proj
        (f := fun y : (Samples D ι × F2) × F2 => (update z i y.2, y.1.1)) (by fun_prop))).mono (by omega)
    have real (b) : sealed D (update z i b) = μ.map (finish b) := by
      simp only [sealed_eq, μ, xorOfCopies, erasedLabel, Law.iid, Law.pi_map, Law.map_map]
      refine Law.map_congr _ fun x => Prod.ext (by simp [finish, assemble]) (funext fun i' => ?_)
      by_cases same : i' = i <;> simp [finish, assemble, same]
    have ideal (b) : ((μ.map Prod.fst).prod (unif F2)).map (finish b) =
        (μ.map Prod.fst).bind fun x => law fun y => assemble (update z i y) x :=
      Law.bind_congr (μ.map Prod.fst) fun x => law_comp (law_add_left b) fun y => assemble (update z i y) x
    have near (b) := real b ▸ ideal b ▸ Indist.map mask (circ b) le_rfl
    exact ((near b).trans (near b').symm).mono le_rfl (add_halves ε).le
  have all := Indist.chain_insert (s := S) (e := fun _ => ε) (fun _ : ι => 0)
    (H := fun U => sealed D fun i => if i ∈ U then z i else z' i) (fun i U new _ => by
      convert change (fun i => if i ∈ U then z i else z' i) i (z i) (z' i) using 2 <;>
        funext i' <;> by_cases same : i' = i <;> simp [same, new]) univ
  simp only [mem_univ, ite_true, notMem_empty, ite_false, sum_const, card_univ, nsmul_eq_mul] at all
  exact all.mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega))
    (add_nonneg (pow_nonneg (by linarith) _) (by positivity)))

end Homomorphic
