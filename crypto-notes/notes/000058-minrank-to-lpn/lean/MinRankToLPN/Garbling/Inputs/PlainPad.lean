import MinRankToLPN.Garbling.Block.Array
import MinRankToLPN.Garbling.Block.Exact
import MinRankToLPN.Garbling.Block.Encrypting

/-!
# A pad with a short binary secret

The circuit has to compute the secrets of the input pads, so they must be binary, and then they cannot cancel the remainder of a table.
Instead we contract the first mode with `m` vectors at once. This gives entries in `Kᵐ`, and confines the remainder to a subspace of
small dimension.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity Cryptography PlainMinRank Module

variable {K I B S : Type} [Field K] [Algebra F2 K] [Fintype I] [Fintype B] {g r m v w n k : ℕ}

/-- `E` is the sum of the products with the factors `α`, up to entries in a subspace of dimension at most `w`. -/
def HasFactors (w : ℕ) (E : Cell g B S → Fin m → K) (α : Fin (g + 1) → Fin r → B → S → Fin m → K) : Prop :=
  (∀ u ≠ 0, ∀ ι a ℓ, IsBit (α u ι a ℓ)) ∧ ∃ Λ : Submodule K (Fin m → K), finrank K Λ ≤ w ∧ ∀ c, E c + productNoise α c ∈ Λ

/-- As in Proposition 10.1(ii), the remainder lies in a small subspace. The noise on the slice `none` is counted with it. -/
theorem exists_hasFactors {T : Table K g r I B (Option S)} (bits : ∀ u ≠ 0, ∀ ι a ℓ i, IsBit (T.factor u ι a ℓ i))
    (J : Fin w → I → K) (y₀ : Fin m → I → F2) (y : Fin g → I → F2)
    (remainder : ∀ c, ∃ z ∈ Submodule.span K (Set.range J), ∀ x, T.remainder (Fin.cons (y₀ x) y) c = ∑ i, y₀ x i • z i) :
    ∃ α : Fin (g + 1) → Fin r → B → S → Fin m → K,
      HasFactors (w + r * Fintype.card B) (fun c x => contract (secret (y₀ x) y) (T.tensor · c)) α := by
  let π : (I → K) →ₗ[K] Fin m → K := (Matrix.of fun x i => algebraMap F2 K (y₀ x i)).mulVecLin
  have π_apply (z x) : π z x = ∑ i, y₀ x i • z i := Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm
  let forms : Fin w ⊕ Fin r × B → I → K := Sum.elim J fun p => T.factor 0 p.1 p.2 none
  refine ⟨fun u ι a ℓ x => ∑ i, secret (y₀ x) y u i • T.factor u ι a (some ℓ) i, fun u ne ι a ℓ => ?_,
    (Submodule.span K (Set.range forms)).map π,
    (Submodule.finrank_map_le _ _).trans ((finrank_range_le_card (R := K) forms).trans (by simp)), fun c => ?_⟩
  · obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.2 ne
    simp only [secret_succ]
    exact .const (.sum_smul _ (bits _ ne _ _ _))
  obtain ⟨z, mem, eq⟩ := remainder c
  have mem : z ∈ Submodule.span K (Set.range forms) := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩) mem
  have eq (x) := ((π_apply z x).trans (eq x).symm).trans (contract_defect (secret (y₀ x) y) T c)
  rcases c with ⟨a, _ | ℓ⟩
  · refine ⟨z + ∑ ι, (∏ u : Fin g, ∑ i, y u i • T.factor u.succ ι (a u.succ) none i) • T.factor 0 ι (a 0) none,
      Submodule.add_mem _ mem (Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (ι, a 0), rfl⟩)),
      funext fun x => ?_⟩
    have products : π (∑ ι, (∏ u : Fin g, ∑ i, y u i • T.factor u.succ ι (a u.succ) none i) • T.factor 0 ι (a 0) none) x =
        ∑ ι, ∏ u, ∑ i, secret (y₀ x) y u i • T.factor u ι (a u) none i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Fin.prod_univ_succ, secret_zero, secret_succ]
      exact Finset.sum_congr rfl fun ι _ => (mul_comm _ _).trans (congrArg (· * _) (π_apply _ x))
    rw [map_add, Pi.add_apply, products, eq]
    exact (add_add_cancel_right _ _).trans (add_zero _).symm
  · refine ⟨z, mem, funext fun x => (eq x).trans ?_⟩
    simp only [Pi.add_apply, productNoise, Option.elim, Finset.sum_apply, Finset.prod_apply]

/-- One table gives a pad with such noise. It is one line of the array of pads over the field with two elements, read as a vector. -/
theorem pad_of_tables [Finite K] [Finite S] [NeZero m] {𝒟 : Tests} {ε : ℝ} (tables : HasTables K I B (Option S) 𝒟 ε g r 1 v w)
    (room : m + n ≤ v) : 𝒟.Pad (2 * ((g + 1) * (1 / 2 ^ n) + (ε + ε))) (m * Fintype.card I ^ (g + 1))
      {E : Cell g B S → Fin m → K | ∃ α, HasFactors (r := r) (w + r * Fintype.card B) E α} := by
  classical
  obtain ⟨real, ideal, valid, pseudorandom, independent⟩ := tables
  have near : 𝒟.Near (ε + ε) (real.map fun T => (T 0).tensor) (unif _) :=
    ((independent F2 0).map (fun p => p.2 0)).trans
      (pseudorandom.congr (congrArg (·.map Table.tensor) (Law.pi_map_apply (fun _ : Fin 1 => ideal) 0).symm) rfl)
  let noise : Set (Cell g B S → Fin m → K) := {E | ∃ α, HasFactors (r := r) (w + r * Fintype.card B) E α}
  let row : ((Fin (g + 1) → Fin m) → Cell g B S → K) →+ Cell g B S → Fin m → K :=
    .mk' (fun R c x => R (Fin.cons x 0) c) fun _ _ => rfl
  have zero : 0 ∈ noise := ⟨0, fun _ _ _ _ _ => .inl rfl, ⊥, by simp, by rintro ⟨a, _ | ℓ⟩ <;> simp [productNoise]⟩
  obtain ⟨ν, near, spans⟩ := exists_array (k := F2) (n := n) real _ near (row ⁻¹' noise) zero rfl fun T hT => by
    obtain ⟨⟨V₀, V, J, large₀, large, remainder⟩, bits⟩ := valid T hT
    rw [Fintype.card_fin]
    refine ⟨V₀, V, room.trans large₀, fun u => room.trans (large u), fun y₀ y mem₀ mem => ?_⟩
    have same : row (contractions y₀ y (T 0).tensor) = fun c x => contract (secret (y₀ x) (y · 0)) ((T 0).tensor · c) :=
      funext fun c => funext fun x => contract_apply ..
    rw [Set.mem_preimage, same]
    exact exists_hasFactors (bits 0) J y₀ (y · 0) fun c =>
      (remainder 0 c _ fun u => mem u 0).imp fun z h => ⟨h.1, fun x => h.2 _ (mem₀ x)⟩
  have given := (Tests.Pseudorandom.snd (Y := Prod.fst) (Z := Prod.snd) (Tests.pseudorandom_unit_iff.2 near)).given (σ' := Prod.fst)
    (AffineIn.refl _).snd
  -- Each of the `m` coordinates has its own secret, and so gets its own copy of the public vectors.
  refine .of (given.image row fun Y => ⟨fun j c => Y c (j 0), rfl⟩)
    (fun p (i : Fin m × Fin _) c x => if x = i.1 then p.1 i.2 c else 0) (by simp) fun p hp => ?_
  obtain ⟨E, mem, spans⟩ := spans p hp
  choose s hs using fun x => (Submodule.mem_span_range_iff_exists_fun F2).1 (spans (Fin.cons x 0))
  refine ⟨row E, mem, fun i => s i.1 i.2, funext fun c => funext fun x => Eq.trans ?_ (congrFun (hs x) c)⟩
  simp only [codeword, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x' _ ne => by simp [ne.symm]) (by simp)]
  simp only [ite_true]

variable (K B S g r m k) in
/-- A sample of a pad, with the factors of its noise. -/
structure Sample where
  vectors : Fin k → Cell g B S → Fin m → K
  secret : Str k
  noise : Cell g B S → Fin m → K
  factor : Fin (g + 1) → Fin r → B → S → Fin m → K

/-- The noisy codeword. -/
def Sample.word (ξ : Sample K B S g r m k) : Cell g B S → Fin m → K := codeword ξ.vectors ξ.secret + ξ.noise

/-- The same pad, as a law of samples. -/
theorem exists_plainPad [Finite K] [Finite S] [NeZero m] {𝒟 : Tests} {ε : ℝ} (tables : HasTables K I B (Option S) 𝒟 ε g r 1 v w)
    (room : m + n ≤ v) : ∃ μ : Law (Sample K B S g r m (m * Fintype.card I ^ (g + 1))),
      (∀ ξ ∈ μ.support, HasFactors (w + r * Fintype.card B) ξ.noise ξ.factor) ∧
      𝒟.Pseudorandom (2 * ((g + 1) * (1 / 2 ^ n) + (ε + ε))) μ Sample.vectors Sample.word := by
  obtain ⟨Ω, μ, A, s, E, shape, pseudorandom⟩ := pad_of_tables tables room
  choose α shape using shape
  refine ⟨μ.map fun ω => ⟨A ω, s ω, E ω, α ω⟩, fun ξ h => ?_, pseudorandom⟩
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 h
  exact shape ω

end MinRankToLPN.Pads
