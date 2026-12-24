import OneHardCode.Garbling.LooksLike
import OneHardCode.Ring.Sums
import Shared.LinearAlgebra.Rank

/-!
# Sharings

A *sharing* is a list with a short relation that is cut into `2 ^ t` shares, so that one share alone reveals nothing: given it,
the list looks like a fresh sample and the sum of all shares looks uniform. It is the raw material of a garbled gate with `t`
inputs. The lemmas about sharings hold in any space, for any set of noise terms that can be shared too.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {V Ω S : Type} [AddCommGroup V] {noise : Set V} {uniform : Prop} {t a a' c c' : ℕ} {ε ε' : ℝ}

/-! ## Sharing the noise -/

/-- Every noise term is a sum of four noise terms, each of which alone has a fixed law. -/
structure Splittable (noise : Set V) : Prop where
  zero_mem : 0 ∈ noise
  splits : ∃ ν : Law V, (∀ J ∈ ν.support, J ∈ noise) ∧
    ∀ J, ∃ μ : Law (F2 × F2 → V), (∀ i, μ.map (· i) = ν) ∧ (J ∈ noise → ∀ x ∈ μ.support, ∑ i, x i = J)

/-- The matrices of rank at most `r`. -/
def lowRank (n r : ℕ) : Set (Matrix (Fin n) (Fin n) F2) := {J | J.rank ≤ r}

/-- Share each of the two factors additively (Remark 15.6). -/
theorem splittable_lowRank (n r : ℕ) : Splittable (lowRank n r) := by
  refine ⟨by simp [lowRank], law fun p : Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2 => p.1 * p.2,
    fun J h => ?_, fun J => ?_⟩
  · obtain ⟨p, rfl⟩ := mem_support_law.1 h
    exact Matrix.rank_le_iff_exists_mul.2 ⟨_, _, rfl⟩
  choose! X Y product using fun (J) (h : J ∈ lowRank n r) => Matrix.rank_le_iff_exists_mul.1 h
  refine ⟨law fun (p : Matrix (Fin n) (Fin r) F2 × Matrix (Fin r) (Fin n) F2) i => (p.1 + i.1 • X J) * (p.2 + i.2 • Y J),
    fun i => law_shift (i.1 • X J, i.2 • Y J) fun p => p.1 * p.2, fun small x hx => ?_⟩
  obtain ⟨p, rfl⟩ := mem_support_law.1 hx
  simp only [sum_prod_type, F2.sum_univ, zero_smul, one_smul, add_zero]
  simp only [Matrix.add_mul, Matrix.mul_add, ← product J small]
  cancel_pairs

/-- A family of noise terms is shared member by member. -/
theorem Splittable.pi (h : Splittable noise) (Q : Type) [Finite Q] : Splittable {J : Q → V | ∀ q, J q ∈ noise} := by
  obtain ⟨zero, ν, small, h⟩ := h
  choose μ marginal sum using h
  refine ⟨fun _ => zero, ν.iid Q, fun J h q => small _ (Law.mem_support_pi.1 h q),
    fun J => ⟨(Law.pi fun q => μ (J q)).map fun x i q => x q i, ?_, ?_⟩⟩
  · exact fun i => (Law.pi_map (fun q => μ (J q)) fun _ x => x i).symm.trans (congrArg Law.pi (funext fun q => marginal _ i))
  · intro hJ _ drawn
    obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 drawn
    exact funext fun q => (Finset.sum_apply _ _ _).trans (sum _ (hJ q) _ (Law.mem_support_pi.1 hx q))

/-! ## Sharings -/

variable [Finite V]

/-- A law on lists of at most `2 ^ a` entries. If `uniform` holds, it is the uniform law. -/
structure ListLaw (V : Type) [AddCommGroup V] [Finite V] (uniform : Prop) (a : ℕ) : Type 1 where
  Entry : Type
  [fintype : Fintype Entry]
  card_le : card Entry ≤ 2 ^ a
  ideal : Law (Entry → V)
  ideal_eq : uniform → ideal = unif _

attribute [instance] ListLaw.fintype

/-- **A sharing** (Definition 15.5) with `2 ^ t` shares of length `2 ^ c`, on a list of `2 ^ a` entries. -/
structure Sharing (noise : Set V) (uniform : Prop) (t a c : ℕ) (ε : ℝ) extends ListLaw V uniform a where
  /-- A list, and the shares as representations over it. -/
  sample : Law ((Entry → V) × (Str t → (Entry → V) → V))
  short : ∀ ω ∈ sample.support, ∀ β, Short noise (2 ^ c) (ω.2 β)
  /-- Given any one share, the list looks fresh and the sum of all shares looks uniform. -/
  secure : ∀ β, LooksLike ε (sample.map fun ω => (ω.2 β, ω.1, ∑ β, ω.2 β ω.1)) (ideal.prod (unif V))

theorem Sharing.nonneg (S : Sharing noise uniform t a c ε) : 0 ≤ ε := (S.secure 0).nonneg

def Sharing.mono (S : Sharing noise uniform t a c ε) (ha : a ≤ a') (hc : c ≤ c') (hε : ε ≤ ε') :
    Sharing noise uniform t a' c' ε' where
  Entry := S.Entry
  card_le := S.card_le.trans (Nat.pow_le_pow_right two_pos ha)
  ideal := S.ideal
  ideal_eq := S.ideal_eq
  sample := S.sample
  short ω h β := (S.short ω h β).mono (Nat.pow_le_pow_right two_pos hc)
  secure β := (S.secure β).mono hε

/-- It is enough to have fewer shares, which add up to a pseudorandom `total` only up to noise. -/
theorem Sharing.of_noisy [Module F2 V] [Fintype S] [Nonempty S] (split : Splittable noise) (room : card S + 4 ≤ 2 ^ t)
    (L : ListLaw V uniform a) (μ : Law Ω) (list : Ω → L.Entry → V) (total : Ω → V) (share : Ω → S → (L.Entry → V) → V)
    (short : ∀ ω ∈ μ.support, ∀ s, Short noise (2 ^ c) (share ω s))
    (sum : ∀ ω ∈ μ.support, total ω + ∑ s, share ω s (list ω) ∈ noise)
    (secure : ∀ s, LooksLike ε (μ.map fun ω => (share ω s, list ω, total ω)) (L.ideal.prod (unif V))) :
    Nonempty (Sharing noise uniform t a c ε) := by
  obtain ⟨-, ν, small, split⟩ := split
  choose parts marginal adds using fun ω => split (total ω + ∑ s, share ω s (list ω))
  -- The new shares are the old ones, four shares of the missing noise, and empty ones.
  have index : Str t ≃ S ⊕ (F2 × F2) ⊕ Fin (2 ^ t - (card S + 4)) := equivOfCardEq (by simp; omega)
  let all (ω) (J : F2 × F2 → V) : S ⊕ (F2 × F2) ⊕ Fin (2 ^ t - (card S + 4)) → (L.Entry → V) → V :=
    Sum.elim (share ω) (Sum.elim (fun i _ => J i) fun _ => 0)
  refine ⟨L, μ.bind fun ω => (parts ω).map fun J => (list ω, fun β => all ω J (index β)), fun x hx β => ?_, fun β => ?_⟩
  · obtain ⟨ω, hω, hx⟩ := Law.mem_support_bind.1 hx
    obtain ⟨J, hJ, rfl⟩ := Law.mem_support_map.1 hx
    dsimp only
    rcases index β with s | i | _
    · exact short ω hω s
    · exact (short_noise (small _ (marginal ω i ▸ Law.mem_support_map.2 ⟨J, hJ, rfl⟩))).mono Nat.one_le_two_pow
    · exact .zero _
  suffices LooksLike ε (μ.bind fun ω => (parts ω).map fun J => (all ω J (index β), list ω, total ω)) (L.ideal.prod (unif V)) by
    refine this.congr ?_ rfl
    nest
    refine μ.bind_congr_support fun ω hω => (parts ω).map_congr_support fun J hJ => ?_
    rw [index.sum_comp fun b => all ω J b (list ω), sum_sum_type, sum_sum_type]
    simp only [all, Sum.elim_inl, Sum.elim_inr, adds ω (sum ω hω) J hJ, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    rw [← add_assoc, add_add_cancel_middle]
  have fixed (J : V) := (secure (Classical.arbitrary S)).given (fun _ (_ : L.Entry → V) => J) (.const _)
  rcases index β with s | i | _ <;> simp only [all, Sum.elim_inl, Sum.elim_inr, Law.map_const]
  · exact secure s
  · refine (LooksLike.bind ν fixed).congr ?_ rfl
    nest
    exact (Law.bind_comm ν μ _).trans (μ.bind_congr fun ω => by rw [← marginal ω i]; rfl)
  · exact fixed 0

end OneHardCode.Planting
