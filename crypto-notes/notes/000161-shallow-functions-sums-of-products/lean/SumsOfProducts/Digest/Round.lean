import SumsOfProducts.Digest.Dealing
import SumsOfProducts.Referee.Bilinear

/-!
# Why a gate splits (Section 2.3, and the inductive step of Lemma 8.3)

Each gate of a batch has a team, which is divided into `k` subteams. Its arguments are written as `x + ∑ i, y i`, where
only the subteam `i` misses anything of `y i`. The digest determines the `y i`, and two bilinear maps of `x` and `y`
under masks that the whole team sees. So the digest can be the referee of Section 7, and the subteams its team. What is
left to a subteam is missed by one member fewer than before.
-/

noncomputable section

namespace SumsOfProducts.PlayerSystem

open Submodule Set

variable {Ω P I : Type} {Δ b d d' k n r u : ℕ}

theorem bilinear_mem_polys {ι κ O : Type} [Fintype ι] [Fintype κ] {Z : Set (Ω → 𝔽₂)} (B : O → ι → κ → 𝔽₂)
    {x : ι → Ω → 𝔽₂} {y : κ → Ω → 𝔽₂} (hx : ∀ i, x i ∈ polys d Z) (hy : ∀ j, y j ∈ polys d' Z) (o : O) :
    bilinear B x y o ∈ polys (d + d') Z :=
  sum_mem fun i _ => sum_mem fun j _ => smul_mem _ _ (mul_mem_polys (hx i) (hy j))

/-- The conclusion of Lemma 7.8 for a team of `k` and strings of `n` bits. -/
def HasReferee (k n u : ℕ) : Prop :=
  ∃ (O O' : Type) (_ : Fintype O) (_ : Fintype O') (B : O → Fin n → Fin k × Fin n → 𝔽₂)
    (B' : O' → Fin n → Fin n ⊕ O → 𝔽₂), Fintype.card O ≤ n * u ∧ Fintype.card O' ≤ n * u ∧ Divides B B'

variable [Finite P] [Fintype I] {S : PlayerSystem Ω P Δ} {team : I → Set P} {sub : I → Fin k → Set P}

/-- The arguments are `x + ∑ i, y i`, where `x` belongs to the team and the `y i` are determined by one short list. -/
theorem exists_strings (disjoint : DisjointTeams team) (subteams : ∀ a, DisjointTeams (sub a))
    (subset : ∀ a i, sub a i ⊆ team a) (bits : Fintype.card I ≤ 2 ^ b) (short : (b + 1) ^ (d * Δ) ≤ u)
    (arg : I → Fin n → Ω → 𝔽₂) (seen : ∀ a j, arg a j ∈ S.seen (team a) (r + 1) d) :
    ∃ (Ψ : Set (Ω → 𝔽₂)) (x : I → Fin n → Ω → 𝔽₂) (y : I → Fin k → Fin n → Ω → 𝔽₂),
      IsList (k * n * u) (polys d S.vars) Ψ ∧ (∀ a j, x a j + ∑ i, y a i j = arg a j) ∧
      (∀ a j, x a j ∈ polys d S.vars ∧ ∀ i, x a j ∈ S.seen (sub a i) r d) ∧
      ∀ a i j, y a i j ∈ polys d S.vars ∧ y a i j ∈ 𝒟 Ψ ∧ ∀ i' ≠ i, y a i j ∈ S.seen (sub a i') 0 d := by
  -- `own a j i` collects the monomials that are missed only within the subteam `i`.
  choose rest hrest total htotal sum using fun a j => mem_sup.1 (seen_succ_le (subset a) (seen a j))
  choose own hown sum_own using fun a j => mem_iSup_iff_shares.1 (htotal a j)
  obtain ⟨Ψ, z, list, hz, known⟩ := deal_lists disjoint bits short (fun a (p : Fin k × Fin n) => own a p.2 p.1)
    fun a p => seen_le_polys (hown a p.2 p.1)
  refine ⟨Ψ, fun a j => rest a j + ∑ i, z a (i, j), fun a i j => z a (i, j) + own a j i, by simpa using list,
    fun a j => ?_, fun a j => ⟨?_, fun i => ?_⟩, fun a i j => ⟨?_, known a (i, j), fun i' ne => ?_⟩⟩
  · rw [Finset.sum_add_distrib, ← add_assoc, add_assoc (rest a j), ZModModule.add_self, add_zero, sum_own, sum]
  · exact add_mem (hrest a j).1 (sum_mem fun i _ => seen_le_polys (hz a _))
  · exact add_mem ((mem_iInf _).1 (hrest a j).2 i) (sum_mem fun _ _ => seen_mono (subset a i) r.zero_le le_rfl (hz a _))
  · exact add_mem (seen_le_polys (hz a _)) (seen_le_polys (hown a j i))
  · have outside : sub a i' ⊆ team a \ sub a i := subset_sdiff.2 ⟨subset a i', subteams a ne⟩
    exact add_mem (seen_mono (subset a i') le_rfl le_rfl (hz a _)) (seen_mono outside le_rfl le_rfl (hown a j i))

/-- One use of the referee. Every function of `Γ a` is a function of the digest `Ψ`, plus for each subteam a function of
a list that fewer of its members miss. -/
theorem round [Finite Ω] (disjoint : DisjointTeams team) (subteams : ∀ a, DisjointTeams (sub a))
    (subset : ∀ a i, sub a i ⊆ team a) (bits : Fintype.card I ≤ 2 ^ b) (short : (b + 1) ^ (3 * d * Δ) ≤ u) (hu : 3 ≤ u)
    (hk : k ≤ u) (referee : HasReferee k n u) {Γ : I → Set (Ω → 𝔽₂)}
    (lists : ∀ a, IsList n (S.seen (team a) (r + 1) d) (Γ a)) :
    ∃ (Ψ : Set (Ω → 𝔽₂)) (Γ' : Fin k → I → Set (Ω → 𝔽₂)), IsList (n * u ^ 4) (polys (3 * d) S.vars) Ψ ∧
      (∀ i a, IsList (n * u ^ 3) (S.seen (sub a i) r (3 * d)) (Γ' i a)) ∧ ∀ a, 𝒟 (Γ a) ≤ 𝒟 Ψ ⊔ ⨆ i, 𝒟 (Γ' i a) := by
  obtain ⟨O, O', _, _, B, B', cardO, cardO', divides⟩ := referee
  have short' {e : ℕ} (he : e ≤ 3 * d) : (b + 1) ^ (e * Δ) ≤ u :=
    short.trans' (Nat.pow_le_pow_right b.succ_pos (Nat.mul_le_mul_right Δ he))
  have raise {e : ℕ} (he : e ≤ 3 * d) : (polys e S.vars : Set (Ω → 𝔽₂)) ⊆ polys (3 * d) S.vars := polys_mono he le_rfl
  have length : n + Fintype.card O + k * Fintype.card O' + k * n ≤ n * u ^ 3 :=
    calc _ ≤ n + n * u + u * (n * u) + u * n := by gcongr
      _ = n * (1 + 2 * u + u * u) := by ring
      _ ≤ n * (u * (u * u)) := Nat.mul_le_mul_left n (by nlinarith [Nat.mul_le_mul_right (u * u) hu])
      _ = n * u ^ 3 := by ring
  choose arg seen entries using fun a => (lists a).exists_tuple (zero_mem (S.seen _ _ _))
  -- The strings, and then the two masks.
  obtain ⟨Ψ₁, x, y, list₁, sum, hx, hy⟩ := exists_strings disjoint subteams subset bits (short' (by omega)) arg seen
  obtain ⟨Ψ₂, w, list₂, hw, shown⟩ := deal_lists (S := S) disjoint bits (short' (e := d + d) (by omega))
    (fun a => bilinear B (x a) (Function.uncurry (y a)))
    fun a => bilinear_mem_polys B (fun j => (hx a j).1) fun p => (hy a p.1 p.2).1
  obtain ⟨Ψ₃, w', list₃, hw', shown'⟩ := deal_lists (S := S) disjoint bits (short' (e := d + (d + d)) (by omega))
    (fun a (p : Fin k × O') => bilinear B' (y a p.1) (Sum.elim (x a) (w a)) p.2)
    fun a p => bilinear_mem_polys B' (fun j => (hy a p.1 j).1) (by
      rintro (j | o)
      exacts [polys_mono (Nat.le_add_right d d) le_rfl (hx a j).1, seen_le_polys (hw a o)]) p.2
  refine ⟨Ψ₁ ∪ Ψ₂ ∪ Ψ₃,
    fun i a => range (x a) ∪ range (w a) ∪ (⋃ i', range fun o => w' a (i', o)) ∪ ⋃ i' ≠ i, range (y a i'),
    ?digest, fun i a => ?lists, fun a => ?splits⟩
  case digest =>
    refine (((list₁.mono le_rfl (raise (by omega))).union (list₂.mono le_rfl (raise (by omega)))).union
      (list₃.mono le_rfl (raise (by omega)))).mono ?_ le_rfl
    rw [Fintype.card_prod, Fintype.card_fin, ← add_mul, ← add_mul, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right u (by omega)
  case lists =>
    have common {e : ℕ} (he : e ≤ 3 * d) : S.seen (team a) 0 e ≤ S.seen (sub a i) r (3 * d) :=
      seen_mono (subset a i) r.zero_le he
    refine IsList.mono (m := n + Fintype.card O + Fintype.card (Fin k) * Fintype.card O' + Fintype.card (Fin k) * n)
      (.union (.union (.union ?_ ?_) (.iUnion fun i' => ?_)) (.iUnion fun i' => ?_)) (by simpa using length) le_rfl
    · exact .range (by simp) fun j => seen_mono le_rfl le_rfl (by omega) ((hx a j).2 i)
    · exact .range le_rfl fun o => common (by omega) (hw a o)
    · exact .range le_rfl fun o => common (by omega) (hw' a _)
    · by_cases same : i' = i
      · simpa [same] using IsList.empty
      · have other : IsList n (S.seen (sub a i) r (3 * d)) (range (y a i')) :=
          .range (by simp) fun j => seen_mono le_rfl r.zero_le (by omega) ((hy a i' j).2.2 i (Ne.symm same))
        simpa [same] using other
  case splits =>
    refine (determined_le ((entries a).trans (range_subset_iff.2 fun j => ?_))).trans
      ((divides Ω (x a) (y a) (w a) fun i o => w' a (i, o)).trans (sup_le_sup_right (determined_le ?_) _))
    · rw [← sum]
      exact add_mem (subset_determined (.inl ⟨j, rfl⟩))
        (sum_mem fun i _ => subset_determined (.inr (mem_iUnion.2 ⟨i, j, rfl⟩)))
    · simp only [union_subset_iff, iUnion_subset_iff, range_subset_iff]
      exact ⟨⟨fun i j => determined_mono (fun _ h => .inl (.inl h)) (hy a i j).2.1,
        fun o => determined_mono (fun _ h => .inl (.inr h)) (shown a o)⟩,
        fun i o => determined_mono (fun _ h => .inr h) (shown' a (i, o))⟩

end SumsOfProducts.PlayerSystem
