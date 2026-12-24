import BlockCiphers.SumsOfProducts.BilinearMasks.MissedByFewPlayers
import BlockCiphers.SumsOfProducts.BilinearMasks.MonomialMasksAndReferee
import BlockCiphers.SumsOfProducts.BilinearMasks.SplittingAmongPlayers

/-! At a node of the tree, the referee game is played on tuples of functions, called words. Every function of the
node's word is a function of the common parts plus functions of the children's words (`IsReferee.splitsAdd`). The
bound on the degree triples from a node to its children (`nodeWord_mem`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

section Words

variable {Ω I J L L' K : Type}

/-- The pointwise application of a bilinear map to two words of functions. -/
def bilinearWord (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)) (t : I → Ω → F2) (u : J → Ω → F2) (l : L) : Ω → F2 :=
  fun x => B (fun i => t i x) (fun j => u j x) l

/-- The word of player `k` in the referee game consists of `t`, all the masks, and `u` with `u k` left out. -/
def playerWord [DecidableEq K] (t : I → Ω → F2) (w : L → Ω → F2) (w' : K × L' → Ω → F2) (u : K × J → Ω → F2) (k : K) :
    (I ⊕ L) ⊕ (K × L') ⊕ (K × J) → Ω → F2 :=
  Sum.elim (Sum.elim t w) (Sum.elim w' fun p => if p.1 = k then 0 else u p)

/-- The referee game on words of functions: whenever a set `S` determines the referee's view, a function of
`(t, u)` is the sum of a function of `S` and functions of the players' words. -/
theorem IsReferee.comp_mem [Fintype K] [DecidableEq K] {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)}
    {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)} (h : IsReferee B B') {t : I → Ω → F2} {u : K × J → Ω → F2}
    {w : L → Ω → F2} {w' : K × L' → Ω → F2} {S : Set (Ω → F2)} (hu : ∀ p, u p ∈ Det S)
    (hw : ∀ l, w l + bilinearWord B t u l ∈ Det S)
    (hw' : ∀ p, w' p + bilinearWord B' (fun j => u (p.1, j)) (Sum.elim t w) p.2 ∈ Det S)
    (Φ : (I → F2) → (K × J → F2) → F2) :
    (fun x => Φ (fun i => t i x) fun p => u p x) ∈
      (Det S).toSubmodule ⊔ ⨆ k, (Det (Set.range (playerWord t w w' u k))).toSubmodule := by
  obtain ⟨Φ₀, Φ₁, e⟩ := h Φ
  have e' : (fun x => Φ (fun i => t i x) fun p => u p x) =
      (fun x => Φ₀ (fun p => u p x) (fun l => (w l + bilinearWord B t u l) x)
        fun k l => (w' (k, l) + bilinearWord B' (fun j => u (k, j)) (Sum.elim t w) l) x) +
      ∑ k, fun x => Φ₁ k (fun i => t i x) (fun l => w l x) (fun k' l => w' (k', l) x)
        fun p => if p.1 = k then 0 else u p x := by
    ext x
    have helim : (fun s => Sum.elim t w s x) = Sum.elim (fun i => t i x) fun l => w l x := by
      ext (s | s) <;> rfl
    rw [e _ _ (fun l => w l x) fun k l => w' (k, l) x, Pi.add_apply, Finset.sum_apply, ← helim]
    rfl
  rw [e']
  refine Submodule.add_mem_sup (fun x y hxy => ?_)
    (Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k (mem_det_range.2 ?_))
  · congr 1
    · exact funext fun p => hu p x y hxy
    · exact funext fun l => hw l x y hxy
    · exact funext fun k => funext fun l => hw' (k, l) x y hxy
  · refine ⟨fun a => Φ₁ k (fun i => a (.inl (.inl i))) (fun l => a (.inl (.inr l)))
      (fun k' l => a (.inr (.inl (k', l)))) fun p => a (.inr (.inr p)), fun x => ?_⟩
    simp only [playerWord, Sum.elim_inl, Sum.elim_inr, ite_apply, Pi.zero_apply]

section Node

variable [Fintype K] (B : (I → F2) →ₗ[F2] (K × I → F2) →ₗ[F2] (L → F2))
  (B' : (I → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2))
  (y : I → Ω → F2) (u : K × I → Ω → F2) (ζ : L → Ω → F2) (ζ' : K × L' → Ω → F2)

/-- The word `t` in the game at a node: the remainder of `y` once the parts `u` are taken off. -/
def nodeRest (i : I) : Ω → F2 := y i + ∑ k, u (k, i)

/-- The shift of the referee's mask at a node. -/
def refereeShift : L → Ω → F2 := bilinearWord B (nodeRest y u) u

/-- The shifts of the players' masks at a node. -/
def playerShift (p : K × L') : Ω → F2 :=
  bilinearWord B' (fun i => u (p.1, i)) (Sum.elim (nodeRest y u) fun l => refereeShift B y u l + ζ l) p.2

/-- The words of a node's children; `u`, `ζ` and `ζ'` are what the referee sees. -/
def nodeWord [DecidableEq K] : K → (I ⊕ L) ⊕ (K × L') ⊕ (K × I) → Ω → F2 :=
  playerWord (nodeRest y u) (fun l => refereeShift B y u l + ζ l) (fun p => playerShift B B' y u ζ p + ζ' p) u

variable {B B' y u ζ ζ'}

theorem IsReferee.splitsAdd [DecidableEq K] (h : IsReferee B B') {S : Set (Ω → F2)}
    (hu : ∀ p, u p ∈ Submodule.span F2 S) (hζ : ∀ l, ζ l ∈ Submodule.span F2 S)
    (hζ' : ∀ p, ζ' p ∈ Submodule.span F2 S) :
    SplitsAdd S (Set.range y) fun k => Set.range (nodeWord B B' y u ζ ζ' k) := by
  intro f hf
  obtain ⟨Φ, hΦ⟩ := mem_det_range.1 hf
  have hy' (i) : y i = nodeRest y u i + ∑ k, u (k, i) := (add_add_cancel_right ..).symm
  have e : f = fun x => Φ fun i => nodeRest y u i x + ∑ k, u (k, i) x := by
    ext x
    rw [hΦ]
    exact congrArg Φ (funext fun i => by rw [hy', Pi.add_apply, Finset.sum_apply])
  rw [e]
  refine h.comp_mem (fun p => span_le_det _ (hu p)) (fun l => ?_) (fun p => ?_)
    fun a b => Φ fun i => a i + ∑ k, b (k, i)
  · exact (add_add_cancel_middle _ (ζ l)).symm ▸ span_le_det _ (hζ l)
  · exact (add_add_cancel_middle _ (ζ' p)).symm ▸ span_le_det _ (hζ' p)

end Node

end Words

variable {Ω K J ι : Type} [Finite K] {U : K → Submodule F2 (Ω → F2)} {V : Submodule F2 (Ω → F2)} {Δ d D X : ℕ}

section Membership

variable {κ L L' : Type} [Fintype ι] [Fintype κ] [Fintype L] {T : Set K} {C : κ → Set K}
  {M : (ι → F2) →ₗ[F2] (κ × ι → F2) →ₗ[F2] (L → F2)} {M' : (ι → F2) →ₗ[F2] (ι ⊕ L → F2) →ₗ[F2] (L' → F2)}
  {y : ι → Ω → F2} {u : κ × ι → Ω → F2} {ζ : L → Ω → F2} {ζ' : κ × L' → Ω → F2}

/-- A halving remains a halving when its parts are changed by functions seen by the whole team. -/
theorem Missed.halving_of_add (hC : ∀ k, C k ⊆ T) {f : Ω → F2} {z u : κ → Ω → F2}
    (hz : ∀ k k', k ≠ k' → z k' ∈ Missed U V Δ d (C k) D) (hf : ∀ k, f + ∑ k', z k' ∈ Missed U V Δ d (C k) D)
    (hu : ∀ k, z k + u k ∈ Missed U V Δ d T 0) :
    (∀ k k', k ≠ k' → u k' ∈ Missed U V Δ d (C k) D) ∧ ∀ k, f + ∑ k', u k' ∈ Missed U V Δ d (C k) D := by
  have hpart (k k') : z k' + u k' ∈ Missed U V Δ d (C k) D := Missed.mono le_rfl (hC k) (Nat.zero_le _) (hu k')
  refine ⟨fun k k' hk => ?_, fun k => ?_⟩
  · rw [← add_add_cancel_middle (z k') (u k')]
    exact Submodule.add_mem _ (hpart k k') (hz k k' hk)
  · have e : f + ∑ k', u k' = (f + ∑ k', z k') + ∑ k', (z k' + u k') := by
      rw [Finset.sum_add_distrib, ← add_add_cancel_middle (∑ k', z k') (f + ∑ k', u k')]
      abel
    rw [e]
    exact Submodule.add_mem _ (hf k) (Submodule.sum_mem _ fun k' _ => hpart k k')

omit [Finite K] [Fintype ι] in
theorem nodeRest_mem {A : Submodule F2 (Ω → F2)} (hy : ∀ i, y i ∈ A) (hu : ∀ p, u p ∈ A) (i : ι) : nodeRest y u i ∈ A :=
  A.add_mem (hy i) (A.sum_mem fun _ _ => hu _)

omit [Finite K] [Fintype L] in
theorem refereeShift_mem (hy : ∀ i, y i ∈ Missed U V Δ d ∅ 0) (hu : ∀ p, u p ∈ Missed U V Δ d ∅ 0) (l : L) :
    refereeShift M y u l ∈ Missed U V Δ (d + d) ∅ 0 :=
  bilin_mem M (fun i p => Missed.mul_mem (nodeRest_mem hy hu i) (hu p)) l

theorem playerShift_mem (hy : ∀ i, y i ∈ Missed U V Δ d ∅ 0) (hu : ∀ p, u p ∈ Missed U V Δ d ∅ 0)
    (hζ : ∀ l, refereeShift M y u l + ζ l ∈ Missed U V Δ (d + d) T 0) (p : κ × L') :
    playerShift M M' y u ζ p ∈ Missed U V Δ (d + (d + d)) ∅ 0 := by
  refine bilin_mem M' (fun i s => Missed.mul_mem (hu _) ?_) p.2
  rcases s with i | l
  · exact Missed.mono (by omega) le_rfl le_rfl (nodeRest_mem hy hu i)
  · exact Missed.le_empty (hζ l)

omit [Fintype ι] [Fintype L] in
theorem nodeWord_mem [DecidableEq κ] (hC : ∀ k, C k ⊆ T) (hu : ∀ k p, k ≠ p.1 → u p ∈ Missed U V Δ d (C k) D)
    (ht : ∀ k i, nodeRest y u i ∈ Missed U V Δ d (C k) D)
    (hζ : ∀ l, refereeShift M y u l + ζ l ∈ Missed U V Δ (d + d) T 0)
    (hζ' : ∀ p, playerShift M M' y u ζ p + ζ' p ∈ Missed U V Δ (d + (d + d)) T 0) (k : κ)
    (s : (ι ⊕ L) ⊕ (κ × L') ⊕ (κ × ι)) : nodeWord M M' y u ζ ζ' k s ∈ Missed U V Δ (3 * d) (C k) D := by
  rcases s with (i | l) | p | p
  · exact Missed.mono (by omega) le_rfl le_rfl (ht k i)
  · exact Missed.mono (by omega) (hC k) (Nat.zero_le _) (hζ l)
  · exact Missed.mono (by omega) (hC k) (Nat.zero_le _) (hζ' p)
  · change (if p.1 = k then 0 else u p) ∈ _
    split_ifs with h
    · exact Submodule.zero_mem _
    · exact Missed.mono (by omega) le_rfl le_rfl (hu k p (Ne.symm h))

end Membership

end Pke.NormalForm
