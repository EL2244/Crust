import BlockCiphers.SumsOfProducts.NormalForm.ComputableSetsOfFunctions
import BlockCiphers.SumsOfProducts.NormalForm.ComputingRefereeMasks

/-! A dealing writes the function of each team of players as a combination of common functions plus a part that the
whole team sees. Dealings (`Teams.exists_dealing`) and halvings among disjoint sets of players
(`Teams.exists_halving`) are computed in polynomial time by solving linear systems. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

variable {α : Type u} {α' : Type u} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Ω K J X ι κ : α → Type} [∀ a, Coded (Ω a)]
  [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Coded (J a)] [∀ a, Finite (J a)] [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)]
  {U : ∀ a, K a → Submodule F2 (Ω a → F2)} {V : ∀ a, Submodule F2 (Ω a → F2)} {team : ∀ a, J a → Set (K a)}
  {c : ∀ a, J a → X a → F2} {N Δ d D : ℕ}

/-- Computed spaces of players, disjoint teams, and coefficients separating one team from `N` other teams. -/
structure Teams (e : α → Unif.Tree) (U : ∀ a, K a → Submodule F2 (Ω a → F2)) (V : ∀ a, Submodule F2 (Ω a → F2))
    (team : ∀ a, J a → Set (K a)) (c : ∀ a, J a → X a → F2) (N : ℕ) : Prop where
  tests : ∀ d, Tests e fun a => NormalForm.Poly d (V a)
  players : Listed e K
  teams : Listed e J
  places : Listed e X
  uSpan_player : USpan (ext e K) fun p => U p.1 p.2
  uSpan : USpan e V
  le : ∀ a v, U a v ≤ V a
  mem : PDec (ext (ext e J) fun p => K p.1) fun p => p.2 ∈ team p.1.1 p.1.2
  disjoint : ∀ a, Pairwise fun j j' => Disjoint (team a j) (team a j')
  coeff : PTime e c
  separating : ∀ a, Separating N (c a)

theorem Teams.pull (h : Teams e U V team c N) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Teams e' (fun a => U (φ a)) (fun a => V (φ a)) (fun a => team (φ a)) (fun a => c (φ a)) N :=
  ⟨fun d => (h.tests d).pull φ hφ, h.players.pull φ hφ, h.teams.pull φ hφ, h.places.pull φ hφ,
    h.uSpan_player.pull _ (hφ.ext_map K), h.uSpan.pull φ hφ, fun a => h.le (φ a),
    h.mem.pull (fun p : Σ q : Σ a, J (φ a), K (φ q.1) => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
      ((hφ.ext_map J).ext_map fun p => K p.1),
    fun a => h.disjoint (φ a), h.coeff.pull φ hφ, fun a => h.separating (φ a)⟩

theorem Teams.missed (h : Teams e U V team c N) {B : ∀ a, Set (K a)} (hB : PDec (ext e K) fun p => p.2 ∈ B p.1)
    (Δ d D : ℕ) : USpan e fun a => Missed (U a) (V a) Δ d (B a) D :=
  USpan.missed (h.tests 1) h.players h.uSpan_player h.uSpan (fun a v => (h.le a v).trans (Poly.le_poly le_rfl _))
    (fun _ => Poly.le_poly le_rfl _) Δ d D hB

/-- The common word of a dealing is a solution of a linear system. -/
theorem Teams.exists_dealing (h : Teams e U V team c N) (hN : d * Δ ≤ N) {Z : ∀ a, J a → Ω a → F2}
    (eZ : PEval (ext e J) fun p => Z p.1 p.2) (hZ : ∀ a j, Z a j ∈ Missed (U a) (V a) Δ d ∅ 0) :
    ∃ ψ : ∀ a, X a → Ω a → F2, PEval (ext e X) (fun p => ψ p.1 p.2) ∧ ∀ a, (∀ x, ψ a x ∈ Missed (U a) (V a) Δ d ∅ 0) ∧
      ∀ j, Z a j + ∑ x, c a j x • ψ a x ∈ Missed (U a) (V a) Δ d (team a j) 0 :=
  exists_solution (h.tests d) h.places h.teams ((h.missed (B := fun _ => ∅) (.const False) Δ d 0).pull _ ptree_ext)
    ((h.pull Sigma.fst ptree_ext).missed h.mem Δ d 0) eZ h.coeff (fun _ _ => Missed.le_poly)
    (fun _ _ => Missed.le_poly) (fun a j => Missed.le_poly (hZ a j))
    fun a => ((h.separating a).mono hN).exists_dealing (team a) (h.disjoint a) (Z a) (hZ a)

/-- Words are dealt one place at a time. -/
theorem Teams.exists_dealing_word (h : Teams e U V team c N) (hN : d * Δ ≤ N) (hι : Listed e ι)
    {Z : ∀ a, J a → ι a → Ω a → F2} (eZ : PEval (ext (ext e J) fun p => ι p.1) fun p => Z p.1.1 p.1.2 p.2)
    (hZ : ∀ a j i, Z a j i ∈ Missed (U a) (V a) Δ d ∅ 0) :
    ∃ (Ψ : ∀ a, Set (Ω a → F2)) (ζ : ∀ a, J a → ι a → Ω a → F2),
      UWord e (fun a => Fintype.card (ι a) * Fintype.card (X a)) Ψ ∧
      PEval (ext (ext e J) fun p => ι p.1) (fun p => ζ p.1.1 p.1.2 p.2) ∧
      ∀ a, Ψ a ⊆ Missed (U a) (V a) Δ d ∅ 0 ∧ (∀ j i, ζ a j i ∈ Submodule.span F2 (Ψ a)) ∧
        ∀ j i, Z a j i + ζ a j i ∈ Missed (U a) (V a) Δ d (team a j) 0 := by
  obtain ⟨ψ, eψ, hψ⟩ := (h.pull (e' := ext e ι) Sigma.fst ptree_ext).exists_dealing hN
    (Z := fun p j => Z p.1 j p.2) (by dsimp only [PEval] at eZ ⊢; ptime) fun p j => hZ p.1 j p.2
  have hX := h.places
  have hc := h.coeff
  refine ⟨fun a => ⋃ i, Set.range (ψ ⟨a, i⟩), fun a j i => ∑ x, c a j x • ψ ⟨a, i⟩ x,
    .iUnion hι (.range (hX.pull _ ptree_ext) eψ fun _ => le_rfl), ?_, fun a => ⟨?_, fun j i => ?_, fun j i => ?_⟩⟩
  · simp only [PEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eψ ⊢
    ptime
  · exact Set.iUnion_subset fun i => Set.range_subset_iff.2 (hψ ⟨a, i⟩).1
  · exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_iUnion_of_mem i (Set.mem_range_self x)))
  · exact (hψ ⟨a, i⟩).2 j

/-- The parts of a halving form a solution of a linear system. -/
theorem Teams.exists_halving (h : Teams e U V team c N) (hκ : Listed e κ) {B : ∀ a, Set (K a)}
    {C : ∀ a, κ a → Set (K a)} (eC : PDec (ext (ext e κ) fun p => K p.1) fun p => p.2 ∈ C p.1.1 p.1.2)
    (hC : ∀ a, Pairwise fun k k' => Disjoint (C a k) (C a k')) (hCB : ∀ a k, C a k ⊆ B a) {f : ∀ a, Ω a → F2}
    (ef : PEval e f) (hf : ∀ a, f a ∈ Missed (U a) (V a) Δ d (B a) D) :
    ∃ z : ∀ a, κ a → Ω a → F2, PEval (ext e κ) (fun p => z p.1 p.2) ∧ ∀ a, (∀ k, z a k ∈ Missed (U a) (V a) Δ d ∅ 0) ∧
      (∀ k k', k ≠ k' → z a k' ∈ Missed (U a) (V a) Δ d (C a k) (D / 2)) ∧
      ∀ k, f a + ∑ k', z a k' ∈ Missed (U a) (V a) Δ d (C a k) (D / 2) := by
  have child := (h.pull (e' := ext e κ) Sigma.fst ptree_ext).missed (B := fun p => C p.1 p.2) eC Δ d (D / 2)
  have parts : USpan (ext e κ) fun p => Missed (U p.1) (V p.1) Δ d ∅ 0 ⊓
      ⨅ (k : κ p.1) (_ : k ≠ p.2), Missed (U p.1) (V p.1) Δ d (C p.1 k) (D / 2) :=
    USpan.inf_biInf (K := fun p : Σ a, κ a => κ p.1) (c := fun p k => k ≠ p.2)
      (U := fun p k => Missed (U p.1) (V p.1) Δ d (C p.1 k) (D / 2)) ((h.tests d).pull _ ptree_ext)
      (hκ.pull _ ptree_ext) (by ptime)
      ((h.missed (B := fun _ => ∅) (.const False) Δ d 0).pull _ ptree_ext)
      (child.pull (fun p : Σ q : Σ a, κ a, κ q.1 => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map κ))
      (fun _ => Missed.le_poly) fun _ _ => Missed.le_poly
  obtain ⟨z, ez, hz⟩ := exists_solution (A := fun _ _ _ => 1) (b := fun a _ => f a)
    (T := fun a k => Missed (U a) (V a) Δ d (C a k) (D / 2)) (Z := fun a k' => Missed (U a) (V a) Δ d ∅ 0 ⊓
      ⨅ (k : κ a) (_ : k ≠ k'), Missed (U a) (V a) Δ d (C a k) (D / 2))
    (h.tests d) hκ hκ parts child
    (ef.pull _ ptree_ext) (by ptime) (fun _ _ => inf_le_left.trans Missed.le_poly) (fun _ _ => Missed.le_poly)
    (fun a _ => Missed.le_poly (hf a)) fun a => by
      simpa only [one_smul, Submodule.mem_inf, Submodule.mem_iInf, forall_and, and_assoc, forall_comm (α := _ ≠ _)]
        using (Missed.exists_halving (C a) (hC a) (hCB a) (hf a)).imp fun z h => ⟨h.1, fun k' k => h.2.1 k k', h.2.2⟩
  simp only [one_smul, Submodule.mem_inf, Submodule.mem_iInf] at hz
  exact ⟨z, ez, fun a => ⟨fun k => ((hz a).1 k).1, fun k k' => ((hz a).1 k').2 k, (hz a).2⟩⟩

/-- Referee masks for all lengths up to `M`, with `k` players and loss `τ`; `F` is the factor by which a node
lengthens words. -/
structure Referees (e : α → Unif.Tree) (X : α → Type) [∀ a, Fintype (X a)] (k τ M F : α → ℕ) : Prop where
  ptime_k : PTime e k
  ptime_τ : PTime e τ
  ptime_F : PTime e F
  referees : HasReferees (ext e fun a => {lam : ℕ // 1 ≤ lam ∧ lam ≤ M a}) (fun p => k p.1) (fun p => τ p.1)
    fun p => p.2
  one_le : ∀ a, 1 ≤ k a ∧ 1 ≤ τ a ∧ 1 ≤ Fintype.card (X a)
  le : ∀ a, 4 * k a * τ a * Fintype.card (X a) ≤ F a

omit [∀ a, Coded (X a)] in
theorem Referees.pull {k τ M F : α → ℕ} (h : Referees e X k τ M F) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Referees e' (fun a => X (φ a)) (fun a => k (φ a)) (fun a => τ (φ a)) (fun a => M (φ a)) fun a => F (φ a) :=
  ⟨h.ptime_k.pull φ hφ, h.ptime_τ.pull φ hφ, h.ptime_F.pull φ hφ, h.referees.pull _ (hφ.ext_map _),
    fun a => h.one_le (φ a), fun a => h.le (φ a)⟩

end Pke.UNormalForm
