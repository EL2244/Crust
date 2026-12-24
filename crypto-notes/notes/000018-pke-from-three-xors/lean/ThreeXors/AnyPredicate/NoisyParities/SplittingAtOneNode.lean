import ThreeXors.AnyPredicate.NoisyParities.ProductsModuloSubspace
import ThreeXors.Pads.Tree.PadsFromSplitNodes

/-! # Splitting at one node of the tree

At one node of the tree, a pseudorandom array is written as a sum of products at prescribed cuts, plus tables that are
blind to the paths of nodes one step deeper (`noisy_array_splits_at_node`). This takes seven unused segments (`floor` in
the code). The first gives the directions in which the errors are sparse, and the other six split the two-part form.

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.Keys.Shape Pke.BiasedNoise.Node

/-- If products over P players can be replaced by products over `Pl`, then so can products over at most P players, at P
+ 1 times the cost in columns. The missing factors are 1. -/
theorem players_of_card_le {L Pl : Type} [Fintype L] [Fintype Pl] {P cost terms : ℕ} (cL : Fintype.card L ≤ P)
    (pl : Halving.Players (Fin P) Pl cost terms) :
    Halving.Players L Pl (cost * (P + 1)) terms := by
  intro X _ _ G R c t col H hG hH hP hn
  -- Treat the players as some of P players. The larger cost pays for the extra columns.
  obtain ⟨e⟩ : Nonempty (L ↪ Fin P) := Function.Embedding.nonempty_of_card_le (by simpa using cL)
  obtain ⟨D, hD, hM⟩ := pl X G R c t col H hG hH hP (by
    refine le_trans ?_ hn
    rw [Fintype.card_fin, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : P ≤ P * (#G + Fintype.card L + t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [add_mul P, one_mul]
    omega)
  refine ⟨fun l => D (e l),
    ⟨fun l => hD.reads _, fun l => hD.subset _, fun x l l' ne => hD.disjoint x _ _ (e.injective.ne ne)⟩, fun h hh => ?_⟩
  -- The other players get the factor 1.
  obtain ⟨g, free, mem⟩ := hM (Function.extend e h 1) fun i => by
    by_cases r : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := r
      rw [e.injective.extend_apply]
      exact hh l
    · rw [Function.extend_apply' _ _ _ r]
      exact fun _ _ _ => rfl
  refine ⟨g, free, ?_⟩
  rwa [← Fintype.prod_of_injective e e.injective h (Function.extend e h 1)
    (fun i hi => Function.extend_apply' h (1 : Fin P → Table X) i hi)
    fun l => (e.injective.extend_apply _ _ l).symm] at mem

/-- Arrays with few errors give a pseudorandom array that splits at any inner node, for any cuts S. The two-part form
splits as it does without noise, and the errors take one more product. -/
theorem noisy_array_splits_at_node (NS : Halving.SplitsAtAnyCut) (er : SparseErrorsSplit) {Pl' : Type} [Fintype Pl']
    [Nonempty Pl'] {τ : Shape} {C : Codes} {n : ℕ} (floor : Fin n → τ.Floor) (label : Fin n → C.Label)
    (col : Fin n → τ.Node → ∀ φ, Fin (τ.cols φ)) {g u a cost terms P t lam s : ℕ} {ε : ℝ} (h6 : 6 ≤ τ.h)
    (pl : Halving.Players (Fin P) Pl' cost terms) (hg : 2 ≤ g) (hu : Fintype.card Pl' ≤ g ^ 2)
    (wide : ∀ φ, 4 * g ^ ((g + 1) * τ.h + 2) *
      (u + a + g * #{x | τ.rank (floor x) < τ.rank φ} + g + τ.t + 1) ≤ τ.cols φ)
    (c1 : terms ≤ u) (l3 : P ≤ u) (c2 : cost * (P + 1) ≤ g ^ g) (c3 : t + 2 ≤ g ^ g)
    (arr : ∀ z ≤ n, ∀ f ≤ n, HasArrayWithFewErrors n z f P (t * (z + 1 + u)) (t * (f + 1 + u)) (2 ^ u) lam s ε)
    {A B : Type} [Fintype A] [Fintype B] (hAB : Fintype.card A * Fintype.card B ≤ 2 ^ a) (addr : A × B → V n)
    (ha : Function.Injective addr) (ν₀ : τ.Node)
    (hν₀ : (system floor label col).depth ν₀ < (system floor label col).last) (D : Finset (Fin n))
    (S : Keys.Node.Index g τ.h → Finset (Fin n)) :
    ∃ (f : A → B → V lam → Table (Fin n)) (P : _) (Q : _), Pseudorandom s ε (fun k (i : A × B) => f i.1 i.2 k) ∧
      (system floor label col).IsSplit f (Fintype.card (V lam) * (len (V lam) + 2 * len (Table (Fin n))))
        ν₀ D S P Q := by
  classical
  set σ := system floor label col
  -- Take seven segments `F 0`, …, `F 6` that the node has not used. They are disjoint, and avoid the node's set.
  obtain ⟨b₀, G₀, hG₀, hb, unused₀⟩ := exists_unused ν₀ hν₀
  let G (i : Fin 7) := G₀ (Fin.castLE (by omega) i)
  have hG : StrictMono G := fun i j h => hG₀ h
  have unused (i) : (b₀, G i) ∉ ν₀.1.map Sigma.fst := unused₀ _
  have below {x} : x ∈ σ.below ν₀ ↔ (floor x).1 < b₀ := by
    rw [mem_system_below, Below, Fin.lt_def]
    omega
  let F (i) : Finset (Fin n) := {x | floor x = (b₀, G i)}
  have hF {i x} : x ∈ F i ↔ floor x = (b₀, G i) := mem_filter_univ x
  have hYF (i) : Disjoint (σ.below ν₀) (F i) :=
    disjoint_left.2 fun x hx hx' => (below.1 hx).ne (congrArg Prod.fst (hF.1 hx'))
  have dj {i i' : Fin 7} (ne : i ≠ i') : Disjoint (F i) (F i') :=
    disjoint_left.2 fun x hx hx' => ne (hG.injective (Prod.ext_iff.1 ((hF.1 hx).symm.trans (hF.1 hx'))).2)
  have hFF : Pairwise fun i i' : Fin 6 => Disjoint (F i.succ) (F i'.succ) :=
    fun i i' ne => dj fun e => ne (Fin.succ_inj.1 e)
  -- Each comes after the node's set and the earlier segments, so its number of columns accounts for their sizes.
  have g0 : 0 < g := by omega
  have subY (i) : σ.below ν₀ ⊆ ({x | τ.rank (floor x) < τ.rank (b₀, G i)} : Finset (Fin n)) :=
    fun x hx => (mem_filter_univ x).2 (rank_lt_of_block_lt (below.1 hx))
  have sub {i j : Fin 7} (h : j < i) : F j ⊆ ({x | τ.rank (floor x) < τ.rank (b₀, G i)} : Finset (Fin n)) :=
    fun x hx => (mem_filter_univ x).2 (hF.1 hx ▸ Nat.add_lt_add_left (hG h) _)
  have count (i : Fin 6) : #(σ.below ν₀) + g * ∑ i' ∈ Iio i, #(F i'.succ) ≤
      g * #{x | τ.rank (floor x) < τ.rank (b₀, G i.succ)} :=
    Keys.Fix.card_add_mul_sum_le g0 (fun i => hYF _) hFF (subY _)
      fun i' hi => sub (Fin.succ_lt_succ_iff.2 (mem_Iio.1 hi))
  have one {i j : Fin 7} (h : j < i) : #(F j) ≤ g * #{x | τ.rank (floor x) < τ.rank (b₀, G i)} :=
    (card_le_card (sub h)).trans (Nat.le_mul_of_pos_left _ g0)
  have pw {i j : ℕ} (h : i ≤ j) : g ^ i ≤ g ^ j := Nat.pow_le_pow_right g0 h
  have hh : (g + 1) * 6 ≤ (g + 1) * τ.h := Nat.mul_le_mul_left _ h6
  have cF (i) : #(F i) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  -- The errors will be sparse along `F 0`, and the players' blocks will lie in `F 4`.
  obtain ⟨Pl, _, cP, ar⟩ := arr _ (cF 0) _ (cF (Fin.succ 3))
  -- The last six segments give rules `Dl` and Z for which every two-part form splits.
  obtain ⟨Dl, Z, rD, rZ, fac⟩ :=
    NS (Fin n) (V lam) A B Pl Pl' g (t * (#(F 0) + 1 + u)) (t * (#(F (Fin.succ 3)) + 1 + u)) a τ.t _ terms (σ.below ν₀)
    (fun i => F i.succ) (fun i => τ.cols (b₀, G i.succ)) (fun i x => col x ν₀ (b₀, G i.succ)) (D ∪ σ.path ν₀)
    (fun j => S (pdEmb hg h6 (.inl j))) (players_of_card_le cP pl) hg hu (fun i => hYF _) hFF hAB
    (fun i _ => pd_num (c := #(F 0)) (u := u) hg le_rfl h6 c3 (by have := one (Fin.succ_pos i); omega) le_rfl
       (wide (b₀, G i.succ)) (by have := count i; omega))
    (le_trans (Nat.mul_le_mul (c2.trans ((pw (by omega)).trans (Nat.le_mul_of_pos_left _ four_pos)))
      (by have := one (show (Fin.succ 2 : Fin 7) < Fin.succ 3 by decide); omega)) (wide (b₀, G (Fin.succ 3))))
    (fun i hi => pd_num (c := #(F (Fin.succ 3))) (u := u) hg (by omega) h6 c3
      (by have := one (Fin.succ_lt_succ_iff.2 (show (3 : Fin 6) < i from lt_of_lt_of_le (by decide) hi)); omega) le_rfl
      (wide (b₀, G i.succ)) (by have := count i; omega))
  -- Take a pseudorandom array of such forms T, plus errors `Er`.
  have d3 {a b c d : Fin 7} (p : a ≠ d) (q : b ≠ d) (r : c ≠ d) : Disjoint (F a ∪ F b ∪ F c) (F d) :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dj p, dj q⟩, dj r⟩
  obtain ⟨T, Er, tf, few, prf⟩ :=
    ar _ _ _ _ (F 0) Dl Z rD rZ (d3 (by decide) (by decide) (by decide)) (d3 (by decide) (by decide) (by decide))
    (dj (by decide)) (dj (by decide)) (dj (by decide)) (d3 (by decide) (by decide) (by decide)).symm (dj (by decide))
    (dj (by decide)) (dj (by decide)) rfl rfl
  -- A table that is blind to the path and to t columns of a segment is blind to the path of a child.
  have up (i : Fin 7) (T : Finset (Fin (τ.cols (b₀, G i)))) (hT : #T = τ.t) :
      Bl (D ∪ σ.path ν₀ ∪ Keys.Node.columns (F i) (fun x => col x ν₀ (b₀, G i)) T) ≤
        ⨆ (ν' : τ.Node) (_ : σ.depth ν' = σ.depth ν₀ + 1), Bl (D ∪ σ.path ν') := by
    refine le_iSup₂_of_le (child ν₀ ⟨(b₀, G i), T, hT⟩ (unused i) hb) rfl (Bl_antitone fun x => ?_)
    simp only [mem_union, Keys.Node.columns, mem_filter, hF, σ, mem_path_child, or_assoc]
    exact id
  -- Split the forms, and split the errors on `F 0`.
  have s1 := pdSplits.mono (f := fun al be k => T (addr (al, be)) k) (fac _ fun al be k => tf _ k)
    (iSup_le fun i => iSup₂_le fun T hT => up i.succ T hT)
  have s2 := (pdSplits_of_few_ones er (D₀ := D ∪ σ.path ν₀) (t := τ.t) (fun j => S (pdEmb hg h6 (.inr j)))
      (fun x => col x ν₀ (b₀, G 0)) (hYF 0) hAB (by
      refine le_trans (Nat.mul_le_mul ?_ ?_) (wide (b₀, G 0))
      · have := (Nat.pow_le_pow_left hg 2).trans (pw (Nat.le_add_left 2 ((g + 1) * τ.h)))
        omega
      · have := (card_le_card (subY 0)).trans (Nat.le_mul_of_pos_left _ g0)
        omega) (fun al be k => Er (addr (al, be)) k) fun al be k => few _ k).mono
          (iSup_le fun _ => iSup₂_le fun T hT => up 0 T hT)
  -- Put the two lists of products together.
  obtain ⟨P, Q, hP, hQ, rest⟩ := pdSplits.extend (S := S) (pdEmb hg h6) (pdSplits.add s1 s2)
  refine ⟨fun al be k x => T (addr (al, be)) k x + Er (addr (al, be)) k x, P, Q, ?_,
    fun j al k => Bl.mono (hP j al k) ?_, fun j be k => Bl.mono (hQ j be k) ?_,
    fun j al => HasCirc.table _, fun j be => HasCirc.table _, rest⟩
  · exact prf.restrict ha
  · grind [System.la]
  · grind [System.la]

end NoisyParity
