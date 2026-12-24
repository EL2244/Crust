import BlockCiphers.SumsOfProducts.NormalForm.ComputingDealingsAndHalvings
import BlockCiphers.SumsOfProducts.NormalForm.RefereeGameAtNode

/-! At one node in the tree of referee games, the common tuple of functions and the children's tuples (`UWord`) are
computable in polynomial time (`Teams.exists_node_step`). Each team's tuple is halved among the children, and three
dealings then split the parts and the shifts of the two masks into common parts and team parts. -/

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
  {L L' : α → Type} [∀ a, Coded (L a)] [∀ a, Fintype (L a)] [∀ a, Coded (L' a)] [∀ a, Fintype (L' a)]

/-- The words `u` at a node, obtained by first halving and then dealing. -/
theorem Teams.exists_halving_word (h : Teams e U V team c N) (hN : d * Δ ≤ N) (hι : Listed e ι) (hκ : Listed e κ)
    {B : ∀ a, J a → Set (K a)} (hB : ∀ a j, B a j ⊆ team a j) {C : ∀ a, J a → κ a → Set (K a)}
    (eC : PDec (ext (ext (ext e J) fun p => κ p.1) fun p => K p.1.1) fun p => p.2 ∈ C p.1.1.1 p.1.1.2 p.1.2)
    (hC : ∀ a j, Pairwise fun k k' => Disjoint (C a j k) (C a j k')) (hCB : ∀ a j k, C a j k ⊆ B a j)
    {y : ∀ a, J a → ι a → Ω a → F2} (ey : PEval (ext (ext e J) fun p => ι p.1) fun p => y p.1.1 p.1.2 p.2)
    (hy : ∀ a j i, y a j i ∈ Missed (U a) (V a) Δ d (B a j) D) :
    ∃ (Ψ : ∀ a, Set (Ω a → F2)) (u : ∀ a, J a → κ a × ι a → Ω a → F2),
      UWord e (fun a => Fintype.card (κ a × ι a) * Fintype.card (X a)) Ψ ∧
      PEval (ext (ext e J) fun p => κ p.1 × ι p.1) (fun p => u p.1.1 p.1.2 p.2) ∧
      ∀ a, Ψ a ⊆ Missed (U a) (V a) Δ d ∅ 0 ∧ (∀ j p, u a j p ∈ Submodule.span F2 (Ψ a)) ∧
        (∀ j k p, k ≠ p.1 → u a j p ∈ Missed (U a) (V a) Δ d (C a j k) (D / 2)) ∧
        ∀ j k i, nodeRest (y a j) (u a j) i ∈ Missed (U a) (V a) Δ d (C a j k) (D / 2) := by
  have down : PTree (ext (ext e J) fun p => ι p.1) fun p => e p.1.1 := ptree_ext.pull _ ptree_ext
  obtain ⟨z, ez, hz⟩ := (h.pull _ down).exists_halving (hκ.pull _ down) (B := fun p => B p.1.1 p.1.2)
    (C := fun p => C p.1.1 p.1.2) (by ptime) (fun p => hC _ _) (fun p => hCB _ _) ey fun p => hy _ _ _
  obtain ⟨Ψ, u, eΨ, eu, hu⟩ := h.exists_dealing_word hN (hκ.prod hι) (Z := fun a j p => z ⟨⟨a, j⟩, p.2⟩ p.1)
    (by dsimp only [PEval] at ez ⊢; ptime) fun a j p => (hz ⟨⟨a, j⟩, p.2⟩).1 p.1
  have half (a j i) := Missed.halving_of_add (fun k => (hCB a j k).trans (hB a j)) (hz ⟨⟨a, j⟩, i⟩).2.1
    (hz ⟨⟨a, j⟩, i⟩).2.2 fun k => (hu a).2.2 j (k, i)
  exact ⟨Ψ, u, eΨ, eu, fun a => ⟨(hu a).1, (hu a).2.1, fun j k p => (half a j p.2).1 k p.1,
    fun j k i => (half a j i).2 k⟩⟩

section Eval

variable {R : ∀ a, ι a → κ a × ι a → L a → F2} {R' : ∀ a, ι a → ι a ⊕ L a → L' a → F2} {y : ∀ a, ι a → Ω a → F2}
  {u : ∀ a, κ a × ι a → Ω a → F2} {ζ : ∀ a, L a → Ω a → F2} {ζ' : ∀ a, κ a × L' a → Ω a → F2}

theorem PEval.bilinearWord {R : ∀ a, ι a → κ a → L a → F2} {t : ∀ a, ι a → Ω a → F2} {u : ∀ a, κ a → Ω a → F2}
    (hκ : Listed e κ) (hR : PTime e R) (et : PEval (ext e ι) fun p => t p.1 p.2)
    (eu : PEval (ext e κ) fun p => u p.1 p.2) :
    PEval (ext e L) fun p => bilinearWord (bilinOf (R p.1)) (t p.1) (u p.1) p.2 := by
  have hι := hR.listed
  simp only [PEval, NormalForm.bilinearWord, bilinOf_apply] at et eu ⊢
  ptime

omit [∀ a, Fintype (ι a)] in
theorem PEval.nodeRest (hκ : Listed e κ) (ey : PEval (ext e ι) fun p => y p.1 p.2)
    (eu : PEval (ext e fun a => κ a × ι a) fun p => u p.1 p.2) :
    PEval (ext e ι) fun p => nodeRest (y p.1) (u p.1) p.2 := by
  simp only [PEval, NormalForm.nodeRest, Pi.add_apply, Finset.sum_apply] at ey eu ⊢
  ptime

theorem PEval.refereeShift (hκ : Listed e κ) (hR : PTime e R) (ey : PEval (ext e ι) fun p => y p.1 p.2)
    (eu : PEval (ext e fun a => κ a × ι a) fun p => u p.1 p.2) :
    PEval (ext e L) fun p => refereeShift (bilinOf (R p.1)) (y p.1) (u p.1) p.2 :=
  PEval.bilinearWord (t := fun a => NormalForm.nodeRest (y a) (u a)) (hκ.prod hR.listed) hR (.nodeRest hκ ey eu) eu

theorem PEval.masked (hκ : Listed e κ) (hR : PTime e R) (ey : PEval (ext e ι) fun p => y p.1 p.2)
    (eu : PEval (ext e fun a => κ a × ι a) fun p => u p.1 p.2) (eζ : PEval (ext e L) fun p => ζ p.1 p.2) :
    PEval (ext e fun a => ι a ⊕ L a) fun p => Sum.elim (NormalForm.nodeRest (y p.1) (u p.1))
      (fun l => NormalForm.refereeShift (bilinOf (R p.1)) (y p.1) (u p.1) l + ζ p.1 l) p.2 :=
  (PEval.nodeRest hκ ey eu).sumElim (w := fun a => NormalForm.nodeRest (y a) (u a))
    (w' := fun a l => NormalForm.refereeShift (bilinOf (R a)) (y a) (u a) l + ζ a l) ((PEval.refereeShift hκ hR ey eu).add eζ)

theorem PEval.playerShift (hκ : Listed e κ) (hL : Listed e L) (hR : PTime e R) (hR' : PTime e R')
    (ey : PEval (ext e ι) fun p => y p.1 p.2) (eu : PEval (ext e fun a => κ a × ι a) fun p => u p.1 p.2)
    (eζ : PEval (ext e L) fun p => ζ p.1 p.2) :
    PEval (ext e fun a => κ a × L' a) fun p =>
      playerShift (bilinOf (R p.1)) (bilinOf (R' p.1)) (y p.1) (u p.1) (ζ p.1) p.2 := by
  have hι := hR.listed
  have etw := PEval.masked hκ hR ey eu eζ
  have shift := PEval.bilinearWord (e := ext e κ) (t := fun p i => u p.1 (p.2, i))
    (u := fun p => Sum.elim (NormalForm.nodeRest (y p.1) (u p.1)) fun l =>
      NormalForm.refereeShift (bilinOf (R p.1)) (y p.1) (u p.1) l + ζ p.1 l) ((hι.sum hL).pull _ ptree_ext)
    (hR'.pull _ ptree_ext) (by dsimp only [PEval] at eu ⊢; ptime) (etw.pull _ (ptree_ext.ext_map _))
  exact shift.pull (fun p : Σ a, κ a × L' a => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
    ((ptree_ext.node PTime.var.fst).node PTime.var.snd)

theorem PEval.nodeWord [∀ a, DecidableEq (κ a)] (hκ : Listed e κ) (hL : Listed e L) (hR : PTime e R) (hR' : PTime e R')
    (ey : PEval (ext e ι) fun p => y p.1 p.2) (eu : PEval (ext e fun a => κ a × ι a) fun p => u p.1 p.2)
    (eζ : PEval (ext e L) fun p => ζ p.1 p.2) (eζ' : PEval (ext e fun a => κ a × L' a) fun p => ζ' p.1 p.2) :
    PEval (ext (ext e κ) fun p => (ι p.1 ⊕ L p.1) ⊕ (κ p.1 × L' p.1) ⊕ (κ p.1 × ι p.1)) fun p =>
      nodeWord (bilinOf (R p.1.1)) (bilinOf (R' p.1.1)) (y p.1.1) (u p.1.1) (ζ p.1.1) (ζ' p.1.1) p.1.2 p.2 := by
  have down : PTree (ext e κ) fun p => e p.1 := ptree_ext
  have etw := PEval.masked hκ hR ey eu eζ
  have eu' : PEval (ext (ext e κ) fun p => κ p.1 × ι p.1) fun p => if p.2.1 = p.1.2 then 0 else u p.1.1 p.2 := by
    simp only [PEval, ite_apply, Pi.zero_apply] at eu ⊢
    ptime
  have rest := PEval.sumElim (e := ext e κ) (w' := fun p (q : κ p.1 × ι p.1) => if q.1 = p.2 then 0 else u p.1 q)
    (w := fun p q => NormalForm.playerShift (bilinOf (R p.1)) (bilinOf (R' p.1)) (y p.1) (u p.1) (ζ p.1) q + ζ' p.1 q)
    (((PEval.playerShift hκ hL hR hR' ey eu eζ).add eζ').pull _ (down.ext_map _)) eu'
  let w (p : Σ a, κ a) := NormalForm.nodeWord (bilinOf (R p.1)) (bilinOf (R' p.1)) (y p.1) (u p.1) (ζ p.1) (ζ' p.1) p.2
  refine PTime.congr (PEval.sumElim (e := ext e κ) (w := fun p s => w p (.inl s)) (w' := fun p s => w p (.inr s))
    (etw.pull _ (down.ext_map _)) rest) ?_
  rintro ⟨⟨p, s | s⟩, x⟩ <;> rfl

end Eval

/-- A single node: the words of its children and the common words of three dealings. -/
theorem Teams.exists_node_step [∀ a, DecidableEq (κ a)] (h : Teams e U V team c N) (hN : 3 * d * Δ ≤ N)
    (hκ : Listed e κ) (hL : Listed e L) (hL' : Listed e L') {R : ∀ a, ι a → κ a × ι a → L a → F2}
    {R' : ∀ a, ι a → ι a ⊕ L a → L' a → F2} (hR : PTime e R) (hR' : PTime e R')
    (href : ∀ a, IsReferee (bilinOf (R a)) (bilinOf (R' a)))
    {B : ∀ a, J a → Set (K a)} (hB : ∀ a j, B a j ⊆ team a j) {C : ∀ a, J a → κ a → Set (K a)}
    (eC : PDec (ext (ext (ext e J) fun p => κ p.1) fun p => K p.1.1) fun p => p.2 ∈ C p.1.1.1 p.1.1.2 p.1.2)
    (hC : ∀ a j, Pairwise fun k k' => Disjoint (C a j k) (C a j k')) (hCB : ∀ a j k, C a j k ⊆ B a j)
    {y : ∀ a, J a → ι a → Ω a → F2} (ey : PEval (ext (ext e J) fun p => ι p.1) fun p => y p.1.1 p.1.2 p.2)
    (hy : ∀ a j i, y a j i ∈ Missed (U a) (V a) Δ d (B a j) D) :
    ∃ (Ψ : ∀ a, Set (Ω a → F2)) (Y : ∀ a, J a → κ a → Set (Ω a → F2)),
      UWord e (fun a => (Fintype.card (L a) + (Fintype.card (κ a × L' a) + Fintype.card (κ a × ι a))) *
        Fintype.card (X a)) Ψ ∧
      UWord (ext (ext e J) fun p => κ p.1) (fun p => Fintype.card (ι p.1.1) + Fintype.card (L p.1.1) +
        (Fintype.card (κ p.1.1 × L' p.1.1) + Fintype.card (κ p.1.1 × ι p.1.1))) (fun p => Y p.1.1 p.1.2 p.2) ∧
      ∀ a, Ψ a ⊆ Missed (U a) (V a) Δ (3 * d) ∅ 0 ∧
        (∀ j k, Y a j k ⊆ Missed (U a) (V a) Δ (3 * d) (C a j k) (D / 2)) ∧
        ∀ j, SplitsAdd (Ψ a) (Set.range (y a j)) (Y a j) := by
  have hN' {d' : ℕ} (le : d' ≤ 3 * d) : d' * Δ ≤ N := (Nat.mul_le_mul_right Δ le).trans hN
  have hι := hR.listed
  have down : PTree (ext e J) fun p => e p.1 := ptree_ext
  have hκ' := hκ.pull _ down
  have hL₁ := hL.pull _ down
  have hR₁ := hR.pull _ down
  have hR₁' := hR'.pull _ down
  obtain ⟨Ψ₁, u, eΨ₁, eu, hu⟩ := h.exists_halving_word (hN' (by omega)) hι hκ hB eC hC hCB ey hy
  have hu₀ (a j p) : u a j p ∈ Missed (U a) (V a) Δ d ∅ 0 := Submodule.span_le.2 (hu a).1 ((hu a).2.1 j p)
  have hy₀ (a j i) : y a j i ∈ Missed (U a) (V a) Δ d ∅ 0 := Missed.le_empty (hy a j i)
  obtain ⟨Ψ₂, ζ, eΨ₂, eζ, hζ⟩ := h.exists_dealing_word (hN' (d' := d + d) (by omega)) hL
    (Z := fun a j => refereeShift (bilinOf (R a)) (y a j) (u a j))
    (PEval.refereeShift (y := fun p => y p.1 p.2) (u := fun p => u p.1 p.2) hκ' hR₁ ey eu)
    fun a j => refereeShift_mem (hy₀ a j) (hu₀ a j)
  obtain ⟨Ψ₃, ζ', eΨ₃, eζ', hζ'⟩ := h.exists_dealing_word (hN' (d' := d + (d + d)) (by omega)) (hκ.prod hL')
    (Z := fun a j => playerShift (bilinOf (R a)) (bilinOf (R' a)) (y a j) (u a j) (ζ a j))
    (PEval.playerShift (y := fun p => y p.1 p.2) (u := fun p => u p.1 p.2) (ζ := fun p => ζ p.1 p.2)
      hκ' hL₁ hR₁ hR₁' ey eu eζ)
    fun a j => playerShift_mem (hy₀ a j) (hu₀ a j) ((hζ a).2.2 j)
  refine ⟨fun a => Ψ₂ a ∪ (Ψ₃ a ∪ Ψ₁ a),
    fun a j k => Set.range (nodeWord (bilinOf (R a)) (bilinOf (R' a)) (y a j) (u a j) (ζ a j) (ζ' a j) k),
    (eΨ₂.union (eΨ₃.union eΨ₁)).mono fun a => by simp only [add_mul, le_refl],
    .range (by ptime) (PEval.nodeWord (y := fun p => y p.1 p.2) (u := fun p => u p.1 p.2) (ζ := fun p => ζ p.1 p.2)
      (ζ' := fun p => ζ' p.1 p.2) hκ' hL₁ hR₁ hR₁' ey eu eζ eζ') fun p => by simp only [Fintype.card_sum, le_refl],
    fun a => ⟨Set.union_subset ?_ (Set.union_subset ?_ ?_), fun j k => Set.range_subset_iff.2 (nodeWord_mem
      (fun k => (hCB a j k).trans (hB a j)) ((hu a).2.2.1 j) ((hu a).2.2.2 j) ((hζ a).2.2 j) ((hζ' a).2.2 j) k),
    fun j => (href a).splitsAdd (fun p => Submodule.span_mono ?_ ((hu a).2.1 j p))
      (fun l => Submodule.span_mono Set.subset_union_left ((hζ a).2.1 j l))
      fun p => Submodule.span_mono ?_ ((hζ' a).2.1 j p)⟩⟩
  · exact (hζ a).1.trans (Missed.mono (by omega) le_rfl le_rfl)
  · exact (hζ' a).1.trans (Missed.mono (by omega) le_rfl le_rfl)
  · exact (hu a).1.trans (Missed.mono (by omega) le_rfl le_rfl)
  · exact Set.subset_union_right.trans Set.subset_union_right
  · exact Set.subset_union_left.trans Set.subset_union_right

end Pke.UNormalForm
