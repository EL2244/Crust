import ThreeXors.Compression.RunningTime.PolynomialTimeCompression
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.TermsInRowWindows
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings

/-! # Random labels and columns give large intersections

This is Theorem 18.14(c). A consistent term of κ literals has a compatible segment in each zone. Each coordinate of that
segment lies in the set of the term with a probability that is not too small, and the segment has so many coordinates
that enough of them do. Rejection sampling then lowers the probability of failure from 1/2 to 2^-J. -/

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.Keys.Shape Pke.IndependentFactors Pke.IndependentFactors.Time Unif Pke.Schemes Classical

variable {Nd : Type} {C : Codes} {ka m : ℕ} {τ : Shape}

/-- The nodes among the literals of a term. -/
def nodesOfTerm (L : Finset (Lit Nd C)) : Finset Nd := L.preimage .node fun _ _ _ _ => Lit.node.inj

/-- The literals of a term that are not nodes. These are conditions on the label of a coordinate. -/
def labelLiterals (L : Finset (Lit Nd C)) : Finset (Lit Nd C) := L.filter fun l => ¬∃ ν, l = .node ν

theorem card_nodesOfTerm_add_card_labelLiterals_le (L : Finset (Lit Nd C)) :
    #(nodesOfTerm L) + #(labelLiterals L) ≤ #L := by
  rw [← card_filter_add_card_filter_not (s := L) fun l => ∃ ν, l = .node ν]
  have : #(nodesOfTerm L) ≤ #(L.filter fun l => ∃ ν, l = .node ν) :=
    card_le_card_of_injOn .node (fun ν h => mem_filter.2 ⟨mem_preimage.1 h, ν, rfl⟩) fun _ _ _ _ => Lit.node.inj
  exact Nat.add_le_add_right this _

/-- A coordinate of the segment φ with the columns `col` lies in the set of the node ν: it is on the path of ν, or below
ν. -/
def LiesInNode (φ : τ.Floor) (col : τ.Node → ∀ φ, Fin (τ.cols φ)) (ν : τ.Node) : Prop :=
  (∃ μ T, Takes ν μ ⟨φ, T⟩ ∧ col μ φ ∈ T.1) ∨ Below φ ν

/-- A coordinate of a compatible segment lies in the sets of all the nodes in N with probability at least (t / K)^#N,
where a step picks t of the K columns. -/
theorem pr_liesInNode {N : Finset τ.Node} {φ : τ.Floor} (h : Compatible N φ) :
    (τ.t / τ.cols φ : ℝ) ^ #N ≤ (unif (τ.Node → ∀ φ, Fin (τ.cols φ))).pr fun col => ∀ ν ∈ N, LiesInNode φ col ν := by
  obtain ⟨W, T, hW, h⟩ := h
  refine (pow_le_pr_forall_mem (E := fun μ c => c φ ∈ (T μ).1) hW (by positivity)
    (div_le_one_of_le₀ (Nat.cast_le.2 (τ.t_le φ)) (by positivity)) fun μ _ => ?_).trans
    (Law.pr_mono _ fun col hc ν hν => (h ν hν).symm.imp_left fun ⟨μ, hμ, e⟩ => ⟨μ, _, e, hc μ hμ⟩)
  rw [← pr_law (fun c : ∀ φ, Fin (τ.cols φ) => c φ) (· ∈ (T μ).1), law_apply, pr_unif]
  simp [(T μ).2]

/-- A coordinate of a compatible segment with t y columns lies in the set of a consistent term of κ literals with
probability at least y^-κ. -/
theorem pr_coordinate_in_term (area : Fintype.card C.Area ≤ m) (cell : Fintype.card C.Cell < m)
    {L : Finset (Lit τ.Node C)} (hL : #L ≤ ka) (clash : NoClash L) {φ : τ.Floor} (h : Compatible (nodesOfTerm L) φ)
    {y : ℕ} (cols : τ.cols φ = τ.t * y) (hy : 4 * m ^ 2 ≤ y) :
    1 / ((y ^ ka : ℕ) : ℝ) ≤ (unif (τ.Coins C)).pr fun ω =>
      (∀ l ∈ labelLiterals L, l.Holds ω.1.label) ∧ ∀ ν ∈ nodesOfTerm L, LiesInNode φ ω.2 ν := by
  have hm : 0 < m := Nat.zero_lt_of_lt cell
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have one : (1 : ℝ) ≤ y := by exact_mod_cast yp
  have a : (1 / y : ℝ) ≤ 1 / (4 * m ^ 2) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy)
  have b : (τ.t / τ.cols φ : ℝ) = 1 / y := by
    have : (τ.t : ℝ) ≠ 0 := by exact_mod_cast τ.t_pos.ne'
    rw [cols]; push_cast; field_simp
  have lies := pr_liesInNode h
  rw [b] at lies
  refine le_trans ?_ (mul_le_pr_unif_and (le_trans (pow_le_pow_left₀ (by positivity) a _)
    (pow_le_pr_holds area cell le_rfl (clash.mono (@filter_subset _ _ (_) _)))) lies (by positivity))
  rw [← pow_add, Nat.cast_pow, ← one_div_pow]
  exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ one (by positivity))
    (by have := card_nodesOfTerm_add_card_labelLiterals_le L; unfold labelLiterals at this; omega)

/-- **Theorem 18.14(c).** If each segment with t y columns has at least 2 y^κ (1 + T + w) coordinates, where 2^T bounds
the number of pairs of a segment and a term, then the set system is κ-wise w-intersecting with probability at least
1/2. -/
theorem rare_not_meets' {X : Type} [Fintype X] [DecidableEq X] (floor : X → τ.Floor) {w T : ℕ} (blocks : ka < τ.half)
    (floors : ka * τ.h + ka ^ 2 < τ.steps + τ.h) (area : Fintype.card C.Area ≤ m) (cell : Fintype.card C.Cell < m)
    (count : Fintype.card τ.Floor * (Fintype.card (Lit τ.Node C) + 1) ^ ka ≤ 2 ^ T)
    (big : ∀ φ, ∃ y, τ.cols φ = τ.t * y ∧ 4 * m ^ 2 ≤ y ∧ 2 * y ^ ka * (1 + T + w) ≤ #{x | floor x = φ}) :
    Rare 1 fun ω : X → τ.Coins C => ¬(system floor (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka w := by
  -- For a pair j of a segment and a term, `E j` says that a coordinate of the segment lies in the set of the term.
  let E (j : τ.Floor × Finset (Lit τ.Node C)) (ω : τ.Coins C) :=
    (∀ l ∈ labelLiterals j.2, l.Holds ω.1.label) ∧ ∀ ν ∈ nodesOfTerm j.2, LiesInNode j.1 ω.2 ν
  -- By a tail bound and a union bound, every consistent term has more than w such coordinates in every compatible
  -- segment, with probability at least 1/2.
  have rare := Rare.exists_mem (T := 1) (k := T) (Ω := X → τ.Coins C)
    {j ∈ (univ : Finset τ.Floor) ×ˢ ({L | #L ≤ ka} : Finset (Finset (Lit τ.Node C))) |
      NoClash j.2 ∧ Compatible (nodesOfTerm j.2) j.1}
    ((card_filter_le ..).trans <| (card_product ..).trans_le <|
      (Nat.mul_le_mul_left _ (card_filter_card_le ka)).trans count)
    (Q := fun j ω => #{x : {x // floor x = j.1} | E j (ω x)} ≤ w) fun j hj => by
      simp only [mem_filter, mem_product, mem_univ, true_and] at hj
      obtain ⟨y, cols, hy, big⟩ := big j.1
      have hm : 0 < m := Nat.zero_lt_of_lt cell
      have tail := rare_card_le (ι := {x // floor x = j.1}) (T := 1 + T) (t := w) (E := E j)
        (Nat.pow_pos (lt_of_lt_of_le (by positivity) hy)) (pr_coordinate_in_term area cell hj.1 hj.2.1 hj.2.2 cols hy)
        (by rwa [Fintype.card_subtype])
      rw [Rare, ← law_restrict (e := ((↑) : {x // floor x = j.1} → X)) Subtype.val_injective] at tail
      exact tail
  -- Suppose so. Every zone has a segment that is compatible with the term L (Lemma 18.15(b)).
  refine rare.mono fun ω h => by_contra fun all => h fun z L hL clash => ?_
  obtain ⟨φ, zone, compatible⟩ := exists_compatible blocks floors
    (N := nodesOfTerm L) (le_trans (by have := card_nodesOfTerm_add_card_labelLiterals_le L; omega) hL) (z = .low)
  refine (not_le.1 fun le => all ⟨(φ, L), by simp [*], le⟩).le.trans
    (card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn)
  obtain ⟨x, at'⟩ := x
  obtain ⟨e, e'⟩ : E (φ, L) (ω x) := (mem_filter.1 hx).2
  show x ∈ (system floor (fun x => (ω x).1.label) fun x => (ω x).2).basicSet z L
  clear hx
  obtain rfl : floor x = φ := at'
  -- Its good coordinates lie in the zone, satisfy the conditions on labels, and lie in the sets of the nodes.
  refine mem_inter.2 ⟨?_, System.mem_meet.2 fun l hl => System.mem_real.2 ⟨?_, ?_⟩⟩
  · cases z
    · simpa [System.zone, system] using zone
    · simpa [System.zone, system] using zone
    · exact mem_univ x
  · by_cases hn : ∃ ν, l = .node ν
    · obtain ⟨ν, rfl⟩ := hn
      trivial
    · exact e l ((@mem_filter _ _ (_) _ _).2 ⟨hl, hn⟩)
  · rintro ν rfl
    simpa [System.la, system, LiesInNode] using e' ν (mem_preimage.2 hl)

/-- Rejection sampling (Lemma 29.1). If half of all labels and columns give a κ-wise w-intersecting set system, then one
can be drawn from b random bits in polynomial time, except with probability 2^-J. -/
theorem drawn_system {α : Type} {e : α → Unif.Tree} {τ : α → Shape} (hτ : VShape e τ) {X : α → Type} [∀ a, Coded (X a)]
    [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {C : α → Codes} [∀ a, (C a).IsCoded] (hC : UCodes e C)
    {floor : ∀ a, X a → (τ a).Floor} (hfloor : PTime e floor) (ka : ℕ) {w J : α → ℕ} (hw : PTime e w) (hJ : PTime e J) :
    ∃ (b : α → ℕ) (label : ∀ a, V (b a) → X a → (C a).Label)
      (col : ∀ a, V (b a) → X a → (τ a).Node → ∀ φ, Fin ((τ a).cols φ)), PTime e b ∧
      (USystem (ext e fun a => V (b a)) fun p => Shape.system (floor p.1) (label p.1 p.2) (col p.1 p.2)) ∧
      ∀ a, (Rare 1 fun ω : X a → (τ a).Coins (C a) =>
          ¬(system (floor a) (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka (w a)) →
        Rare (J a) fun y => ¬(Shape.system (floor a) (label a y) (col a y)).Meets ka (w a) := by
  have points := hfloor.listed
  have nodes := hτ.nodes
  have floors := hτ.floors
  have cols := hτ.cols
  have coins : Drawable e fun a => X a → (τ a).Coins (C a) :=
    .pi points (.prod (hC.pull _ ptree_ext).drawable_coins
      (.pi (by ptime) (.pi (by ptime) (Unif.Listed.drawable (by ptime)))))
  have system {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
      {ω : ∀ a, X (φ a) → (τ (φ a)).Coins (C (φ a))} (hω : PTime e' ω) :
      USystem e' fun a => Shape.system (floor (φ a)) (fun x => (ω a x).1.label) fun x => (ω a x).2 := by
    have hC := hC.pull φ hφ
    have := hω.listed
    exact (hτ.pull φ hφ).system hC (hfloor.pull φ hφ) (.lam this ((hC.pull _ ptree_ext).label hω.unlam.fst))
      (by ptime)
  obtain ⟨b, pick, hb, hpick, rare⟩ := coins.exists_pick
    (P := fun a ω => (Shape.system (floor a) (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka (w a))
    ((system _ ptree_ext .var).meets ka hw.weaken) hJ
  exact ⟨b, _, _, hb, system _ ptree_ext hpick, rare⟩

end Pke.GeneralProof
