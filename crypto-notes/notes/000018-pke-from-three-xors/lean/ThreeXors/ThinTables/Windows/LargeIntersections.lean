import ThreeXors.Pads.Tree.CompatibleSegments
import ThreeXors.ThinTables.Windows.DimensionBound
import Foundations.Prob.Sample

/-! # Random labels and columns give large intersections

A form of Theorem 18.14(c). Every coordinate draws a random label and, for each node, a random column. Given a
consistent term of at most κ literals, each zone has a segment (`Floor`) that is compatible with the nodes of the term.
A coordinate of that segment lies in the set of the term with a probability that is not too small, and the segment is so
long that many do. A union bound over the terms shows that the system is κ-wise w-intersecting with probability at least
1/2 (`rare_not_meets`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

variable {Nd : Type} {C : Codes} {ka m : ℕ}

/-- The randomness used to sample a label. -/
abbrev Codes.Coins (C : Codes) : Type :=
  (C.Region → C.Area) × (C.Region × C.Area × C.Chunk → Bool) × (C.Plain → Bool) × (C.Part → Option C.Cell)

/-- The label that the coins determine. -/
def Codes.Coins.label (ω : C.Coins) : C.Label :=
  ⟨ω.1, fun c j a => ω.2.1 (c, j, a), ω.2.2.1, ω.2.2.2⟩

/-- A random label satisfies a consistent term of at most κ literals with probability at least (4m²)^(−κ), where m
bounds the numbers of regions and of parts. It is enough that it agrees with one satisfying label at the few places that
the term reads. -/
theorem pow_le_pr_holds (area : Fintype.card C.Area ≤ m) (cell : Fintype.card C.Cell < m) {L : Finset (Lit Nd C)}
    (hL : #L ≤ ka) (h : NoClash L) :
    (1 / (4 * m ^ 2) : ℝ) ^ ka ≤ (unif C.Coins).pr fun ω => ∀ l ∈ L, l.Holds ω.label := by
  -- Fix a label ω₀ that satisfies the term.
  obtain ⟨ω₀, h₀⟩ := noClash_iff_exists_label.1 h
  -- The term reads each of the four maps of a label at no more than κ places, and the maps are independent.
  have h1 := pow_le_pr_agree hL area (fun | .reg _ c _ _ => some c | _ => none) ω₀.area
  have h2 := pow_le_pr_agree hL Fintype.card_bool.le (fun | .reg _ c j a => some (c, j, a) | _ => none)
    fun v => ω₀.half v.1 v.2.1 v.2.2
  have h3 := pow_le_pr_agree hL Fintype.card_bool.le (fun | .plain _ y => some y | _ => none) ω₀.plain
  have h4 := pow_le_pr_agree hL (Fintype.card_option.trans_le cell) (fun | .part _ p _ => some p | _ => none) ω₀.cell
  have all := mul_le_pr_unif_and h1 (mul_le_pr_unif_and h2 (mul_le_pr_unif_and h3 h4 (by positivity)) (by positivity))
    (by positivity)
  refine le_trans (le_of_eq ?_) (all.trans (Law.pr_mono _ fun ω ⟨e1, e2, e3, e4⟩ l hl => ?_))
  · simp only [← mul_pow]
    congr 1
    push_cast
    ring
  -- A label that agrees with ω₀ at these places satisfies the term as well.
  · have := h₀ l hl
    cases l with
    | node ν => trivial
    | reg s c j a => exact ⟨(e1 _ hl _ rfl).trans this.1, (e2 _ hl _ rfl).trans this.2⟩
    | plain s y => exact (e3 _ hl _ rfl).trans this
    | part s p i => exact (congrArg (· = some i) (e4 _ hl _ rfl)).to_iff.trans this

open Classical in
/-- The nodes among the literals of the term L. -/
noncomputable def nodes (L : Finset (Lit Nd C)) : Finset Nd := L.preimage .node fun _ _ _ _ => Lit.node.inj

theorem card_nodes_le (L : Finset (Lit Nd C)) : #(nodes L) ≤ #L :=
  card_le_card_of_injOn .node (fun _ h => mem_preimage.1 h) fun _ _ _ _ => Lit.node.inj

namespace Shape

variable {τ : Shape}

theorem cols_pos (φ : τ.Floor) : 0 < τ.cols φ := τ.t_pos.trans_le (τ.t_le φ)

instance (φ : τ.Floor) : Nonempty (Fin (τ.cols φ)) := ⟨⟨0, cols_pos φ⟩⟩

/-- A coordinate in the segment φ with the columns `col` lies in the set of the node ν: either a step of ν picks its
column, or the segment is below ν. -/
def InSetOfNode (φ : τ.Floor) (col : τ.Node → ∀ φ, Fin (τ.cols φ)) (ν : τ.Node) : Prop :=
  (∃ μ T, Takes ν μ ⟨φ, T⟩ ∧ col μ φ ∈ T.1) ∨ Below φ ν

/-- In a segment that is compatible with at most κ nodes, random columns put a coordinate into the sets of all of them
with probability at least (t/K)^κ, where a step picks t of the K columns. -/
theorem pow_le_pr_inSetOfNode {N : Finset τ.Node} (hN : #N ≤ ka) {φ : τ.Floor} (h : Compatible N φ) :
    (τ.t / τ.cols φ : ℝ) ^ ka ≤ (unif (τ.Node → ∀ φ, Fin (τ.cols φ))).pr fun col => ∀ ν ∈ N, InSetOfNode φ col ν := by
  obtain ⟨W, T, hW, h⟩ := h
  refine (pow_le_pr_forall_mem (E := fun μ c => c φ ∈ (T μ).1) (hW.trans hN) (by positivity)
    (div_le_one_of_le₀ (Nat.cast_le.2 (τ.t_le φ)) (by positivity)) fun μ _ => ?_).trans
    (Law.pr_mono _ fun col hc ν hν => (h ν hν).symm.imp_left fun ⟨μ, hμ, e⟩ => ⟨μ, _, e, hc μ hμ⟩)
  rw [← pr_law (fun c : ∀ φ, Fin (τ.cols φ) => c φ) (· ∈ (T μ).1), law_apply, pr_unif]
  simp [(T μ).2]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A coordinate lies in the set of a term if its label satisfies the term and it lies in the sets of the term's
nodes. -/
theorem mem_meet_system {floor : X → τ.Floor} {label : X → C.Label} {col : X → τ.Node → ∀ φ, Fin (τ.cols φ)}
    {L : Finset (Lit τ.Node C)} {x : X} (h : ∀ l ∈ L, l.Holds (label x))
    (h' : ∀ ν ∈ nodes L, InSetOfNode (floor x) (col x) ν) : x ∈ (system floor label col).meet L := by
  refine System.mem_meet.2 fun l hl => System.mem_real.2 ⟨h l hl, ?_⟩
  rintro ν rfl
  simpa [System.la, system, InSetOfNode] using h' ν (mem_preimage.2 hl)

/-- The randomness used to sample the label and the columns of a coordinate. -/
abbrev Coins (τ : Shape) (C : Codes) : Type := C.Coins × (τ.Node → ∀ φ, Fin (τ.cols φ))

/-- With probability at least 1/2, the set of every short consistent term has w coordinates in every segment that is
compatible with its nodes. The hypothesis `count` bounds the number of pairs in the union bound, and `big` says that the
segments are long enough. -/
theorem rare_card_meet_lt (floor : X → τ.Floor) {w T : ℕ}
    (area : Fintype.card C.Area ≤ m) (cell : Fintype.card C.Cell < m)
    (count : Fintype.card τ.Floor * (Fintype.card (Lit τ.Node C) + 1) ^ ka ≤ 2 ^ T)
    (big : ∀ φ, 8 * (T + w + 2) * (4 * m ^ 2 * τ.cols φ) ^ (2 * ka) ≤ #{x | floor x = φ} * τ.t ^ (2 * ka)) :
    Rare 1 fun ω : X → τ.Coins C => ∃ (φ : τ.Floor) (L : Finset (Lit τ.Node C)), #L ≤ ka ∧ NoClash L ∧
      Compatible (nodes L) φ ∧
        #{x ∈ (system floor (fun x => (ω x).1.label) fun x => (ω x).2).meet L | floor x = φ} < w := by
  classical
  -- Apply a tail bound to each pair of a term and a compatible segment, and take the union bound. A coordinate is good
  -- for the pair if its label satisfies the term and its columns put it into the sets of the term's nodes.
  have rare := rare_exists_card_lt (X := X) (Ω := τ.Coins C) (T := T) (w := w)
    (s := {j ∈ (univ : Finset τ.Floor) ×ˢ ({L | #L ≤ ka} : Finset (Finset (Lit τ.Node C))) |
      NoClash j.2 ∧ Compatible (nodes j.2) j.1})
    ((card_filter_le ..).trans <| (card_product ..).trans_le <|
      (Nat.mul_le_mul_left _ (card_filter_card_le ka)).trans count)
    (fun j => {x | floor x = j.1}) (fun j ω => (∀ l ∈ j.2, l.Holds ω.1.label) ∧ ∀ ν ∈ nodes j.2, InSetOfNode j.1 ω.2 ν)
    (p := fun j => (1 / (4 * m ^ 2)) ^ ka * (τ.t / τ.cols j.1) ^ ka) (fun _ _ => by positivity)
    (fun j hj => by
      simp only [mem_filter, mem_product, mem_univ, true_and] at hj
      exact mul_le_pr_unif_and (pow_le_pr_holds area cell hj.1 hj.2.1)
        (pow_le_pr_inSetOfNode ((card_nodes_le _).trans hj.1) hj.2.2) (by positivity))
    fun j _ => by
      have hm : 0 < m := Nat.zero_lt_of_lt cell
      have := cols_pos j.1
      rw [← mul_pow, ← pow_mul', div_mul_div_comm, one_mul, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact_mod_cast big j.1
  -- The good coordinates lie in the set of the term.
  refine rare.mono fun ω ⟨φ, L, hL, h, h', lt⟩ => ⟨(φ, L), by simp [*], lt_of_le_of_lt (card_le_card fun x hx => ?_) lt⟩
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨rfl, e, e'⟩ := hx
  exact ⟨mem_meet_system e e', rfl⟩

/-- A form of Theorem 18.14(c): with probability at least 1/2, random labels and columns give a κ-wise w-intersecting
system. The hypotheses `blocks` and `floors` provide enough tiers, and enough segments in each, for every zone to have a
compatible segment. -/
theorem rare_not_meets {τ : Shape} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] (floor : X → τ.Floor)
    {ka w T m : ℕ} (blocks : ka < τ.half) (floors : ka * τ.h + ka ^ 2 < τ.steps + τ.h)
    (area : Fintype.card C.Area ≤ m) (cell : Fintype.card C.Cell < m)
    (count : Fintype.card τ.Floor * (Fintype.card (Lit τ.Node C) + 1) ^ ka ≤ 2 ^ T)
    (big : ∀ φ, 8 * (T + w + 2) * (4 * m ^ 2 * τ.cols φ) ^ (2 * ka) ≤ #{x | floor x = φ} * τ.t ^ (2 * ka)) :
    Rare 1 fun ω : X → τ.Coins C => ¬(system floor (fun x => (ω x).1.label) fun x => (ω x).2).Meets ka w := by
  refine (rare_card_meet_lt floor area cell count big).mono fun ω h => by_contra fun all => h fun z L hL clash => ?_
  -- The zone has a segment that is compatible with the nodes of the term, and w of its coordinates lie in the set of
  -- the term.
  obtain ⟨φ, zone, compatible⟩ := exists_compatible blocks floors ((card_nodes_le L).trans hL) (z = .low)
  refine (not_lt.1 fun lt => all ⟨φ, L, hL, clash, compatible, lt⟩).trans (card_le_card fun x hx => ?_)
  obtain ⟨meet, rfl⟩ := mem_filter.1 hx
  refine mem_inter.2 ⟨?_, meet⟩
  cases z
  · simpa [System.zone, system] using zone
  · simpa [System.zone, system] using zone
  · exact mem_univ x

/-- In particular, some labels and columns give a κ-wise w-intersecting system. -/
theorem exists_meets {τ : Shape} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] (floor : X → τ.Floor)
    {ka w T m : ℕ} (blocks : ka < τ.half) (floors : ka * τ.h + ka ^ 2 < τ.steps + τ.h)
    (area : Fintype.card C.Area ≤ m) (cell : Fintype.card C.Cell < m)
    (count : Fintype.card τ.Floor * (Fintype.card (Lit τ.Node C) + 1) ^ ka ≤ 2 ^ T)
    (big : ∀ φ, 8 * (T + w + 2) * (4 * m ^ 2 * τ.cols φ) ^ (2 * ka) ≤ #{x | floor x = φ} * τ.t ^ (2 * ka)) :
    ∃ label col, (system (C := C) floor label col).Meets ka w :=
  let ⟨_, h⟩ := exists_not_of_rare (rare_not_meets floor blocks floors area cell count big)
  ⟨_, _, not_not.1 h⟩

end Shape

end Pke.Keys
