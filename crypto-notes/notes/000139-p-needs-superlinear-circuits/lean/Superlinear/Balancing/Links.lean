import Superlinear.Balancing.Ports
import Superlinear.Balancing.Rerouted

/-! # Detours along short walks (the construction of Lemma 12.3)

The network has degree `D`, and the walks have length `R`. A wire has one part for each time `t` and each string of
ports, that is, for each walk that crosses it at the time `t`. Its bits are dealt out among the parts whose walks are
good. A part travels over three links (Figure 5 of the paper): from one end of the wire back to the start of its walk,
from there to the finish, and from the finish back to the other end of the wire.

The paper omits letter `t` from the string, since the wire determines it. We keep it, so every walk occurs `D` times. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Function Walks

/-! ## Dealing -/

/-- Dealing out the numbers 0, 1, 2, … in turn among the members of a set. -/
def deal {α : Type} [Nonempty α] (S : Finset α) (i : ℕ) : α :=
  if h : 0 < S.card then S.equivFin.symm ⟨i % S.card, Nat.mod_lt i h⟩ else Classical.arbitrary α

theorem deal_mem {α : Type} [Nonempty α] {S : Finset α} (h : 0 < S.card) (i : ℕ) : deal S i ∈ S := by
  rw [deal, dite_eq_left h]; exact coe_mem _

/-- Nobody gets more than one number in each round. -/
theorem card_dealt {α : Type} [Nonempty α] [DecidableEq α] {S : Finset α} (h : 0 < S.card) (n : ℕ) (x : α) :
    ((range n).filter (deal S · = x)).card ≤ n / S.card + 1 := by
  refine (card_le_card_of_injOn (· / S.card) (fun i hi => mem_range.2 (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_range.1 (mem_filter.1 hi).1).le))) fun i hi j hj round => ?_).trans (card_range _).le
  have same := (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
  simp only [deal, dite_eq_left h] at same
  exact Nat.ext_div_mod round (congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext same)))

theorem sum_comp_le_of_injOn {α β : Type} [Fintype β] {S : Finset α} (φ : α → β) (g : β → ℕ)
    (injective : Set.InjOn φ S) : ∑ x ∈ S, g (φ x) ≤ ∑ y, g y := by
  classical
  rw [← sum_image injective]
  exact sum_le_sum_of_subset (subset_univ _)

/-! ## Links and paths -/

namespace Network.Ports
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ} {D R : ℕ} [NeZero D]
  [NeZero R] (P : N.Ports (Fin D)) (A : Translations G Δ)

/-- The kind `none` is a middle link, `some (t, false)` is a first link and `some (t, true)` a last link. First and last
links are the *outer* ones. -/
abbrev LinkKind (R : ℕ) : Type := Option (Fin R × Bool)

/-- A site has one link of each kind for each node in `U` and each string of ports. -/
abbrev WalkLink (U : Type) (D R : ℕ) : Type := LinkKind R × State U (Fin D) R

/-- A link spans a whole walk, or its steps before some time, backwards, or its steps after some time. -/
def span : LinkKind R → List (Fin R)
  | none => List.finRange R
  | some (t, false) => (before t).reverse
  | some (t, true) => after t

/-- The link of the given kind that begins at the state `x`, with its site. -/
def linkAt (kind : LinkKind R) (x : State (N.Node × G) (Fin D) R) : WalkLink N.Node D R × G :=
  ((kind, x.1.1, x.2), x.1.2)

theorem linkAt_inj {kind kind' : LinkKind R} {x x' : State (N.Node × G) (Fin D) R} :
    linkAt kind x = linkAt kind' x' ↔ kind = kind' ∧ x = x' := by
  simp only [linkAt, Prod.ext_iff]
  tauto

/-- The node, with its site, at either end of a link of site 0. -/
def linkEnd (i : WalkLink N.Node D R × Bool) : N.Node × G :=
  (walk P.rot (if i.2 then span i.1.1 else []) ((i.1.2.1, 0), i.1.2.2)).1

/-- At every site, a link joins the first and the last node of the steps that it spans. -/
theorem touches_linkAt (kind : LinkKind R) (x) (side : Bool) :
    Touches (fun i => (P.linkEnd i).1) (fun i => -(P.linkEnd i).2) (linkAt kind x)
      (walk P.rot (if side then span kind else []) x).1 := by
  have shifted := P.walk_shift x.1.2 (if side then span kind else []) (x.1.1, 0) x.2
  simp only [zero_add, Prod.mk.eta] at shifted
  rw [shifted]
  exact ⟨side, rfl, by simp only [linkAt, linkEnd]; abel⟩

/-- The detours along walks of length `R`, for nodes that have at most `M` bits.

A wire has `R * D ^ R` parts, of which at least half are good. An outer link has room for one part of each of the `D`
wires at a node, and a middle link has `4 * R` times as much room. -/
abbrev detours (R M : ℕ) [NeZero R] : Detours N where
  Link := WalkLink N.Node D R
  Part := Fin R × (Fin R → Fin D)
  node i := (P.linkEnd i).1
  offset i := -(P.linkEnd i).2
  capacity l := (l.1.elim (4 * R) fun _ => 1) * (2 * M + R * D ^ R * D) / (R * D ^ R)
  path w p hop := hop.elim (linkAt none (start P.rot (P.socket (w, false)) p.1 p.2))
    fun side => linkAt (some (p.1, side)) ((P.socket (w, side)).1, p.2)
  path_shift e a b p hop := by
    cases hop
    · simp only [Option.elim, start_shift]; rfl
    · simp only [Option.elim, ← socket_shift]; rfl
  path_ends w p side := P.touches_linkAt _ _ false
  path_middle w p
    | none => ⟨_, P.touches_linkAt _ _ false, P.touches_linkAt _ _ false⟩
    | some false => ⟨_, P.touches_linkAt _ _ true,
        (walk_update P.rot 0 (notMem_before p.1) (P.socket (w, false)).1 p.2 _).1 ▸ P.touches_linkAt none _ false⟩
    | some true => ⟨_, P.touches_linkAt _ _ true, by
        simpa only [ite_true, span, finish_eq P.rot_rot, rot_socket, Bool.not_false, Option.elim] using
          P.touches_linkAt none (start P.rot (P.socket (w, false)) p.1 p.2) true⟩
  part e δ := deal (good P.rot (P.loadAt A δ) R M (P.socket ((e, 0), false)))

variable {M : ℕ}

/-- To deal out the bits of a wire, it is enough to read the loads on all walks through it. -/
theorem part_reads {c : ℕ} (reads : ∀ e, Reads c (N.load e)) (e : N.Wire) :
    Reads (R * D ^ R * (R * c)) ((P.detours A R M).part e) :=
  (Reads.of_family univ (fun p : Fin R × (Fin R → Fin D) =>
    P.walkLoad_reads A reads (List.finRange R) (start P.rot (P.socket ((e, 0), false)) p.1 p.2))
    fun _ _ same => congrArg deal (filter_congr fun p hp => by rw [same p hp])).mono (by simp)

/-! ## The parts that use a link -/

/-- A part uses the middle link of its own walk. -/
theorem uses_middle {y} {x : State (N.Node × G) (Fin D) R} (h : y ∈ (P.detours A R M).users (linkAt none x)) :
    start P.rot (P.socket (y.1, false)) y.2.1 y.2.2 = x := by
  obtain ⟨_ | side, same⟩ := (mem_filter.1 h).2
  exacts [(linkAt_inj.1 same).2, nomatch (linkAt_inj.1 same).1]

/-- An outer link is used by at most one part of each wire at its node. -/
theorem sum_users_end (t : Fin R) (side : Bool) (x) (g : (N.Node × G) × Fin D → ℕ) :
    ∑ y ∈ (P.detours A R M).users (linkAt (some (t, side)) x), g (P.socket (y.1, side)) ≤ ∑ p, g (x.1, p) := by
  have uses {y} (h : y ∈ (P.detours A R M).users (linkAt (some (t, side)) x)) :
      (P.socket (y.1, side)).1 = x.1 ∧ y.2 = (t, x.2) := by
    obtain ⟨_ | side, same⟩ := (mem_filter.1 h).2 <;> obtain ⟨⟨⟩, rfl⟩ := linkAt_inj.1 same
    exact ⟨rfl, rfl⟩
  -- So a user is determined by the port of its wire.
  refine le_trans (sum_le_sum fun y h => by rw [← (uses h).1])
    (sum_comp_le_of_injOn (fun y => (P.socket (y.1, side)).2) _ fun y h y' h' port => ?_)
  have wire := P.socket_injective (Prod.ext ((uses h).1.trans (uses h').1.symm) port)
  exact Prod.ext (Prod.mk.inj wire).1 ((uses h).2.trans (uses h').2.symm)

/-- A middle link is used by at most `D` parts of the wire of each step of its walk. -/
theorem sum_users_middle (x) (g : (N.Node × G) × Fin D → ℕ) :
    ∑ y ∈ (P.detours A R M).users (linkAt none x), g (P.socket (y.1, false)) ≤
      D * ∑ t, g ((walk P.rot (before t) x).1, (walk P.rot (before t) x).2 t) := by
  have uses {y} (h : y ∈ (P.detours A R M).users (linkAt none x)) :
      walk P.rot (before y.2.1) x = ((P.socket (y.1, false)).1, update y.2.2 y.2.1 (P.socket (y.1, false)).2) := by
    rw [← P.uses_middle A h, walk_start P.rot_rot]
  -- So a user is determined by its time `t` and by letter `t` of its string.
  have determined := sum_comp_le_of_injOn (S := (P.detours A R M).users (linkAt none x))
    (fun y : _ × Fin R × (Fin R → Fin D) => (y.2.2 y.2.1, y.2.1))
    fun q => g ((walk P.rot (before q.2) x).1, (walk P.rot (before q.2) x).2 q.2)
  refine le_trans (sum_le_sum fun y h => by simp [uses h]) ((determined ?_).trans (by simp [Fintype.sum_prod_type]))
  rintro ⟨w, t, η⟩ h ⟨w', t', η'⟩ h' same
  obtain ⟨letter, rfl⟩ : η t = η' t' ∧ t = t' := Prod.mk.inj same
  have first := uses h
  have second := uses h'
  dsimp only at first second
  obtain ⟨node, string⟩ := Prod.mk.inj (first.symm.trans second)
  have sockets : P.socket (w, false) = P.socket (w', false) := Prod.ext node (by simpa using congrFun string t)
  have strings := congrArg₂ (fun (f : Fin R → Fin D) p => update f t p) string letter
  simp only [update_idem, update_eq_self] at strings
  rw [strings, (Prod.mk.inj (P.socket_injective sockets)).1]

theorem card_users (l) : ((P.detours A R M).users l).card ≤ D * R := by
  rw [card_eq_sum_ones]
  obtain ⟨⟨_ | ⟨t, side⟩, v, η⟩, a⟩ := l
  · exact (P.sum_users_middle A ((v, a), η) fun _ => 1).trans (by simp)
  · exact (P.sum_users_end A t side ((v, a), η) fun _ => 1).trans
      (le_trans (by simp) (Nat.le_mul_of_pos_right D (NeZero.pos R)))

/-! ## The links at a node -/

/-- Walking permutes the states, so every node is an end of equally many links of each kind. -/
theorem sum_linkEnd (kind : LinkKind R) (side : Bool) (v : N.Node) (n : ℕ) :
    ∑ x : State N.Node (Fin D) R, (if (P.linkEnd ((kind, x), side)).1 = v then n else 0) = D ^ R * n := by
  -- A walk from site 0, with the site at which it ends forgotten, can still be undone.
  let onBase (ts : List (Fin R)) (x : State N.Node (Fin D) R) := (fun y => (y.1.1, y.2)) (walk P.rot ts ((x.1, 0), x.2))
  have undone (ts) : LeftInverse (onBase ts.reverse) (onBase ts) := fun x => by
    have back (y : State (N.Node × G) (Fin D) R) := P.walk_shift (-y.1.2) ts.reverse y.1 y.2
    specialize back (walk P.rot ts ((x.1, 0), x.2))
    simp only [add_neg_cancel, Prod.mk.eta, walk_reverse P.rot_rot] at back
    simp only [onBase, back]
  have permutes := (undone (if side then span kind else [])).injective.bijective_of_finite
  refine (permutes.sum_comp fun x => if x.1 = v then n else 0).trans ?_
  rw [Fintype.sum_prod_type, sum_comm]
  simp

/-- The new wires at a node have at most `24 * M` bits, apart from rounding. The middle links account for `16 * M` of
them and the outer links for `8 * M`. -/
theorem detours_degree {u : ℕ} (u0 : 0 < u) (v : N.Node) :
    u * (((P.detours A R M).network A u).ends v).card ≤ 24 * M + 18 * (R * D ^ R * D) * u := by
  rw [Detours.card_ends, sum_comm]
  conv_lhs => enter [2, 2, side]; rw [Fintype.sum_prod_type]
  simp only [sum_linkEnd, Fintype.sum_option, Option.elim, sum_const, card_univ, smul_eq_mul]
  lengths
  have rounded (bits : ℕ) : R * D ^ R * (u * (bits / (R * D ^ R) / u)) ≤ bits :=
    (Nat.mul_le_mul_left _ (Nat.mul_div_le _ u)).trans (Nat.mul_div_le _ _)
  have middle := rounded (4 * R * (2 * M + R * D ^ R * D))
  have outer := rounded (1 * (2 * M + R * D ^ R * D))
  generalize 4 * R * (2 * M + R * D ^ R * D) / (R * D ^ R) / u = inMiddle at middle
  generalize 1 * (2 * M + R * D ^ R * D) / (R * D ^ R) / u = inOuter at outer
  replace middle : D ^ R * (u * inMiddle) ≤ 4 * (2 * M + R * D ^ R * D) :=
    Nat.le_of_mul_le_mul_left (by linarith) (NeZero.pos R)
  linarith [Nat.le_mul_of_pos_right (R * D ^ R * D) u0, Nat.le_mul_of_pos_right (R * D ^ R * u) (NeZero.pos D),
    Nat.le_mul_of_pos_right (D ^ R * u) (NeZero.pos R)]

end Network.Ports
end Superlinear
