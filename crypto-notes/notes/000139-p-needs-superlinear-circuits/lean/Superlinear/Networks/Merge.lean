import Superlinear.Networks.Basic

/-! # Merging nodes (operations O3 and O7)

A *host* takes over the wires of its *guests*, and its tensor is the product of theirs.

The host of a node may even depend on the data. For this, make one copy of the node for each option, of which only the
chosen one does anything, and merge the copies into fixed hosts. -/

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations
variable {G Δ U O : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] [Fintype U] [DecidableEq U]
  [Fintype O] [DecidableEq O] (N : Network G Δ) (A : Translations G Δ) {l r c b : ℕ}

/-- The number of bits on the wires at the node `u` of site 0. -/
def nodeLoad (u : N.Node) (δ : Δ) : ℕ := ∑ i ∈ N.ends u, N.load i.1 (A.act (N.offset i) δ)

/-- The nodes count every bit twice. -/
theorem sum_nodeLoad (δ : Δ) : ∑ u, ∑ a, N.nodeLoad A u (A.act a δ) = 2 * N.totalLoad A δ := by
  have shift (i : N.Wire × Bool) : ∑ a, N.load i.1 (A.act (N.offset i + a) δ) = ∑ a, N.load i.1 (A.act a δ) :=
    Equiv.sum_comp (Equiv.addLeft (N.offset i)) fun a => N.load i.1 (A.act a δ)
  simp only [nodeLoad, act_act, sum_comm (s := (univ : Finset G)), shift, ends, totalLoad]
  rw [sum_fiberwise, Fintype.sum_prod_type, mul_sum]
  simp

/-- The same network, on data with further bits `Z` that it ignores. -/
abbrev ignoring (Z : Type) : Network G (Δ × Z) where
  Node := N.Node
  Wire := N.Wire
  node := N.node
  offset := N.offset
  load e x := N.load e x.1
  tensor u x := N.tensor u x.1
  tensor_local u x := N.tensor_local u x.1

theorem Tame.ignoring {N : Network G Δ} (h : N.Tame l r c) (Z : Type) [Bits Z] : (N.ignoring Z).Tame l r c where
  degree := h.degree
  load_le e x := h.load_le e x.1
  load_reads e := (h.load_reads e).comp (Circ.fst Circ.id)
  tensor_reads u := (h.tensor_reads u).comp (Circ.fst Circ.id)
  height u x := h.height u x.1

/-! ## Fixed hosts -/

/-- **Operation O3.** The new nodes are `U`. The node `u` at the site `lag u + a` becomes a guest of the node `host u`
at the site `a`. -/
abbrev merge (host : N.Node → U) (lag : N.Node → G) : Network G Δ where
  Node := U
  Wire := N.Wire
  node i := host (N.node i)
  offset i := lag (N.node i) + N.offset i
  load := N.load
  tensor v δ z := ∏ u ∈ univ.filter (host · = v), N.tensor u (A.act (lag u) δ) z
  tensor_local _ _ z z' same := prod_congr rfl fun u guest =>
    N.tensor_local u _ z z' fun i here => same i ((congrArg host here).trans (mem_filter.1 guest).2)

variable (host : N.Node → U) (lag : N.Node → G)

/-- Merging only regroups the factors of each term. -/
theorem term_merge (δ : Δ) (Z : N.Wire × Bool → G → ℕ) : (N.merge A host lag).term A δ Z = N.term A δ Z := by
  show ∏ a, ∏ v, ∏ u ∈ univ.filter (host · = v), _ = ∏ a, ∏ u, _
  simp only [prod_fiberwise, prod_comm (s := (univ : Finset G))]
  refine prod_congr rfl fun u _ => Fintype.prod_equiv (Equiv.addLeft (lag u)) _ _ fun a => ?_
  rw [act_act]
  refine N.tensor_local _ _ _ _ fun i here => congrArg (Z i) ?_
  show a + (lag (N.node i) + N.offset i) = lag u + a + N.offset i
  rw [here]
  abel

theorem contraction_merge (δ : Δ) : (N.merge A host lag).contraction A δ = N.contraction A δ :=
  sum_congr rfl fun z _ => N.term_merge A host lag δ fun i b => z (i.1, b)

/-- A host has the wire ends of its guests. So degrees and loads add up. -/
theorem sum_ends_merge (v : U) (f : N.Wire × Bool → ℕ) :
    ∑ i ∈ (N.merge A host lag).ends v, f i = ∑ u ∈ univ.filter (host · = v), ∑ i ∈ N.ends u, f i := by
  simp only [ends]
  rw [sum_fiberwise_eq_sum_filter]
  simp

theorem card_ends_merge (v : U) :
    ((N.merge A host lag).ends v).card = ∑ u ∈ univ.filter (host · = v), (N.ends u).card := by
  simpa using N.sum_ends_merge A host lag v fun _ => 1

theorem nodeLoad_merge (v : U) (δ : Δ) :
    (N.merge A host lag).nodeLoad A v δ = ∑ u ∈ univ.filter (host · = v), N.nodeLoad A u (A.act (lag u) δ) := by
  refine (N.sum_ends_merge A host lag v _).trans (sum_congr rfl fun u _ => sum_congr rfl fun i here => ?_)
  rw [act_act, add_comm (N.offset i), ← mem_ends.1 here]

/-- **Lemma 10.7**, for a merge. With at most `b` guests for each host, all bounds grow by at most a factor of `b`. -/
theorem Tame.merge {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) {host : N.Node → U} (lag : N.Node → G)
    (guests : ∀ v, (univ.filter (host · = v)).card ≤ b) (b_pos : 0 < b) : (N.merge A host lag).Tame l r (b * c) :=
  have allGuests (v : U) (x : ℕ) : (univ.filter (host · = v)).card * (c * x) ≤ b * c * x :=
    (Nat.mul_le_mul_right _ (guests v)).trans (Nat.mul_assoc b c x).ge
  have weaker := h.mono (Nat.le_mul_of_pos_left c b_pos)
  { degree v := (N.card_ends_merge A host lag v).trans_le
      ((sum_le_card_nsmul _ _ c fun u _ => h.degree u).trans (Nat.mul_le_mul_right _ (guests v)))
    load_le := weaker.load_le
    load_reads := weaker.load_reads
    tensor_reads v := (Reads.of_family (univ.filter (host · = v)) (fun u => (h.tensor_reads u).comp (A.wiring (lag u)))
      fun _ _ same => funext fun z => prod_congr rfl fun u guest => congrFun (same u guest) z).mono (allGuests v _)
    height v _ _ := (HasHeight.prod fun u _ => h.height u _ _).mono (allGuests v _) }

/-! ## One copy for each option

The options are `O`, and on the data `δ` the node `u` of site 0 chooses the option `choice u δ`. -/

variable (choice : N.Node → Δ → O)

/-- The options that the two end nodes of a wire of site 0 have chosen. -/
def chosenAtEnds (e : N.Wire) (δ : Δ) (side : Bool) : O := choice (N.node (e, side)) (A.act (-N.offset (e, side)) δ)

/-- **Operation O7**, before the copies are merged.

A node has one copy for each option. The chosen copy has the old tensor, and the others have the tensor 1. A wire has
one copy for each pair of options, and all but the chosen one have no bits. So a node finds the number on a wire by
adding up the numbers on its copies. -/
abbrev copies : Network G Δ where
  Node := N.Node × O
  Wire := N.Wire × (Bool → O)
  node i := (N.node (i.1.1, i.2), i.1.2 i.2)
  offset i := N.offset (i.1.1, i.2)
  load e δ := if e.2 = N.chosenAtEnds A choice e.1 δ then N.load e.1 δ else 0
  tensor u δ z :=
    if choice u.1 δ = u.2 then
      N.tensor u.1 δ fun i => ∑ o ∈ univ.filter fun o : Bool → O => o i.2 = u.2, z ((i.1, o), i.2)
    else 1
  tensor_local u δ _ _ same := if_congr Iff.rfl (N.tensor_local u.1 δ _ _ fun i here =>
    sum_congr rfl fun o option => same ((i.1, o), i.2) (Prod.ext here (mem_filter.1 option).2)) rfl

theorem contraction_copies (δ : Δ) : (N.copies A choice).contraction A δ = N.contraction A δ := by
  symm
  -- The number on a wire moves to its chosen copy.
  refine sum_nbij' (fun z e => if e.1.2 = N.chosenAtEnds A choice e.1.1 (A.act e.2 δ) then z (e.1.1, e.2) else 0)
    (fun z e => z ((e.1, N.chosenAtEnds A choice e.1 (A.act e.2 δ)), e.2)) ?moved ?fetched (by simp) ?back ?term
  case term =>
    refine fun z _ => prod_congr rfl fun a _ => ?_
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun u _ => ?_
    simp only [prod_ite_eq, mem_univ, ite_true]
    exact N.tensor_local _ _ _ _ fun i here => by simp [chosenAtEnds, here]
  all_goals simp only [assignments, Fintype.mem_piFinset, mem_range]
  case moved =>
    intro z fits e
    split_ifs
    exacts [fits (e.1.1, e.2), by omega]
  case fetched =>
    intro z fits e
    simpa using fits ((e.1, N.chosenAtEnds A choice e.1 (A.act e.2 δ)), e.2)
  case back =>
    refine fun z fits => funext fun e => ?_
    have fits := fits e
    split_ifs at fits ⊢ with chosen
    exacts [by rw [← chosen], by omega]

theorem totalLoad_copies (δ : Δ) : (N.copies A choice).totalLoad A δ = N.totalLoad A δ := by
  simp [totalLoad, Fintype.sum_prod_type]

/-- The wire ends at a copy of a node. -/
theorem sum_ends_copies (u : N.Node × O) (f : (N.Wire × (Bool → O)) × Bool → ℕ) :
    ∑ i ∈ (N.copies A choice).ends u, f i =
      ∑ i ∈ N.ends u.1, ∑ o ∈ univ.filter fun o : Bool → O => o i.2 = u.2, f ((i.1, o), i.2) := by
  rw [sum_sigma']
  refine sum_nbij' (fun i => ⟨(i.1.1, i.2), i.1.2⟩) (fun x => ((x.1.1, x.2), x.1.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  all_goals simp +contextual [ends, Prod.ext_iff]

theorem card_ends_copies (u : N.Node × O) :
    ((N.copies A choice).ends u).card ≤ (N.ends u.1).card * Fintype.card O ^ 2 := by
  rw [card_eq_sum_ones, sum_ends_copies]
  exact sum_le_card_nsmul _ _ _ fun i _ => (card_eq_sum_ones _).ge.trans ((card_le_univ _).trans (by simp))

/-- The chosen copy of a node has all its load. -/
theorem nodeLoad_copies (u : N.Node × O) (δ : Δ) :
    (N.copies A choice).nodeLoad A u δ = if choice u.1 δ = u.2 then N.nodeLoad A u.1 δ else 0 :=
  calc _ = ∑ i ∈ N.ends u.1, if choice u.1 δ = u.2 then N.loadAtEnd A i δ else 0 := by
        rw [nodeLoad, sum_ends_copies]
        exact sum_congr rfl fun i here => by simp [chosenAtEnds, mem_ends.1 here]
    _ = _ := by split_ifs <;> simp [nodeLoad]

/-- The copies form a tame network, if a choice reads only `b` bits. -/
theorem Tame.copies {N : Network G Δ} (h : N.Tame l r c) (A : Translations G Δ) {choice : N.Node → Δ → O}
    (r_pos : 0 < r) (reads : ∀ u, Reads b (choice u)) :
    (N.copies A choice).Tame l r (c * Fintype.card O ^ 2 + c + 2 * b) where
  degree u := by
    linarith [N.card_ends_copies A choice u, Nat.mul_le_mul_right (Fintype.card O ^ 2) (h.degree u.1)]
  load_le e δ := by
    dsimp only
    split_ifs
    exacts [(h.mono (by omega)).load_le e.1 δ, Nat.zero_le _]
  load_reads e := by
    have options : Reads _ (N.chosenAtEnds A choice e.1) :=
      .of_family univ (fun side => (reads (N.node (e.1, side))).comp (A.wiring (-N.offset (e.1, side))))
        fun _ _ same => funext fun side => same side (mem_univ side)
    exact ((options.pair (h.load_reads e.1)).map fun x => if e.2 = x.1 then x.2 else 0).mono (by simp; omega)
  tensor_reads u := by
    have few : b + c * r ≤ (c * Fintype.card O ^ 2 + c + 2 * b) * r := by
      have := Nat.le_mul_of_pos_right (2 * b) r_pos
      simp only [Nat.add_mul]
      omega
    refine (((reads u.1).pair (h.tensor_reads u.1)).mono few).determines fun δ δ' same => ?_
    simp only [(Prod.mk.inj same).1, (Prod.mk.inj same).2]
  height u δ z := by
    dsimp only
    split_ifs
    exacts [(h.mono (by omega)).height _ _ _, .one]

end Superlinear.Network
