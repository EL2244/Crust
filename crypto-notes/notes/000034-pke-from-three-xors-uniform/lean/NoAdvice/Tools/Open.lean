import NoAdvice.Method.FastTime
import NoAdvice.Tools.Copy
import NoAdvice.Tools.OpenTables

/-! # The tool Open

An opening writes one pad as a product in many ways, one for each word of a binary tree. The product at a word is the
new product of the last edge on the way to it, so no recursion is needed to compute it. The posts are replaced in one
hybrid argument, level by level: those of an edge hide a product that depends only on the keys of the edges above. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

/-! ## The products along the tree -/
section Chain
variable {X Cell Comp : Type} [Fintype X] [Fintype Comp] [Fintype Cell] [DecidableEq Cell] {m : ℕ}
  {w : Cell → IndependentFactors.Word m → Comp → Fin 2 → Finset X} {σ : Copy (rounds w)} (μ : σ.Maps 0 1)
  (f : Comp ≃ σ.Comp) (κ : Cell) (root : Comp → Fin 2 → Table X)

open Classical in
/-- The last edge of a word is found by trying all edges. -/
theorem chain_eq_sum (k) (x : IndependentFactors.Word m) : μ.chain f κ root k x =
    if x.1 = [] then root
    else ∑ st : Step m, if st.2 :: st.1.1 = x.1 then fun c => μ.out (κ, st) (k st) (f c) else 0 := by
  obtain ⟨_ | ⟨b, x⟩, h⟩ := x
  · rfl
  rw [ite_eq_right (List.cons_ne_nil _ _), Finset.sum_eq_single (⟨x, h⟩, b) ?_ (by simp), ite_eq_left rfl]
  · rfl
  · exact fun st _ ne => ite_eq_right fun eq => ne (Prod.ext (Subtype.ext (List.cons.inj eq).2) (List.cons.inj eq).1)

/-- The product that an edge copies depends only on the keys of the edges above it. -/
theorem chain_parent_congr (st : Step m) {k k' : ∀ st, μ.Key (κ, st)}
    (h : ∀ st' : Step m, st'.1.1.length < st.1.1.length → k st' = k' st') :
    μ.chain f κ root k st.parent = μ.chain f κ root k' st.parent := by
  obtain ⟨⟨_ | ⟨_, x⟩, _⟩, _⟩ := st
  · rfl
  · simp only [Copy.Maps.chain, Step.parent]
    rw [h _ x.length.lt_succ_self]

end Chain

/-! ## The opening -/
variable {α : Type} {e : α → Unif.Tree} {X Cell Name Kd Ta Nm : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)] [∀ a, DecidableEq (Cell a)]
  [∀ a, Coded (Name a)] [∀ a, Fintype (Kd a)] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {m idx : α → ℕ}

/-- The edges of an opening are listed, and its windows and the cuts of its pads are computed. -/
structure URenaming (e : α → Unif.Tree) (ρ : ∀ a, Renaming (T a) (Cell a) (m a) (Kd a) (Ta a) (Nm a)) : Prop where
  steps : Unif.Listed e fun a => Step (m a)
  D : PTime e fun a => (ρ a).D
  plus : PTime (ext (ext e Cell) fun p => IndependentFactors.Word (m p.1))
    fun q => ((ρ q.1.1).code q.2.odd).plus ((ρ q.1.1).home q.1.2 q.2)
  minus : PTime (ext (ext e Cell) fun p => IndependentFactors.Word (m p.1))
    fun q => ((ρ q.1.1).code q.2.odd).minus ((ρ q.1.1).home q.1.2 q.2)
  origin : PTime (ext e fun _ => Bool) fun p => ((ρ p.1).code p.2).g 0 (ρ p.1).org
  name : ∀ i, PTime (ext (ext (ext e fun _ => Bool) fun p => (T p.1).Node × (T p.1).Node) fun q => (T q.1.1).Node)
    fun r => ((ρ r.1.1.1).code r.1.1.2).g i ((ρ r.1.1.1).name r.1.2 r.2)

variable {ρ : ∀ a, Renaming (T a) (Cell a) (m a) (Kd a) (Ta a) (Nm a)}

omit [∀ a, Fintype (X a)] [∀ a, Fintype (Kd a)] in
/-- The windows of the products that the edges copy are computed. -/
theorem URenaming.rounds (h : URenaming e ρ) (hT : UPadTree e T) : UPairs e fun a => rounds (ρ a).win := by
  obtain ⟨steps, D, plus, minus, -, -⟩ := h
  exact uPairs_ofComps (D.listed.prod steps) (by ptime) (by unfold Renaming.win; ptime)

omit [∀ a, Fintype (X a)] [∀ a, Fintype (Kd a)] in
/-- So is the plan by which they copy them. -/
theorem URenaming.plan (h : URenaming e ρ) : UPlan e fun a => (ρ a).plan := by
  obtain ⟨-, -, plus, -, origin, name⟩ := h
  have := name 1
  have := name 2
  constructor <;> dsimp only [Renaming.plan] <;> ptime

/-- **Open** (Lemma 18.1(d)). Secure pads realize every computed opening: an algorithm can run it, and no algorithm
tells the value and the posts of a cell from uniform tables. -/
theorem secure_renaming [HasInput α] (pads : PadsOn e T idx) (hρ : URenaming e ρ)
    {nm : ∀ a, Name a → IndependentFactors.Word (m a)} (hnm : PTime (ext e Name) fun p => nm p.1 p.2) :
    SecureOpen e fun a => (ρ a).opening (nm a) := by
  have ⟨hZ, hT, _, _, _⟩ := pads
  have steps := hρ.steps
  have cells := hρ.D.listed
  have products := hρ.rounds hT
  -- A pad u for each cell, and a copy μ for all the edges.
  obtain ⟨u, _, uCoins, uz, up, uq, uHides⟩ := secure_merge (pads.pull (Extends.fst (e := e) (ι := Cell)))
    (fun κ => (ρ κ.1).root κ.2) (.const _) hρ.D.unlam.weaken
    (hρ.plus.pull (fun κ => ⟨κ, [], Nat.zero_le _⟩) (PTree.self.node (PTime.const ([] : List Bool))))
    (by have := hρ.name 1; dsimp only [Renaming.root]; ptime)
  obtain ⟨μ, _, hμ, μHides⟩ := secure_plan pads products hρ.plan
  have posts := uPosts_plan products fun a => (ρ a).plan
  have wins : PTime (ext (ext e Cell) fun κ => Step (m κ.1)) fun q => (ρ q.1.1).plan.copy.win (q.1.2, q.2) :=
    posts.wins⟪fun q => ⟨q.1.1, q.1.2, q.2⟩⟫
  have := wins.listed
  -- The product at each word, for the key b of the pad and the keys k of the edges.
  let pair (κ : Σ a, Cell a) (b : (u κ).Key) (k : ∀ st, (μ κ.1).Key (κ.2, st)) :=
    (μ κ.1).chain (.refl _) κ.2 ((rootFactored (ρ κ.1) κ.2 (u κ)).pair b) k
  have hpair : PTime (ext (ext (ext (ext e Cell) fun κ => (u κ).Key) fun b => ∀ st, (μ b.1.1).Key (b.1.2, st))
      fun k => IndependentFactors.Word (m k.1.1.1)) fun x => pair x.1.1.1 x.1.1.2 x.1.2 x.2 := by
    simp only [pair, chain_eq_sum, rootFactored, Equiv.refl_apply]
    ptime
  -- Each edge copies the product at its upper end.
  let data (κ : Σ a, Cell a) (b : (u κ).Key) (k : ∀ st, (μ κ.1).Key (κ.2, st)) : (rounds (ρ κ.1).win).Data :=
    Pairs.dataOn _ (fun o : Cell κ.1 × Step (m κ.1) => o.1 = κ.2) fun o => pair κ b k o.2.parent
  have hdata : PTime (ext (ext (ext e Cell) fun κ => (u κ).Key) fun b => ∀ st, (μ b.1.1).Key (b.1.2, st))
      fun k => data k.1.1 k.1.2 k.2 := by
    unfold data Pairs.dataOn
    clear data
    clear_value pair
    ptime
  have valid (κ : Σ a, Cell a) (b k) : (rounds (ρ κ.1).win).Valid (data κ b k) := Pairs.valid_dataOn fun o eq => by
    rw [eq]
    exact (openMaps (ρ κ.1) id (fun c => u ⟨κ.1, c⟩) (μ κ.1) : ((ρ κ.1).opening id).Maps 0 1).pair_mem κ.2 (b, k)
      o.2.parent
  have dep (κ : Σ a, Cell a) (b) (st : Step (m κ.1)) (k k')
      (h : ∀ st' : Step _, st'.1.1.length < st.1.1.length → k st' = k' st') (c) :
      (μ κ.1).post (κ.2, st) c (data κ b k) = (μ κ.1).post (κ.2, st) c (data κ b k') := by
    have : pair κ b k st.parent = pair κ b k' st.parent := chain_parent_congr _ _ _ _ st h
    refine (μ κ.1).post_congr _ _ ?_ ?_ <;> rintro ⟨_, i⟩ ⟨⟩ <;> simp only [data, Pairs.dataOn, this]
  refine ⟨fun a => openMaps (ρ a) (nm a) (fun κ => u ⟨a, κ⟩) (μ a),
    fun a κ => inferInstanceAs (Coded ((u ⟨a, κ⟩).Key × ∀ st, (μ a).Key (κ, st))), mk% ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  -- The keys are drawn, and the values, the posts and the factors are computed.
  · show Coins (ext e Cell) fun κ => (u κ).Key × ∀ st, (μ κ.1).Key (κ.2, st)
    ptime
  · show PTime (ext (ext e Cell) fun κ => (u κ).Key × ∀ st, (μ κ.1).Key (κ.2, st)) fun k => (u k.1).z k.2.1 ()
    ptime
  · show PTime (ext (ext e Cell) fun κ => (u κ).Key × ∀ st, (μ κ.1).Key (κ.2, st))
      fun k (i : Σ st, (ρ k.1.1).plan.copy.Post (k.1.2, st)) =>
        (μ k.1.1).post (k.1.2, i.1) (k.2.2 i.1) (data k.1 k.2.1 k.2.2) i.2
    clear_value data
    ptime
  · show PTime (ext (ext (ext e Cell) fun κ => (u κ).Key × ∀ st, (μ κ.1).Key (κ.2, st)) fun k => Name k.1.1)
      fun x => pair x.1.1 x.1.2.1 x.1.2.2 (nm x.1.1.1 x.2)
    clear_value data pair
    ptime
  refine Secure.congr (μ := fun κ => law fun k : (u κ).Key × ∀ st, (μ κ.1).Key (κ.2, st) => ((u κ).z k.1 (),
    fun i : Σ st, (ρ κ.1).plan.copy.Post (κ.2, st) => (μ κ.1).post (κ.2, i.1) (k.2 i.1) (data κ k.1 k.2) i.2)) ?_
    (fun _ => rfl) fun _ => (law_pair _ _).symm
  clear_value data
  -- For a fixed pad, the posts of one edge look uniform given the other keys. Hence those of all the edges do.
  have edge := μHides.post
    (e' := ext (ext (ext (ext e Cell) fun κ => (u κ).Key) fun b => Step (m b.1.1))
      fun s => ∀ st, (μ s.1.1.1).Key (s.1.1.2, st))
    (φ := fun k => k.1.1.1.1) posts hZ ⟨by ptree, fun _ => rfl⟩ (fun k => (k.1.1.1.2, k.1.2))
    (fun k => data k.1.1.1 k.1.1.2 k.2) (fun _ => valid _ _ _) (by ptime) (by ptime)
  have edges := secure_in_order (e := ext (ext e Cell) fun κ => (u κ).Key) (ι := fun b => Step (m b.1.1))
    (K := fun b st => (μ b.1.1).Key (b.1.2, st))
    (fun _ st => st.1.1.length) (fun b k st c => (μ b.1.1).post (b.1.2, st) c (data b.1 b.2 k))
    (fun b st (t : ∀ i, Bl ((ρ b.1.1).plan.copy.win (b.1.2, st) i)) i => (t i : Table (X b.1.1)))
    (fun b st k k' h => funext (dep b.1 b.2 st k k' h)) edge
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  -- Then the pad is replaced.
  have value : Secure (ext e Cell) (fun κ => law fun b => (u κ).z b ())
      fun κ => law fun t : Bl ((ρ κ.1).D κ.2) => (t : Table (X κ.1)) :=
    (uHides.map fun _ t => t ()).congr (fun _ => rfl)
      fun κ => (law_comp (law_apply (K := fun _ : Unit => Bl ((ρ κ.1).D κ.2)) ()) Subtype.val).symm
  refine Secure.then_pair (fun κ b => (u κ).z b ()) _
    (fun κ b (k : ∀ st, (μ κ.1).Key (κ.2, st)) (i : Σ st, (ρ κ.1).plan.copy.Post (κ.2, st)) =>
      (μ κ.1).post (κ.2, i.1) (k i.1) (data κ b k) i.2)
    (fun κ (t : ∀ i : Σ st, (ρ κ.1).plan.copy.Post (κ.2, st), Bl ((ρ κ.1).plan.copy.win (κ.2, i.1) i.2)) i =>
      (t i : Table (X κ.1))) value ?_
  exact (edges.map fun b t (i : Σ st, (ρ b.1.1).plan.copy.Post (b.1.2, st)) => t i.1 i.2).congr (fun _ => rfl)
    fun b => (law_equiv (Equiv.piCurry fun st i => Bl ((ρ b.1.1).plan.copy.win (b.1.2, st) i)).symm _).symm

end NoAdvice
