import NoAdvice.Pads.Absorbing
import NoAdvice.Pads.Node

/-! # Pads from a generator in two parts

Every inner node of the tree has seven floors that its path has not used. An algorithm finds them, and their columns, by
search. So a generator in two parts gives pads for the whole tree. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.Keys.Node Pke.Keys.Shape Pke.Schemes Pke.IndependentFactors Unif Finset

/-- The task of a node with the unused floors G in block b. -/
def Floors.ofShape {τ : Shape} {n ka k m g u : ℕ} {floor : Fin n → τ.Floor} (fit : τ.Fits floor ka k m 0 g u)
    (sizes : τ.h = 6 ∧ 0 < ka ∧ 0 < k ∧ 0 < m ∧ τ.t ≤ u) (b : Fin (2 * τ.half)) (G : Fin 7 → Fin (τ.steps + τ.h))
    (mono : StrictMono G) (col : Fin n → ∀ f, Fin (τ.cols f)) (S : (Index g 2 ⊕ Index g 1) ⊕ Unit → Finset (Fin n)) :
    Floors n g u :=
  have low (i) : Disjoint (α := Finset (Fin n)) {x | (floor x).1.val < b.val} {x | floor x = (b, G i)} :=
    disjoint_filter.2 fun _ _ lt eq => (eq ▸ lt).false
  have apart : Pairwise fun i i' => Disjoint (α := Finset (Fin n)) {x | floor x = (b, G i)} {x | floor x = (b, G i')} :=
    fun _ _ ne => disjoint_filter.2 fun _ _ eq eq' => ne (mono.injective (congrArg Prod.snd (eq.symm.trans eq')))
  have lower {i j} (lt : j < i) : ({x | floor x = (b, G j)} : Finset (Fin n)) ⊆
      ({x | τ.rank (floor x) < τ.rank (b, G i)} : Finset (Fin n)) :=
    monotone_filter_right _ fun _ _ eq => by rw [eq]; exact Nat.add_lt_add_left (mono lt) _
  { w := 4 * (k * u), t := τ.t, Y := {x | (floor x).1.val < b.val}, S, low, apart
    G := fun i => {x | floor x = (b, G i)}
    K := fun i => τ.cols (b, G i)
    col := fun _ x => col x _
    small := fun _ => fit.cols _
    wide := fun i => by
      have count := Keys.Fix.card_add_mul_sum_le (I := {j : Fin 7 | j.1 < i.1}) fit.g_pos low apart
        (monotone_filter_right _ fun _ _ => rank_lt_of_block_lt (φ' := (b, G i)))
        fun j mem => lower (mem_filter.1 mem).2
      refine le_trans (Nat.mul_le_mul (by rw [sizes.1]) ?_) (fit.wide (b, G i))
      refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) _
      exact (add_assoc ..).trans_le (Nat.add_le_add (by omega) count)
    grows := by
      obtain ⟨-, ka_pos, k_pos, m_pos, le⟩ := sizes
      have wide := (Nat.le_mul_of_pos_left _ (Nat.mul_pos four_pos (Nat.pow_pos fit.g_pos))).trans (fit.wide (b, G 4))
      refine ((card_le_card (lower (show (0 : Fin 7) < 4 by decide))).trans (Nat.le_mul_of_pos_left _ fit.g_pos)).trans
        (le_trans (b := τ.cols (b, G 4)) (by omega)
          (Nat.le_of_mul_le_mul_right (le_trans ?_ (fit.big (b, G 4))) (Nat.pow_pos τ.t_pos)))
      obtain ⟨j, eq⟩ := Nat.exists_eq_add_one_of_ne_zero (show 2 * ka ≠ 0 by omega)
      have more : τ.cols (b, G 4) ≤ 4 * m ^ 2 * τ.cols (b, G 4) := Nat.le_mul_of_pos_left _ (by positivity)
      have := Nat.le_mul_of_pos_left u k_pos
      rw [eq, pow_succ (4 * m ^ 2 * _)]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (show τ.t ≤ _ by omega)
        (Nat.mul_le_mul (Nat.pow_le_pow_left ((τ.t_le _).trans more) j) more)) }

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {n u : α → ℕ} {g : ℕ}

/-- Seven unused floors of a node, with columns that lead to its children, are found by search. -/
theorem exists_floors {τ : α → Shape} {C : α → Codes} [∀ a, (C a).IsCoded] {floor : ∀ a, Fin (n a) → (τ a).Floor}
    {label : ∀ a, Fin (n a) → (C a).Label} {col : ∀ a, Fin (n a) → (τ a).Node → ∀ f, Fin ((τ a).cols f)}
    {ν : ∀ a, (τ a).Node} (hτ : VShape e τ) (hfloor : PTime e floor)
    (hσ : USystem e fun a => system (floor a) (label a) (col a)) (hν : PTime e ν) (six : ∀ a, (τ a).h = 6)
    (inner : ∀ a, (ν a).1.length < 2 * (τ a).half * (τ a).steps) :
    ∃ (b : ∀ a, Fin (2 * (τ a).half)) (G : ∀ a, {G : Fin 7 → Fin ((τ a).steps + (τ a).h) // StrictMono G})
      (c : ∀ a, Fin (n a) → ∀ f, Fin ((τ a).cols f)), PTime e b ∧ PTime e G ∧ PTime e c ∧
      ∀ a, (system (floor a) (label a) (col a)).below (ν a) = ({x | (floor a x).1.val < (b a).val} : Finset _) ∧
        thin ∅ (fun i => {x | floor a x = (b a, (G a).1 i)}) (fun i x => c a x (b a, (G a).1 i)) (τ a).t ≤
          remainders (system (floor a) (label a) (col a)) (ν a) := by
  have ⟨_, _, _, _, _, _, _⟩ := hτ
  have := hτ.nodes
  have := hτ.listed_sets.pull (e' := ext (ext e fun a => Fin (n a)) fun p => (τ p.1).Floor) (fun q => ⟨q.1.1, q.2⟩)
    (ptree_ext.ext_map fun a => (τ a).Floor)
  dsimp only at this
  have := hσ.path
  have steps : PTime (ext e fun a => (τ a).Node) fun p => p.2.1 := PTime.var (ι := fun a => (τ a).Node)
  have own : PTime e fun a => (ν a).1 := hν
  have := (Listed.fin (hτ.steps.addNat hτ.h)).piConst (Fin 7)
  -- The block and the floors.
  obtain ⟨p, hp, found⟩ := PDec.exists_ptime (e := e)
      (p := fun a (p : Fin (2 * (τ a).half) × (Fin 7 → Fin ((τ a).steps + (τ a).h))) =>
        (∀ i j : Fin 7, i.val < j.val → (p.2 i).val < (p.2 j).val) ∧
        p.1 + (ν a).1.length / (τ a).steps + 1 = 2 * (τ a).half ∧ ∀ i, (p.1, p.2 i) ∉ (ν a).1.map Sigma.fst)
      (by ptime) (by ptime) fun a => by
    obtain ⟨b, G, mono, block, unused⟩ := exists_unused (ν a) (inner a)
    exact ⟨(b, fun i => G (i.castLE (by rw [six]))), fun _ _ lt => mono lt, block, fun _ => unused _⟩
  -- The column of a coordinate is read off the paths of the children.
  obtain ⟨c, hc, leads⟩ := PDec.exists_ptime (e := ext (ext e fun a => Fin (n a)) fun p => (τ p.1).Floor)
    (p := fun q (c : Fin ((τ q.1.1).cols q.2)) => ∀ (ν' : (τ q.1.1).Node) T, ν'.1 = ⟨q.2, T⟩ :: (ν q.1.1).1 →
      q.1.2 ∈ (system (floor q.1.1) (label q.1.1) (col q.1.1)).path ν' →
      q.1.2 ∈ (system (floor q.1.1) (label q.1.1) (col q.1.1)).path (ν q.1.1) ∨ floor q.1.1 q.1.2 = q.2 ∧ c ∈ T.1)
    (by ptime) (by ptime) fun ⟨⟨a, x⟩, f⟩ => ⟨col a x (ν a) f, by
      rintro ⟨_, valid⟩ T (rfl : _ = _)
      cases valid with | cons _ new block => exact (mem_path_child (ν := ν a) (s := ⟨f, T⟩) new block).1⟩
  refine ⟨fun a => (p a).1, fun a => ⟨(p a).2, fun i j => (found a).1 i j⟩, fun a x f => c ⟨⟨a, x⟩, f⟩, hp.fst, hp.snd,
    .lam hfloor.listed (.lam hτ.floors.weaken hc), fun a => ?_⟩
  obtain ⟨-, block, unused⟩ := found a
  refine ⟨Finset.ext fun x => ?_, iSup_le fun i => iSup₂_le fun T size =>
    le_iSup₂_of_le _ ⟨child (ν a) ⟨((p a).1, (p a).2 i), T, size⟩ (unused i) block, rfl, fun x mem => ?_⟩ le_rfl⟩
  · simp only [mem_system_below, Below, mem_filter, mem_univ, true_and]
    omega
  · simpa only [mem_union, empty_union, Node.columns, mem_filter, mem_univ, true_and] using
      leads ⟨⟨a, x⟩, ((p a).1, (p a).2 i)⟩ _ ⟨T, size⟩ rfl mem

variable [HasInput α]

/-- Every computed task of a node has a pad. -/
def NodesHavePads (e : α → Unif.Tree) (n : α → ℕ) (g : ℕ) (u : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ ν : ∀ a, Floors (n (φ a)) g (u (φ a)), Floors.Computed e' ν →
    PadAtNode e' (fun a => V (ν a).w) (fun a => (ν a).Y) (fun a => (ν a).S) fun a => thin ∅ (ν a).G (ν a).col (ν a).t

/-- Pads at the nodes give pads for every set system on the tree τ, and one length of key serves them all. -/
theorem NodesHavePads.exists_key {τ : α → Shape} {floor : ∀ a, Fin (n a) → (τ a).Floor} {ka k m : ℕ} {J : α → Type}
    [∀ a, Coded (J a)] [∀ a, Fintype (J a)] {cut : ∀ a, (Index g 2 ⊕ Index g 1) ⊕ Unit ↪ J a}
    (pads : NodesHavePads e n g u) (hn : LogSize e n) (hu : PTime e u) (hτ : VShape e τ) (hfloor : PTime e floor)
    (fit : ∀ a, (τ a).Fits (floor a) ka k m 0 g (u a))
    (sizes : ∀ a, (τ a).h = 6 ∧ 0 < ka ∧ 0 < k ∧ 0 < m ∧ (τ a).t ≤ u a) (hJ : Listed e J)
    (hcut : PTime e fun a => ⇑(cut a)) :
    ∃ lam : α → ℕ, PTime e lam ∧ ∀ {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
      ∀ {C : α' → Codes} [∀ a, (C a).IsCoded] (label : ∀ a, Fin (n (φ a)) → (C a).Label)
        (col : ∀ a, Fin (n (φ a)) → (τ (φ a)).Node → ∀ f, Fin ((τ (φ a)).cols f)),
        (USystem e' fun a => system (floor (φ a)) (label a) (col a)) →
        ∀ {d : α' → ℕ}, PTime e' d → (∀ a, d a ≤ (system (floor (φ a)) (label a) (col a)).last) →
          SecurePads e' (fun a => (system (floor (φ a)) (label a) (col a)).padTree (J (φ a)) (d a) (lam (φ a)))
            fun a => 4 * (k * u (φ a)) := by
  classical
  have ⟨_, _, _, _, _, _, _⟩ := hτ
  have := hn.ptime
  -- The length is fixed for all the tasks that a node could have.
  obtain ⟨lam, F, hlam, secure, splits⟩ := (pads (Extends.fst (ι := fun a => Fin (2 * (τ a).half) ×
      {G : Fin 7 → Fin ((τ a).steps + (τ a).h) // StrictMono G} × (Fin (n a) → ∀ f, Fin ((τ a).cols f)) ×
      ((Index g 2 ⊕ Index g 1) ⊕ Unit → Finset (Fin (n a)))))
    (fun p => .ofShape (fit p.1) (sizes p.1) p.2.1 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2)
    (by
      refine ⟨hn.pull _ ptree_ext, hu.weaken, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals dsimp only [Floors.ofShape]; ptime)).exists_key (by ptime)
  refine ⟨lam, hlam, fun {α' _ e' φ} hφ C _ label col hσ d hd shallow => ?_⟩
  let σ (a) := system (floor (φ a)) (label a) (col a)
  let Request (a) := Finset (Fin (n (φ a))) × ((σ a).Inner (d a) × J (φ a) → Finset (Fin (n (φ a))))
  have request := (Extends.fst (ι := Request)).trans hφ
  have node := (Extends.fst (ι := fun p : Σ a, Request a => (σ p.1).Inner (d p.1))).trans request
  -- Each inner node finds its task, and takes the pad for it.
  obtain ⟨b, G, c, hb, hG, hc, found⟩ :=
    exists_floors (e := ext (ext e' Request) fun p => (σ p.1).Inner (d p.1)) (τ := fun q => τ (φ q.1.1))
      (floor := fun q => floor (φ q.1.1)) (label := fun q => label q.1.1) (col := fun q => col q.1.1)
      (ν := fun q => q.2.1) (hτ.pull _ node.code) (hfloor.pull _ node.code) (hσ.pull _ (ptree_ext.pull _ ptree_ext))
      PTime.var.subtypeVal (fun _ => (sizes _).1) fun q => q.2.2.trans_le (shallow _)
  have task : PTree (ext (ext e' Request) fun p => (σ p.1).Inner (d p.1)) fun q =>
      .node (e (φ q.1.1)) (enc (b q, G q, c q, fun j => q.1.2.2 (q.2, cut (φ q.1.1) j))) :=
    node.code.node (hb.pair (hG.pair (hc.pair (by have := hcut.pull _ node.code; unfold Request; ptime))))
  obtain ⟨P, Q, hP, hQ, left, right, hidden⟩ := exists_tree_pads (e := ext e' Request) (σ := fun p => σ p.1)
    (d := fun p => d p.1) (J := fun p => J (φ p.1)) (D := fun p => p.2.1) (S := fun p => p.2.2)
    (cut := fun p => cut (φ p.1)) (w := fun p => 4 * (k * u (φ p.1))) (lam := fun p => lam (φ p.1))
    (len := fun p => ((σ p.1).padTree (J (φ p.1)) (d p.1) (lam (φ p.1))).keyLen)
    (F := fun q => F ⟨φ q.1.1, b q, G q, c q, fun j => q.1.2.2 (q.2, cut (φ q.1.1) j)⟩)
    (hσ.pull _ ptree_ext) (hn.pull _ request.code)
    ((hn.of_le (m := fun a => 4 * (k * u a)) (by ptime) fun a => by have := (fit a).short; omega).pull _ request.code)
    hd.weaken (hlam.pull _ request.code) (hJ.pull _ request.code) PTime.var.fst (hcut.pull _ request.code)
    (fun _ => congrArg (· * _) Nat.card_eq_fintype_card.symm)
    (Secure.pull secure (fun q => ⟨φ q.1.1, b q, G q, c q, fun j => q.1.2.2 (q.2, cut (φ q.1.1) j)⟩) task node.same) (by
      rw [funext fun q : Σ q, V (lam (φ q.1.1)) => (found q.1).1]
      exact (splits.pull (fun q : Σ q : Σ p : Σ a, Request a, (σ p.1).Inner (d p.1), V (lam (φ q.1.1)) =>
        ⟨⟨φ q.1.1.1, b q.1, G q.1, c q.1, fun j => q.1.1.2.2 (q.1.2, cut (φ q.1.1.1) j)⟩, q.2⟩)
        ((task.pull _ ptree_ext).node PTime.var)).mono fun q => (found q.1).2)
  exact ⟨fun a r => P ⟨a, r⟩, fun a r => Q ⟨a, r⟩, hP, hQ, fun a r => left ⟨a, r⟩, fun a r => right ⟨a, r⟩, hidden⟩

/-- Checked random choices may be assumed at all the nodes. -/
theorem NodesHavePads.choosing {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] {Ω : ∀ a, ι a → Type}
    [∀ a i, Coded (Ω a i)] [∀ a i, Finite (Ω a i)] [∀ a i, Nonempty (Ω a i)] (good : ∀ a i, Ω a i → Prop) (two : 2 ≤ g)
    (small : Negligible e fun a => 1 / 2 ^ 2 ^ u a) (hι : Listed e ι) (hΩ : Coins (ext e ι) fun p => Ω p.1 p.2)
    (check : PDec (ext (ext e ι) fun p => Ω p.1 p.2) fun q => good q.1.1 q.1.2 q.2)
    (h : ∀ {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
      (Chooses e' fun a => good (φ a)) → NodesHavePads e' (fun a => n (φ a)) g fun a => u (φ a)) :
    NodesHavePads e n g u := fun α' _ _ φ hφ ν hν =>
  .choosing (good := fun a => good (φ a)) hν.n (hν.rows two) hν.Y hν.S (hι.pull _ hφ.code)
    (hΩ.pull (fun p : Σ a, ι (φ a) => ⟨φ p.1, p.2⟩) (hφ.code.ext_map ι))
    (check.pull (fun q : Σ p : Σ a, ι (φ a), Ω (φ p.1) p.2 => ⟨⟨φ q.1.1, q.1.2⟩, q.2⟩)
      (((hφ.code.ext_map ι).pull _ ptree_ext).node PTime.var)) (hν.chunk two).two_pow (small.pull φ hφ.code hφ.same)
    fun hψ chosen => h (hψ.trans hφ) chosen .refl _ (hν.pull _ hψ.code)

/-- There are generators in two parts for all lengths f of the blocks and all error rates 2^-z that a node can ask
for. -/
def HasTwoParts (e : α → Unif.Tree) (L : Type) [Coded L] [Fintype L] (c : ℕ) (n u : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α}, Extends e' e φ →
    ∀ {z f : α' → ℕ}, PTime e' z → PTime e' f → (∀ a, 1 ≤ z a ∧ z a ≤ f a ∧ f a ≤ n (φ a) + 1) →
      TwoParts e' L (fun a => n (φ a)) f (fun a => c * (z a + u (φ a))) (fun a => c * (f a + u (φ a))) z

/-- **A generator in two parts gives pads** (Propositions 10.3 and 10.4). The patterns and the tags are drawn and
checked. -/
theorem HasTwoParts.nodesHavePads {L : Type} [Coded L] [Fintype L] [Nonempty L] {c Q : ℕ}
    (parts : HasTwoParts e L c n u) (τ : Teams L Q) (hn : LogSize e n) (two : 2 ≤ g) (hc : c + 2 ≤ g ^ g)
    (windows : 32 * (Q + 1) ^ 3 ≤ g ^ 2) (cost : 2 ^ (256 * (Q + 1) ^ 3) ≤ g ^ g)
    (large : ∀ a, τ.terms + Fintype.card L ≤ u a) (small : Negligible e fun a => 1 / 2 ^ 2 ^ u a) :
    NodesHavePads e n g u := by
  have : NeZero g := ⟨by omega⟩
  have ⟨_, _, _, _⟩ := hn
  refine NodesHavePads.choosing (fun a (i : Fin (n a + 1) × Fin (n a + 1) × Fin (n a + 1) × Fin (2 * g + 1))
      (f : Fin i.1 → V i.2.1 → Fin g) => ShowsPatterns i.2.2.2 i.2.2.1 f) two small (by ptime) ?_ ?_
    fun {α' _ e' φ} hφ patterns => ?_
  · have := ((hn.pull (e' := ext e fun a => Fin (n a + 1) × Fin (n a + 1) × Fin (n a + 1) × Fin (2 * g + 1)) _
      ptree_ext).of_le (m := fun p => p.2.2.1) (by ptime) fun p => Nat.le_of_lt_succ p.2.2.1.2).cube
    ptime
  · exact pdec_showsPatterns (R := 2 * g)
      ((hn.pull _ (ptree_ext.pull _ ptree_ext)).of_le (by ptime) fun q => Nat.le_of_lt_succ q.1.2.2.1.2) (by ptime)
      (fun q => Nat.le_of_lt_succ q.1.2.2.2.2.2) (by ptime) .var
  have hn' := hn.pull φ hφ.code
  have ⟨_, _, _, _⟩ := hn'
  refine NodesHavePads.choosing
    (fun a (i : Fin (n (φ a) + 1) × Fin (n (φ a) + 1) × Finset (Fin (n (φ a))) × (τ.Window → Finset (Fin (n (φ a)))))
      (tags : Fin i.1 → Halving.Bx.Tags (Q + 1) (Fin (n (φ a))) τ.Member) => τ.GoodTags i.2.2.1 i.2.2.2 i.2.1 tags) two
    (small.pull φ hφ.code hφ.same) ?_ (by ptime)
    (τ.pdec_goodTags (hn'.pull _ (ptree_ext.pull _ ptree_ext)) (by ptime) (by ptime) (by ptime) .var)
    fun hψ tags _ _ _ _ hχ ν hν => ?_
  · have sets := (Listed.fin hn'.ptime).finset (by simpa using hn'.pbound)
    have := sets.piConst τ.Window
    ptime
  have all := (hχ.trans hψ).trans hφ
  have := hν.G
  exact hν.pad (τ := τ) (Chooses.pull patterns _ (hχ.trans hψ).code) (Chooses.pull tags _ hχ.code) two hc windows cost
    (fun _ => large _) (small.pull _ all.code all.same) (parts all (by ptime) (by ptime) fun a =>
      ⟨Nat.succ_pos _, Nat.succ_le_succ (ν a).grows, by simpa using card_le_univ ((ν a).G 4)⟩)

/-- Pads at the nodes give the pads that the scheme asks for. -/
theorem NodesHavePads.hasSecurePads (pads : NodesHavePads e n g u) : HasSecurePads e n (fun _ => g) u := by
  intro ka m k _ B hB same k_pos le
  obtain rfl : (fun a => (B a).n) = n := funext fun a => (same a).1
  obtain rfl : (fun a => (B a).u) = u := funext fun a => (same a).2.2
  have fit (a) : (B a).τ.Fits (B a).floor ka k m 0 g (B a).u :=
    (congrArg (fun g => (B a).τ.Fits (B a).floor ka k m 0 g (B a).u) (same a).2.1).mp
      ((B a).fit.mono (le.trans (B a).le))
  have sizes (a) : (B a).τ.h = 6 ∧ 0 < ka ∧ 0 < k ∧ 0 < m ∧ (B a).τ.t ≤ (B a).u :=
    ⟨rfl, Nat.pos_of_ne_zero (NeZero.ne ka), k_pos, by omega, Nat.le_mul_of_pos_left _ (B a).ωp⟩
  obtain ⟨cut, hcut⟩ := (Listed.const ((Index g 2 ⊕ Index g 1) ⊕ Unit)).exists_embedding hB.index fun a => by
    rw [← show (B a).g = g from (same a).2.1]
    exact Nat.card_le_card_of_injective _ (NoisyParity.pdEmb (B a).g2 le_rfl).injective
  exact exists_key (τ := fun a => (B a).τ) pads (.of_two_pow hB.points) hB.u hB.shape hB.floor fit sizes hB.index hcut

end NoAdvice
