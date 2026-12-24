import NoAdvice.Tools.SinglePads
import NoAdvice.Tools.CopyTables

/-! # The tool Copy

The key of a copy consists of independent pads, one for each post, and its new factors are sums and products of their
factors. So an algorithm can run a copy as soon as it can compute the cuts that the plan asks of the pads. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {idx : α → ℕ}

/-! ## The posts -/
section Posts
variable {σ : ∀ a, Copy (P a)} [∀ a o, Coded ((σ a).Post o)] {o : ∀ a, (P a).O}

/-- For each post, its window and the component that it hides are computed. -/
structure UPosts (e : α → Unif.Tree) (σ : ∀ a, Copy (P a)) [∀ a o, Coded ((σ a).Post o)] : Prop where
  wins : PTime (ext e fun a => (P a).O) fun p => (σ p.1).win p.2
  srcs : PTime (ext e fun a => (P a).O) fun p => (σ p.1).src p.2

omit [∀ a, Fintype (X a)] in
theorem UPosts.pull (h : UPosts e σ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPosts e' fun a => σ (φ a) :=
  ⟨h.wins.pull _ (hφ.ext_map fun a => (P a).O), h.srcs.pull _ (hφ.ext_map fun a => (P a).O)⟩

variable [∀ a, Coded (σ a).Comp] {μ : ∀ a, (σ a).Maps 0 1} [∀ a o, Coded ((μ a).Key o)] {d : ∀ a, (P a).Data}

@[ptime] theorem UCopy.post {k : ∀ a, (μ a).Key (o a)} (h : UCopy e μ) (hσ : UPosts e σ)
    (hZ : Unif.Listed e fun a => X a → F2) (ho : PTime e o) (hk : PTime e k) (hd : PTime e d) :
    PTime e fun a => (μ a).post (o a) (k a) (d a) := by
  have src : PTime e fun a => (σ a).src (o a) := hσ.srcs.pull _ ho.ptree_ext
  have := src.listed
  unfold Copy.Maps.post Copy.datum
  ptime

omit [∀ a, Coded (σ a).Comp] [∀ a o, Coded ((μ a).Key o)] in
/-- Lemma 18.1(a). The posts of a computed origin hide all computed valid factors. -/
theorem CopyHides.post [HasInput α] [HasInput α'] (h : CopyHides e μ) (hσ : UPosts e σ)
    (hZ : Unif.Listed e fun a => X a → F2) {φ : α' → α} (hφ : Extends e' e φ) (o : ∀ a, (P (φ a)).O)
    (d : ∀ a, (P (φ a)).Data) (valid : ∀ a, (P (φ a)).Valid (d a)) (ho : PTime e' o) (hd : PTime e' d) :
    Secure e' (fun a => law fun k => (μ (φ a)).post (o a) k (d a)) fun a => (σ (φ a)).unif (o a) := by
  have code : PTree e' fun a => ext e (fun a => (P a).O) ⟨φ a, o a⟩ := hφ.code.node ho
  have src : PTime e' fun a => (σ (φ a)).src (o a) := hσ.srcs.pull _ code
  have := src.listed
  have := hZ.pull φ hφ.code
  refine ((Secure.pull h _ code hφ.same).map (fun a t i => t i + (σ (φ a)).datum (d a) (o a) i)
    (by unfold Copy.datum; ptime)).congr (fun _ => rfl) fun a => ?_
  have mem (i) : (σ (φ a)).datum (d a) (o a) i ∈ Bl ((σ (φ a)).win (o a) i) := by
    obtain ⟨k⟩ := (μ (φ a)).nonempty (o a)
    exact (add_mem_cancel_left ((μ (φ a)).pad_mem _ k i)).1 ((μ (φ a)).post_mem _ k (valid a) i)
  exact (law_comp (law_add_right fun i => (⟨_, mem i⟩ : Bl ((σ (φ a)).win (o a) i)))
    fun u i => (u i : Table (X (φ a)))).symm

end Posts

/-! ## The copy of a plan -/
variable [∀ a, DecidableEq (X a)] {Cl Ta Nm : α → Type}

/-- The cuts that a plan asks of its pads are computed. -/
structure UPlan (e : α → Unif.Tree) (π : ∀ a, Plan (P a) (T a) (Cl a) (Ta a) (Nm a)) : Prop where
  plus : PTime (ext e fun a => (P a).O) fun p => ((π p.1).target p.2).plus ((π p.1).ta p.2)
  origin : PTime (ext e fun a => (P a).O) fun p => ((π p.1).target p.2).g 0 ((π p.1).org p.2)
  left : PTime (ext (ext e fun a => (P a).A) fun p => (T p.1).Node)
    fun q => ((π q.1.1).target ((P q.1.1).orgA q.1.2)).g 1 ((π q.1.1).nameA q.1.2 q.2)
  right : PTime (ext (ext e fun a => (P a).B) fun p => (T p.1).Node)
    fun q => ((π q.1.1).target ((P q.1.1).orgB q.1.2)).g 2 ((π q.1.1).nameB q.1.2 q.2)

variable [∀ a, Fintype (Cl a)]

omit [∀ a, Fintype (X a)] [∀ a, (T a).IsCoded] in
/-- The posts of a plan are the components of the given products. -/
theorem uPosts_plan (hP : UPairs e P) (π : ∀ a, Plan (P a) (T a) (Cl a) (Ta a) (Nm a)) :
    UPosts e fun a => (π a).copy :=
  ⟨by dsimp only [Plan.copy, Plan.board]; ptime,
    by dsimp only [Plan.copy, Plan.board]; unfold Sum.map Function.comp; ptime⟩

variable [HasInput α]

/-- Independent pads look uniform together, and the two factors of the single product that they sum to are computed from
their keys. -/
theorem secure_merge {I : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] (pads : PadsOn e T idx)
    (m : ∀ a, Merge (T a) (I a)) (hI : Unif.Listed e I) (hα : PTime (ext e I) fun p => (m p.1).α p.2)
    (hH : PTime e fun a => (m a).H)
    (hG : PTime (ext (ext e I) fun p => (T p.1).Node) fun q => (m q.1.1).G q.1.2 q.2) :
    ∃ (u : ∀ a, (m a).Maps 0 1) (_ : ∀ a, Coded (u a).Key), (Coins e fun a => (u a).Key) ∧
      PTime (ext e fun a => (u a).Key) (fun k => (u k.1).z k.2) ∧
      PTime (ext e fun a => (u a).Key) (fun k => (u k.1).p k.2) ∧
      PTime (ext e fun a => (u a).Key) (fun k => (u k.1).q k.2) ∧
      Secure e (fun a => law (u a).z) fun a => unifIn fun i => Bl ((m a).α i) := by
  have ⟨hZ, hT, hlen, _, _⟩ := pads
  obtain ⟨Z, p, hp, hides⟩ := pads.single (fun a => (m a).α) (fun a i y => (m a).H ∪ (m a).G i y) hα (by ptime)
  let K (a) := ∀ i, (T a).Key × (T a).mask ((m a).α i)
  refine ⟨fun a => mergeMaps (m a) (p a), fun a => inferInstanceAs (Coded (K a)), ?_, ?_, ?_, ?_, ?_⟩
  · show Coins e fun a => ∀ i, (T a).Key × (T a).mask ((m a).α i)
    ptime
  · show PTime (ext e fun a => ∀ i, (T a).Key × (T a).mask ((m a).α i))
      fun k i => ((k.2 i).2 : Table (X k.1)) + (p k.1).diag i (k.2 i).1 () ()
    ptime
  · show PTime (ext e fun a => ∀ i, (T a).Key × (T a).mask ((m a).α i)) fun k y => ∑ i, (p k.1).P i (k.2 i).1 y ()
    ptime
  · show PTime (ext e fun a => ∀ i, (T a).Key × (T a).mask ((m a).α i)) fun k y => ∑ i, (p k.1).Q i (k.2 i).1 y ()
    ptime
  · exact Secure.pi
      (fun a i (k : (T a).Key × (T a).mask ((m a).α i)) => (k.2 : Table (X a)) + (p a).diag i k.1 () ())
      (fun a i (t : Bl ((m a).α i)) => (t : Table (X a))) hides

/-- **Copy** (Lemma 18.1(b)). Secure pads realize the copy of every computed plan: an algorithm can run it, and no
algorithm tells the pads of an origin from uniform tables. -/
theorem secure_plan (pads : PadsOn e T idx) (hP : UPairs e P) {π : ∀ a, Plan (P a) (T a) (Cl a) (Ta a) (Nm a)}
    (hπ : UPlan e π) : SecureCopy e fun a => (π a).copy := by
  have ⟨hZ, hT, _, _, _⟩ := pads
  have each := pads.pull (Extends.fst (e := e) (ι := fun a => (P a).O))
  have left := hπ.left.pull (e' := ext (ext (ext e fun a => (P a).O) fun o => {i // (P o.1).orgA i = o.2})
    fun i => (T i.1.1).Node) (fun q => ⟨⟨q.1.1.1, q.1.2.1⟩, q.2⟩) (by ptree)
  have right := hπ.right.pull (e' := ext (ext (ext e fun a => (P a).O) fun o => {j // (P o.1).orgB j = o.2})
    fun j => (T j.1.1).Node) (fun q => ⟨⟨q.1.1.1, q.1.2.1⟩, q.2⟩) (by ptree)
  obtain ⟨u, _, uCoins, uz, up, uq, uHides⟩ := secure_merge each (fun o => (π o.1).left o.2) (by ptime)
    (by dsimp only [Plan.left]; ptime) (hπ.plus.union hπ.origin)
    (left.congr fun q => by simp only [Plan.left, q.1.2.2])
  obtain ⟨v, _, vCoins, vz, vp, vq, vHides⟩ := secure_merge each (fun o => (π o.1).right o.2) (by ptime)
    (by dsimp only [Plan.right]; ptime) (hπ.plus.union hπ.origin)
    (right.congr fun q => by simp only [Plan.right, q.1.2.2])
  refine ⟨fun a => planMaps (π a) (fun o => u ⟨a, o⟩) fun o => v ⟨a, o⟩,
    fun a o => inferInstanceAs (Coded ((u ⟨a, o⟩).Key × (v ⟨a, o⟩).Key)), mk% ⟨uCoins.prod vCoins, ?_, ?_⟩, ?_⟩
  · show PTime (ext (ext e fun a => (P a).O) fun o => (u o).Key × (v o).Key)
      fun k => Sum.elim ((u k.1).z k.2.1) ((v k.1).z k.2.2)
    ptime
  · show PTime (ext (ext e fun a => (P a).O) fun o => (u o).Key × (v o).Key)
      fun k (c : (T k.1.1).Node × (T k.1.1).Node) =>
        ![(u k.1).p k.2.1 c.1 * (v k.1).p k.2.2 c.2, (u k.1).q k.2.1 c.1 * (v k.1).q k.2.2 c.2]
    ptime
  · exact secure_sumElim (e := ext e fun a => (P a).O) (fun o => (π o.1).copy.win o.2) (fun o => (u o).z)
      (fun o _ => (v o).z) uHides vHides.weaken (by ptime) (by ptime) (uPosts_plan hP π).wins uCoins uz

/-- Copying twice (Lemma 18.1(c)). The posts of the second copy hide the new factors of the first. -/
theorem secure_plan_twice {Cl' Ta' Nm' : α → Type} [∀ a, Fintype (Cl' a)] (pads : PadsOn e T idx) (hP : UPairs e P)
    {π : ∀ a, Plan (P a) (T a) (Cl a) (Ta a) (Nm a)} {π' : ∀ a, Plan (π a).next (T a) (Cl' a) (Ta' a) (Nm' a)}
    (hπ : UPlan e π) (next : UPairs e fun a => (π a).next) (hπ' : UPlan e π') :
    SecureCopy e fun a => (π a).copy.comp (π' a).copy := by
  have ⟨hZ, hT, _, _, _⟩ := pads
  obtain ⟨μ, _, hμ, first⟩ := secure_plan pads hP hπ
  obtain ⟨μ', _, hμ', second⟩ := secure_plan pads next hπ'
  have posts := uPosts_plan next π'
  let data (a) (o : (P a).O) (k : (μ a).Key o) : (π a).next.Data := Pairs.dataOn _ (· = o) fun _ => (μ a).out o k
  have hdata : PTime (ext (ext e fun a => (P a).O) fun o => (μ o.1).Key o.2) fun k => data k.1.1 k.1.2 k.2 := by
    unfold data Pairs.dataOn
    ptime
  refine ⟨fun a => compMaps (μ a) (μ' a) fun _ => pairWin_mono subset_rfl (Target.side_subset_marked _ _ _),
    fun a o => inferInstanceAs (Coded ((μ a).Key o × (μ' a).Key o)), mk% ⟨hμ.coins.prod hμ'.coins, ?_, ?_⟩, ?_⟩
  · show PTime (ext (ext e fun a => (P a).O) fun o => (μ o.1).Key o.2 × (μ' o.1).Key o.2)
      fun k => Sum.elim ((μ k.1.1).pad k.1.2 k.2.1) ((μ' k.1.1).post k.1.2 k.2.2 (data k.1.1 k.1.2 k.2.1))
    clear_value data
    ptime
  · show PTime (ext (ext e fun a => (P a).O) fun o => (μ o.1).Key o.2 × (μ' o.1).Key o.2)
      fun k => (μ' k.1.1).out k.1.2 k.2.2
    ptime
  · refine secure_sumElim (e := ext e fun a => (P a).O) (fun o => ((π o.1).copy.comp (π' o.1).copy).win o.2)
      (fun o => (μ o.1).pad o.2) (fun o k k' => (μ' o.1).post o.2 k' (data o.1 o.2 k)) first
      (second.post (e' := ext (ext e fun a => (P a).O) fun o => (μ o.1).Key o.2) posts hZ (Extends.fst.trans .fst)
        (fun k => k.1.2) (fun k => data k.1.1 k.1.2 k.2) (fun k => Pairs.valid_dataOn ?_) PTime.var.weaken hdata)
      (by ptime) posts.wins.listed ((uPosts_plan hP π).wins.sumElimTable posts.wins) hμ.coins hμ.pads
    rintro _ rfl c i
    exact Bl.mono ((μ _).out_mem _ k.2 c i) (pairWin_mono subset_rfl (Target.side_subset_marked _ _ _) c i)

end NoAdvice
