import NoAdvice.Method.FastTime
import NoAdvice.Tools.SecretMatrix
import NoAdvice.Tools.Layers

/-! # One step of the sharing

Every left component has two copies of the secret matrix. On either side, one copy shows its first inner product and the
other its second, and the masking row of the latter hides the component. This is Proposition 17.9. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

section Codes
variable {X Name Col Mask : Type} [DecidableEq X] [Coded Name] [Fintype Name] [Coded Col] [Fintype Col] [Coded Mask]
  [Fintype Mask] {P : Pairs X} [P.IsCoded] (ar : Arrays P Name Col Mask) [ar.T.IsCoded]
instance : ar.next.IsCoded where
  origin := inferInstanceAs (Coded (P.O ⊕ ar.Keyed ⊕ ar.Opened))
  left := inferInstanceAs (Coded (((P.A × F2) ⊕ ar.Keyed ⊕ ar.Opened) × Mask))
  right := inferInstanceAs (Coded (P.B ⊕ ar.Keyed ⊕ ar.Opened))
instance : Coded ar.layer.J := inferInstanceAs (Coded (ar.Keyed ⊕ ar.Opened))
end Codes

theorem sum_bit {M : Type} [AddCommMonoid M] (f : F2 → M) (b : F2) : ∑ t, f t = f b + f (b + 1) := by
  rcases F2.eq_zero_or_one b with rfl | rfl
  exacts [F2.sum_univ f, (F2.sum_univ f).trans (add_comm _ _)]

open Classical in
/-- The class sums of uniform components are uniform, and independent of all other coins. -/
theorem law_classSum_beside {X Cl β : Type} [Fintype X] [Fintype Cl] {P : Pairs X} (cls : P.O → Cl) {K : P.A → Type}
    [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] (Ψ : (∀ i, K i) → β) :
    (law fun p : (∀ c, P.classSpace cls c) × ∀ i, K i => (fun c => (p.1 c : Table X), Ψ p.2)) =
      law fun k : ∀ i, Bl (P.α i) × K i => (P.classSum cls fun i => (k i).1, Ψ fun i => (k i).2) := by
  rw [← law_equiv (Equiv.arrowProdEquivProdArrow _ (fun i => Bl (P.α i)) K).symm, law_prod', law_prod']
  refine Law.bind_congr _ fun k => ?_
  simpa using law_comp_congr (Pairs.law_classSum (cls := cls) (v := 0) fun _ => zero_mem _).symm fun u => (u, Ψ k)

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Name Col Mask Cl : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)] [∀ a, Coded (Col a)]
  [∀ a, Fintype (Col a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] [∀ a, Coded (Cl a)] [∀ a, Fintype (Cl a)]
  {P : ∀ a, Pairs (X a)} {ar : ∀ a, Arrays (P a) (Name a) (Col a) (Mask a)} [∀ a, (ar a).T.IsCoded]

/-! ## One component -/

open Arrays.Factors in
/-- The copies F and F' hide the component d. The second copy is replaced for fixed coins of the first, and then the
first is replaced. -/
theorem hides_component [HasInput α] {i : ∀ a, (P a).A} {t t' : α → F2} {F : ∀ a, (ar a).Factors (i a, t a)}
    {F' : ∀ a, (ar a).Factors (i a, t' a)} [∀ a s, Coded (F a s).K] [∀ a s, Coded (F' a s).K] (good : ∀ a, (ar a).Good)
    (h : MatrixHides e F) (h' : MatrixHides e F') (hF : UMatrix e F) (hF' : UMatrix e F') (d b : ∀ a, Table (X a))
    (hd : PTime e d) (hb : PTime e b) (left : ∀ a, d a ∈ Bl ((P a).α (i a)))
    (right : ∀ a y, b a ∈ Bl (((ar a).G (i a, t a) true).own y)) :
    Secure e (fun a => law fun c : (F a).Coins × (F' a).Coins =>
        (d a + (post c.1 + post c.2), prods c.1 (b a) true, prods c.2 (b a) false))
      fun a => law fun p : Bl ((P a).α (i a)) × (F a).Ideal true × (F' a).Ideal false =>
        ((p.1 : Table (X a)), ideal p.2.1, ideal p.2.2) := by
  have hZ := hF.first.points
  have second : Secure (ext e fun a => (F a).Coins)
      (fun p => law fun c : (F' p.1).Coins => (d p.1 + (post p.2 + post c), prods c (b p.1) false))
      fun p => law fun q : Bl ((P p.1).α (i p.1)) × (F' p.1).Ideal false => ((q.1 : Table (X p.1)), ideal q.2) := by
    refine (Secure.map (e := ext e fun a => (F a).Coins) (h'.prods_false hF' b).weaken
      fun p y => (d p.1 + post p.2 + y.1, y.2)).congr (fun p => by simp only [← add_assoc]; rfl) fun p => ?_
    exact (law_comp_fst (fun _ => law_add_left
      (⟨d p.1 + post p.2, add_mem (left _) (post_mem p.2 (good _))⟩ : Bl ((P p.1).α (i p.1)))) _).symm
  have both := Secure.then_pair _ _
    (fun a (c : (F a).Coins) (c' : (F' a).Coins) => (d a + (post c + post c'), prods c' (b a) false))
    (fun a (q : Bl ((P a).α (i a)) × (F' a).Ideal false) => ((q.1 : Table (X a)), ideal q.2))
    (h.prods_true hF hb right) second hF.coins
    ((Coins.subspace (uSpan_blind hZ hF.left) (by ptime)).prod (hF'.idealCoins false))
  exact (both.map fun _ y => (y.2.1, y.1, y.2.2)).congr (fun _ => rfl) fun _ => law_left_comm _

/-! ## The tables of the step are computed -/
variable [∀ a, (P a).IsCoded]

omit [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] in
/-- The products of the step are tabulated through their index by copy, family and name. -/
theorem ptime_layerTable {β : α → Type} [∀ a, Coded (β a)]
    (f : ∀ a, (P a).A × F2 → Bool → Name a ⊕ Col a × (ar a).T.Node → β a)
    (products : Unif.Listed e fun a => (ar a).Keyed ⊕ (ar a).Opened)
    (hf : PTime (ext e fun a => ((P a).A × F2) × Bool) fun x => f x.1 x.2.1 x.2.2) :
    PTime e fun a (x : (ar a).Keyed ⊕ (ar a).Opened) =>
      f a ((ar a).index x).1 ((ar a).index x).2.1 ((ar a).index x).2.2 := by
  have index : PTime (ext e fun a => (ar a).Keyed ⊕ (ar a).Opened) fun x => (ar x.1).index x.2 := by
    simp only [Arrays.index, Equiv.coe_fn_mk]
    ptime
  exact .lam products (.app (fun x : Σ a, (ar a).Keyed ⊕ (ar a).Opened => f x.1 _ _) _
    (hf.pull (fun x : Σ a, (ar a).Keyed ⊕ (ar a).Opened => ⟨x.1, ((ar x.1).index x.2).1, ((ar x.1).index x.2).2.1⟩)
      (ptree_ext.node (index.fst.pair index.snd.fst))) index.snd.snd)

omit [∀ a, Coded (Mask a)] in
/-- The products on the chosen sides are put in their places, and the others are 0. -/
theorem ptime_place {b : ∀ a, (P a).O → F2} {w : ∀ a, (P a).A →
      (Name a ⊕ Col a × (ar a).T.Node → Fin 2 → Table (X a)) × (Name a ⊕ Col a × (ar a).T.Node → Fin 2 → Table (X a))}
    (hZ : Unif.Listed e fun a => X a → F2) (hP : UPairs e P)
    (entries : Unif.Listed e fun a => Name a ⊕ Col a × (ar a).T.Node)
    (products : Unif.Listed e fun a => (ar a).Keyed ⊕ (ar a).Opened) (hb : PTime e b) (hw : PTime e w) :
    PTime e fun a => Arrays.place (a := ar a) (b a) (w a) := by
  unfold Arrays.place Layer.live
  simp only [Arrays.layer_side, Arrays.layer_org]
  exact ptime_layerTable (ar := ar) (fun a g s y => if (g.2 + if s then 0 else 1) = b a ((P a).orgA g.1) then
    (if s then (w a g.1).1 y else (w a g.1).2 y) else 0) products (by ptime)

section Matrices
variable {F : ∀ a g, (ar a).Factors g} [∀ a g s, Coded (F a g s).K]
  (hF : UMatrix (ext e fun a => (P a).A × F2) fun g => F g.1 g.2)
include hF

/-- The matrix of a computed copy is computed. -/
theorem UMatrix.copy (φ : α' → α) (g : ∀ a, (P (φ a)).A × F2) (hφ : PTree e' fun a => e (φ a) := by ptree)
    (hg : PTime e' g := by ptime) : UMatrix e' fun a => F (φ a) (g a) :=
  hF.pull (fun a => ⟨φ a, g a⟩) (hφ.node hg)

variable (hZ : Unif.Listed e fun a => X a → F2) (hP : UPairs e P)
include hP

include hZ in
/-- The posts are computed. -/
theorem ptime_stepPost : PTime (ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data)
    fun q i => q.2.1 i + ∑ t, Arrays.Factors.post (q.1.2 i t) := by
  have copies := hF.copy
    (e' := ext (ext (ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data) fun q => (P q.1.1).A) fun _ => F2)
    (fun t => t.1.1.1.1) fun t => (t.1.2, t.2)
  ptime

variable (products : Unif.Listed e fun a => (ar a).Keyed ⊕ (ar a).Opened)
include products

include hZ in
/-- The products that the step creates are computed. -/
theorem ptime_stepProd : PTime (ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data)
    fun q => Arrays.prod q.1.2 q.2 := by
  have copies := hF.copy
    (e' := ext (ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data) fun q => ((P q.1.1).A × F2) × Bool)
    (fun x => x.1.1.1) fun x => x.2.1
  exact ptime_layerTable (e := ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data) (ar := fun q => ar q.1.1)
    (fun q g s => Arrays.Factors.prods (q.1.2 g.1 g.2) ((P q.1.1).right q.2 ((P q.1.1).orgA g.1)) s)
    (products.pull _ PTree.self.fst.fst) (by unfold Pairs.right; ptime)

/-- The factors that it hands to the inner sharing are computed. -/
theorem ptime_stepInner (masks : Unif.Listed e Mask) :
    PTime (ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data) fun q => Arrays.inner q.1.2 q.2 := by
  have copies := hF.copy
    (e' := ext (ext (ext e fun a => Arrays.Coins (F a)) fun ω => Mask ω.1) fun m => ((P m.1.1).A × F2) × Bool)
    (fun x => x.1.1.1) fun x => x.2.1
  have each := copies.inner (c := fun x => x.1.1.2 x.2.1.1 x.2.1.2) (m := fun x => x.1.2) (by ptime) PTime.var.snd
    (by ptime)
  have left := ptime_layerTable (e := ext (ext e fun a => Arrays.Coins (F a)) fun ω => Mask ω.1)
    (ar := fun m => ar m.1.1) (fun m g s => (F m.1.1 g s).prods (Arrays.Factors.key (m.1.2 g.1 g.2) s)
      (Arrays.Factors.mask (m.1.2 g.1 g.2) s · m.2)) (products.pull _ PTree.self.fst.fst) each
  replace copies := hF.copy (e' := ext (ext e fun a => Arrays.Coins (F a)) fun ω => ((P ω.1).A × F2) × Bool)
    (fun x => x.1.1) fun x => x.2.1
  replace each := copies.cofactor (c := fun x => x.1.2 x.2.1.1 x.2.1.2) (by ptime) PTime.var.snd
  have right := ptime_layerTable (e := ext e fun a => Arrays.Coins (F a)) (ar := fun ω => ar ω.1)
    (fun ω g s => (F ω.1 g s).second (Arrays.Factors.key (ω.2 g.1 g.2) s)) (products.pull _ ptree_ext) each
  obtain ⟨L, hL, eqL⟩ := exists_name left
  obtain ⟨R, hR, eqR⟩ := exists_name right
  clear copies each left right
  have time : PTime (ext (ext e fun a => Arrays.Coins (F a)) fun ω => (P ω.1).Data) fun q =>
      (fun i : (((P q.1.1).A × F2) ⊕ (ar q.1.1).Keyed ⊕ (ar q.1.1).Opened) × Mask q.1.1 =>
        i.1.elim (fun g => ((q.1.2 g.1 g.2).1.2.1 none i.2 : Table (X q.1.1))) fun x => L ⟨q.1, i.2⟩ x 0,
        Sum.elim q.2.2 (R q.1)) := by ptime
  subst eqL eqR
  exact time.congr fun q => Prod.ext (funext fun | (.inl _, _) => rfl | (.inr _, _) => rfl)
    (funext fun | .inl _ => rfl | .inr _ => rfl)

/-! ## The step hides the factors -/

include hZ in
/-- On the chosen sides, the class sums of the posts and the new products look like uniform tables and the products of
uniform rows. The components are hidden one at a time, each by its own two copies. -/
theorem hides_step [HasInput α] {cls : ∀ a, (P a).O → Cl a}
    (entries : Unif.Listed e fun a => Name a ⊕ Col a × (ar a).T.Node) (good : ∀ a, (ar a).Good)
    (hides : MatrixHides (ext e fun a => (P a).A × F2) fun g => F g.1 g.2) (hCl : Unif.Listed e Cl)
    (hcls : PTime e cls) : Secure (withSides e P)
      (fun p => law fun ω : Arrays.Coins (F p.1.1) => ((P p.1.1).classSum (cls p.1.1) (Arrays.post ω p.1.2.2),
        (ar p.1.1).layer.live p.1.2.1 (Arrays.prod ω p.1.2.2)))
      fun p => law fun q : (∀ c, (P p.1.1).classSpace (cls p.1.1) c) × _ =>
        (fun c => (q.1 c : Table (X p.1.1)), Arrays.idealProd (F := F p.1.1) p.1.2.1 q.2) := by
  -- The two copies of a component, numbered by the side that is chosen for its origin.
  have one : Extends (ext (withSides e P) fun p => (P p.1.1).A) (ext e fun a => (P a).A × F2)
    fun i => ⟨i.1.1.1, i.2, i.1.1.2.1 ((P i.1.1.1).orgA i.2)⟩ := ⟨by unfold withSides; ptree, fun _ => rfl⟩
  have other : Extends (ext (withSides e P) fun p => (P p.1.1).A) (ext e fun a => (P a).A × F2)
    fun i => ⟨i.1.1.1, i.2, i.1.1.2.1 ((P i.1.1.1).orgA i.2) + 1⟩ := ⟨by unfold withSides; ptree, fun _ => rfl⟩
  unfold withSides at one other ⊢
  have h₁ := hF.pull _ one.code
  have h₂ := hF.pull _ other.code
  have right : PTime (ext (ext e fun a => (P a).Data) fun d => (P d.1).O) fun o => (P o.1.1).right o.1.2 o.2 := by
    unfold Pairs.right
    ptime
  have first := hides.pull one
  have second := hides.pull other
  have each := hides_component (fun i => good i.1.1.1) first second h₁ h₂
    (fun i => i.1.1.2.2.1 i.2) (fun i => (P i.1.1.1).right i.1.1.2.2 ((P i.1.1.1).orgA i.2)) (by ptime) (by ptime)
    (fun i => i.1.2.1 i.2) fun i => Arrays.right_mem (good _) i.1.2 (i.2, _)
  have all := each.family (by ptime) (h₁.coins.prod (h₂.coins :))
    (Coins.prod (by ptime) ((h₁.idealCoins true).prod (h₂.idealCoins false :)))
    (by dsimp only at h₁ h₂ ⊢; ptime) (by dsimp only at h₁ h₂ ⊢; ptime)
  refine (all.map (fun p w => ((P p.1.1).classSum (cls p.1.1) fun i => (w i).1,
    Arrays.place (a := ar p.1.1) p.1.2.1 fun i => (w i).2)) (by unfold Pairs.classSum; ptime [ptime_place])).congr
    (fun ⟨⟨a, b, d⟩, _⟩ => ?_) fun p => (law_classSum_beside (cls p.1.1) (Arrays.idealProd (F := F p.1.1) p.1.2.1) :)
  refine Eq.trans ?_ (congrArg (Law.map · _)
    (law_comp (law_pi_unif fun i => law_pair_bit (C := fun t => (F a (i, t)).Coins) (b ((P a).orgA i))) _))
  exact law_congr fun ω => Prod.ext
    (congrArg ((P a).classSum (cls a)) (funext fun i =>
      congrArg (d.1 i + ·) (sum_bit (fun t => Arrays.Factors.post (ω i t)) (b ((P a).orgA i)))))
    (Arrays.place_eq b fun g s => Arrays.Factors.prods (ω g.1 g.2) ((P a).right d ((P a).orgA g.1)) s).symm

end Matrices

/-! ## The step -/
variable [HasInput α] {idx idx' : α → ℕ} (good : ∀ a, (ar a).Good)
  (rows : ∀ s, SecureRows (ext e fun a => (P a).A × F2) (fun g => (ar g.1).G g.2 s) fun g => idx g.1)
  (few : ∀ a, Fintype.card (Name a) + Fintype.card (Col a) + 1 ≤ 2 ^ idx a) (pads : PadsOn e (fun a => (ar a).T) idx')
  (hP : UPairs e P) (hG : ∀ s, PTime (ext e fun a => (P a).A × F2) fun g => (ar g.1).G g.2 s)
  (hS : ∀ s, PTime (ext (ext e fun a => (P a).A × F2) fun g => Col g.1) fun w => (ar w.1.1).S w.1.2 s w.2)
  (names : Unif.Listed e Name) (cols : Unif.Listed e Col)
include good rows few pads hP hG hS names cols

/-- Secure rows and pads give every copy a computed secret matrix, whose two families of rows look uniform. -/
theorem exists_matrices : ∃ (F : ∀ a g, (ar a).Factors g) (_ : ∀ a g s, Coded (F a g s).K),
    UMatrix (ext e fun a => (P a).A × F2) (fun g => F g.1 g.2) ∧
      MatrixHides (ext e fun a => (P a).A × F2) fun g => F g.1 g.2 := by
  have ⟨hZ, hT, _, _, _⟩ := pads
  have each := pads.pull (Extends.fst (e := e) (ι := fun a => (P a).A × F2))
  have further : PTime (ext e fun a => (P a).A × F2) fun g => (ar g.1).further g.2 := by
    have := hG false
    unfold Arrays.further
    ptime
  obtain ⟨f, c, hf, first⟩ := secure_factors (rows true .refl _ further (fun g => by simpa using few g.1)
      fun g => fun | none => (good g.1).left_common g.2 | some z => (good g.1).own_common g.2 true z)
    each (fun g => (ar g.1).S g.2 true) (hG true) (hS true) further
    (fun g => fun | none => (good g.1).base_left g.2 | some z => (good g.1).base_own g.2 true z) _ fun _ _ _ => rfl
  obtain ⟨f', c', hf', second⟩ := secure_factors (rows false .refl _ (ptime_rowsOwn (hG true))
      (fun g => by simpa using Nat.le_of_succ_le (few g.1)) fun g => (good g.1).own_common g.2 false)
    each (fun g => (ar g.1).S g.2 false) (hG false) (hS false) (ptime_rowsOwn (hG true))
    (fun g => (good g.1).base_own g.2 false) (fun g y z => ((ar g.1).G g.2 true).own y ∪ ((ar g.1).G g.2 false).own z)
    fun _ _ _ => Finset.union_comm _ _
  let F (a g) : (ar a).Factors g := fun | true => f ⟨a, g⟩ | false => f' ⟨a, g⟩
  let coded (a g) : ∀ s, Coded (F a g s).K := fun | true => c ⟨a, g⟩ | false => c' ⟨a, g⟩
  exact ⟨F, coded, ⟨hf, hf', hG true, hG false, by ptime⟩, first, second⟩

/-- **Proposition 17.9.** Secure rows and pads make the step a secure layer. -/
theorem secure_step {cls : ∀ a, (P a).O → Cl a} (hCl : Unif.Listed e Cl) (hcls : PTime e cls)
    (masks : Unif.Listed e Mask) :
    SecureLayer e (fun a => (ar a).layer) cls (fun _ d d' => d.2 = d'.2) fun _ d d' => d.2 = d'.2 := by
  have ⟨hZ, hT, _, _, _⟩ := pads
  have entries : Unif.Listed e fun a => Name a ⊕ Col a × (ar a).T.Node := by ptime
  have products : Unif.Listed e fun a => (ar a).Keyed ⊕ (ar a).Opened := by ptime
  obtain ⟨F, _, hF, hides⟩ := exists_matrices good rows few pads hP hG hS names cols
  have coins := hF.coins
  exact ⟨_, fun a => stepMaps (good a) (F a) (cls a), fun a => inferInstanceAs (Coded (Arrays.Coins (F a))),
    Coins.pi hP.lefts (.pi (.const F2) coins⟪fun t => ⟨t.1.1, t.1.2, t.2⟩⟫), (ptime_stepPost hF hZ hP :),
    (ptime_stepInner hF hP products masks :), (ptime_stepProd hF hZ hP products :), _, fun _ _ => inferInstance,
    fun _ _ => inferInstance, fun a b => Arrays.idealProd (F := F a) b,
    (hides_step hF hZ hP products entries good hides hCl hcls :)⟩

end NoAdvice
