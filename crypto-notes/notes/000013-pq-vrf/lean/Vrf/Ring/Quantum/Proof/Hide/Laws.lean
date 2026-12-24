import Vrf.Ring.Quantum.Proof.Hide.Agree
import Vrf.Ring.Quantum.Proof.Hide.Split
import Vrf.Ring.Proof.HashedCalls
/-! # Hidden entries written over uniform blocks leave them uniform -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
theorem unif_eq {A : Type} {i j : Fintype A} {a : Nonempty A} : @unif A i a = @unif A j a := by rw [Subsingleton.elim i j]
theorem fill_new {Z : Type} {V : Z → Type} {A A' : Over V} {T : Table V} {b v} {d : DecidableEq Z} (h : A' b = some v) (h' : A b = none) :
    fill A' T b = fill A (@update _ _ d T b v) b := by rw [Late.fill, Late.fill, h, h', update_self]; rfl
def tapes (T : Shape) : PMF ((i : Fin T.τ) → T.Tape i) := unif _
def spares (T : Shape) : PMF (T.Mask → Vole.Bits T.Spare) := unif _
def labs (T : Shape) : PMF (T.E → Vole.Bits T.Mask) := unif _
theorem mean_unseen {T : Shape} {R : Rel T.K T.Wit T.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g x w σ c s) (hS : T.Exact)
    (f : T.Unseen → ℝ≥0∞) : (mean (tapes T) fun t => mean (spares T) fun k => mean (labs T) fun y => f (t, k, y)) =
    mean (draws T) fun d => mean (lefts T) fun l => f (Ops.explain x w c d l (val g (O.look x σ c s d))) := by
  have := mean_explain O g x w σ c s hS f
  rw [mean_unif_prod] at this
  conv at this => lhs; enter [2, t]; rw [mean_unif_prod]
  exact this
variable {S : Setup} {ℓ : S.Lanes} {X M : Type}
variable (S X M) in
abbrev Marks := Over (Pt.Ans : S.Point X M → Type)
/-- Entries at nodes, leaves and labels, as entries at blocks. -/
def lift (A : Marks S X M) : Over (Spot.Ans (ℓ := ℓ) (X := X) (M := M))
  | ⟨.rest ⟨.node σ p s, _⟩, _⟩ => A (.node σ p s)
  | ⟨.rest ⟨.leaf σ i j s, _⟩, _⟩ => A (.leaf σ i j s)
  | ⟨.rest ⟨.label σ t k l, _⟩, _⟩ => A (.label σ t k l)
  | _ => none
def planAt (h : S.z.D) (P : Plan S) : Over (Spot.Ans (ℓ := ℓ) (X := X) (M := M))
  | ⟨.rest ⟨.grind h' i, _⟩, _⟩ => if h' = h then some (P i) else none
  | _ => none
def Spot.isLabel : Spot ℓ X M → Prop | ⟨.rest ⟨.label .., _⟩, _⟩ => True | _ => False
def Spot.isTree : Spot ℓ X M → Prop | ⟨.rest ⟨.node .., _⟩, _⟩ | ⟨.rest ⟨.leaf .., _⟩, _⟩ => True | _ => False
def Spot.isLast : Spot ℓ X M → Prop | ⟨.rest ⟨.grind .., _⟩, _⟩ => True | _ => False
theorem lift_or (A B : Marks S X M) (T : Slate ℓ X M) : fill (lift (Ov.or A B)) T = fill (lift A) (fill (lift B) T) := funext fun b => by
  have (z : S.Point X M) (v) : ((A z).or (B z)).getD v = (A z).getD ((B z).getD v) := by cases A z <;> rfl
  rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
  cases z <;> first | rfl | exact this ..
section Any
variable (μ : Model ℓ X M) {T T' : Slate ℓ X M}
/-- Points other than the first digests of statements, coins and keys. -/
def used : S.Point X M → Prop | .first (some _) .. | .coins .. | .keyed .. => False | _ => True
theorem off_label (h : ∀ b, ¬ b.isLabel → T b = T' b) {z : S.Point X M} (u : used z) (n : ∀ σ, ¬ z.isLabel σ) : μ.pts T z = μ.pts T' z :=
  μ.pts_via h (by
    cases z with
    | first s => cases s; exacts [⟨fun _ _ => id, fun _ => id⟩, u]
    | label => exact (n _ rfl).elim
    | _ => first | exact ⟨id, fun _ => id⟩ | exact fun _ _ => id | exact u)
theorem off_last (h : ∀ b, ¬ b.isLast → T b = T' b) {z : S.Point X M} (u : used z) (n : ¬ z.isLast) : μ.pts T z = μ.pts T' z :=
  μ.pts_via h (by
    cases z with
    | first s => cases s; exacts [⟨fun _ _ => id, fun _ => id⟩, u]
    | grind | delta => exact (n trivial).elim
    | _ => first | exact ⟨id, fun _ => id⟩ | exact fun _ _ => id | exact u)
theorem same_last {C} {t : Talk S X M C} {s x} (h : ∀ b, ¬ b.isLast → T b = T' b) : t.Same s x (μ.pts T) 7 (μ.pts T') := fun z m =>
  off_last μ h (by cases z <;> first | trivial | exact m | (obtain ⟨⟨rfl, -⟩, -⟩ := m; trivial))
    (by cases z <;> first | exact id | exact absurd m.2 (by omega))
variable [Fintype (Spot ℓ X M)] {ν : (b : Spot ℓ X M) → PMF b.Ans}
theorem law_leaves (hν : ∀ b, b.isTree → ν b = unif _) (σ c seed) (φ : Slate ℓ X M → ℝ≥0∞) :
    mean (pi ν) φ = mean (pi ν) fun T => mean (tapes (Sh S X M)) fun t => φ (fill (lift (leafOv σ c seed t)) T) :=
  mean_write _ (fun _ => True) (fun _ i => leafAt σ i (part c i) (seed i)) (fun _ _ => hν _ trivial)
    (fun _ _ _ e => by injection e with e; injection e with e; injection e with e; injection e) (fun _ _ => trivial)
    (fun _ _ _ => rfl) (fun _ => .refl _) _ (fun T y i => congrArg (Option.getD · _) (if_pos ⟨rfl, rfl, rfl⟩)) (fun T y b h => by
      rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
      cases z with
      | leaf σ' i j s => exact congrArg (Option.getD · _) (if_neg fun ⟨a, b, c⟩ => h i (by subst a b c; rfl))
      | _ => rfl) φ
theorem law_labels (hν : ∀ b, b.isLabel → ν b = unif _) (σ) (t : Slate ℓ X M → _) (l : Slate ℓ X M → S.G.E → _)
    (same : ∀ T T', (∀ b, ¬ b.isLabel → T b = T' b) → t T = t T' ∧ l T = l T') (φ : Slate ℓ X M → ℝ≥0∞) :
    mean (pi ν) φ = mean (pi ν) fun T => mean (labs (Sh S X M)) fun y => φ (fill (lift (labOv σ (t T) (l T) y)) T) := by
  rw [show labs (Sh S X M) = unif (S.G.E → Vole.Bits (Sh S X M).Mask) from unif_eq]
  exact mean_write _ Spot.isLabel (fun T k => labelAt σ (t T) k (l T k)) (fun _ _ => hν _ trivial)
    (fun _ _ _ e => by injection e with e; injection e with e; injection e with e; injection e) (fun _ _ => trivial)
    (fun T T' h => by rw [(same T T' h).1, (same T T' h).2]) (fun _ => .refl _) _
    (fun T y i => congrArg (Option.getD · _) (if_pos ⟨rfl, rfl, rfl⟩)) (fun T y b h => by
      rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
      cases z with
      | label σ' t' k l' => exact congrArg (Option.getD · _) (if_neg fun ⟨a, b, c⟩ => h k (by subst a b c; rfl))
      | _ => rfl) φ
theorem law_plan (hν : ∀ b, b.isLast → ν b = unif _) (h : Slate ℓ X M → S.z.D)
    (same : ∀ T T', (∀ b, ¬ b.isLast → T b = T' b) → h T = h T') (φ : Slate ℓ X M → ℝ≥0∞) :
    mean (pi ν) φ = mean (pi ν) fun T => mean (unif _) fun P => φ (fill (planAt (h T) P) T) :=
  mean_write _ Spot.isLast (fun T i => grindAt (h T) i) (fun _ _ => hν _ trivial)
    (fun _ _ _ e => by injection e with e; injection e with e; injection e with e; injection e) (fun _ _ => trivial)
    (fun T T' e => by rw [same T T' e]) (fun _ => .refl _) _ (fun T y i => congrArg (Option.getD · _) (if_pos rfl)) (fun T y b e => by
      rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
      cases z with
      | grind h' i => exact congrArg (Option.getD · _) (if_neg fun a => e i (by subst a; rfl))
      | _ => rfl) φ
/-- A lazy run on nodes, with the rest of the table filled in, leaves a table drawn whole. -/
theorem lazy_lift (hν : ∀ b, b.isTree → ν b = unif _) {α : Type} (p : Prog (S.Point X M) Pt.Ans α) (A : Marks S X M) (φ : Slate ℓ X M → ℝ≥0∞)
    (hp : p.Calls (fun z => ¬ ∃ σ, z.isNode σ) 0) :
    mean (lawWith (ro Pt.law) p A) (fun r => mean (pi ν) fun T => φ (fill (lift r.2) T)) = mean (pi ν) fun T => φ (fill (lift A) T) := by
  induction p generalizing A with
  | ret a => exact mean_pure _ _
  | draw p k ih => simp only [lawWith, mean_bind, fun b A => ih b A (hp b), mean_const]
  | ask z k ih =>
    have c : ∃ σ, z.isNode σ := by simpa using hp.1
    simp only [lawWith, mean_bind, fun v A => ih v A (by simpa using hp.2 v)]
    rcases h : A z with _ | v
    swap
    · rw [ro_some _ h, mean_pure]
    rw [ro_none _ h, mean_map]
    cases z with
    | node σ p s =>
      have off (v) (b : Spot ℓ X M) (n : b.1 ≠ rest (.node σ p s) trivial) : lift (update A (.node σ p s) (some v)) b = lift A b := by
        rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
        cases z <;> first | rfl | exact update_of_ne (a' := Pt.node σ p s) (fun e => n (by cases e <;> rfl)) ..
      by_cases m : p ∈ S.tree.1.nodes ++ S.tree.2.nodes
      · rw [Tape.pi_update ν ⟨rest (.node σ p s) trivial, m⟩, hν ⟨rest (.node σ p s) trivial, m⟩ trivial]
        refine mean_congr _ fun v _ => mean_congr _ fun T _ => congrArg φ (funext fun b => ?_)
        by_cases e : b = ⟨rest (.node σ p s) trivial, m⟩
        · subst e
          have e1 : lift (ℓ := ℓ) (update A (.node σ p s) (some v)) ⟨rest (.node σ p s) trivial, m⟩ = some v := Core.Proof.up_self (f := A) (a := Pt.node σ p s) (v := some v)
          have e2 : lift (ℓ := ℓ) A ⟨rest (.node σ p s) trivial, m⟩ = none := h
          exact fill_new e1 e2
        · rw [Late.fill, Late.fill, off v b fun c => e (Subtype.ext c)]
          exact congrArg _ (Core.Proof.up_ne e).symm
      · refine (mean_congr _ fun v _ => mean_congr _ fun T _ => congrArg φ (funext fun b => ?_)).trans (mean_const _ (mean (pi ν) fun T => φ (fill (lift A) T)))
        rw [Late.fill, Late.fill, off v b fun c => m (by have := b.2; rw [c] at this; exact this)]
    | _ => exact c.elim fun _ c => c.elim
theorem reveal_nodes (σ a δ c) : ((O S X M).T.reveal σ a δ c).Calls (fun z => ¬ ∃ σ, z.isNode σ) 0 := by
  have tr (t : Tr S.P S.Leaf) (s hid) : (t.reveal (fun p s => at' (S := Sh S X M) (R := (S.whole X M).R) (X := (S.whole X M).X) (.node σ p s)) hid s).Calls
      (fun z => ¬ ∃ σ, z.isNode σ) 0 := Tr.silent_reveal (fun p s => .call_zero (by simpa using ⟨σ, rfl⟩) 0) hid t s
  show Prog.Calls _ (if _ then _ else _) 0
  split
  · trivial
  · exact (tr ..).bind (b := 0) fun _ => (tr ..).bind (b := 0) fun _ => trivial
theorem law_nodes (hν : ∀ b, b.isTree → ν b = unif _) (σ) {c} (sh : Whole.size (F := S.whole X M) c ≤ S.cap) (φ : S.Seed × S.Seed → Slate ℓ X M → ℝ≥0∞) :
    (mean (opening X M c) fun o => mean (unif (S.whole X M).Rest) fun u => mean (pi ν) fun T =>
      let y := Whole.hidden (F := S.whole X M) σ c o u; φ y.1 (fill (lift y.2) T)) = mean (unif _) fun a => mean (pi ν) (φ a) := by
  let ψ (r : (S.Seed × S.Seed) × Option (List S.Seed) × Marks S X M) := mean (pi ν) fun T => φ r.1 (fill (lift r.2.2) T)
  have := congrArg (mean · ψ) ((wholeOpens (S.whole X M) σ c 0).2 sh).1
  refine .trans (.trans ?_ this.symm) ((mean_bind ..).trans (mean_congr _ fun a _ =>
    (mean_map ..).trans ((lazy_lift hν _ _ (φ a) (reveal_nodes ..)).trans ?_)))
  · rw [mean_bind]
    exact (mean_map ..).trans (mean_congr _ fun _ _ => by rw [mean_map]; rfl)
  · refine congrArg _ (funext fun T => congrArg _ (funext fun b => ?_))
    rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
    cases z <;> rfl
variable (s : Req S X M) (r : S.z.Sent) (P : Plan S) (σ : S.z.Salt)
/-- The hidden tapes, the spare coins and the hashes of the labels that the verifier lacks. -/
def unseen (x : Draw S X M) (g : Pts S X M) : (Sh S X M).Unseen := Ops.explain s.msg s.str (chal X M x.2.1) x.2.2.2.1 x.2.2.2.2 (seen s x σ g)
def lack (x : Draw S X M) (g : Pts S X M) : Marks S X M := let v := seen s x σ g
  labOv σ ((S.whole X M).X.tag fun i j => (v.t i j).1) (fun k => v.lab k + (Sh S X M).cut s.str) (unseen s σ x g).2.2
/-- The labels that the verifier lacks are uniform, and so are the hidden tapes and the spare coins. -/
theorem law_lack (hS : S.G.Exact) (hν : ∀ b, b.isLabel → ν b = unif _) (o)
    (ψ : ((i : Fin S.G.τ) → (Sh S X M).Tape i) → ((Sh S X M).Mask → Vole.Bits S.G.Spare) → Slate ℓ X M → ℝ≥0∞) :
    (mean (pi ν) fun T => mean (draws (Sh S X M)) fun d => mean (lefts (Sh S X M)) fun left => let y := unseen s σ (r, P, o, d, left) (μ.pts T)
      ψ y.1 y.2.1 (fill (lift (lack s σ (r, P, o, d, left) (μ.pts T))) T)) =
    mean (tapes (Sh S X M)) fun t => mean (spares (Sh S X M)) fun k => mean (pi ν) (ψ t k) := by
  let c := chal X M P
  have one (t k) := law_labels hν σ (fun T => (S.whole X M).X.tag fun i j => (tapesOf (μ.pts T) σ c (seeds (μ.pts T) σ c o) t i j).1)
    (fun T => lacking (μ.pts T) σ c (seeds (μ.pts T) σ c o) s.str t) (fun T T' h => by
      have e := seeds_congr (σ := σ) (fun z n => off_label μ h (by cases z <;> first | exact n.elim | trivial)
        fun _ => by cases z <;> first | exact n.elim | exact id) c o
      have e' : tapesOf (μ.pts T) σ c (seeds (μ.pts T) σ c o) t = tapesOf (μ.pts T') σ c (seeds (μ.pts T') σ c o) t := by
        rw [← e]; funext i j; simp only [tapesOf, off_label μ h (z := .leaf ..) trivial fun _ => id]
      refine ⟨by rw [e'], funext fun k => ?_⟩
      rw [lacking, lacking, e', e]) (ψ t k)
  simp only [one]
  simp only [mean_comm (spares (Sh S X M)) (pi ν)]
  rw [mean_comm (tapes (Sh S X M)) (pi ν)]
  refine congrArg _ (funext fun T => ?_)
  generalize μ.pts T = g
  have := mean_unseen (O S X M) g s.msg s.str σ c (seeds g σ c o) hS fun y => ψ y.1 y.2.1 (fill (lift (labOv σ
    ((S.whole X M).X.tag fun i j => (tapesOf g σ c (seeds g σ c o) y.1 i j).1) (lacking g σ c (seeds g σ c o) s.str y.1) y.2.2)) T)
  refine Eq.trans ?_ this.symm
  refine congrArg _ (funext fun d => congrArg _ (funext fun left => ?_))
  have key : let v := seen s (r, P, o, d, left) σ g; let y := unseen s σ (r, P, o, d, left) g
      v.t = tapesOf g σ c (seeds g σ c o) y.1 ∧ (fun k => v.lab k + (Sh S X M).cut s.str) = lacking g σ c (seeds g σ c o) s.str y.1 := by
    intro v y
    obtain ⟨_, _, _, a⟩ := Ops.looks (O := O S X M) g s.msg σ c (seeds g σ c o) d
    have et : v.t = tapesOf g σ c (seeds g σ c o) y.1 := a.t
    refine ⟨et, funext fun k => ?_⟩
    rw [lacking, ← et, show v.lab = _ from a.lab]
    refine congrArg (· k + (Sh S X M).cut s.str) (label_fix _ _ _ _ (funext fun i => ?_))
    show d.1.1 i = (if h : S.G.lead i then d.1.1 ⟨i, h⟩ + s.str ∘ .inr + ∑ j, (v.t i j).2.1 else left ⟨i, h⟩) + s.str ∘ .inr + _
    rw [dif_pos i.2, add_right_comm _ (s.str ∘ Sum.inr) (∑ j, (v.t i j).2.1), add_cancel2, add_cancel2]
  simp only [lack]
  rw [key.2, key.1]; rfl
/-- The hidden nodes and leaves. -/
def hid (x : Draw S X M) (u : (S.whole X M).Rest) (g : Pts S X M) : Marks S X M :=
  (S.whole X M).paths.hid σ (chal X M x.2.1) x.2.2.1 u (unseen s σ x g).1
/-- The coins and the table that a page explains are uniform. -/
theorem law_all (hS : S.G.Exact) (hν : ∀ b, b.isTree ∨ b.isLabel → ν b = unif _) (sh : Whole.size (F := S.whole X M) (chal X M P) ≤ S.cap)
    (φ : _ × _ → Slate ℓ X M → ℝ≥0∞) :
    (mean (opening X M (chal X M P)) fun o => mean (unif _) fun u => mean (pi ν) fun T => mean (draws (Sh S X M)) fun d => mean (lefts (Sh S X M)) fun left =>
      let x : Draw S X M := (r, P, o, d, left); let g := μ.pts T
      φ ((Whole.hidden (F := S.whole X M) σ (chal X M P) o u).1, (unseen s σ x g).2.1) (fill (lift (hid s σ x u g)) (fill (lift (lack s σ x g)) T))) =
    mean (unif _) fun a => mean (spares (Sh S X M)) fun k => mean (pi ν) (φ (a, k)) := by
  let c := chal X M P
  have one (o u) := law_lack μ s r P σ hS (fun b h => hν b (.inr h)) o fun t k T =>
    φ ((Whole.hidden (F := S.whole X M) σ c o u).1, k) (fill (lift ((S.whole X M).paths.hid σ c o u t)) T)
  have two (o u) : (mean (tapes (Sh S X M)) fun t => mean (spares (Sh S X M)) fun k => mean (pi ν) fun T =>
      φ ((Whole.hidden (F := S.whole X M) σ c o u).1, k) (fill (lift ((S.whole X M).paths.hid σ c o u t)) T)) = mean (pi ν) fun T => mean (spares (Sh S X M)) fun k =>
      φ ((Whole.hidden (F := S.whole X M) σ c o u).1, k) (fill (lift (Whole.hidden (F := S.whole X M) σ c o u).2) T) := by
    rw [law_leaves (fun b h => hν b (.inl h)) σ c fun i => u (.inr ⟨i, part c i⟩), mean_comm (pi ν)]
    refine congrArg _ (funext fun t => ?_)
    rw [mean_comm]; simp only [← lift_or]; rfl
  refine (congrArg _ (funext fun o => congrArg _ (funext fun u => (one o u).trans (two o u)))).trans ?_
  rw [law_nodes (fun b h => hν b (.inl h)) σ sh fun a T => mean (spares (Sh S X M)) fun k => φ (a, k) T]
  exact congrArg _ (funext fun a => mean_comm ..)
end Any
end Vrf.Ring.Hide
