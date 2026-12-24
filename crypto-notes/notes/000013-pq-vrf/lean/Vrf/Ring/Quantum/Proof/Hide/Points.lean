import Vrf.Ring.Quantum.Proof.Hide.Defs
import Vrf.Nizk.Proof.DigestsCore
/-! # Which blocks a point of the model reads -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M : Type}
def inner (a : (S.digests ℓ X M).A) : Spot ℓ X M := ⟨.inner a, trivial⟩
def outer (b : S.z.Salt × (Sh S X M).Fix × (S.G.E → Vole.Bits (Sh S X M).Mask)) (d : Fin 8 → S.z.D) : Spot ℓ X M := ⟨.outer (.inr b) d, trivial⟩
/-- The points that are hashed in one step. -/
def single : S.Point X M → Prop | .salt .. | .first none .. => False | _ => True
theorem unmarked {z : S.Point X M} (h : single z) (τ) : (S.digests ℓ X M).ι.e τ ≠ z := by
  rintro rfl; rcases τ with ⟨_ | _, _⟩ <;> exact h
def rest (z : S.Point X M) (h : single z) : S.Hash ℓ X M := .rest ⟨z, unmarked h⟩
def leafAt (σ : S.z.Salt) (i : Fin S.G.τ) (j : Idx (S.G.n i)) (s : S.Seed) : Spot ℓ X M := ⟨rest (.leaf σ i j s) trivial, trivial⟩
def labelAt (σ : S.z.Salt) (t : Option (S.G.Leaves S.Com)) (k : S.G.E) (l : Vole.Bits (Wire S.c)) : Spot ℓ X M := ⟨rest (.label σ t k l) trivial, trivial⟩
def secondAt (h : S.z.D) (α β : Fin 4 → S.G.K) : Spot ℓ X M := ⟨rest (.second h α β ()) trivial, trivial⟩
def thirdAt (h : S.z.D) (a : Fin 8 → S.G.K) (b : S.G.K) : Spot ℓ X M := ⟨rest (.third h a b) trivial, trivial⟩
def grindAt (h : S.z.D) (i : Fin S.z.counters) : Spot ℓ X M := ⟨rest (.grind h i) trivial, trivial⟩
namespace Model
variable (μ : Model ℓ X M) (T : Slate ℓ X M)
theorem pts_rest (z : S.Point X M) (h : single z) : μ.pts T z = μ.tab T (rest z h) :=
  congrArg (val (μ.tab T)) (Digests.run_rest (δ := S.digests ℓ X M) ⟨z, unmarked h⟩)
theorem tab_inner (a) : μ.tab T (.inner a) = T (inner a) := μ.plain T (.inner a) trivial id id
theorem tab_outer (b d) : μ.tab T (.outer (.inr b) d) = T (outer b d) := μ.plain T (.outer (.inr b) d) trivial id id
theorem pts_mark (τ) : μ.pts T ((S.digests ℓ X M).ι.e τ) = ((S.digests ℓ X M).ι.m τ).symm
    (μ.tab T (.outer τ.1 fun j => T (inner ((S.digests ℓ X M).parts τ.1 τ.2 j)))) := by
  refine (congrArg (val (μ.tab T)) (Digests.run_e τ)).trans ?_
  rw [val_map, Digests.twice, val_bind, val_each, val_call]
  exact congrArg _ (congrArg (fun d => μ.tab T (.outer τ.1 d)) (funext fun j => μ.tab_inner T _))
theorem pts_salt (s r) : μ.pts T (.salt s r) = μ.mix (s.1.x, s.1.m, s.1.v, r) (fun _ => T (inner (.inl s.1.root)))
    (T (saltAt (s.1.x, s.1.m, s.1.v, r) fun _ => T (inner (.inl s.1.root)))) :=
  (μ.pts_mark T ⟨.inl (s.1.x, s.1.m, s.1.v, r), s.1.root, s.2⟩).trans (μ.salt ..)
theorem pts_first (σ f) : μ.pts T (.first none σ f ()) =
    T (outer (σ, f.2) fun j => T (inner (.inr (j, σ, ℓ.lane j f.1)))) := (μ.pts_mark T ⟨.inr (σ, f.2), f.1⟩).trans (μ.tab_outer ..)
theorem pts_plain (z : S.Point X M) (h : single z) (n) (c : ¬ ciphered (rest (ℓ := ℓ) z h)) :
    μ.pts T z = (rest z h).read (T ⟨(rest z h).home, n⟩) := (μ.pts_rest T z h).trans (μ.plain T _ n c id)
theorem pts_label (σ t k l) : μ.pts T (.label σ t k l) = T (labelAt σ t k l) := μ.pts_plain T (.label ..) trivial trivial id
theorem pts_second (h α β) : μ.pts T (.second h α β ()) = T (secondAt h α β) := μ.pts_plain T (.second ..) trivial trivial id
theorem pts_third (h a b) : μ.pts T (.third h a b) = T (thirdAt h a b) := μ.pts_plain T (.third ..) trivial trivial id
theorem pts_grind (h i) : μ.pts T (.grind h i) = (T (grindAt h i)).1 := μ.pts_plain T (.grind ..) trivial trivial id
theorem pts_delta (h i) : μ.pts T (.delta h i) = (T (grindAt h i)).2 := μ.pts_plain T (.delta ..) trivial trivial id
end Model
/-- The point reads blocks in Q alone. -/
def Via (Q : Spot ℓ X M → Prop) : S.Point X M → Prop
  | .salt s r => Q (inner (.inl s.1.root)) ∧ ∀ d, Q (saltAt (s.1.x, s.1.m, s.1.v, r) d)
  | .first none σ f _ => (∀ j l, Q (inner (.inr (j, σ, l)))) ∧ ∀ d, Q (outer (σ, f.2) d)
  | .first (some _) .. | .coins .. | .keyed .. => False
  | z => ∀ p h, Q ⟨(rest z p).home, h⟩
theorem Model.pts_via (μ : Model ℓ X M) {Q} {T T' : Slate ℓ X M} (h : ∀ b, Q b → T b = T' b) {z} (v : Via Q z) : μ.pts T z = μ.pts T' z := by
  have one (z : S.Point X M) (p : single z) (n : ¬ ciphered (rest (ℓ := ℓ) z p) → near (rest (ℓ := ℓ) z p).home) (v : ∀ p h, Q ⟨(rest z p).home, h⟩) : μ.pts T z = μ.pts T' z := by
    rw [μ.pts_rest T z p, μ.pts_rest T' z p]
    by_cases c : ciphered (rest (ℓ := ℓ) z p)
    · exact μ.own _ _ _ c fun n => by cases z <;> first | exact c.elim | exact h _ (v p n)
    · rw [μ.plain T _ (n c) c id, μ.plain T' _ (n c) c id, h _ (v p (n c))]
  cases z with
  | salt s r => exact (μ.pts_salt ..).trans ((congrArg _ (h _ (v.2 _))).trans ((congrArg (fun d => μ.mix _ d (T' (saltAt _ d)))
      (funext fun _ => h _ v.1)).trans (μ.pts_salt ..).symm))
  | first s σ f m =>
    cases s with
    | none => exact (μ.pts_first ..).trans ((h _ (v.2 _)).trans ((congrArg (fun d => T' (outer _ d))
        (funext fun _ => h _ (v.1 _ _))).trans (μ.pts_first ..).symm))
    | some s => exact v.elim
  | coins | keyed => exact v.elim
  | node => exact one _ trivial (· trivial |>.elim) v
  | _ => exact one _ trivial (fun _ => trivial) v

theorem pre_iff {i y} {b : Spot ℓ X M} : (kinds ℓ X M).pre i b = some y ↔ kind b.1 = some ⟨i, y⟩ := by
  show (kind b.1).bind _ = _ ↔ _
  rcases kind b.1 with _ | ⟨j, a⟩
  · simp
  · by_cases e : j = i
    · subst e
      exact ⟨fun h => congrArg (fun y => (some ⟨j, y⟩ : Option (Σ i, Pre S i))) (Option.some.inj ((dif_pos rfl).symm.trans h)), fun h => by cases h; exact dif_pos rfl⟩
    · exact ⟨fun h => (nomatch (dif_neg e).symm.trans h), fun h => by cases h; exact (e rfl).elim⟩
theorem marked_iff {b : Spot ℓ X M} : (kinds ℓ X M).Marked b ↔ kind b.1 ≠ none :=
  ⟨fun ⟨i, h⟩ e => h (by show (kind b.1).bind _ = _; rw [e]; rfl), fun h => by
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨a.1, by rw [pre_iff.2 e]; nofun⟩⟩
theorem under_iff {k y} {b : Spot ℓ X M} : (kinds ℓ X M).Under k y b ↔ ∃ i < k, kind b.1 = some ⟨i, y i⟩ :=
  exists_congr fun _ => and_congr_right fun _ => pre_iff

theorem finite_spot [Finite X] : Finite (Spot ℓ X M) := by
  have := ℓ.fin
  have : Finite (S.whole X M).X.Tag := inferInstanceAs (Finite (Option _))
  have : Finite {m : M // m = base m} := @Finite.of_subsingleton _ ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  have : Finite (S.digests ℓ X M).A := inferInstanceAs (Finite (_ ⊕ _))
  have f {α} [Finite α] (g : α → Spot ℓ X M) := Set.finite_range g
  refine .of_finite_univ ((((((((((((((f inner).union (f fun a : _ × _ => outer a.1 a.2)).union
    (f fun a : (_ × {m : M // m = base m} × _) × (Fin 1 → S.z.D) => ⟨.outer (.inl (a.1.1, a.1.2.1, a.1.2.2)) a.2, a.1.2.1.2⟩)).union
    (f fun a : _ × {p // p ∈ S.tree.1.nodes ++ S.tree.2.nodes} × _ => ⟨rest (.node a.1 a.2.1 a.2.2) trivial, a.2.1.2⟩)).union
    (f fun a : _ × (Σ i, Idx (S.G.n i)) × _ => leafAt a.1 a.2.1.1 a.2.1.2 a.2.2)).union
    (f fun a : _ × _ × _ × _ => labelAt a.1 a.2.1 a.2.2.1 a.2.2.2)).union (f fun a : _ × _ × _ => secondAt a.1 a.2.1 a.2.2)).union
    (f fun a : _ × _ => ⟨rest (.next a.1 a.2 ()) trivial, trivial⟩)).union (f fun a : _ × _ × _ => thirdAt a.1 a.2.1 a.2.2)).union
    (f fun a => ⟨rest (.one a) trivial, trivial⟩)).union (f fun a : _ × _ => ⟨rest (.ask a.1 a.2) trivial, trivial⟩)).union
    (f fun a => ⟨rest (.chi a) trivial, trivial⟩)).union (f fun a : _ × _ => grindAt a.1 a.2)).union
    (f fun a : _ × _ => ⟨rest (.delta a.1 a.2) trivial, trivial⟩) |>.subset fun z _ => ?_)
  simp only [Set.mem_union, Set.mem_range, Prod.exists, Sigma.exists, Subtype.exists, or_assoc]
  rcases z with ⟨a | ⟨b | b, d⟩ | ⟨z, p⟩, h⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr (.inr (.inl ⟨_, _, h, _, _, d, rfl⟩))
  · exact .inr (.inl ⟨_, _, _, _, d, rfl⟩)
  refine .inr (.inr (.inr ?_))
  cases z with
  | salt | coins | keyed => exact h.elim
  | first s σ f => cases s; exacts [(p ⟨.inr (σ, f.2), f.1⟩ rfl).elim, h.elim]
  | node => exact .inl ⟨_, _, h, _, rfl⟩
  | _ => repeat (first | exact ⟨_, _, _, _, rfl⟩ | exact ⟨_, _, _, rfl⟩ | exact ⟨_, _, rfl⟩ | exact ⟨_, rfl⟩ | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inl ⟨_, _, _, rfl⟩ | exact .inl ⟨_, _, rfl⟩ | exact .inl ⟨_, rfl⟩ | refine .inr ?_)

/-- The value at a place that the other points name is uniform. -/
theorem even_at {Z I D : Type} [Fintype Z] [Fintype D] [Nonempty D] {V : Z → Type} [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
    (ν : (z : Z) → PMF (V z)) (pos : I → Z) (c : ∀ i, D ≃ V (pos i)) (hν : ∀ i, ν (pos i) = unif _) (κ : Table V → I)
    {Y : Table V → D} (hY : ∀ T, Y T = (c (κ T)).symm (T (pos (κ T))))
    (same : ∀ T T', (∀ z, (∀ i, z ≠ pos i) → T z = T' z) → κ T = κ T') : (pi ν).map Y = unif D := by
  rw [funext hY]
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_write (I := Unit) ν (∃ i, · = pos i) (fun T _ => pos (κ T)) (fun _ _ => hν _) (fun _ _ _ _ => rfl)
    (fun _ _ => ⟨_, rfl⟩) (fun T T' h => by rw [same T T' fun z n => h z fun ⟨i, e⟩ => n i e])
    (fun T => (c (κ T)).trans (Equiv.funUnique Unit _).symm) (fun T y => update T (pos (κ T)) (c _ y))
    (fun _ _ _ => update_self ..) fun _ _ _ n => update_of_ne (n ()).symm ..]
  refine (congrArg _ (funext fun T => congrArg _ (funext fun y => ?_))).trans (mean_const _ (mean (unif D) φ))
  rw [same _ T fun z n => update_of_ne (n _) .., update_self, Equiv.symm_apply_apply]

/-! ## The points that a proof reads, step by step -/
namespace Talk
variable {C : Type} (t : Talk S X M C) (s : Req S X M) (x : C) (g : Pts S X M)
def Reads (n : ℕ) : S.Point X M → Prop
  | .salt s' r => (s' = s.1.1 ∧ r = t.sent x) ∧ 1 ≤ n
  | .node σ .. | .leaf σ .. | .label σ .. => σ = t.σ s x g ∧ 2 ≤ n
  | .first a σ .. => (a = none ∧ σ = t.σ s x g) ∧ 3 ≤ n
  | .one h => h = t.h₁ s x g ∧ 4 ≤ n | .second h .. => h = t.h₁ s x g ∧ 5 ≤ n
  | .chi h => h = t.h₂ s x g ∧ 6 ≤ n | .third h .. => h = t.h₂ s x g ∧ 7 ≤ n
  | .grind h _ | .delta h _ => h = t.h₃ s x g ∧ 8 ≤ n
  | _ => False
def Same (n : ℕ) (g' : Pts S X M) : Prop := ∀ z, t.Reads s x g n z → g z = g' z
/-- The messages read the tree and the labels under the salt. -/
def Own : Prop := ∀ s x σ (g g' : Pts S X M), (∀ z, z.isTree σ ∨ z.isLabel σ → g z = g' z) →
  t.fst s x σ g = t.fst s x σ g' ∧ t.snd s x σ g = t.snd s x σ g' ∧ t.thd s x σ g = t.thd s x σ g'
variable {t s x g} {g' : Pts S X M} {n : ℕ} (h : t.Same s x g n g')
include h
theorem Same.σ (l : 1 ≤ n) : t.σ s x g = t.σ s x g' := h (.salt ..) ⟨⟨rfl, rfl⟩, l⟩
theorem Same.tree (l : 2 ≤ n) (z : S.Point X M) (m : z.isTree (t.σ s x g) ∨ z.isLabel (t.σ s x g)) : g z = g' z :=
  h z (by rcases m with m | m <;> cases z <;> first | exact ⟨m, l⟩ | exact m.elim)
variable (o : t.Own)
include o
theorem Same.h₁ (l : 3 ≤ n) : t.h₁ s x g = t.h₁ s x g' := by
  rw [Talk.h₁, Talk.h₁, ← h.σ (by omega), ← (o s x _ g g' (h.tree (by omega))).1]; exact h _ ⟨⟨rfl, rfl⟩, l⟩
theorem Same.snd (l : 4 ≤ n) : t.snd s x (t.σ s x g) g (g (.one (t.h₁ s x g))).1 = t.snd s x (t.σ s x g') g' (g' (.one (t.h₁ s x g'))).1 := by
  rw [← h.σ (by omega), ← h.h₁ o (by omega), ← (o s x _ g g' (h.tree (by omega))).2.1, h (.one _) ⟨rfl, l⟩]
theorem Same.h₂ (l : 5 ≤ n) : t.h₂ s x g = t.h₂ s x g' := by
  simp only [Talk.h₂]; rw [← h.snd o (by omega), ← h.h₁ o (by omega)]; exact h _ ⟨rfl, l⟩
theorem Same.thd (l : 6 ≤ n) : t.thd s x (t.σ s x g) g (g (.chi (t.h₂ s x g))) = t.thd s x (t.σ s x g') g' (g' (.chi (t.h₂ s x g'))) := by
  rw [← h.σ (by omega), ← h.h₂ o (by omega), ← (o s x _ g g' (h.tree (by omega))).2.2, h (.chi _) ⟨rfl, l⟩]
theorem Same.h₃ (l : 7 ≤ n) : t.h₃ s x g = t.h₃ s x g' := by
  simp only [Talk.h₃]; rw [← h.thd o (by omega), ← h.h₂ o (by omega)]; exact h _ ⟨rfl, l⟩
theorem Same.ys (l : 7 ≤ n) : t.ys s x g = t.ys s x g' := funext fun
  | 0 => rfl | 1 => h.σ (by omega) | 2 => h.h₁ o (by omega) | 3 => h.h₂ o (by omega) | _ + 4 => h.h₃ o l
omit h o
variable (μ : Model ℓ X M) {T T' : Slate ℓ X M}
theorem same_of {Q} (h : ∀ b, Q b → T b = T' b) (v : ∀ z, t.Reads s x (μ.pts T) n z → Via Q z) : t.Same s x (μ.pts T) n (μ.pts T') :=
  fun z m => μ.pts_via h (v z m)
theorem same_agree {k} (h : (kinds ℓ X M).Agree k (t.ys s x (μ.pts T)) T T') (l : n < 2 * k) : t.Same s x (μ.pts T) n (μ.pts T') := by
  refine same_of μ h fun z m => ?_
  have u (i) (l : i < k) {b : Spot ℓ X M} (e : kind b.1 = some ⟨i, t.ys s x (μ.pts T) i⟩) :
      ¬ (kinds ℓ X M).Marked b ∨ (kinds ℓ X M).Under k (t.ys s x (μ.pts T)) b := .inr (under_iff.2 ⟨i, l, e⟩)
  cases z with
  | salt s' r => obtain ⟨⟨rfl, rfl⟩, m⟩ := m; exact ⟨.inl fun c => marked_iff.1 c rfl, fun _ => u 0 (by omega) rfl⟩
  | first s' σ f _ =>
    obtain ⟨⟨rfl, rfl⟩, m⟩ := m
    exact ⟨fun _ _ => u 1 (by omega) rfl, fun _ => u 1 (by omega) rfl⟩
  | node | leaf | label => obtain ⟨rfl, m⟩ := m; exact fun _ _ => u 1 (by omega) rfl
  | one | second => obtain ⟨rfl, m⟩ := m; exact fun _ _ => u 2 (by omega) rfl
  | chi | third => obtain ⟨rfl, m⟩ := m; exact fun _ _ => u 3 (by omega) rfl
  | grind | delta => obtain ⟨rfl, m⟩ := m; exact fun _ _ => u 4 (by omega) rfl
  | _ => exact m.elim
theorem reads (o : t.Own) (i) (h : (kinds ℓ X M).Agree i (t.ys s x (μ.pts T)) T T') : t.ys s x (μ.pts T) i = t.ys s x (μ.pts T') i :=
  match i with
  | 0 => rfl | 1 => (same_agree μ h (n := 1) (by omega)).σ le_rfl | 2 => (same_agree μ h (n := 3) (by omega)).h₁ o le_rfl
  | 3 => (same_agree μ h (n := 5) (by omega)).h₂ o le_rfl | _ + 4 => (same_agree μ h (n := 7) (by omega)).h₃ o le_rfl
/-- Each digest is uniform on a table that is new under all prefixes. -/
theorem even [Fintype (Spot ℓ X M)] (o : t.Own) (g : Slate ℓ X M) (i) :
    (pi ((kinds ℓ X M).laws Spot.law g)).map (fun T => t.ys s x (μ.pts T) (i + 1)) = unif ((kinds ℓ X M).D (i + 1)) := by
  have law {b : Spot ℓ X M} (h : kind b.1 ≠ none) : (kinds ℓ X M).laws Spot.law g b = unif _ := if_pos (marked_iff.2 h)
  have off {I} (pos : I → Spot ℓ X M) {T T' : Slate ℓ X M} (h : ∀ z, (∀ i, z ≠ pos i) → T z = T' z) (n)
      (v : ∀ z, t.Reads s x (μ.pts T) n z → Via (fun z => ∀ i, z ≠ pos i) z) := same_of μ h v
  match i with
  | 0 =>
    refine even_at _ (fun d => saltAt (s.1.1.1.x, s.1.1.1.m, s.1.1.1.v, t.sent x) d) (fun d => (μ.mix (s.1.1.1.x, s.1.1.1.m, s.1.1.1.v, t.sent x) d).symm)
      (fun _ => law nofun) (fun T _ => T (inner (.inl s.1.1.1.root))) (fun T => μ.pts_salt T ..) fun T T' h => ?_
    exact funext fun _ => h (inner _) fun _ e => by cases e
  | 1 =>
    refine even_at _ (fun a : _ × _ => outer a.1 a.2) (fun _ => .refl _) (fun _ => law nofun) (fun T => let σ := t.σ s x (μ.pts T)
      let f := t.fst s x σ (μ.pts T); ((σ, f.2), fun j => T (inner (.inr (j, σ, ℓ.lane j f.1))))) (fun T => μ.pts_first T ..) fun T T' h => ?_
    have a := off _ h 2 fun z m => by cases z <;> first | exact ⟨fun _ => nofun, fun _ _ => nofun⟩ | exact fun _ _ _ => nofun | exact absurd m.2 (by omega) | exact m
    have e1 := a.σ one_le_two
    have e2 := (o s x _ _ _ (a.tree le_rfl)).1
    dsimp only
    generalize t.σ s x (μ.pts T) = σ at *
    subst e1
    generalize t.fst s x _ (μ.pts T) = f at *
    subst e2
    exact Prod.ext rfl (funext fun _ => h (inner _) fun _ e => by cases e)
  | 2 =>
    refine (even_at _ (fun a : _ × _ × _ => secondAt a.1 a.2.1 a.2.2) (fun _ => .refl _)
      (fun _ => law nofun) (fun T => let g := μ.pts T; (t.h₁ s x g, t.snd s x (t.σ s x g) g (g (.one (t.h₁ s x g))).1))
      (fun T => μ.pts_second T ..) fun T T' h => ?_)
    have a := off _ h 4 fun z m => by
      cases z with
      | first s' => obtain ⟨⟨rfl, -⟩, -⟩ := m; exact ⟨fun _ _ _ => nofun, fun _ _ => nofun⟩
      | _ => first | exact ⟨fun _ => nofun, fun _ _ => nofun⟩ | exact absurd m.2 (by omega) | exact fun _ _ _ => nofun | exact m
    exact Prod.ext (a.h₁ o (by omega)) (a.snd o le_rfl)
  | _ + 3 =>
    refine (even_at _ (fun a : _ × _ × _ => thirdAt a.1 a.2.1 a.2.2) (fun _ => .refl _)
      (fun _ => law nofun) (fun T => let g := μ.pts T; (t.h₂ s x g, t.thd s x (t.σ s x g) g (g (.chi (t.h₂ s x g)))))
      (fun T => μ.pts_third T ..) fun T T' h => ?_)
    have a := off _ h 6 fun z m => by
      cases z with
      | first s' => obtain ⟨⟨rfl, -⟩, -⟩ := m; exact ⟨fun _ _ _ => nofun, fun _ _ => nofun⟩
      | _ => first | exact ⟨fun _ => nofun, fun _ _ => nofun⟩ | exact absurd m.2 (by omega) | exact fun _ _ _ => nofun | exact m
    exact Prod.ext (a.h₂ o (by omega)) (a.thd o le_rfl)
end Talk
end Vrf.Ring.Hide
