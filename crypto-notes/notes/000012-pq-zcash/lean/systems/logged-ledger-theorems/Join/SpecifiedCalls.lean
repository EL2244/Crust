import Join.RealCalls
/-! The specified calls: ty, pid and the ids of types are nested G-digests, a pair's name is nested, lk_0 of a node is
its type's id. V7 gives acceptance in the block game. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
/-- A constant made of nested calls; l is the role with all plain fields. -/
inductive Tm (Lb : Type) where
  | c0 (l : Lb)
  | c1 (l : Lb) (a : Tm Lb)
  | c2 (l : Lb) (a b : Tm Lb)
/-- One constructor a role. other is any call that V7 never makes. -/
inductive Wq (S : Sys) (Lb Nu Gi : Type) where
  | con (l : Lb) (ks : List S.Link)
  | dg (l : Nm S)
  | leaf (ty : S.Link) (i : ℕ) (prev : S.Hd ⊕ S.Link) (d : S.Dig) (cl : S.Cl)
  | node (lk : S.Link) (i : ℕ) (t : S.Link ⊕ Nu) (hd : Option S.Hd) (d : S.Dig) (cl : S.Cl)
  | one (lk : S.Link) (g : Gi)
  | pair (th lk : S.Link) (g : Gi)
  | top (lk : S.Link) (t : S.Link ⊕ Nu) (nv : S.Sl → S.NV)
  | other (l : Lb)
structure Spec (S : Sys) extends Short S where
  (Lb Nu Gi A : Type)
  [finA : Fintype A]
  (ty tid : S.Ty → Tm Lb)
  iT : Function.Injective ty
  iI : Function.Injective tid
  /-- none: node calls hold the digest ty; some: any number of the type (the format) -/
  num : Option (S.Ty → Nu)
  /-- how records of a group and of an approval write g -/
  (nvL nvA : Gi → S.Sl → S.NV)
  iL : Function.Injective nvL
  /-- one law for all calls; the link; zero bits and coins by type and round -/
  μ : Law A
  lk : A → S.Link
  par : S.Ty → ℕ → A → Option S.Chal
  unif : ∀ f : S.Link → ℝ, μ.E (fun a => f (lk a)) = (Law.uniform _).E f
  coins : ∀ id, ∀ i ≤ S.last id, ∀ f : Option S.Ans → ℝ, μ.E (fun a => f ((par id i a).map (lk a, ·))) =
    (1 - (1 / 2) ^ S.b id i) * f none + (1 / 2) ^ S.b id i * ((Law.uniform _).prod (S.law id i)).E fun x => f (some x)
attribute [instance] Spec.finA
namespace Spec
variable {S : Sys} (Z : Spec S)
abbrev W := Wq S Z.Lb Z.Nu Z.Gi
def flds : Z.W → List S.Link
  | .con _ ks => ks
  | .dg l => l.map (·.1)
  | .leaf k _ p _ _ => k :: p.elim Z.roots fun _ => []
  | .node k _ t _ _ _ => k :: t.getLeft?.toList
  | .one k _ => [k]
  | .pair k _ _ => [k]
  | .top k t _ => k :: t.getLeft?.toList
  | .other _ => []
def read : S.Qry → Z.A → Option S.Ans
  | .step id i _ _ _, a => (Z.par id i a).map (Z.lk a, ·)
  | .name _, a => some (Z.lk a, default)
section
variable (g : Z.W → S.Link → Prop)
inductive Ev : Tm Z.Lb → S.Link → Prop
  | c0 {l k} : g (.con l []) k → Ev (.c0 l) k
  | c1 {l a x k} : Ev a x → g (.con l [x]) k → Ev (.c1 l a) k
  | c2 {l a b x y k} : Ev a x → Ev b y → g (.con l [x, y]) k → Ev (.c2 l a b) k
/-- k lies on a chain of node calls that starts at the id of the type. -/
inductive At (id : S.Ty) : S.Link → Prop
  | zero {k} : Z.Ev g (Z.tid id) k → At id k
  | step {x i t hd d cl k} : At id x → g (.node x i t hd d cl) k → At id k
def TyIs (t : S.Link ⊕ Z.Nu) (id : S.Ty) : Prop := Z.num.elim (∃ k, t = .inl k ∧ Z.Ev g (Z.ty id) k) fun f => t = .inr (f id)
def Tru (hd : S.Hd) : Prop := Z.full hd ∧ ∀ z ∈ Z.need hd, g (.dg z.1) z.2
inductive Means : Z.W → S.Qry → Prop
  | l0 {id k hd hs d cl} : S.leaf id → Z.Ev g (Z.ty id) k → Z.Tru g hd → hs = Z.sh hd →
      Means (.leaf k 0 (.inl hs) d cl) (.step id 0 (.inl hd) d cl)
  | l1 {id k i x d cl} : S.leaf id → Z.Ev g (Z.ty id) k → i ≤ S.last id → Means (.leaf k i (.inr x) d cl) (.step id i (.inr x) d cl)
  | n0 {id k t hd d cl} : ¬ S.leaf id → Z.Ev g (Z.tid id) k → Z.TyIs g t id → Means (.node k 0 t (some hd) d cl) (.step id 0 (.inl hd) d cl)
  | n1 {id x i t d cl} : ¬ S.leaf id → Z.At g id x → Z.TyIs g t id → i ≤ S.last id →
      Means (.node x i t none d cl) (.step id i (.inr x) d cl)
  | one {k i p d cl x j nv} : g (.leaf k i p d cl) x → nv = Z.nvL j → Means (.one x j) (.name [(x, nv)])
  | pair {x x' j th nv nv'} : g (.one x j) th → nv = Z.nvL j → nv' = Z.nvA j → Means (.pair th x' j) (.name [(x, nv), (x', nv')])
  | top {id x t nv} : Z.At g id x → Z.TyIs g t id → Means (.top x t nv) (.name [(x, nv)])
/-- The call that V makes for round i of r. -/
inductive Call (r : S.Rec) : ℕ → Z.W → Prop
  | l0 {k} : S.leaf r.id → Z.Ev g (Z.ty r.id) k → Z.Tru g r.hd → Call r 0 (.leaf k 0 (.inl (Z.sh r.hd)) (r.st 0).d (r.st 0).cl)
  | l1 {k i} : S.leaf r.id → Z.Ev g (Z.ty r.id) k → Call r (i + 1) (.leaf k (i + 1) (.inr (r.st i).lk) (r.st (i + 1)).d (r.st (i + 1)).cl)
  | n0 {k t} : ¬ S.leaf r.id → Z.Ev g (Z.tid r.id) k → Z.TyIs g t r.id → Call r 0 (.node k 0 t (some r.hd) (r.st 0).d (r.st 0).cl)
  | n1 {t i} : ¬ S.leaf r.id → Z.TyIs g t r.id → Call r (i + 1) (.node (r.st i).lk (i + 1) t none (r.st (i + 1)).d (r.st (i + 1)).cl)
/-- name = G(last link, g), of a pair G(that, the approval's link, g), of a node G(last link, ty, all nv). -/
inductive Named : List S.Rec → S.Link → Prop
  | one {r j k} : S.leaf r.id → r.nv = Z.nvL j → g (.one (S.key r).1 j) k → Named [r] k
  | pair {r r' j th k} : r.nv = Z.nvL j → r'.nv = Z.nvA j → g (.one (S.key r).1 j) th → g (.pair th (S.key r').1 j) k → Named [r, r'] k
  | top {r t k} : ¬ S.leaf r.id → Z.TyIs g t r.id → g (.top (S.key r).1 t r.nv) k → Named [r] k
variable {Z g}
theorem Ev.con {t k} (h : Z.Ev g t k) : ∃ l ks, g (.con l ks) k := by cases h <;> exact ⟨_, _, ‹_›⟩
theorem Ev.fn (b : Bij g) {t k} (h : Z.Ev g t k) : ∀ {k'}, Z.Ev g t k' → k = k' := by
  induction h with
  | c0 e => rintro _ ⟨e'⟩; exact b.1 _ _ _ e e'
  | c1 _ e i => rintro _ (_ | ⟨x, e'⟩); exact b.1 _ _ _ e (i x ▸ e')
  | c2 _ _ e i j => rintro _ (_ | _ | ⟨x, y, e'⟩); exact b.1 _ _ _ e (i x ▸ j y ▸ e')
theorem Ev.inj (b : Bij g) {t k} (h : Z.Ev g t k) : ∀ {t'}, Z.Ev g t' k → t = t' := by
  induction h with
  | c0 e => rintro _ (e' | ⟨_, e'⟩ | ⟨_, _, e'⟩) <;> cases b.2 _ _ _ e e'; rfl
  | c1 _ e i => rintro _ (e' | ⟨x, e'⟩ | ⟨_, _, e'⟩) <;> cases b.2 _ _ _ e e'; rw [i x]
  | c2 _ _ e i j => rintro _ (e' | ⟨_, e'⟩ | ⟨x, y, e'⟩) <;> cases b.2 _ _ _ e e'; rw [i x, j y]
theorem At.inj (b : Bij g) {id id' k} (h : Z.At g id k) : Z.At g id' k → id = id' := by
  induction h with
  | zero e => rintro (e' | ⟨_, e'⟩); exacts [Z.iI (e.inj b e'), e.con.elim fun _ x => x.elim fun _ x => nomatch b.2 _ _ _ x e']
  | step _ e i =>
    rintro (e' | ⟨x, e'⟩)
    · exact e'.con.elim fun _ x => x.elim fun _ x => nomatch b.2 _ _ _ x e
    · cases b.2 _ _ _ e e'; exact i x
theorem At.not_leaf (b : Bij g) {id x k i p d cl} (h : Z.At g id x) (e : g (.leaf k i p d cl) x) : False := by
  rcases h with e' | ⟨_, e'⟩
  · exact e'.con.elim fun _ x => x.elim fun _ x => nomatch b.2 _ _ _ x e
  · exact nomatch b.2 _ _ _ e e'
theorem TyIs.fn (b : Bij g) {t t' id} : Z.TyIs g t id → Z.TyIs g t' id → t = t' := by
  unfold TyIs; cases Z.num
  exacts [fun ⟨_, e, x⟩ ⟨_, e', x'⟩ => e.trans (x.fn b x' ▸ e'.symm), fun e e' => e.trans e'.symm]
variable {g' : Z.W → S.Link → Prop} {s : S.Link → Prop} (c : ∀ w k, g w k → s k → g' w k ∧ ∀ k' ∈ Z.flds w, s k')
include c
theorem Ev.reach {t k} (h : Z.Ev g t k) : s k → Z.Ev g' t k := by
  induction h with
  | c0 e => exact fun u => .c0 (c _ _ e u).1
  | c1 _ e i => exact fun u => .c1 (i ((c _ _ e u).2 _ (.head _))) (c _ _ e u).1
  | c2 _ _ e i j => exact fun u => .c2 (i ((c _ _ e u).2 _ (.head _))) (j ((c _ _ e u).2 _ (.tail _ (.head _)))) (c _ _ e u).1
theorem At.reach {id k} (h : Z.At g id k) : s k → Z.At g' id k := by
  induction h with
  | zero e => exact fun u => .zero (e.reach c u)
  | step _ e i => exact fun u => .step (i ((c _ _ e u).2 _ (.head _))) (c _ _ e u).1
theorem TyIs.reach {t id} (u : ∀ k ∈ t.getLeft?.toList, s k) : Z.TyIs g t id → Z.TyIs g' t id := by
  unfold TyIs; cases Z.num
  exacts [fun ⟨k, e, x⟩ => ⟨k, e, x.reach c (u k (by simp [e]))⟩, _root_.id]
theorem Tru.reach {hd} (h : Z.Tru g hd) (u : ∀ k ∈ Z.roots (Z.sh hd), s k) : Z.Tru g' hd := by
  refine ⟨h.1, fun z m => (c _ _ (h.2 z m) ?_).1⟩
  generalize z.2 = k, Z.toShort.reach hd h.1 z m = r
  induction r with
  | root m => exact u _ m
  | down m _ w ih => exact (c _ _ (h.2 _ m) ih).2 _ w
end
noncomputable def calls : Calls S where
  W := Z.W
  A := Z.A
  μ _ := Z.μ
  lk := Z.lk
  flds := Z.flds
  read := Z.read
  Means := Z.Means
  unif _ k := ((Z.unif fun x => ind (x = k)).trans (Law.P_uniform_eq k)).le
  coins _ _ q m f := by
    cases q with
    | step id i => exact Z.coins id i (by cases m <;> first | assumption | exact Nat.zero_le _) f
    | name l => simpa [read, Sys.oracle, Law.E_prod, Law.E_dirac] using Z.unif fun x => f (some (x, default))
  reach g g' w q s m u c := by
    cases m with
    | l0 l e t x => exact .l0 l (e.reach c (u _ (.head _))) (t.reach c fun k m => u k (.tail _ (x ▸ m))) x
    | l1 l e x => exact .l1 l (e.reach c (u _ (.head _))) x
    | n0 l e t => exact .n0 l (e.reach c (u _ (.head _))) (t.reach c fun k m => u k (.tail _ m))
    | n1 l e t x => exact .n1 l (e.reach c (u _ (.head _))) (t.reach c fun k m => u k (.tail _ m)) x
    | one e x => exact .one (c _ _ e (u _ (.head _))).1 x
    | pair e x y => exact .pair (c _ _ e (u _ (.head _))).1 x y
    | top e t => exact .top (e.reach c (u _ (.head _))) (t.reach c fun k m => u k (.tail _ m))
  uniq g w q q' b m m' := by
    cases m with
    | l0 _ e t x => cases m' with
      | l0 _ e' t' x' => rw [Z.iT (e.inj b e'), Z.toShort.uniq _ _ t.1 t'.1 (x.symm.trans x') fun z m z' m' y =>
          Wq.dg.inj (b.2 _ _ _ (t.2 z m) (y ▸ t'.2 z' m'))]
    | l1 _ e => cases m' with | l1 _ e' => rw [Z.iT (e.inj b e')]
    | n0 _ e => cases m' with | n0 _ e' => rw [Z.iI (e.inj b e')]
    | n1 _ e => cases m' with | n1 _ e' => rw [e.inj b e']
    | one _ x => cases m' with | one _ x' => rw [x, x']
    | pair e x y => cases m' with | pair e' x' y' => rw [x, x', y, y', (Wq.one.inj (b.2 _ _ _ e e')).1]
    | top => cases m' with | top => rfl
  func g w w' q b m m' := by
    cases m with
    | l0 l e _ x => cases m' with
      | l0 _ e' _ x' => rw [x, x', e.fn b e']
      | n0 n => exact absurd l n
    | l1 l e => cases m' with
      | l1 _ e' => rw [e.fn b e']
      | n1 n => exact absurd l n
    | n0 n e t => cases m' with
      | l0 l => exact absurd l n
      | n0 _ e' t' => rw [e.fn b e', t.fn b t']
    | n1 n e t => cases m' with
      | l1 l => exact absurd l n
      | n1 _ _ t' => rw [t.fn b t']
    | one e x => cases m' with
      | one _ x' => rw [Z.iL (x.symm.trans x')]
      | top e' => exact (e'.not_leaf b e).elim
    | pair e x => cases m' with
      | pair e' x' => cases Z.iL (x.symm.trans x'); rw [b.1 _ _ _ e e']
    | top e t => cases m' with
      | one e' => exact (e.not_leaf b e').elim
      | top e' t' => cases e.inj b e'; rw [t.fn b t']

variable (tr : Z.calls.Tab)
/-- All rounds of r were called and gave zero bits, these links and these coins. -/
def Asked (r : S.Rec) : Prop := (∀ i, S.last r.id < i → r.st i = r.st 0) ∧ ∀ i ≤ S.last r.id, ∃ w a,
  Z.Call (Z.calls.gr tr) r i w ∧ tr w = some a ∧ Z.lk a = (r.st i).lk ∧ Z.par r.id i a = some (r.st i).ρ
/-- The tests on a tree: Sys.Local with the specified calls. -/
def V7 : S.Occ → Prop
  | .mk rc cnt kid => let o := Occ.mk rc cnt kid
    (Z.Asked tr rc ∧ S.allowed rc.id rc.hd ∧ (S.leaf rc.id → o.content (S.pick rc.id rc.nv) = some [] ∧
      ∀ c R, o.content c = some R → c = S.pick rc.id rc.nv ∧ R = []) ∧
    ∀ c R, o.content c = some R → c ∈ S.slots rc.id ∧ (¬ S.leaf rc.id → R.map (·.id) = S.types rc.id rc.hd c ∧
      Z.Named (Z.calls.gr tr) R (S.nm rc.hd c) ∧
      rc.nv c = S.Nat rc.id rc.hd c R (rc.past (S.last rc.id + 1)) ∧ S.rule rc.id rc.hd c R)) ∧ ∀ c j, V7 (kid c j)
variable {Z tr}
theorem Asked.on {r} (h : Z.Asked tr r) (n : ¬ S.leaf r.id) : ∀ i ≤ S.last r.id, Z.At (Z.calls.gr tr) r.id (r.st i).lk := by
  intro i
  induction i with
  | zero => intro hi; obtain ⟨_, a, l | _ | ⟨_, e⟩, x, y, -⟩ := h.2 _ hi; exacts [absurd l n, .step (.zero e) ⟨a, x, y⟩]
  | succ i ih => intro hi; obtain ⟨_, a, _ | l | _ | _, x, y, -⟩ := h.2 _ hi; exacts [absurd l n, .step (ih (by omega)) ⟨a, x, y⟩]
theorem Asked.sees {r} (h : Z.Asked tr r) {i} (hi : i ≤ S.last r.id) : Z.calls.Sees tr (r.q i) ((r.st i).lk, (r.st i).ρ) := by
  obtain ⟨w, a, c, x, y, z⟩ := h.2 i hi
  refine ⟨w, a, ?_, x, by cases i <;> exact (congrArg (Option.map _) z).trans (y ▸ rfl)⟩
  cases c with
  | l0 l e t => exact .l0 l e t rfl
  | l1 l e => exact .l1 l e hi
  | n0 n e t => exact .n0 n e t
  | n1 n t => exact .n1 n (h.on n _ (by omega)) t hi
theorem Named.sees {R k} (h : Z.Named (Z.calls.gr tr) R k) (a : ∀ r ∈ R, Z.Asked tr r) : Z.calls.Sees tr (.name (R.map S.key)) (k, default) := by
  have fin : ∀ {w q}, Z.Means (Z.calls.gr tr) w (.name q) → Z.calls.gr tr w k → Z.calls.Sees tr (.name q) (k, default) :=
    fun m ⟨x, e, l⟩ => ⟨_, x, m, e, l ▸ rfl⟩
  cases h with
  | @one r _ _ l e x =>
    obtain ⟨w, y, c, u, v, -⟩ := (a r (.head _)).2 _ le_rfl
    have : ∃ k i p d cl, w = .leaf k i p d cl := by
      generalize S.last r.id = i at c
      rcases c with _ | _ | n | n; exacts [⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, absurd l n, absurd l n]
    obtain ⟨_, _, _, _, _, rfl⟩ := this
    exact fin (.one ⟨y, u, v⟩ e) x
  | pair e e' x y => exact fin (.pair x e e') y
  | top n t x => exact fin (.top ((a _ (.head _)).on n _ le_rfl) t) x
theorem gather {ι E : Type} [Fintype ι] {G : E → Prop} {Φ : ι → List E → Prop} (h : ∀ i, ∃ L, (∀ e ∈ L, G e) ∧ Φ i L) :
    ∃ L, (∀ e ∈ L, G e) ∧ ∀ i, ∃ L' ⊆ L, Φ i L' := by
  choose f a b using h
  exact ⟨univ.toList.flatMap f, fun e he => (List.mem_flatMap.mp he).elim fun i x => a i e x.2,
    fun i => ⟨f i, fun _ x => List.mem_flatMap.mpr ⟨i, by simp, x⟩, b i⟩⟩
/-- V7 gives acceptance on what V read. -/
theorem V7.acc {o} (h : Z.V7 tr o) : Z.calls.AccW tr o := by
  induction o with
  | mk rc cnt kid ih =>
    obtain ⟨⟨a1, a2, a3, a4⟩, k⟩ := h
    obtain ⟨L1, g1, b1⟩ := gather (ι := Σ c, Fin ((cnt c).getD 0)) fun z => ih z.1 z.2 (k _ _)
    obtain ⟨L2, g2, b2⟩ := gather (ι := Fin (S.last rc.id + 1)) (G := fun e : S.Ask × S.Ans => Z.calls.Sees tr e.1.1 e.2)
      (Φ := fun i L => ((rc.q i, none), (rc.st i).lk, (rc.st i).ρ) ∈ L) fun i =>
      ⟨[_], List.forall_mem_singleton.mpr (a1.sees (Nat.le_of_lt_succ i.2)), .head _⟩
    obtain ⟨L3, g3, b3⟩ := gather (G := fun e : S.Ask × S.Ans => Z.calls.Sees tr e.1.1 e.2) (Φ := fun c L => ∀ R, ¬ S.leaf rc.id →
      (Occ.mk rc cnt kid).content c = some R → ((.name (R.map S.key), none), S.nm rc.hd c, default) ∈ L) fun c => by
      by_cases x : ∃ R, ¬ S.leaf rc.id ∧ (Occ.mk rc cnt kid).content c = some R
      · obtain ⟨R, n, e⟩ := x
        refine ⟨[((.name (R.map S.key), none), S.nm rc.hd c, default)], List.forall_mem_singleton.mpr (((a4 c R e).2 n).2.1.sees
          fun r m => ?_), fun R' _ e' => Option.some.inj (e.symm.trans e') ▸ List.mem_singleton_self _⟩
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp m
        have := k c j
        generalize kid c j = o at this
        cases o; exact this.1.1
      · exact ⟨[], nofun, fun R n e => absurd ⟨R, n, e⟩ x⟩
    refine ⟨L1 ++ (L2 ++ L3), List.forall_mem_append.mpr ⟨g1, List.forall_mem_append.mpr ⟨g2, g3⟩⟩, ⟨⟨a1.1, fun i hi => ?_⟩, a2, a3,
      fun c R e => ⟨(a4 c R e).1, fun n => ⟨((a4 c R e).2 n).1, ?_, ((a4 c R e).2 n).2.2⟩⟩⟩, fun c j => ?_⟩
    · obtain ⟨_, s, m⟩ := b2 ⟨i, Nat.lt_succ_of_le hi⟩
      exact ⟨_, List.mem_append_right _ (List.mem_append_left _ (s m))⟩
    · obtain ⟨_, s, m⟩ := b3 c
      exact ⟨_, _, List.mem_append_right _ (List.mem_append_right _ (s (m R n e)))⟩
    · obtain ⟨_, s, m⟩ := b1 ⟨c, j⟩
      exact acc_mono (fun _ _ _ x => ⟨_, List.mem_append_left _ (s x)⟩) _ m
/-- So V7 gives AccT on any table that holds what V read (Calls.lifted: the lifted run's does, off a link seen before). -/
theorem V7.accT {o} {tm : Table S.Qry S.Ans Unit} (h : Z.V7 tr o) (ag : ∀ q x, Z.calls.Sees tr q x → tm q = some (none, x)) : AccT tm o :=
  h.acc.imp fun _ => And.imp_left fun x e he => ag _ _ (x e he)
/-- On a table that answers every call, V's calls and all three names are defined. -/
theorem defined (G : Z.W → Z.A) : let g := Z.calls.gr fun w => some (G w)
    (∀ r i, (S.leaf r.id → Z.Tru g r.hd) → ∃ w, Z.Call g r i w) ∧ (∀ r j, S.leaf r.id → r.nv = Z.nvL j → ∃ k, Z.Named g [r] k) ∧
    (∀ r r' j, r.nv = Z.nvL j → r'.nv = Z.nvA j → ∃ k, Z.Named g [r, r'] k) ∧ ∀ r, ¬ S.leaf r.id → ∃ k, Z.Named g [r] k := by
  intro g
  have a : ∀ w, g w (Z.lk (G w)) := fun w => ⟨_, rfl, rfl⟩
  have e : ∀ t, ∃ k, Z.Ev g t k := fun t => by
    induction t with
    | c0 => exact ⟨_, .c0 (a _)⟩
    | c1 _ _ i => exact i.elim fun _ x => ⟨_, .c1 x (a _)⟩
    | c2 _ _ _ i j => exact i.elim fun _ x => j.elim fun _ y => ⟨_, .c2 x y (a _)⟩
  have t : ∀ id, ∃ t, Z.TyIs g t id := fun id => by
    unfold TyIs; cases Z.num; exacts [(e _).elim fun k x => ⟨_, k, rfl, x⟩, ⟨_, rfl⟩]
  refine ⟨fun r i u => ?_, fun _ _ l x => ⟨_, .one l x (a _)⟩, fun _ _ _ x y => ⟨_, .pair x y (a _) (a _)⟩,
    fun r n => (t _).elim fun _ x => ⟨_, .top n x (a _)⟩⟩
  obtain ⟨_, x⟩ := e (Z.ty r.id); obtain ⟨_, y⟩ := e (Z.tid r.id); obtain ⟨_, z⟩ := t r.id
  by_cases l : S.leaf r.id <;> cases i
  exacts [⟨_, .l0 l x (u l)⟩, ⟨_, .l1 l x⟩, ⟨_, .n0 l y z⟩, ⟨_, .n1 l z⟩]
/-- Zero bits with chance 2^-b, then a draw from ν. -/
noncomputable def ground {α : Type} [Fintype α] (b : ℕ) (ν : Law α) : Law (Option α) where
  w x := x.elim (1 - (1 / 2) ^ b) fun y => (1 / 2) ^ b * ν.w y
  nonneg x := by
    cases x
    exacts [sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)), mul_nonneg (by positivity) (ν.nonneg _)]
  total := by simp [Fintype.sum_option, ← mul_sum, ν.total]
/-- Any system with finitely many types has such calls, over any short headers, with ty or a number in node calls; ty and the id
read pid, the id reads ty. -/
noncomputable def std [Fintype S.Ty] (X : Short S) {Nu : Type} (num : Option (S.Ty → Nu)) : Spec S where
  toShort := X
  Lb := Option S.Ty
  Nu := Nu
  Gi := S.Sl → S.NV
  A := S.Link × ((Σ id, Fin (S.last id + 1)) → Option S.Chal)
  ty id := .c1 (some id) (.c0 none)
  tid id := .c2 none (.c0 none) (.c1 (some id) (.c0 none))
  iT _ _ e := Option.some.inj (Tm.c1.inj e).1
  iI _ _ e := Option.some.inj (Tm.c1.inj (Tm.c2.inj e).2.2).1
  num := num
  nvL := _root_.id
  nvA := _root_.id
  iL _ _ := _root_.id
  μ := (Law.uniform _).prod (Law.pi fun z => ground (S.b z.1 z.2) (S.law z.1 z.2))
  lk := Prod.fst
  par id i a := if x : i < S.last id + 1 then a.2 ⟨id, i, x⟩ else none
  unif f := (Law.E_prod _ _ _).trans (Law.E_congr _ fun k => Law.E_const _ (f k))
  coins id i hi f := by
    rw [Law.E_prod, Law.E_prod, ← Law.E_const (Law.uniform S.Link) (_ * f none), ← Law.E_mul, ← Law.E_add]
    refine Law.E_congr _ fun k => ?_
    simp only [dif_pos (Nat.lt_succ_of_le hi)]
    refine (Law.E_pi (ι := Σ id, Fin (S.last id + 1)) _ ⟨id, i, Nat.lt_succ_of_le hi⟩ fun y => f (Option.map (k, ·) y)).trans ?_
    simp [Law.E, ground, Fintype.sum_option, mul_sum, mul_assoc]
end Spec
end LoggedLedger
