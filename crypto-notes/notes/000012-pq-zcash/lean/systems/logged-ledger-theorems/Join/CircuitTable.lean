import Join.SlotTestFamilies
import Join.CheckHashLinear
/-! The table of a circuit: strings that are prefixes of one string share their calls; links are homed at their source. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine.Car
noncomputable def pick {α : Type} (P : α → Prop) : Option α := if h : ∃ a, P a then some h.choose else none
theorem pick_mem {α : Type} {P : α → Prop} {a} (h : a ∈ pick P) : P a := by
  unfold pick at h; split_ifs at h with x <;> cases h; exact x.choose_spec
theorem pick_eq {α : Type} {P : α → Prop} {a} (h : P a) (u : ∀ b, P b → b = a) : pick P = some a := by
  rw [pick, dif_pos ⟨a, h⟩, u _ (Exists.choose_spec ⟨a, h⟩)]
variable {B K Gk Gm Rc Bd Sc : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  [Fintype Gm] [Fintype Sc] {ga : Gm → (Gk → K) → K} {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)}
abbrev tk {V : Type} (t : List (V ⊕ B)) (n : ℕ) : V ⊕ B := t.getD n (.inr 0)
theorem tk_sub {V V' : Type} (f : V → V' ⊕ B) (t : List (V ⊕ B)) (n) : tk (sub f t) n = (tk t n).elim f .inr :=
  List.getD_map t (Sum.inr 0) (Sum.elim f Sum.inr)
theorem tk_mem {V : Type} {t : List (V ⊕ B)} {n v} (h : tk t n = .inl v) : .inl v ∈ t := by
  rw [tk, List.getD_eq_getElem?_getD] at h
  cases e : t[n]? <;> rw [e] at h <;> cases h
  exact List.mem_of_getElem? e
namespace HL
variable {Dom : Rc → Prop} {Good : Rc → Bd → Prop} (c : HL ga (blocks p) Dom Good)
theorem ptok_tk (r z) : c.ptok r z = tk (c.tok r z.1.1) (z.1.2 * 68 + z.2) := by simp [ptok]
/-- top g is the longest string that begins with g. lx g is the string whose hash opens g. Apart from that every datum and every
hash is read at one place. Hashes meet constants dg or data tp; A is the rest of the test. -/
structure Wires where
  top : c.Sg → c.Sg
  top_top : ∀ g, top (top g) = top g
  le : ∀ g, c.len g ≤ c.len (top g)
  pre : ∀ r g, ∀ n < c.len g, tk (c.tok r (top g)) n = tk (c.tok r g) n
  whole : ∀ g, 0 < c.len g ∧ 68 ∣ c.len g
  ends : ∀ g g', top g = top g' → c.len g = c.len g' → g = g'
  lx : c.Sg → Option c.Sg
  lx_eq : ∀ r g (o : Fin 32), ∀ g' ∈ lx g, tk (c.tok r g) o = .inl (.inr (g', o))
  once : ∀ r g n g' n' v, top g = g → top g' = g' → tk (c.tok r g) n = .inl v → tk (c.tok r g') n' = .inl v →
    (lx g = none ∨ 32 ≤ n) → (lx g' = none ∨ 32 ≤ n') → g = g' ∧ n = n'
  dg : Rc → c.Sg → Fin 32 → Option B
  tp : Rc → c.Sg → Fin 32 → Option c.X
  free : ∀ r g o g', .inl (.inr (g, o)) ∈ c.tok r g' → tp r g o = none
  A : Rc → (c.X → B) → Prop
  iff : ∀ r u, c.P r u ↔ (∀ g o, ∀ b ∈ dg r g o, u (.inr (g, o)) = b) ∧ (∀ g o, ∀ x ∈ tp r g o, u (.inr (g, o)) = u (.inl x)) ∧
    A r (u ∘ .inl)
namespace Wires
variable {c} (w : c.Wires)
abbrev Ca := {x : c.Ca // w.top x.1 = x.1}
def q (x : c.Ca) : w.Ca := ⟨⟨w.top x.1, x.2, x.2.2.trans_le (by have := w.le x.1; dsimp only; omega)⟩, w.top_top _⟩
theorem q_tok (r x a) : c.ptok r ((w.q x).1, a) = c.ptok r (x, a) := by
  rw [ptok_tk, ptok_tk]
  exact w.pre r _ _ (by have := w.whole x.1; have := x.2.2; have := a.2; dsimp only [q] at *; omega)
noncomputable def en (y : w.Ca) : Option c.Sg := pick fun g => w.q ⟨g, Fin.last _⟩ = y
theorem en_eq (g) : w.en (w.q ⟨g, Fin.last _⟩) = some g := pick_eq rfl fun g' e => w.ends _ _ (congrArg (·.1.1) e) (by
  have : _ = (c.len g - 1) / 68 := congrArg (·.1.2.1) e
  have := w.whole g; have := w.whole g'; simp only [q, Fin.val_last] at *; omega)
def At (r : Rc) (v : c.X ⊕ c.Sg × Fin 32) (z : w.Ca × Fin 68) : Prop := c.ptok r (z.1.1, z.2) = .inl v ∧ (w.lx z.1.1.1 = none ∨ 32 ≤ z.1.1.2.1 * 68 + z.2)
theorem At.one {r v z} (h : w.At r v z) : pick (w.At r v) = some z := pick_eq h fun ⟨⟨⟨g, i⟩, t⟩, a⟩ h' => by
  obtain ⟨⟨⟨g', i'⟩, t'⟩, a'⟩ := z
  obtain ⟨rfl, e⟩ := w.once r _ _ _ _ v t t' ((c.ptok_tk _ _).symm.trans h'.1) ((c.ptok_tk _ _).symm.trans h.1) h'.2 h.2
  have : i = i' ∧ a = a' := by have := a.2; have := a'.2; dsimp only at *; omega
  rw [this.2]; simp only [this.1]
theorem split {r z v} (h : c.ptok r z = .inl v) : w.At r v (w.q z.1, z.2) ∨ ∃ g ∈ w.lx (w.top z.1.1), ∃ o, v = .inr (g, o) ∧
    z.1.2.1 = 0 ∧ z.2 = o32 o := by
  rw [← w.q_tok] at h
  refine or_iff_not_imp_left.mpr fun n => ?_
  obtain ⟨a, b⟩ := not_or.mp fun x => n ⟨h, x⟩
  obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.mp a
  simp only [q] at b
  exact ⟨g, e, ⟨_, not_le.mp b⟩, Sum.inl.inj (((c.ptok_tk _ _).symm.trans h).symm.trans (w.lx_eq r _ ⟨_, not_le.mp b⟩ g e)), by omega,
    Fin.ext (by simp only [o32, Fin.val_castLE]; omega)⟩
theorem dat {r z x} (h : c.ptok r z = .inl (.inl x)) : w.At r (.inl x) (w.q z.1, z.2) :=
  (w.split h).resolve_right fun ⟨_, _, _, e, _⟩ => nomatch e
noncomputable def pl (r : Rc) (x : c.X) : w.Ca × Fin 68 := (w.q (c.loc r x).1, (c.loc r x).2)
theorem pl_at (r x) : w.At r (.inl x) (w.pl r x) := w.dat (c.located r x).choose_spec
variable (t : Tests B K Gk Gm Rc c.X Sc) {ub : Sc → Fin 2 → K}
noncomputable def tab : Tab B K Gk Gm Rc w.Ca Sc where
  prev y := (c.prev y.1).map w.q
  rk y := y.1.2
  down := by
    rintro ⟨⟨g, i⟩, _⟩ y e
    induction i using Fin.cases <;> cases e
    simp [q]
  cst r y a := (c.ptok r (y.1, a)).getRight?
  dig r y a := (w.en y).bind fun g => if h : a.1 < 32 then w.dg r g ⟨a, h⟩ else none
  lnk r y o := (w.en y).bind fun g => pick (w.At r ((w.tp r g o).elim (.inr (g, o)) .inl))
  lx y := if y.1.2.1 = 0 then (w.lx y.1.1).map fun g => w.q ⟨g, Fin.last _⟩ else none
  t := t.at fun r x => ((w.pl r x).1, false, (w.pl r x).2)
theorem tab_end (r g o) : (w.tab t).dig r (w.q ⟨g, Fin.last _⟩) (o.castLE (by norm_num)) = w.dg r g o ∧
    (w.tab t).lnk r (w.q ⟨g, Fin.last _⟩) o = pick (w.At r ((w.tp r g o).elim (.inr (g, o)) .inl)) :=
  ⟨(congrArg (Option.bind · _) (w.en_eq g)).trans (dif_pos o.2), congrArg (Option.bind · _) (w.en_eq g)⟩
noncomputable def has (h : ∀ r d, Dom r → t.Hold ga ub r d → w.A r d) : (w.tab t).Has ub c where
  q := w.q
  pl := w.pl
  prev := by
    rintro ⟨g, _ | i, l⟩
    exacts [rfl, congrArg some (Subtype.ext (Sigma.ext (w.top_top g) ((Fin.heq_ext_iff (by simp only [q, w.top_top])).mpr rfl)))]
  cst r z b e := congrArg Sum.getRight? ((w.q_tok _ _ _).trans e)
  dat r z x e := Option.some.inj ((w.pl_at r x).one.symm.trans (w.dat e).one)
  hsh r z g o e := (w.split e).imp (fun a => by
    rw [(w.tab_end t r g o).2, w.free r g o _ (tk_mem ((c.ptok_tk _ _).symm.trans e))]; exact a.one)
    fun ⟨g', a, o', b, i, j⟩ => by cases b; exact ⟨j, (if_pos i).trans (congrArg (Option.map _) a)⟩
  rest r s d a b := (w.iff _ _).mpr ⟨fun g o x e => a.dig _ _ x ((w.tab_end t r g o).1.trans e),
    fun g o x e => a.lnk _ o _ (by rw [(w.tab_end t r g o).2, Option.mem_def.mp e]; exact (w.pl_at r x).one), h r _ d b⟩
theorem exact {h} (h' : ∀ r d, Dom r → w.A r d → t.Hold ga ub r d) : (w.has t (ub := ub) h).Exact := fun r u d a => by
  obtain ⟨a1, a2, a3⟩ := (w.iff _ _).mp a
  refine ⟨fun y a => (c.ptok r (y.1, a)).elim u id, fun z => congrArg _ (w.q_tok _ _ _), fun s b e => ?_⟩
  subst e
  dsimp only at b
  refine ⟨⟨fun y a x e => by rw [b, Sum.getRight?_eq_some_iff.mp e]; rfl, fun y a x e => ?_, fun y o z e => ?_, fun y o z e => ?_⟩,
    h' r _ d a3⟩
  · obtain ⟨g, i, j⟩ := Option.mem_bind_iff.mp e
    split_ifs at j with l
    exacts [pick_mem i ▸ a1 g _ x j, nomatch j]
  · obtain ⟨g, i, j⟩ := Option.mem_bind_iff.mp e
    rw [b, (pick_mem j).1, ← pick_mem i]
    cases x : w.tp r g o
    exacts [rfl, a2 g o _ x]
  · simp only [tab] at e
    split_ifs at e with l
    · obtain ⟨g, i, rfl⟩ := Option.mem_map.mp e
      rw [b, ptok_tk, l, zero_mul, zero_add]
      exact congrArg (Sum.elim _ id) (w.lx_eq r _ o g i)
    · cases e
/-- Wires of a list of circuits. -/
noncomputable def all {ι Rc' : Type} [Fintype ι] {Dom : ι → Rc → Prop} {Good : ι → Rc → Bd → Prop}
    {c : ∀ i, HL ga (blocks p) (Dom i) (Good i)} (w : ∀ i, (c i).Wires) (f : Rc' → ι → Rc) : (HL.all c f).Wires where
  top g := ⟨g.1, (w g.1).top g.2⟩
  top_top g := congrArg (Sigma.mk g.1) ((w g.1).top_top _)
  le g := (w g.1).le _
  pre r g n l := (tk_sub _ _ _).trans ((congrArg _ ((w g.1).pre _ _ n l)).trans (tk_sub _ _ _).symm)
  whole g := (w g.1).whole _
  ends := by rintro ⟨i, g⟩ ⟨j, g'⟩ e l; cases (Sigma.mk.inj e).1; rw [(w i).ends g g' (eq_of_heq (Sigma.mk.inj e).2) l]
  lx g := ((w g.1).lx g.2).map (⟨g.1, ·⟩)
  lx_eq r g o := Option.forall_mem_map.mpr fun g' e => (tk_sub _ _ _).trans (congrArg _ ((w g.1).lx_eq _ _ o g' e))
  once := by
    rintro r ⟨i, g⟩ n ⟨j, g'⟩ n' v a b e e' x y
    replace e := (tk_sub _ _ _).symm.trans e
    replace e' := (tk_sub _ _ _).symm.trans e'
    rcases k : tk ((c i).tok (f r i) g) n with (u | ⟨u, o⟩) | u <;> rcases k' : tk ((c j).tok (f r j) g') n' with (u' | ⟨u', o'⟩) | u' <;>
      rw [k] at e <;> rw [k'] at e' <;> cases e <;> cases e'
    all_goals
      exact ((w _).once _ _ _ _ _ _ (eq_of_heq (Sigma.mk.inj a).2) (eq_of_heq (Sigma.mk.inj b).2) k k'
        (x.imp_left Option.map_eq_none_iff.mp) (y.imp_left Option.map_eq_none_iff.mp)).imp_left (congrArg _)
  dg r g := (w g.1).dg (f r g.1) g.2
  tp r g o := ((w g.1).tp (f r g.1) g.2 o).map (⟨g.1, ·⟩)
  free := by
    rintro r ⟨i, g⟩ o ⟨j, g'⟩ m
    obtain ⟨_ | ⟨a, b⟩, m', e⟩ := mem_sub.mp m <;> cases e
    exact congrArg (Option.map _) ((w _).free _ _ _ _ m')
  A r d := ∀ i, (w i).A (f r i) fun x => d ⟨i, x⟩
  iff r u := (forall_congr' fun i => (w i).iff _ _).trans ⟨fun h => ⟨fun g => (h g.1).1 g.2,
    fun g o => Option.forall_mem_map.mpr ((h g.1).2.1 g.2 o), fun i => (h i).2.2⟩,
    fun h i => ⟨fun g => h.1 ⟨i, g⟩, fun g o _ e => h.2.1 ⟨i, g⟩ o _ (Option.mem_map_of_mem _ e), h.2.2 i⟩⟩
noncomputable def also {Cn : Type} [Fintype Cn] (a : Rc → Cn → Af B K c.X) {G : Rc → Bd → Prop} (h) : (c.also a (G := G) h).Wires :=
  {w with A := fun r d => w.A r d ∧ ∀ e, (a r e).ev d = 0
          iff := fun r u => (and_congr_left' (w.iff r u)).trans (by rw [and_assoc, and_assoc]; rfl)}
end Wires
end HL
def Once {V : Type} (t : List (V ⊕ B)) : Prop := ∀ n n' v, tk t n = .inl v → tk t n' = .inl v → n = n'
def Whole (n : ℕ) : Prop := 0 < n ∧ 68 ∣ n
namespace Lay
variable {S : CompiledLine.Sys} {Y : Bytes S (blocks p)} {id : S.Ty} (L : Lay Y id)
/-- Whole blocks; no token twice in a string; a datum in one string. grow: the strings of the rounds are prefixes of the last one
and read no hash; else each begins with the hash of the round before (a link LX, if that hash also climbs). -/
structure Neat where
  grow : Bool
  whole : ∀ i k, Whole (L.lb i) ∧ Whole (L.lp i k) ∧ Whole (L.ln i k) ∧ Whole L.tl.length ∧ Whole (Y.tc id k).length
  mono : grow → ∀ i < S.last id, L.lb i < L.lb (i + 1)
  pre : grow → ∀ r, ∀ i ≤ S.last id, (∀ z, .inl (.inr z) ∉ L.tb r i) ∧ ∀ n < L.lb i, tk (L.tb r (S.last id)) n = tk (L.tb r i) n
  lx : ¬ grow → ∀ r i (o : Fin 32), tk (L.tb r (i + 1)) o = .inl (.inr (false, o))
  once : ∀ r i k, Once (L.tb r i) ∧ Once (L.tp r i k) ∧ Once (L.tn r i k) ∧ Once L.tl ∧ Once (Y.tc id k)
  own : S.Rec → L.X → ℕ × ℕ × ℕ
  own_eq : ∀ r x i k, (.inl (.inl x) ∈ L.tb r i → (grow → i = S.last id) → own r x = (1, i, 0)) ∧
    (.inl (.inl x) ∈ L.tp r i k → own r x = (0, i, k)) ∧ (.inl (.inl x) ∈ L.tn r i k → own r x = (1, i, k + 1))
  ci : Function.Injective L.ci
def code : L.Sg → (ℕ × ℕ × ℕ) ⊕ L.Q × ℕ
  | .inl z => .inl (0, z.1, z.2)
  | .inr (.inl z) => .inl (1, z.1, z.2)
  | .inr (.inr z) => .inr (z.1, z.2)
theorem code_inj : Function.Injective L.code := by
  rintro (⟨⟨i, _⟩, k, _⟩ | ⟨⟨i, _⟩, k, _⟩ | ⟨i, k, _⟩) (⟨⟨j, _⟩, l, _⟩ | ⟨⟨j, _⟩, l, _⟩ | ⟨j, l, _⟩) e <;> cases e <;> rfl
variable {L} (N : L.Neat)
namespace Neat
def top : L.Sg → L.Sg
  | .inr (.inl ⟨i, ⟨0, h⟩⟩) => if N.grow then .inr (.inl ⟨Fin.last _, 0⟩) else .inr (.inl ⟨i, 0, h⟩)
  | g => g
def lxs : L.Sg → Option L.Sg
  | .inr (.inl ⟨i, ⟨0, _⟩⟩) => if N.grow ∨ L.cap (i - 1) = 0 then none else L.bef i
  | _ => none
def home (r : S.Rec) : L.Xs ⊕ L.Sg × Fin 32 → (ℕ × ℕ × ℕ) ⊕ L.Q × ℕ
  | .inl (.inl (.inl x)) => .inl (N.own r x)
  | .inl (.inl (.inr z)) => .inr (z.1, 0)
  | .inl (.inr (.inl z, _)) => .inl (1, z.1, z.2 + 1)
  | .inl (.inr (.inr z, _)) => .inr (z.1, z.2 + 1)
  | .inr (.inl z, _) => .inl (if z.2 + 1 < L.nP z.1 then (0, z.1, z.2 + 1) else (1, z.1, 0))
  | .inr (.inr (.inl z), _) => .inl (if L.cap z.1 = 0 then (1, z.1 + 1, 0) else (1, z.1, z.2 + 1))
  | .inr (.inr (.inr z), _) => .inr (z.1, z.2 + 1)
theorem step_eq {j g s z v} (e : L.step j g s z = .inl v) : (z.1 = decide (j % 2 = 1) ∧ v = .inr (g, z.2)) ∨
    (z.1 ≠ decide (j % 2 = 1) ∧ v = .inl (.inr (s, z.2))) := by
  unfold step at e; split_ifs at e with h <;> cases e; exacts [.inl ⟨h, rfl⟩, .inr ⟨h, rfl⟩]
theorem step_inj {j g s z z' v} (e : L.step j g s z = .inl v) (e' : L.step j g s z' = .inl v) : z = z' := by
  rcases step_eq e with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases step_eq e' with ⟨b, c⟩ | ⟨b, c⟩ <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
    Prod.mk.injEq, true_and, reduceCtorEq] at c
  exacts [Prod.ext (a.trans b.symm) c, Prod.ext (by revert a b; cases z.1 <;> cases z'.1 <;> simp) c]
theorem two_eq {a a' x v} (e : L.two a a' x = .inl v) : (∃ y, x = .inl y ∧ v = .inl (.inl (.inl y))) ∨
    ∃ b o g, x = .inr (b, o) ∧ cond b a' a = some g ∧ v = .inr (g, o) := by
  rcases x with y | ⟨b, o⟩
  · cases e; exact .inl ⟨_, rfl, rfl⟩
  · change L.opt (cond b a' a) o = _ at e
    cases k : cond b a' a <;> rw [k] at e <;> cases e
    exact .inr ⟨_, _, _, rfl, k, rfl⟩
theorem pre_eq {i k g} (e : L.pre i k = some g) : ∃ j : Fin _, k = j + 1 ∧ g = .inl ⟨i, j⟩ := by
  cases k; · cases e
  rw [Lay.pre] at e; split_ifs at e with h; cases e; exact ⟨⟨_, h⟩, rfl, rfl⟩
theorem bef_eq {i g} (e : L.bef i = some g) : ∃ j : Fin _, i = j.succ ∧ g = .inr (.inl ⟨j.castSucc, 0⟩) := by
  induction i using Fin.cases <;> cases e; exact ⟨_, rfl, rfl⟩
theorem two_inj {a a' x x' v} (n : ∀ g ∈ a, a' ≠ some g) (e : L.two a a' x = .inl v) (e' : L.two a a' x' = .inl v) : x = x' := by
  rcases two_eq e with ⟨_, rfl, rfl⟩ | ⟨b, _, _, rfl, u, rfl⟩ <;> rcases two_eq e' with ⟨_, rfl, c⟩ | ⟨b', _, _, rfl, u', c⟩ <;> cases c
  · rfl
  · cases b <;> cases b'
    exacts [rfl, absurd u' (n _ u), absurd u (n _ u'), rfl]
theorem shape (r g) : ∃ (X : Type) (t : List (X ⊕ B)) (f : X → L.Tk), L.tok r g = sub f t ∧ Once t ∧
    (∀ x x' v, f x = .inl v → f x' = .inl v → x = x') ∧ ∀ n x v, tk t n = .inl x → f x = .inl v →
      (∀ q o, v ≠ .inr (.inr (.inr (q, Fin.last _)), o)) ∧ (N.top g = g → N.lxs g = none ∨ 32 ≤ n → L.code g = N.home r v) := by
  have st : ∀ {X} {d : X → L.Tk} {j g s}, (∀ x x', d x = d x' → x = x') → (∀ x, ∃ y, d x = .inl (.inl (.inl y))) → ∀ x x' v,
      Sum.elim d (L.step j g s) x = .inl v → Sum.elim d (L.step j g s) x' = .inl v → x = x' := by
    rintro X d j g s i n (x | x) (x' | x') v e e'
    · exact congrArg _ (i _ _ (e.trans e'.symm))
    · obtain ⟨y, k⟩ := n x; cases k.symm.trans e; rcases step_eq e' with ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩
    · obtain ⟨y, k⟩ := n x'; cases k.symm.trans e'; rcases step_eq e with ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩
    · exact congrArg _ (step_inj e e')
  rcases g with ⟨i, k⟩ | ⟨i, _ | k, l⟩ | ⟨q, _ | k, l⟩
  · refine ⟨_, _, _, rfl, (N.once r i k).2.1, fun _ _ _ => two_inj nofun, fun n x v e f => ?_⟩
    rcases two_eq f with ⟨y, rfl, rfl⟩ | ⟨_ | _, o, g, rfl, u, rfl⟩
    · exact ⟨nofun, fun _ _ => congrArg _ ((N.own_eq r y i k).2.1 (tk_mem e)).symm⟩
    · obtain ⟨j, y, rfl⟩ := pre_eq u
      exact ⟨nofun, fun _ _ => by simp only [code, home, ← y, k.2, if_true]⟩
    · cases u
  · refine ⟨_, _, _, rfl, (N.once r i 0).1, fun _ _ _ => two_inj fun g a b => ?_, fun n x v e f => ?_⟩
    · obtain ⟨_, -, rfl⟩ := bef_eq a; obtain ⟨_, -, ⟨⟩⟩ := pre_eq b
    rcases two_eq f with ⟨y, rfl, rfl⟩ | ⟨_ | _, o, g, rfl, u, rfl⟩
    · refine ⟨nofun, fun t _ => congrArg _ ((N.own_eq r y i 0).1 (tk_mem e) fun g => ?_).symm⟩
      rw [top, if_pos g] at t; cases t; rfl
    · obtain ⟨j, rfl, rfl⟩ := bef_eq u
      by_cases c : L.cap j = 0
      · exact ⟨nofun, fun _ _ => by rw [home, if_pos (show L.cap j.castSucc = 0 from c)]; rfl⟩
      refine ⟨nofun, fun _ x => absurd x ?_⟩
      have g : ¬ N.grow := fun g => (N.pre g r _ (Nat.le_of_lt_succ j.succ.2)).1 _ (tk_mem e)
      rw [lxs, if_neg (show ¬ (_ ∨ L.cap (j.succ - 1) = 0) from not_or.mpr ⟨g, c⟩), (N.once r _ 0).1 _ _ _ e (N.lx g r j o)]
      exact fun x => x.elim nofun o.2.not_ge
    · obtain ⟨j, y, rfl⟩ := pre_eq u
      exact ⟨nofun, fun _ _ => by simp only [code, home, y.not_gt, if_false]⟩
  · refine ⟨_, _, _, rfl, (N.once r i k).2.2.1, st (fun _ _ e => by cases e; rfl) fun _ => ⟨_, rfl⟩, ?_⟩
    rintro n (x | x) v e f
    · cases f; exact ⟨nofun, fun _ _ => congrArg _ ((N.own_eq r x i k).2.2 (tk_mem e)).symm⟩
    · rcases step_eq f with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [⟨nofun, fun _ _ => by rw [home, if_neg (show ¬ L.cap i = 0 by omega)]; rfl⟩, ⟨nofun, fun _ _ => rfl⟩]
  · exact ⟨_, _, _, rfl, (N.once r 0 0).2.2.2.1, fun _ _ _ e e' => by cases e; cases e'; rfl,
      fun _ _ _ _ f => by cases f; exact ⟨nofun, fun _ _ => rfl⟩⟩
  · refine ⟨_, _, _, rfl, (N.once r 0 k).2.2.2.2, st nofun nofun, ?_⟩
    rintro n (x | x) v e f
    · cases x
    rcases step_eq f with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨fun _ _ e => (Fin.castSucc_lt_last _).ne (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj e)).1))).2,
      fun _ _ => rfl⟩, ⟨nofun, fun _ _ => rfl⟩]
theorem lb_lt (g : N.grow) {i} : ∀ {j}, i < j → j ≤ S.last id → L.lb i < L.lb j
  | j + 1, a, b => (Nat.lt_succ_iff_lt_or_eq.mp a).elim (fun a => (lb_lt g a (by omega)).trans (N.mono g j b)) (· ▸ N.mono g j b)
theorem top_eq (g) : N.top g = g ∨ N.grow ∧ N.top g = .inr (.inl ⟨Fin.last _, 0⟩) ∧ ∃ i, g = .inr (.inl ⟨i, 0⟩) := by
  rcases g with _ | ⟨i, _ | k, l⟩ | _ <;> try exact .inl rfl
  by_cases g : N.grow
  exacts [.inr ⟨g, if_pos g, _, rfl⟩, .inl (if_neg g)]
noncomputable def wires (V : L.Ver ga) : V.hl.Wires where
  top := N.top
  top_top g := (N.top_eq g).elim (congrArg _) fun ⟨a, b, _⟩ => b ▸ if_pos a
  le g := (N.top_eq g).elim (fun e => (congrArg L.len e).ge) fun ⟨a, b, i, e⟩ => by
    rw [b, e]; exact (Nat.le_of_lt_succ i.2).lt_or_eq.elim (fun x => (N.lb_lt a x le_rfl).le) fun x => (congrArg L.lb x).le
  pre r g n l := (N.top_eq g).elim (fun e => by rw [e]) fun ⟨a, b, i, e⟩ => by
    subst e
    obtain ⟨x, y⟩ := N.pre a r i (Nat.le_of_lt_succ i.2)
    rw [b]
    refine (tk_sub _ _ _).trans (Eq.trans ?_ (tk_sub _ _ _).symm)
    rw [Fin.val_last, y n l]
    rcases e : tk (L.tb r i) n with (_ | z) | _
    exacts [rfl, absurd (tk_mem e) (x z), rfl]
  whole := by
    rintro (⟨i, k⟩ | ⟨i, _ | k, l⟩ | ⟨q, _ | k, l⟩)
    exacts [(N.whole i k).2.1, (N.whole i 0).1, (N.whole i k).2.2.1, (N.whole 0 0).2.2.2.1, (N.whole 0 k).2.2.2.2]
  ends g g' e l := by
    have k : N.grow → ∀ i j : L.Rd, L.lb i = L.lb j → i = j := fun a i j x => le_antisymm
      (not_lt.mp fun y => (N.lb_lt a y (Nat.le_of_lt_succ i.2)).ne' x) (not_lt.mp fun y => (N.lb_lt a y (Nat.le_of_lt_succ j.2)).ne x)
    rcases N.top_eq g with a | ⟨a, b, i, rfl⟩ <;> rcases N.top_eq g' with a' | ⟨a', b', j, rfl⟩
    · exact a.symm.trans (e.trans a')
    · cases a.symm.trans (e.trans b'); rw [k a' _ _ l]
    · cases a'.symm.trans (e.symm.trans b); rw [k a _ _ l]
    · rw [k a _ _ l]
  lx := N.lxs
  lx_eq := by
    rintro r (_ | ⟨i, _ | k, l⟩ | _) o g e <;> try cases e
    rw [lxs] at e
    split_ifs at e with x
    · cases e
    obtain ⟨j, rfl, rfl⟩ := bef_eq e
    exact (tk_sub _ _ _).trans (congrArg (Sum.elim _ _) (N.lx (not_or.mp x).1 r j o))
  once r g n g' n' v a a' e e' x x' := by
    have k : ∀ {X} {f : X → L.Tk} {t n}, tk (sub f t) n = .inl v → ∃ x, tk t n = .inl x ∧ f x = .inl v := fun {X f t n} e => by
      rw [tk_sub] at e; cases y : tk t n <;> rw [y] at e; exacts [⟨_, rfl, e⟩, nomatch e]
    change tk (L.tok r _) _ = _ at e e'
    obtain ⟨_, _, _, b, o, i, h⟩ := N.shape r g
    obtain ⟨_, u, w⟩ := k (b ▸ e :)
    obtain rfl : g = g' := by
      obtain ⟨_, _, _, b', -, -, h'⟩ := N.shape r g'
      obtain ⟨_, u', w'⟩ := k (b' ▸ e' :)
      exact L.code_inj (((h _ _ _ u w).2 a x).trans ((h' _ _ _ u' w').2 a' x').symm)
    obtain ⟨_, u', w'⟩ := k (b ▸ e' :)
    exact ⟨rfl, o _ _ _ u (i _ _ _ w w' ▸ u')⟩
  dg r g o := match g with
    | .inr (.inl z) => if z.2 = cl _ (L.dep r z.1) then Function.extend L.ci (fun a => some (L.cs r z.1 a)) (fun _ => none) o else none
    | _ => none
  tp r g o := match g with
    | .inr (.inr z) => if z.2 = Fin.last _ then some (.inl (.inl (L.top (L.en r z.1) o))) else none
    | _ => none
  free := by
    rintro r (_ | _ | ⟨q, k⟩) o g m <;> try rfl
    refine if_neg fun x => ?_
    change _ ∈ L.tok r _ at m
    obtain ⟨_, t, _, b, -, -, h⟩ := N.shape r g
    obtain ⟨y, m, e⟩ := mem_sub.mp (b ▸ m :)
    obtain ⟨n, l, z⟩ := List.getElem_of_mem m
    exact (h n y _ ((List.getD_eq_getElem _ _ l).trans z) e).1 q o (by cases x; rfl)
  A r d := L.Range r ∧ V.A r (d ∘ .inl)
  iff r u := by
    refine ⟨fun ⟨a, b, c, d⟩ => ⟨?_, ?_, a, d⟩, fun ⟨b, c, a, d⟩ => ⟨a, fun z => b (.inr (.inl ⟨_, _⟩)) _ _
      ((if_pos rfl).trans (N.ci.extend_apply _ _ _)), fun z => c (.inr (.inr _)) _ _ (if_pos rfl), d⟩⟩
    · rintro (_ | ⟨i, k⟩ | _) o x e <;> try cases e
      dsimp only at e
      split_ifs at e with l
      · subst l
        by_cases m : ∃ a, L.ci a = o
        · obtain ⟨a, rfl⟩ := m; rw [N.ci.extend_apply] at e; cases e; exact b (i, a)
        · rw [Function.extend_apply' _ _ _ m] at e; cases e
      · cases e
    · rintro (_ | _ | ⟨q, k⟩) o x e <;> try cases e
      dsimp only at e
      split_ifs at e with l <;> cases e
      subst l; exact c (q, o)
end Neat
end Lay
end LoggedLedger
