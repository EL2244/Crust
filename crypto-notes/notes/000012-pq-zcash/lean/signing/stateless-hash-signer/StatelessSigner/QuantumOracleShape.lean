import StatelessSigner.RandomFunctionBound
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)

/-- For each target set, a value off it (any value if the set is everything). -/
abbrev Cz (Out : Type) := (Y : Set Out) → {o : Out // o ∉ Y ∨ Y = Set.univ}
@[ext] structure Ex (t : Ty) where
  Hp : t.U → t.R × t.M → t.Out
  cH : t.P × t.Ad × t.Msg → Cz t.Out
  c8 : t.P × t.R × t.Out × t.M → Cz t.Out
abbrev Oq (t : Ty) (Q : ℕ) := Om t Q × Ex t

def pt8 (ω : Om t Q) (i : t.U × t.R × t.M) : t.P × t.R × t.Out × t.M :=
  (ω.p i.1, i.2.1, ω.V i.1 A.top, i.2.2)
/-- Common shape of the oracles of all worlds. -/
noncomputable def gen (ω : Om t Q) (rB : t.U → Prop) (rH : t.U × t.Ad → Prop)
    (r8 : t.U → t.O → t.M → Prop) (bH : t.P × t.Ad × t.Msg → t.Out)
    (b8 : t.P × t.R × t.Out × t.M → t.Out) (hp : t.U → t.R × t.M → t.Out) : Qry t → Ans t
  | .pub u => .pub (ω.p u) (A.view (ω.V u) (ω.S u) ∅)
  | .sign u o m => .sig (ω.p u) (A.view (ω.V u) (ω.S u) (A.sel (hp u (ω.R u (o, m), m))))
      (ω.R u (o, m)) (hp u (ω.R u (o, m), m))
  | .corrupt u => .seed (ω.seed u)
  | .evH x => .out (ovr (fun i x => rH i ∧ ptH A mk ω i = x) (fun i => ω.V i.1 i.2) bH x)
  | .ev8 x => .out (ovr (fun i x => (∃ o, ω.R i.1 (o, i.2.2) = i.2.1 ∧ r8 i.1 o i.2.2) ∧ pt8 A ω i = x)
      (fun i => hp i.1 i.2) b8 x)
  | .b11 s => .keys (ovr (fun u s => rB u ∧ ω.seed u = s) (fun u => (ω.k1 u, ω.k2 u, ω.p u)) ω.B11 s)
  | .b9 k => .secs (ovr (fun u k => rB u ∧ ω.k1 u = k) ω.S ω.B9 k)
  | .b12 k => .rs (ovr (fun u k => rB u ∧ ω.k2 u = k) ω.R ω.B12 k)
def sgd (θ : Hist t) (u : t.U) (o : t.O) (m : t.M) : Prop := cor θ u ∨ asked θ (.sign u o m)
noncomputable def ans0 (ω : Oq t Q) (_ : Hist t) : Qry t → Ans t :=
  gen A mk ω.1 (fun _ => True) (fun _ => True) (fun _ _ _ => True) ω.1.H ω.1.H8 ω.2.Hp
noncomputable def ans1 (ω : Oq t Q) (θ : Hist t) : Qry t → Ans t :=
  gen A mk ω.1 (cor θ) (fun _ => True) (sgd θ) ω.1.H ω.1.H8 ω.2.Hp
noncomputable def stp (R : t.U → t.O × t.M → t.R) (θ : Hist t) (u : t.U) (l : List (t.R × t.M)) :
    Qry t → List (t.R × t.M)
  | .sign u' o m => if u' = u ∧ ¬ cor θ u then ins l (R u (o, m), m) else l
  | _ => l
noncomputable def lstR (R : t.U → t.O × t.M → t.R) : Hist t → t.U → List (t.R × t.M)
  | [], _ => []
  | e :: θ, u => stp R θ u (lstR R θ u) e.1
noncomputable def hpl (ω : Oq t Q) (l : t.U → List (t.R × t.M)) (u : t.U) : t.R × t.M → t.Out :=
  ovr (fun (j : Fin Q) y => (l u)[j.1]? = some y) (ω.1.L u) (ω.2.Hp u)
/-- World 1 with lists. -/
noncomputable def ansL (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Ans t :=
  gen A mk ω.1 (cor θ) (fun _ => True) (sgd θ) ω.1.H ω.1.H8
    (hpl ω fun u => stp ω.1.R θ u (lstR ω.1.R θ u) q) q
def gone (ω : Om t Q) (θ : Hist t) (u : t.U) : Prop := cor θ u ∨ Q < (lstR ω.R θ u).length
def YH (ω : Om t Q) (x : t.P × t.Ad × t.Msg) : Set t.Out :=
  {o | (x.2.1 = A.top ∧ ∃ u, o = ω.V u A.top) ∨
    (x.2.1 ≠ A.top ∧ ∃ u, ω.p u = x.1 ∧ ¬ A.hid (ω.V u) (.inl x.2.1) ∧ A.hit (ω.V u) x.2.1 o)}
def Y8 (ω : Om t Q) (x : t.P × t.R × t.Out × t.M) : Set t.Out :=
  {o | ∃ u, ω.p u = x.1 ∧ ∀ s ∈ A.sel o, covd A ω u s}
noncomputable def ans2 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Ans t :=
  gen A mk ω.1 (cor θ) (fun i => gone ω.1 θ i.1 ∨ ∀ c ∈ A.kids i.2, ¬ hidc A ω.1 i.1 c) (sgd θ)
    (fun x => (ω.2.cH x (YH A ω.1 x)).1) (fun x => (ω.2.c8 x (Y8 A ω.1 x)).1)
    (hpl ω fun u => stp ω.1.R θ u (lstR ω.1.R θ u) q) q
def S1 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop :=
  bad1 ω.1 θ q ∨ bad2 ω.1 θ q ∨ bad3 ω.1 θ q ∨ bad4 ω.1 θ q
def s5 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.Ad,
  (¬ gone ω.1 θ i.1 ∧ hidc A ω.1 i.1 (.inl i.2)) ∧ (Injective ω.1.p ∧
    ∃ T, A.kids T = [.inl i.2] ∧ q = .evH (ω.1.p i.1, T, mk [A.tr (ω.1.V i.1 i.2)]))
def s6 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop := ∃ i : t.U × t.Sec,
  (¬ gone ω.1 θ i.1 ∧ hidc A ω.1 i.1 (.inr i.2)) ∧ (Injective ω.1.p ∧
    ∃ T, A.kids T = [.inr i.2] ∧ q = .evH (ω.1.p i.1, T, mk [ω.1.S i.1 i.2]))
def s7 (ω : Oq t Q) (_ : Hist t) (q : Qry t) : Prop :=
  ∃ x, True ∧ (q = .evH x ∧ Injective ω.1.p ∧ ω.1.H x ∈ YH A ω.1 x)
def s8 (ω : Oq t Q) (_ : Hist t) (q : Qry t) : Prop :=
  ∃ x, True ∧ (q = .ev8 x ∧ Injective ω.1.p ∧ ω.1.H8 x ∈ Y8 A ω.1 x)
def S2 (ω : Oq t Q) (θ : Hist t) (q : Qry t) : Prop :=
  s5 A mk ω θ q ∨ s6 A mk ω θ q ∨ s7 A ω θ q ∨ s8 A ω θ q
/-- No classical query of the history lies in S. -/
def Clean (S : Hist t → Qry t → Prop) (θ : Hist t) : Prop := ∀ η q a, (q, a) :: η <:+ θ → ¬ S η q
/-- At most Q signed pairs a key. -/
def InQ (Q : ℕ) (θ : Hist t) : Prop := ∀ u, Set.ncard {x : t.O × t.M | asked θ (.sign u x.1 x.2)} ≤ Q
noncomputable def allH (ω : Om t Q) := ovr (fun i x => True ∧ ptH A mk ω i = x) (fun i => ω.V i.1 i.2) ω.H
/-- The winning event read in world 1; it does not read H' or the lists. -/
def E1 (ω : Om t Q) (θ : Hist t) : Prop :=
  Good A ω ∧ InQ Q θ ∧ ∃ u m, ¬ cor θ u ∧
    ((∃ p M, p ≠ ω.p u ∧ asked θ (.evH (p, A.top, M)) ∧ allH A mk ω (p, A.top, M) = ω.V u A.top) ∨
     ∃ r, asked θ (.ev8 (ω.p u, r, ω.V u A.top, m)) ∧
       A.Desc (ω.V u) (ω.S u) (fun T M o => asked θ (.evH (ω.p u, T, mk M)) ∧ allH A mk ω (ω.p u, T, mk M) = o)
         (ω.H8 (ω.p u, r, ω.V u A.top, m)))
def hon (ω : Om t Q) (i : t.U × t.R × t.M) (x : t.P × t.R × t.Out × t.M) : Prop :=
  (∃ o, ω.R i.1 (o, i.2.2) = i.2.1 ∧ True) ∧ pt8 A ω i = x
/-- World 0 as a point of the real space. -/
noncomputable def psi0 (ω : Oq t Q) : Oq t Q :=
  ({psi A mk [] ω.1 with H8 := ovr (hon A ω.1) (fun i => ω.2.Hp i.1 i.2) ω.1.H8},
   {ω.2 with Hp := fun u y => if ∃ o, ω.1.R u (o, y.2) = y.1 then ω.1.H8 (pt8 A ω.1 (u, y)) else ω.2.Hp u y})
/-- Swap H' at the listed points with the list entries. -/
noncomputable def phi (θ : Hist t) (ω : Oq t Q) : Oq t Q :=
  ({ω.1 with L := fun u j => match (lstR ω.1.R θ u)[j.1]? with
      | some y => ω.2.Hp u y
      | none => ω.1.L u j},
   {ω.2 with Hp := hpl ω (lstR ω.1.R θ)})
noncomputable def sw {Out : Type} (Y : Set Out) (g : Out × Cz Out) : Out × Cz Out :=
  if h : g.1 ∈ Y then g else ((g.2 Y).1, update g.2 Y ⟨g.1, Or.inl h⟩)
theorem sw_sw {Out : Type} (Y : Set Out) (g : Out × Cz Out) : sw Y (sw Y g) = g := by
  by_cases h : g.1 ∈ Y
  · simp [sw, h]
  · have : (g.2 Y).1 ∉ Y := (g.2 Y).2.resolve_right fun e => h (by rw [e]; trivial)
    simp [sw, h, this]
/-- Marks: an unmarked background value is swapped with the value off the target. -/
noncomputable def theta (ω : Oq t Q) : Oq t Q :=
  ({ω.1 with H := fun x => (sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x)).1
             H8 := fun x => (sw (Y8 A ω.1 x) (ω.1.H8 x, ω.2.c8 x)).1},
   {ω.2 with cH := fun x => (sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x)).2
             c8 := fun x => (sw (Y8 A ω.1 x) (ω.1.H8 x, ω.2.c8 x)).2})
theorem theta_inv : Involutive (theta (Q := Q) A) := fun ω => by
  refine Prod.ext (Om.ext rfl rfl rfl rfl ?_ ?_ rfl rfl rfl rfl rfl rfl rfl) (Ex.ext rfl ?_ ?_) <;> funext x
  · exact congrArg Prod.fst (sw_sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x))
  · exact congrArg Prod.fst (sw_sw (Y8 A ω.1 x) (ω.1.H8 x, ω.2.c8 x))
  · exact congrArg Prod.snd (sw_sw (YH A ω.1 x) (ω.1.H x, ω.2.cH x))
  · exact congrArg Prod.snd (sw_sw (Y8 A ω.1 x) (ω.1.H8 x, ω.2.c8 x))

def _root_.HashSigs.Lens.fst {Ω W : Type} (l : Lens Ω W) (E : Type) : Lens (Ω × E) W :=
  ⟨fun ω => l.get ω.1, fun ω v => (l.set ω.1 v, ω.2), fun _ _ => l.gs _ _, fun _ _ => by simp [l.sg]⟩
/-- A family of hidden cells that accounts for the set S with weight wt. -/
structure _root_.HashSigs.Fam {Ω Q A : Type} (ans : Ω → List (Q × A) → Q → A) (ev : Q → Prop)
    (S : Ω → List (Q × A) → Q → Prop) (wt : Ω → Q → ℝ) where
  W : Type
  ι : Type
  [fW : Fintype W]
  [nW : Nonempty W]
  [fι : Fintype ι]
  l : ι → Lens Ω W
  hid : Ω → List (Q × A) → ι → Prop
  tgt : Ω → Q → ι → W → Prop
  hS : ∀ ω θ q, S ω θ q → ∃ i, hid ω θ i ∧ tgt ω q i ((l i).get ω)
  ha : ∀ ω e θ i, hid ω (e :: θ) i → hid ω θ i
  he : ∀ ω q a θ i, ev q → hid ω θ i → hid ω ((q, a) :: θ) i
  hb : ∀ ω q a θ i v, hid ω ((q, a) :: θ) i → ans ((l i).set ω v) θ q = ans ω θ q
  hc : ∀ ω θ i v, hid ω θ i → hid ((l i).set ω v) θ i
  hd : ∀ ω q i v x, tgt ω q i x → tgt ((l i).set ω v) q i x
  hw : ∀ ω θ q, ∑ i, pr (fun v => hid ω θ i ∧ tgt ω q i v) ≤ wt ω q

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
instance : Finite (Ex t) := Finite.of_injective (fun e : Ex t => (e.Hp, e.cH, e.c8)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext1 <;> tauto)
noncomputable instance : Fintype (Ex t) := Fintype.ofFinite _
instance : Nonempty (Cz t.Out) := ⟨fun Y => if h : ∃ o, o ∉ Y then ⟨h.choose, Or.inl h.choose_spec⟩
  else ⟨Classical.arbitrary _, Or.inr (Set.eq_univ_of_forall (by simpa using h))⟩⟩
instance : Nonempty (Ex t) := ⟨by constructor <;> exact Classical.arbitrary _⟩
end HashSigs.RandomFunctionGame
