import LedgerRules.RecursiveNode
/-! The recursive design, link to circuits: maps, variables and flat vectors in one order, inputs of each fact, the split. -/
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type}
section
variable (f : Fn W N B W' N' B')
def mapP (p : Path W B) : Path W' B' := p.map fun s => (f.b s.1, f.w s.2)
def mapC (l : Cks W N B) : Cks W' N' B' := l.map fun c => (c.1, c.2.map f)
def mapG (g : B × W × W) : B' × W' × W' := (f.b g.1, f.w g.2.1, f.w g.2.2)
def mapH (p : B × W × N) : B' × W' × N' := (f.b p.1, f.w p.2.1, f.n p.2.2)
def Row.map (r : Row W N B) : Row W' N' B' := ⟨r.ws.map f.w, r.ns.map f.n, r.bs.map f.b, mapP f r.path⟩
def Link.map (l : Link W N B) : Link W' N' B' := ⟨f.w l.rk, f.w l.b, f.w l.rho, f.n l.s, f.n l.x1, f.b l.owed⟩
def Pos.map (p : Pos W N B) : Pos W' N' B' :=
  ⟨f.b p.sp, f.b p.r, f.b p.vt, f.n p.v, f.w p.o, f.w p.x, f.w p.z, f.w p.f, f.w p.t, mapP f p.path, p.row.map f⟩
def VPub.map (x : VPub W N B) : VPub W' N' B' := ⟨f.w x.anc, f.b x.first, f.b x.last, f.b x.hasU, f.w x.Ap, f.w x.A, f.w x.u,
  x.g.map (mapG f), f.n x.vbal, f.n x.fee, f.w x.cmF, f.n x.x, f.b x.don, f.w x.d0, f.w x.d1⟩
def VWit.map (w : VWit W N B) : VWit W' N' B' := ⟨f.n w.e, f.w w.rt, f.w w.hr, f.w w.sp, f.w w.al, f.w w.rho, f.w w.tr,
  f.w w.gr, f.b w.nw, f.b w.cu, f.n w.x1, w.pos.map (Pos.map f), w.prev.map f, f.w w.kF, f.n w.w, f.n w.cap,
  w.hist.map (Row.map f), f.b w.bd, f.n w.db⟩
def SPub.map (x : SPub W N) : SPub W' N' := ⟨f.w x.A, f.n x.k, f.w x.m, f.w x.Ap⟩
def SWit.map (w : SWit W N B) : SWit W' N' B' :=
  ⟨f.w w.au, f.w w.al, f.w w.rest, w.blinds.map f.w, f.n w.lo, f.n w.hi, w.auth.map (Row.map f)⟩
def LWit.map (l : LWit W N B) : LWit W' N' B' := ⟨f.w l.low, f.n l.e, f.w l.rt, f.w l.hr, f.w l.sp, mapP f l.path⟩
end

/-- All inputs of the one leaf. In w, the field o of a position holds bl. -/
structure LeafIn (W N B : Type) where
  x : VPub W N B
  k : N
  m : W
  w : VWit W N B
  au : W
  (lo hi : N)
  auth : List (Row W N B)
abbrev VIn (W N B : Type) := VPub W N B × VWit W N B
abbrev SIn (W N B : Type) := SPub W N × SWit W N B
abbrev LIn (W N B : Type) := W × LWit W N B
def LeafIn.map (f : Fn W N B W' N' B') (i : LeafIn W N B) : LeafIn W' N' B' :=
  ⟨i.x.map f, f.n i.k, f.w i.m, i.w.map f, f.w i.au, f.n i.lo, f.n i.hi, i.auth.map (Row.map f)⟩

section
variable (A : Alg W N B) (P : Par) (Hs : Hist) (Au : Auth)
def LeafIn.cks (i : LeafIn W N B) : Cks W N B := Leaf A P Hs Au i.x i.k i.m i.w i.au i.lo i.hi i.auth
def LeafIn.item (i : LeafIn W N B) : W := ChainCircuits.item A i.x i.k i.m
/-- (key, message) handed to the signature gadget -/
def LeafIn.ports (i : LeafIn W N B) : List (W × W) := Au.ports A i.au (msgOf A P i.m i.lo i.hi) i.auth
def SIn.ports (i : SIn W N B) : List (W × W) := Au.ports A i.2.au (i.2.msg A P i.1) i.2.auth
def LeafIn.shape (i : LeafIn W N B) : Bool := i.x.g.length == P.C && i.w.shape P Hs && i.auth.map Row.shape == Au.shape
def VIn.shape (i : VIn W N B) : Bool := i.1.g.length == P.C && i.2.shape P Hs
def SIn.shape (i : SIn W N B) : Bool := i.2.blinds.length == P.C && i.2.auth.map Row.shape == Au.shape
def LIn.shape (i : LIn W N B) : Bool := i.2.path.length == P.lgE + 2
/-- the leaf input from a VWit and an SWit witness (as Plan.wits gives them) -/
def LeafIn.ofWits (x : VPub W N B) (k : N) (m : W) (w : VWit W N B) (s : SWit W N B) : LeafIn W N B :=
  ⟨x, k, m, { w with pos := (w.pos.zip s.blinds).map fun q => { q.1 with o := q.2 } }, s.au, s.lo, s.hi, s.auth⟩
end

/-! Shapes. -/
abbrev E := Unit
def blankP (n : Nat) : Path E E := .replicate n ((), ())
def Row.blank (s : Nat × Nat × Nat × Nat) : Row E E E := ⟨.replicate s.1 (), .replicate s.2.1 (), .replicate s.2.2.1 (), blankP s.2.2.2⟩
def VPub.blank (P : Par) : VPub E E E := ⟨(), (), (), (), (), (), (), .replicate P.C ((), (), ()), (), (), (), (), (), (), ()⟩
def Pos.blank (P : Par) : Pos E E E := ⟨(), (), (), (), (), (), (), (), (), blankP (P.dI + P.dH), Row.blank P.vt.shape⟩
def VWit.blank (P : Par) (Hs : Hist) : VWit E E E := ⟨(), (), (), (), (), (), (), (), (), (), (), .replicate P.C (Pos.blank P),
  ⟨(), (), (), (), (), ()⟩, (), (), (), Hs.shape.map Row.blank, (), ()⟩
def LeafIn.blank (P : Par) (Hs : Hist) (Au : Auth) : LeafIn E E E :=
  ⟨.blank P, (), (), .blank P Hs, (), (), (), Au.shape.map Row.blank⟩
def VIn.blank (P : Par) (Hs : Hist) : VIn E E E := (.blank P, .blank P Hs)
def SIn.blank (P : Par) (Au : Auth) : SIn E E E := (⟨(), (), (), ()⟩, ⟨(), (), (), .replicate P.C (), (), (), Au.shape.map Row.blank⟩)
def LIn.blank (P : Par) : LIn E E E := ((), ⟨(), (), (), (), (), blankP (P.lgE + 2)⟩)

/-! Traversals: flat lists the words, numbers and bits in field order; num numbers them in the same order. -/
structure Vec (W N B : Type) where
  ws : List W
  ns : List N
  bs : List B
def Vec.app (a b : Vec W N B) : Vec W N B := ⟨a.ws ++ b.ws, a.ns ++ b.ns, a.bs ++ b.bs⟩
abbrev Cnt := Nat × Nat × Nat
def Vec.len (a : Vec W N B) : Cnt := (a.ws.length, a.ns.length, a.bs.length)
def Cnt.add (c d : Cnt) : Cnt := (c.1 + d.1, c.2.1 + d.2.1, c.2.2 + d.2.2)
def At (g : Nat → α) (c : Nat) (l : List α) : Prop := ∀ i x, l[i]? = some x → g (c + i) = x
def Vec.At (a : Vec W N B) (f : Fn Nat Nat Nat W N B) (c : Cnt) : Prop := ChainCircuits.At f.w c.1 a.ws ∧ ChainCircuits.At f.n c.2.1 a.ns ∧ ChainCircuits.At f.b c.2.2 a.bs
def Vec.fn (a : Vec W N B) (w : W) (n : N) (b : B) : Fn Nat Nat Nat W N B := ⟨(a.ws.getD · w), (a.ns.getD · n), (a.bs.getD · b)⟩
def Fn.comp (f : Fn W N B W' N' B') (g : Fn W' N' B' W'' N'' B'') : Fn W N B W'' N'' B'' :=
  ⟨fun x => g.w (f.w x), fun x => g.n (f.n x), fun x => g.b (f.b x)⟩
def unit : Fn W N B E E E := ⟨fun _ => (), fun _ => (), fun _ => ()⟩
theorem At.app {g : Nat → α} {c a b} (h : At g c (a ++ b)) : At g c a ∧ At g (c + a.length) b :=
  ⟨fun i x e => h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]),
   fun i x e => by rw [Nat.add_assoc]; exact h _ x (by rw [List.getElem?_append_right (by omega)]; simpa using e)⟩
theorem Vec.At.app {a b : Vec W N B} {f c} (h : (a.app b).At f c) : a.At f c ∧ b.At f (c.add a.len) :=
  ⟨⟨h.1.app.1, h.2.1.app.1, h.2.2.app.1⟩, h.1.app.2, h.2.1.app.2, h.2.2.app.2⟩
theorem Vec.len_app (a b : Vec W N B) : (a.app b).len = a.len.add b.len := by simp [len, app, Cnt.add]

structure Tr (F : Type → Type → Type → Type) : Type 1 where
  map : {W N B W' N' B' : Type} → Fn W N B W' N' B' → F W N B → F W' N' B'
  flat : {W N B : Type} → F W N B → Vec W N B
  num : {W N B : Type} → F W N B → Cnt → F Nat Nat Nat
  back : ∀ {W N B} (x : F W N B) f c, (flat x).At f c → map f (num x c) = x
  len : ∀ {W N B W' N' B'} (f : Fn W N B W' N' B') x, (flat (map f x)).len = (flat x).len
  nat : ∀ {W N B W' N' B'} (f : Fn W N B W' N' B') x c, num (map f x) c = num x c
  comp : ∀ {W N B W' N' B' W'' N'' B''} (f : Fn W N B W' N' B') (g : Fn W' N' B' W'' N'' B'') x, map g (map f x) = map (f.comp g) x
namespace Tr
def w : Tr fun W _ _ => W := ⟨fun f => f.w, fun x => ⟨[x], [], []⟩, fun _ c => c.1, fun x _ _ h => h.1 0 x rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
def n : Tr fun _ N _ => N := ⟨fun f => f.n, fun x => ⟨[], [x], []⟩, fun _ c => c.2.1, fun x _ _ h => h.2.1 0 x rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
def b : Tr fun _ _ B => B := ⟨fun f => f.b, fun x => ⟨[], [], [x]⟩, fun _ c => c.2.2, fun x _ _ h => h.2.2 0 x rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
def prod (s : Tr F) (t : Tr G) : Tr fun W N B => F W N B × G W N B where
  map f x := (s.map f x.1, t.map f x.2)
  flat x := (s.flat x.1).app (t.flat x.2)
  num x c := (s.num x.1 c, t.num x.2 (c.add (s.flat x.1).len))
  back x f c h := Prod.ext (s.back _ _ _ h.app.1) (t.back _ _ _ h.app.2)
  len f x := by simp only [Vec.len_app, s.len, t.len]
  nat f x c := by simp only [s.len, s.nat, t.nat]
  comp f g x := by simp only [s.comp, t.comp]
def flatL (s : Tr F) (l : List (F W N B)) : Vec W N B := l.foldr (fun a v => (s.flat a).app v) ⟨[], [], []⟩
def numL (s : Tr F) : List (F W N B) → Cnt → List (F Nat Nat Nat)
  | [], _ => [] | a :: l, c => s.num a c :: numL s l (c.add (s.flat a).len)
def list (s : Tr F) : Tr fun W N B => List (F W N B) where
  map f l := l.map (s.map f)
  flat := s.flatL
  num := s.numL
  back l f := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a l ih => intro c h; simp only [numL, List.map_cons, s.back _ _ _ (Vec.At.app h).1, ih _ (Vec.At.app h).2]
  len f l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [flatL, List.map_cons, List.foldr_cons, Vec.len_app, s.len] at *; rw [ih]
  nat f l := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro c; simp only [List.map_cons, numL, s.len, s.nat, ih]
  comp f g l := by simp only [List.map_map, Function.comp_def, s.comp]
def iso (t : Tr G) (map : {W N B W' N' B' : Type} → Fn W N B W' N' B' → F W N B → F W' N' B')
    (to : {W N B : Type} → F W N B → G W N B) (of : {W N B : Type} → G W N B → F W N B)
    (h1 : ∀ {W N B} (x : F W N B), of (to x) = x := by intros; rfl)
    (h2 : ∀ {W N B W' N' B'} (f : Fn W N B W' N' B') y, map f (of y) = of (t.map f y) := by intros; rfl)
    (h3 : ∀ {W N B W' N' B'} (f : Fn W N B W' N' B') x, to (map f x) = t.map f (to x) := by intros; rfl) : Tr F where
  map := map
  flat x := t.flat (to x)
  num x c := of (t.num (to x) c)
  back x f c h := by rw [h2, t.back _ _ _ h, h1]
  len f x := by rw [h3, t.len]
  nat f x c := by rw [h3, t.nat]
  comp f g x := by rw [← h1 x, h2, h2, h2, t.comp]
local infixr:35 " ⊗ " => prod
def path := (b ⊗ w).list
def row : Tr Row := iso (w.list ⊗ n.list ⊗ b.list ⊗ path) Row.map (fun r => (r.ws, r.ns, r.bs, r.path))
  fun (a, b, c, d) => ⟨a, b, c, d⟩
def link : Tr Link := iso (w ⊗ w ⊗ w ⊗ n ⊗ n ⊗ b) Link.map (fun l => (l.rk, l.b, l.rho, l.s, l.x1, l.owed))
  fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩
def pos : Tr Pos := iso (b ⊗ b ⊗ b ⊗ n ⊗ w ⊗ w ⊗ w ⊗ w ⊗ w ⊗ path ⊗ row) Pos.map
  (fun p => (p.sp, p.r, p.vt, p.v, p.o, p.x, p.z, p.f, p.t, p.path, p.row))
  fun (a, b, c, d, e, f, g, h, i, j, k) => ⟨a, b, c, d, e, f, g, h, i, j, k⟩
def vpub : Tr VPub := iso (w ⊗ b ⊗ b ⊗ b ⊗ w ⊗ w ⊗ w ⊗ (b ⊗ w ⊗ w).list ⊗ n ⊗ n ⊗ w ⊗ n ⊗ b ⊗ w ⊗ w) VPub.map
  (fun x => (x.anc, x.first, x.last, x.hasU, x.Ap, x.A, x.u, x.g, x.vbal, x.fee, x.cmF, x.x, x.don, x.d0, x.d1))
  fun (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o) => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩
def vwit : Tr VWit := iso (n ⊗ w ⊗ w ⊗ w ⊗ w ⊗ w ⊗ w ⊗ w ⊗ b ⊗ b ⊗ n ⊗ pos.list ⊗ link ⊗ w ⊗ n ⊗ n ⊗ row.list ⊗ b ⊗ n) VWit.map
  (fun x => (x.e, x.rt, x.hr, x.sp, x.al, x.rho, x.tr, x.gr, x.nw, x.cu, x.x1, x.pos, x.prev, x.kF, x.w, x.cap, x.hist, x.bd, x.db))
  fun (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s) => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s⟩
def spub : Tr fun W N _ => SPub W N := iso (w ⊗ n ⊗ w ⊗ w) SPub.map (fun x => (x.A, x.k, x.m, x.Ap)) fun (a, b, c, d) => ⟨a, b, c, d⟩
def swit : Tr SWit := iso (w ⊗ w ⊗ w ⊗ w.list ⊗ n ⊗ n ⊗ row.list) SWit.map (fun x => (x.au, x.al, x.rest, x.blinds, x.lo, x.hi, x.auth))
  fun (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩
def lwit : Tr LWit := iso (w ⊗ n ⊗ w ⊗ w ⊗ w ⊗ path) LWit.map (fun l => (l.low, l.e, l.rt, l.hr, l.sp, l.path))
  fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩
def leaf : Tr LeafIn := iso (vpub ⊗ n ⊗ w ⊗ vwit ⊗ w ⊗ n ⊗ n ⊗ row.list) LeafIn.map (fun i => (i.x, i.k, i.m, i.w, i.au, i.lo, i.hi, i.auth))
  fun (a, b, c, d, e, f, g, h) => ⟨a, b, c, d, e, f, g, h⟩
def vin : Tr VIn := vpub ⊗ vwit
def sin : Tr SIn := spub ⊗ swit
def lin : Tr LIn := w ⊗ lwit
/-- variables of a shape: words, numbers and bits are each numbered from 0 -/
def vars (t : Tr F) (s : F E E E) : F Nat Nat Nat := t.num s (0, 0, 0)
theorem vars_unit (t : Tr F) (s : F E E E) : t.map unit (t.vars s) = s :=
  t.back s unit _ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
/-- a value is the variables of its shape, read in its flat vectors -/
theorem vars_flat (t : Tr F) (x : F W N B) (w n b) : t.map ((t.flat x).fn w n b) (t.vars (t.map unit x)) = x := by
  rw [vars, t.nat]; apply t.back
  refine ⟨?_, ?_, ?_⟩ <;> intro i y e <;> simp [Vec.fn, e]
/-- inputs of shape s read from variables -/
def ofVars (t : Tr F) (s : F E E E) (f : Fn Nat Nat Nat W N B) : F W N B := t.map f (t.vars s)
theorem map_ofVars (t : Tr F) (s) (f : Fn Nat Nat Nat W N B) (g : Fn W N B W' N' B') : t.map g (t.ofVars s f) = t.ofVars s (f.comp g) :=
  t.comp _ _ _
theorem unit_ofVars (t : Tr F) (s) (f : Fn Nat Nat Nat W N B) : t.map unit (t.ofVars s f) = s := (t.comp _ _ _).trans (t.vars_unit s)
theorem ofVars_flat (t : Tr F) {s} (x : F W N B) (h : t.map unit x = s) (w n b) : t.ofVars s ((t.flat x).fn w n b) = x :=
  h ▸ t.vars_flat x w n b
end Tr
def LeafIn.ofVars (P : Par) (Hs : Hist) (Au : Auth) (f : Fn Nat Nat Nat W N B) : LeafIn W N B := Tr.leaf.ofVars (.blank P Hs Au) f
theorem LeafIn.map_ofVars (P Hs Au) (f : Fn Nat Nat Nat W N B) (g : Fn W N B W' N' B') :
    (ofVars P Hs Au f).map g = ofVars P Hs Au (f.comp g) := Tr.leaf.map_ofVars _ f g
def LeafIn.vars (P : Par) (Hs : Hist) (Au : Auth) : LeafIn Nat Nat Nat := Tr.leaf.vars (.blank P Hs Au)
def LeafIn.flat (i : LeafIn W N B) : Vec W N B := Tr.leaf.flat i
end LedgerRules.ChainCircuits
