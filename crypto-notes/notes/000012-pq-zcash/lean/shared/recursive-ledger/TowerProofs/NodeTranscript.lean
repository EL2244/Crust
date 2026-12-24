import TowerProofs.NodeLayout
/-! From single calls to an accepted transcript of a node. Keys of trees and tags of rounds are those of the format (tk, tg). -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable (π : Par) (B : Log In Out)
/-- absorb the halves hs from the state st; z is the closing step call -/
inductive Fl (tg : In → Prop) : D → List D → In → Prop
  | last {z} : srt π z.ct = .abs → isKB π z → tg z → Fl tg z.cv [z.m0, z.m1] z
  | more {u y hs z} : srt π u.ct = .abs → ¬ isKB π u → B (u, y) → Fl tg (low y) hs z → Fl tg u.cv (u.m0 :: u.m1 :: hs) z
/-- a column (o = none) or a digest chain of rank r (o = some r): calls s, digest d -/
inductive Ch : Option ℕ → List In → D → Prop
  | col0 {z y} : srt π z.ct = .col true → B (z, y) → Ch none [z] (low y)
  | col {z y s} : Ch none s z.cv → srt π z.ct = .col false → B (z, y) → Ch none (s ++ [z]) (low y)
  | digBase {r z y} : srt π z.ct = .dig r → z.cv ∈ π.C0 → B (z, y) → Ch (some r) [z] (low y)
  | dig {r z y s} : Ch (some r) s z.cv → srt π z.ct = .dig r → B (z, y) → Ch (some r) (s ++ [z]) (low y)
/-- h nodes above the column of words w at position i -/
inductive Path (k : ℕ → ℕ → D → Prop) (i : ℕ) (w : List K) : ℕ → D → Prop
  | col {s d} : Ch π B none s d → w = (halves s).flatMap D.l → Hd (k 0 i) s → Path k i w 0 d
  | node {h z y} : Path k i w h (if i.testBit h then z.m1 else z.m0) → srt π z.ct = .node → k (h + 1) (i / 2 ^ (h + 1)) z.cv → B (z, y) → Path k i w (h + 1) (low y)
def Opn : (ℕ ⊕ ℕ) × (ℕ → ℕ → D → Prop) → ℕ → D → List K → Prop
  | (.inl dp, k), i, r, w => Path π B k i w (dp + 1) r
  | (.inr k, _), _, r, w => ∃ s, Ch π B (some k) s r ∧ w = (halves s).flatMap D.l
variable {π} {n0 : ℕ} (N : NF π n0) {α : Type}
/-- c agrees with the step call (z, y) and with every logged squeeze of round rd -/
def Agree (f : N.X) (rd : ℕ) (z : In) (y : Out) (c : NF.Cell0 n0) : Prop := c.1 = outp z.cv y ∧ ∀ j t y', π.sqc z.ct.c = some t →
  B (⟨π.key (N.kx f rd j), { z.ct with c := t }, low y, ⟨0, 0, 0, 0⟩⟩, y') → c.2 j = outp (π.key (N.kx f rd j)) y'
/-- The node verifier on single calls: state, pending words, round, places of this segment's roots, all roots. -/
inductive Ex (f : N.X) : IOP (List K) (NF.Cell0 n0) (List K) α → D → List K → ℕ → List ℕ → List D → α → Prop
  | ret {a st pe rd off rts} : Ex f (.ret a) st pe rd off rts a
  | send {n k st pe rd off rts a} (m : List K) : m.length = n → Ex f (k m) st (pe ++ m) rd off rts a → Ex f (.send n k) st pe rd off rts a
  | commit {n k st pe rd off rts a} (r : D) (o : ℕ) : pe.length = 4 * o → Ex f k st (pe ++ r.l) rd (off ++ [o]) (rts ++ [r]) a → Ex f (.commit n k) st pe rd off rts a
  | coin {n k st pe rd rts a hs pad z y} : Fl π B (N.tg f rd) st hs z → hs.flatMap D.l = pe ++ pad → B (z, y) →
      (∀ c, Agree B N f rd z y c → Ex f (k c) (low y) [] (rd + 1) [] rts a) → Ex f (.coin n k) st pe rd (N.ro f rd) rts a
  | read {l i k st pe rd off rts a r w} : rts[l]? = some r → Opn π B (N.tb f l) i r w → Ex f (k w) st pe rd off rts a → Ex f (.read l i k) st pe rd off rts a
variable {B} {C : Log In (Cell π)}
/-- a transcript or digest-chain call whose digest is a value that starts chains -/
def Hit (π : Par) (e : In × Cell π) : Prop := (srt π e.1.ct = .abs ∨ ∃ r, srt π e.1.ct = .dig r) ∧ (e.2.1 0).lo ∈ π.C0
def Srt.g : Srt → Bool | .col _ | .node | .abs | .dig _ => true | _ => false
theorem isG {t} (h : (srt π t).g = true) : IsG t := by
  unfold srt at h; split_ifs at h with g <;> first | exact g | cases h
theorem ent {z y s} (a : srt π z.ct = s) (g : s.g = true) (m : prim π C (z, y)) : ∃ c, C (z, c) ∧ c.1 0 = outp z.cv y :=
  prim_own π (own_plain π (fun b => by rw [← a, b] at g; cases g) (.inr (.inr (isG (a ▸ g)).2.1))) m
theorem Ch.den (nh : ∀ e, C e → ¬ Hit π e) {o s d} (h : Ch π (prim π C) o s d) :
    ∃ e, C e ∧ (e.2.1 0).lo = d ∧ (links π).Den C s e.1 ∧ (sig π).cls e.1 = .inl (o.elim .col .dig) ∧ ∀ r, o = some r → d ∉ π.C0 := by
  induction h with
  | col0 a m => obtain ⟨c, m, e⟩ := ent a rfl m; exact ⟨_, m, congrArg Out.lo e, .start (by simp only [links, a]), cls_of a rfl, nofun⟩
  | col _ a m ih =>
    obtain ⟨c, m, e⟩ := ent a rfl m; obtain ⟨u, u1, u2, u3, u4, -⟩ := ih
    exact ⟨_, m, congrArg Out.lo e, .more (by simp only [links, a, u2]) (u4.trans (by simp only [links, a]; rfl)) u1 u3, cls_of a rfl, nofun⟩
  | digBase a b m =>
    obtain ⟨c, m, e⟩ := ent a rfl m
    exact ⟨_, m, congrArg Out.lo e, .start (by simp only [links, a, b, if_true]), cls_of a rfl, fun r _ x => nh _ m ⟨.inr ⟨_, a⟩, congrArg Out.lo e ▸ x⟩⟩
  | dig _ a m ih =>
    obtain ⟨c, m, e⟩ := ent a rfl m; obtain ⟨u, u1, u2, u3, u4, u5⟩ := ih
    exact ⟨_, m, congrArg Out.lo e, .more (by simp only [links, a, u2, u5 _ rfl, if_false]) (u4.trans (by simp only [links, a]; rfl)) u1 u3, cls_of a rfl,
      fun r _ x => nh _ m ⟨.inr ⟨_, a⟩, congrArg Out.lo e ▸ x⟩⟩
theorem Path.reads (nh : ∀ e, C e → ¬ Hit π e) {k i w h d} (p : Path π (prim π C) k i w h d) : (down π k i h d).Reads C w := by
  induction p with
  | col c e t => obtain ⟨u, u1, u2, u3, u4, -⟩ := c.den nh; exact .look' u3 u1 u4 u2 (by show RP.Reads C (if _ then _ else _) w; rw [if_pos t]; exact e ▸ .ret)
  | @node h z y _ a t m ih =>
    obtain ⟨c, m, e⟩ := ent a rfl m
    refine RP.Reads.look' (μ := (links π).mode) (s := [z]) (z := z) (show (links π).Den C [z] z from .start (by simp only [links, a])) m (cls_of a rfl) (congrArg Out.lo e) ?_
    show RP.Reads C (if _ then _ else _) w
    rwa [if_pos ⟨a, t⟩]
theorem Opn.reads (nh : ∀ e, C e → ¬ Hit π e) {t i r w} (p : Opn π (prim π C) t i r w) : (rdT π t i r).Reads C w := by
  obtain ⟨t, k⟩ := t
  cases t with
  | inl => exact Path.reads nh p
  | inr => obtain ⟨s, c, e⟩ := p; obtain ⟨u, u1, u2, u3, u4, -⟩ := c.den nh; exact .look' u3 u1 u4 u2 (e ▸ .ret)
def Inv (C : Log In (Cell π)) (f : N.X) (L : List (In × Cell π)) (st : D) (pre : N.fmt.Tr) (rd : ℕ) (acc : List D) : Prop :=
  (∀ z, srt π z.ct = .abs → z.cv = st → Tx π C (N.fd f) L z) ∧ ∀ L' z, N.items f 0 [] (L ++ L') z = pre ++ N.items f rd acc L' z ∧ (N.Tg f rd L' z → N.Tg f 0 (L ++ L') z)
variable {N}
theorem Inv.next (nh : ∀ e, C e → ¬ Hit π e) {f L e} (t : Tx π C (N.fd f) L e.1) (m : C e) (z) (a : srt π z.ct = .abs) (c : z.cv = (e.2.1 0).lo) : Tx π C (N.fd f) (L ++ [e]) z :=
  .more a (fun x => nh e m ⟨.inl t.abs, c ▸ x⟩) m c.symm t
theorem Fl.inv (nh : ∀ e, C e → ¬ Hit π e) {f st hs z pre rd} (h : Fl π (prim π C) (N.tg f rd) st hs z) : ∀ {L acc}, Inv N C f L st pre rd acc →
    srt π z.ct = .abs ∧ N.fmt.Chain C f (pre ++ N.seg f rd (acc ++ hs)) z ∧ ∀ c, C (z, c) → ∃ L', Inv N C f L' (c.1 0).lo (pre ++ N.seg f rd (acc ++ hs) ++ [.coin c]) (rd + 1) [] := by
  induction h with
  | @last z a k t =>
    intro L acc i
    refine ⟨a, ⟨L, i.1 z a rfl, by simpa [NF.items] using (i.2 [] z).1.symm, by simpa using (i.2 [] z).2 t⟩, fun c m => ⟨L ++ [(z, c)], Inv.next nh (i.1 z a rfl) m, fun L' z' => ?_⟩⟩
    rw [List.append_assoc, (i.2 _ _).1]; exact ⟨by simp [NF.items, k], fun x => (i.2 _ _).2 ((if_pos k).mpr ⟨t, x⟩)⟩
  | @more u y hs z a k m _ ih =>
    intro L acc i
    obtain ⟨c, m, e⟩ := ent a rfl m
    have := ih (L := L ++ [(u, c)]) (acc := acc ++ [u.m0, u.m1]) ⟨fun z a' x => Inv.next nh (i.1 u a rfl) m z a' (x.trans (congrArg Out.lo e).symm), fun L' z' => by
      rw [List.append_assoc, (i.2 _ _).1]; exact ⟨by simp [NF.items, k], fun x => (i.2 _ _).2 ((if_neg k).mpr x)⟩⟩
    simpa using this
theorem half_at {r : D} {b} : ∀ (o) (hs : List D) (a : List K), a.length = 4 * o → hs.flatMap D.l = a ++ r.l ++ b → hs[o]? = some r
  | _, [], a, _, e => by have := congrArg List.length e; simp [D.l] at this
  | 0, h :: _, [], _, e => by cases h; cases r; simp only [List.flatMap_cons, D.l, List.nil_append, List.cons_append, List.cons.injEq] at e; simp [e]
  | o + 1, h :: t, _ :: _ :: _ :: _ :: a, l, e => by
    simp only [List.flatMap_cons, D.l, List.nil_append, List.cons_append, List.cons.injEq] at e
    exact half_at o t a (by simp at l; omega) e.2.2.2.2
theorem padSplit : ∀ l : List K, ∃ (hs : List D) (p : List K), hs.flatMap D.l = l ++ p
  | [] => ⟨[], [], rfl⟩
  | [a] => ⟨[⟨a, 0, 0, 0⟩], _, rfl⟩
  | [a, b] => ⟨[⟨a, b, 0, 0⟩], _, rfl⟩
  | [a, b, c] => ⟨[⟨a, b, c, 0⟩], _, rfl⟩
  | a :: b :: c :: d :: l => have ⟨hs, p, e⟩ := padSplit l; ⟨⟨a, b, c, d⟩ :: hs, p, by rw [List.flatMap_cons, e]; rfl⟩
theorem agree (lw : Law π C) {f rd z y c} (a : srt π z.ct = .abs) (m : C (z, c)) (e : c.1 0 = outp z.cv y) : Agree (prim π C) N f rd z y (N.rdc f rd c) := by
  refine ⟨e, fun j t y' s q => ?_⟩
  have g := isG (t := z.ct) (by rw [a]; rfl)
  obtain ⟨-, b, c1, c2⟩ := π.sqc_ok _ _ s
  obtain ⟨c', m', e'⟩ := prim_own π (own_sq π ((if_pos ⟨⟨g.1.1, g.1.2.1, c2, g.1.2.2.2⟩, c1, g.2.2⟩).trans b) rfl) q
  exact (congrFun (lw _ _ m m' (by simp only [sq, if_pos g, s, e]; rfl)) _).trans e'
theorem Ex.acc' (nh : ∀ e, C e → ¬ Hit π e) (lw : Law π C) {f} {p : IOP (List K) (NF.Cell0 n0) (List K) α} {st pe rd off rts a} (h : Ex (prim π C) N f p st pe rd off rts a) :
    ∀ L pre rs, Inv N C f L st pre rd [] → List.Forall₂ (fun o (r : D) => ∃ x y, pe = x ++ r.l ++ y ∧ x.length = 4 * o) off rs → rts = roots pre ++ rs →
      ∃ hs rest suf, List.flatMap D.l hs = pe ++ rest ∧ N.fmt.Acc C f (N.norm f p rd rest) (pre ++ .msg hs :: rs.map .root) suf a := by
  induction h with
  | @ret a st pe => exact fun _ _ _ _ _ _ => have ⟨hs, p, e⟩ := padSplit pe; ⟨hs, p, [], e, .ret⟩
  | send m l _ ih =>
    intro L pre rs i o t
    obtain ⟨hs, rest, suf, e, c⟩ := ih L pre rs i (o.imp fun _ _ ⟨x, y, u, v⟩ => ⟨x, y ++ m, by simp [u], v⟩) t
    exact ⟨hs, m ++ rest, suf, by simp [e], by subst l; simpa only [NF.norm, List.take_left, List.drop_left] using c⟩
  | commit r o l _ ih =>
    intro L pre rs i q t
    obtain ⟨hs, rest, suf, e, c⟩ := ih L pre (rs ++ [r]) i (List.rel_append (q.imp fun _ _ ⟨x, y, u, v⟩ => ⟨x, y ++ r.l, by simp [u], v⟩) (.cons ⟨_, [], by simp, l⟩ .nil)) (by simp [t])
    exact ⟨hs, r.l ++ rest, .root r :: suf, by simp [e], .commit (by simpa [D.l] using c)⟩
  | @coin n k st pe rd rts a hs pad z y fl e m _ ih =>
    intro L pre rs i q t
    obtain ⟨s, ch, nx⟩ := fl.inv nh i
    obtain ⟨c, m, ec⟩ := ent s rfl m
    obtain ⟨L', i'⟩ := nx c m
    have sg : N.seg f rd ([] ++ hs) = .msg hs :: rs.map .root := by
      rw [NF.seg, List.nil_append]; congr 2
      generalize N.ro f rd = off at q
      clear t
      induction q with
      | nil => rfl
      | cons h _ ih => obtain ⟨x, y, u, v⟩ := h; rw [List.filterMap_cons, half_at _ hs x v (by rw [e, u, List.append_assoc]), ih]
    rw [sg] at ch i'
    obtain ⟨hs', rest, suf, e', c'⟩ := ih _ (agree lw s m ec) L' _ [] (congrArg Out.lo ec ▸ i') .nil (by simp [t, roots_append, roots, NF.roots_root])
    exact ⟨hs, pad, .coin c :: .msg hs' :: suf, e, .coin ch m (.send (by rw [e']; exact c'))⟩
  | read m o _ ih =>
    intro L pre rs i q t
    obtain ⟨hs, rest, suf, e, c⟩ := ih L pre rs i q t
    exact ⟨hs, rest, suf, e, .read (by simpa [t, roots_append, roots, NF.roots_root] using m) (o.reads nh) c⟩
/-- a run on single calls is an accepted transcript -/
theorem Ex.acc (nh : ∀ e, C e → ¬ Hit π e) (lw : Law π C) {f} {p : N.X → IOP (List K) (NF.Cell0 n0) (List K) α} {a}
    (h : Ex (prim π C) N f (p f) (N.fd f) [] 0 [] [] a) : ∃ tr, N.fmt.Acc C f (N.ver p f) [] tr a := by
  obtain ⟨hs, rest, suf, e, c⟩ := h.acc' nh lw [] [] [] ⟨fun z a x => .start a (x ▸ N.fd_mem f) x, fun _ _ => ⟨rfl, id⟩⟩ .nil rfl
  exact ⟨.msg hs :: suf, .send (by rw [e]; exact c)⟩
end TowerProofs.BlakeCipher
