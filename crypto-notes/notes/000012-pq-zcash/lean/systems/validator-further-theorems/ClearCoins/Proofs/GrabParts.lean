import ClearCoins.GrabStatement
import Authority.AuthorityProofs.TapeKeyHop
import Authority.AuthorityProofs.DeviceHop
/-! The parts, for Grab. -/
namespace ByteValidator
def Seen (b : Str) (y : Mined × Ext) (z : (Form × Signed) × Move) : Prop := let x := y.2; let h := y.1.st.headD default; let ni := y.1.ids.length
      (z.1.1 = y.1.f ∧ z.1.2.vbal = y.1.f.vbal ∧ z.1.2.m = h.m ∧ y.1.f.as[0]? = some h.a) ∧ (ni < 256 ∧ (y.1.f.tl = 0 → ni = 0)) ∧ ((x.tp.getD 0 0).1 = 2 → ∃ s ∈ cols b, ∃ i, x.sig = sub (s.getD 11 []) (17088 * i) 17088) ∧
      x.ev.length = (if (x.tp.getD 0 0).1 = 1 then 164 else if (x.tp.getD 0 0).1 = 0 then 0 else 64) + 64 * ni ∧
      z.2 = ⟨[z.1.2.txc, z.1.2.tpc], y.1.ids, chunks 52 (x.tp.getD (2 + 38 * ni) 0).1 (x.tp.drop (3 + 38 * ni))⟩
/-- COLUMNS: what V's readers see of a block is what the specification's readers see. The second premise is checked by tests. -/
def ColsI : Prop := ∀ c net g (s s' : LS) b k, s.step c net g b = some (s', k) → let c0 := k.cols.getD 0 []; let nc := ((leb 0 5).run' [c0]).getD 0
  let a := (lebE 5 nc).length; let cb := sub c0 a (52 * nc); c0.length = a + 52 * nc + (lebE 5 k.ms.length).length + 83 * k.ms.length → ∃ tx : List (Form × Signed), ∃ ms : List Move,
    (cols b >>= (moves c b s.len).run') = some (tx, (ms ++ [Move.mk [tqc 3 cb] [] (chunks 52 nc cb)]).map (val (b.take 4), ·)) ∧ tx.length = ms.length ∧
    (cols b >>= (forms c s.len b.length >>= (·.mapM Form.ev)).run') = some ((k.ys.zip k.xs).map fun y => (y.1.f.n, y.2.ev)) ∧
    List.Forall₂ (Seen b) (k.ys.zip k.xs) (tx.zip ms)
/-- RING: a form whose first word opens on an account's word kd has a seat at a clean key. -/
def RingI : Prop := ∀ (c : Cfg) (ch : Chain) (ys : List Mined) (N : Claims) (Kn K1 : Str → Prop) (Lk : Str → Str → Str → Prop) (App : Str → ℕ → Str → Prop),
  c.Ok → Valid c ch ys → N.Fits → (∀ y ∈ ys, ∀ x ∈ y.st, ∃ q pc w s, Tie K1 x q ∧ RelSeat c Kn Lk x q pc w s ∧ (x.g < x.R → App x.m x.g pc)) →
  (∀ s, N.Pub c ch s → Kn s ∧ K1 s) → ¬ Pair (·.take 62) Kn → ¬ Pair nmf K1 → ∀ a ∈ N.accts, ∀ z ∈ ch.txs, ∀ (hd D2 : Str) (Clean : Str → Str → Prop),
  hd.length = 44 → D2.length = 64 → let D := two 14 3 D2 (H a.po); let B := two 13 z.1.n hd (H D); Kn D → Kn B → K1 (two 12 0 (H B) []) → z.1.as[0]? = some (name (H B)) →
  (∃ dirty : List ℕ, dirty.length < a.t ∧ ∀ p < 16, p ∈ dirty ∨ a.pl p = .pad ∨ ∃ Y r, a.pl p = .key Y r ∧ Clean Y z.2.m) →
  ∃ g k Y pc, Clean Y z.2.m ∧ App z.2.m g pc ∧ k.length = 32 ∧ Y.length = 48 ∧ Lk k Y pc
/-- PartsZ with another last clause. -/
structure PartsI (W : Warden) extends PartsZ W where
  glue2 : ∀ c fl r g bs R, W.run c fl r g bs = some R → ∃ ch, ∃ os : List Oc0, (parse c bs = some ch ∧ R.octets = os.map L.pub) ∧
    (∀ o ∈ os, L.Der g o ∧ W.keep fl (L.pub o) = L.keep o.κ o.six) ∧
    (∀ n g0, I n g0 → (∀ p, (g0 p).map (· 0) = (g p).map (· 0)) → (∀ p, ¬ p[0]! < 32 → g0 p = g p) → Sound c fl →
      ∀ S : Str → Prop, (∀ s, Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read W.1 g a) s → S s) → ∀ o ∈ os, ∀ j < o.xs.length, let x := o.xs[j]!; ∃ b : Body,
      ((L.pub o).Sp S j b ∧ L.chk o.κ (L.nm x) b.c1 b.rt (b.ms 6) o.six ∧ (∀ p ∈ L.places (o.an 6), L.keep o.κ o.six (b.m 1) (b.m 6) p (b.col p)) ∧
        L.Tied S x b.c1) ∧ (x.g < x.R → ∃ a : Ap0, (a.x = x ∧ a.Der g ∧ a.pub ∈ R.apps ∧ sl a.κ 76 144 = W.hm fl) ∧ ∃ d : ABody,
          let pl := ((apPlaces (a.ac.drop 1232)).getD · 0); d.Sp S x.as pl ∧ achk (W.hm fl) (a.ac.take 1232) d.rt d.m2 d.m3 ∧
          (∀ q < 37, akeep (W.hm fl) (a.ac.take 1232) d.m2 d.m3 (pl q) (d.col q)) ∧ sl d.rt 0 112 = pc b.c1 b.rt)) ∧
    ∀ (N : Claims) (Kn K0 K1 : Str → Prop) (App : Str → Str → Prop), N.Fits → (∀ o ∈ os, ∀ j < o.xs.length, let x := o.xs[j]!; ∃ c1 rt,
      L.Tied K0 x c1 ∧ L.Has o.κ Kn (L.nm x) c1 rt ∧ (x.g < x.R → App x.m (pc c1 rt))) → (∀ s, K0 s → K1 s) →
      (∀ s, N.Clear c bs s ∨ N.Pub c ch s → Kn s ∧ K1 s) → ¬ Pair (·.take 62) Kn → ¬ Pair nmf K1 →
      ∀ C, N.Grab c bs ch C → ∃ m k Y, C Y m ∧ k.length = 32 ∧ App m (lk (W.hm fl) k Y)
/-- GAME: the bound of Owned, from the parts. -/
def GameI : Prop := ∀ W : Warden, PartsI W → (∀ g g' : Log, (∀ p, GhostCalls.Own g p → g p = g' p) → ∀ c fl r bs, W.run c fl r g bs = W.run c fl r g' bs) →
  (∀ h, (W.dev h).Z h) → Link W → (∀ c files r g bs, W.run c files r g bs ≠ none → ∀ ch ∈ parse c bs, ch.Even) → Owned W
end ByteValidator
