import NextBlock.Proofs.FailedNonces
import Acceptance.AcceptanceProofs.JoinWords
import NextBlock.Proofs.MaskedGroupStrings
import Hiding.Proofs.ShownRows
/-! What the leaf gives; form_sure, presses_sure and form_items prove it. -/
namespace ByteValidator
/-- Columns and messages are those of rows b that may be shown. -/
structure Gr.Ok (T : Tables) (y : Gr) : Prop where
  key : y.key.length = 32
  rows : ∃ b, (∀ p, ∃ s : Str, s.length = 32 ∧ y.col p = s ++ (Mk.shown T y.x b).1 p) ∧ (∀ s i, y.msg s (i + 1) = Mk.msg T y.x b (T.cn s) (i + 1)) ∧ ∀ (k : T.Ok) co, Mk.Fit k y.x y.po co b
  lt : y.po < 2 ^ 14464 ∧ (y.x.p ≠ 1 → y.po / 2 ^ 1024 % 2 ^ 1024 = 0)
  tie : Tie (fun _ => True) y.x (portsOf y.po)
variable (T : Tables) (n : ℕ) (ys : ℕ → Gr)
def FormOk : Prop := (T.ok ∧ T.nO ≤ 160 ∧ T.NPW = 113) ∧ ∀ g < n, let x := (ys g).x; let u := (ys 0).x; (ys g).Ok T ∧ (x.fill (zero 420) []).Fits ∧ x.g = g ∧ (x.n + 1) / 2 = n ∧
  x.pre = u.pre ∧ x.recs = u.recs ∧ x.nx = u.nx ∧ x.nr = u.nr
def GM (i : Item) (b : GS) : Prop := let G := T.gw T.pre i; let x := i.st
  (T.okW i ∧ i.co.length = T.nco ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16) ∧ b.OkLens x T ∧ Alg T (G.w[·]!) (b.c x 0) b.rt (b.ms x) ∧
    ∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms x 1) (b.ms x 6) (b.cs (i.pl T)[q]!)
/-- The statements, with stubs and approvals. -/
def stsOf (u : ℕ → Str × Str × GS) (as : ℕ → Str) (g : ℕ) : Stmt := (ys g).x.fill (u g).1 (as g)
def FormDone (u : ℕ → Str × Str × GS) (h : Log) : Prop := ∀ g < n, ((u g).1.length = 420 ∧ (u g).1 = (u (8 * (g / 8))).1 ∧ (u g).2.2.pc = le 112 ((ys g).po / 2 ^ 13568)) ∧
  ∀ as, (∀ ac, GM T ⟨(stsOf ys u as g).cut, (u g).2.1, ac⟩ (u g).2.2) ∧ ∀ k, h.Le k →
    ∃ o, octet k ((List.range n).map (stsOf ys u as)) (g / 8) = some o ∧ T.coins 0 o.ans = some (u g).2.1
def FormS : Prop := ∀ T n ys g ms, FormOk T n ys → (formQ T n ys).Sure Dry (fun u h _ => FormDone T n ys u h) ((n + 7) / 8 * 2 ^ 38) g ms
/-- y is a reply on the port pc for txid and group of x, with coins ac and strings e. -/
def Apd (A : ApTab) (aty pc : Str) (x : Stmt) (y : List Str) (h : Log) (ac : Str) (e : AS) : Prop := let as := asOf pc x y; let W := A.words as x.m x.g ac
  y = e.reply (apPlaces (ac.drop 1232)) ∧ (as.length = 180 ∧ ac.length = 1454) ∧
  (∀ u : Stmt, u.as = as → u.m = x.m → u.g = x.g → (∀ k, h.Le k → acOf k aty u = some ac) ∧ e.Ok pc u) ∧
  ApAlg (W.a2[·]!) W.p5 (e.rt pc) (e.ms x 1) (e.ms x 2) fun q => e.cs (apPlaces (ac.drop 1232))[q]!
/-- Presses in a row, as the statement writes them (a host may run the same on keys of its own). -/
def PressS : Prop := ∀ {α : Type} B (Φ : α → Log → List Mark → Prop) (A : ApTab) hm L (e : List (List Str) → Q α) m, A.test hm → ∀ (l : List (Req 1 × Wd 32 × Wd 32)) l0 g ms,
  (∀ r h ms', g.Le h → ms ⊆ ms' → List.Forall₂ (fun (q : Req 1 × Wd 32 × Wd 32) y => ∀ x : Stmt, q.1.m = x.m → q.1.g = x.g →
    ∃ ac a, Apd A q.1.ty (lk hm q.1.k (vk q.2.1)) x y h ac a) l r → (e (l0 ++ r)).Sure B Φ m h ms') →
  (l.foldr (fun (q, z, tn) e l => press A.dev 0 hm z tn (vk z) L q fun y => e (l ++ [y])) e l0).Sure B Φ (20 * l.length + m) g ms
/-- V derives the items of the form, and they are made. y g is the reply for g < R. -/
def ItemsS : Prop := ∀ c (fl : Files Lib) s b n ys u h (y : ℕ → List Str), let T := (fl.at s).tb; FormOk T n ys → FormDone T n ys u h → s < 2 ∧ b < 2 ^ 16 →
  (∀ g < n, let x := (ys g).x; (x.step = s ∧ x.pid = c.pid ∧ x.K = T.K ∧ x.br = b) ∧ (g < x.R → ∃ ac a, Apd fl.x.ap fl.aty (u g).2.2.pc x (y g) h ac a)) →
  let st := stsOf ys u fun g => if g < (ys g).x.R then asOf (u g).2.2.pc (ys g).x (y g) else []
  ∃ (ac : ℕ → Str) (e : ℕ → AS), let it := fun g => (⟨(st g).cut, (u g).2.1, ac g⟩ : Item)
    (∀ g < n, MadeByStrings (fl.on s) (it g) (u g).2.2 (e g) ∧ (g < (ys g).x.R → y g = (e g).reply (apPlaces ((ac g).drop 1232)))) ∧ ∀ k, h.Le k →
    (∃ os w, octets k ((List.range n).map st) = some os ∧ os.mapM (itemsOf c fl k b) = some w ∧ w.length = (n + 7) / 8 ∧ w.flatMap (·.2) = (List.range n).map it) ∧
    (∃ ap, (((List.range n).map st).filter fun x => x.g < x.R).mapM (apx k fl.aty) = some ap) ∧
    ∀ g < n, (if g < (ys g).x.R then acOf k fl.aty (st g) else some []) = some (ac g)
end ByteValidator
