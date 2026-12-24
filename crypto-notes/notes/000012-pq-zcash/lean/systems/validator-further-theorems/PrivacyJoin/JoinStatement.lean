import Hiding.HidingStatement
import PrivacyJoin.CoreHeaders
/-! The three parts of the join with the privacy game, on V's own code and total logs. Read with it: Core, coreOf, LS.step; slots, filed;
path, gap, Core.st, stateOf, tipOf, Roomy; body. Tested, not proved: Roomy (V runs none), ok, room; an owed that refuses all
meets the claim. Not covered: that a passed plan meets the clauses other than paths and reads; changes in other columns, later leaves or order;
depth of trees, time. -/
namespace ByteValidator
variable (B : Prover theZ.Files) (c : Cfg) (fl : theZ.Files) (r : Coin) (g : Log) (bs : List Str) (ch : Chain)
def L1 : Prop := ∀ κ, Fmt c κ → let S := stm c fl g bs κ; ∀ x ∈ S, x.l ≤ ch.len → (∃ z ∈ (Raws.of fl).load.net.steps.getD x.br [], x.e ≤ z.1) →
  (callQ 1 "nx" x.pre none (.done <| ·.out 32 0)).run g = x.nx ∧ (∀ J : List Grp, J.map ({·.x with as := []}) = (S.drop (x.g / 8 * 8)).take 8 → B.ok fl [x.br, x.step, x.K] →
    (∀ y ∈ J, y.po < 2 ^ 14464 ∧ (x.p ≠ 1 → y.po / 2 ^ 1024 % 2 ^ 1024 = 0) ∧ Tie (fun _ => True) y.x (portsOf y.po)) → Formed B c fl J) ∧
  (∀ t < x.l, ∀ i, ∀ y ∈ (ch.born c t)[i]?, climb 23 (ch.path c x.l (t * 2 ^ 15 + i)) (wd y (c.era t)) 40 = x.rt) ∧
  (∀ f < x.e, ∀ y, name y ∉ ch.file c f → let a := ch.gap c f (name y); (∀ t < 4, (a.k t).length = 32) ∧ a.t < 3 ∧
    (a.x < 342 ∧ a.x < ntops (x.recs.getD f [])) ∧ (val (a.k a.t) < val (name y) ∧ val (name y) < val (a.k (a.t + 1))) ∧
    (∀ t < 19, (a.p t).2.length = 64) ∧ climb 25 a.p (H (frame 24 0 a.leaf)) 19 = topAt (x.recs.getD f []) a.x) ∧
  ∀ h po w s z ρ e α (t n : ℕ → ℕ), RelFull c h {x with rt := ρ, recs := e} po w s z → (∀ j < 2, let i := w.ins j; i.real → (t j < x.l ∧ i.b = c.era (t j) ∧
    i.o.cm c ∈ (ch.born c (t j))[n j]?) ∧ ∀ f < x.e, i.b ≤ f → i.o.nf c f ∉ ch.file c f) → RelFull c h {x with as := α} po w s
    {z with path := fun j => ch.path c x.l (t j * 2 ^ 15 + n j), rd := fun j f => ch.gap c f ((w.ins j).o.nf c f)}
def L2 : Prop := ∀ z, ∀ u ∈ cols z, let ow := fun b z => B.owed b c fl r g (bs ++ [z]) ≠ none
  (theZ.run c fl r g (bs ++ [z]) ≠ none ∨ ow true z → z = redo c fl g bs u ∧ ∃ x ∈ ch.add c z, x.Fresh c) ∧
  ∀ u' : List Str, u'.map List.length = u.map List.length → (∀ j ∉ [3, 4, 8], u'[j]? = u[j]?) →
  ∀ z', cols z' = u' → z'.take 4 = z.take 4 → ∀ x ∈ ch.add c z, ∃ x' ∈ ch.add c z',
    let new := x'.forms.drop ch.forms.length; let bl := List.map (zero ∘ List.length); let sh := fun f : Form => {f with cms := bl f.cms, nf := bl f.nf}
    (x'.mints = x.mints ∧ x'.forms.map sh = x.forms.map sh ∧ new.flatMap (·.cms.flatten) <+: u'[3]! ∧ new.flatMap (·.nf.flatten) <+: u'[4]!) ∧
    (x'.forms.map (·.cms.tail) = x.forms.map (·.cms.tail) → x'.txs = x'.forms.zip (x.txs.map (·.2)) ∧ x'.moves = x.moves ∧
      ∀ b, ow b z → (b → z' = redo c fl g bs u' ∧ x'.Fresh c) → ow b z')
def L3 : Prop := ∀ b z, ∀ o ∈ B.owed b c fl r g (bs ++ [z]), ∃ u ∈ cols z, ∃ x ∈ ch.add c z, let κ := (x.txs.drop ch.txs.length).map fun y => y.1.core y.2
  (∀ k ∈ κ, Fmt c k) ∧ o.1.length = 32 ∧ o = (((Raws.of fl).load.kit (c.no (c.br ch.len).bd)).aty, stubbed (κ.map (stm c fl g bs)) u[8]!)
def Joins : Prop := (∀ c fl r Φ bs, ∀ ch ∈ parse c bs, let g := some ∘ Φ; theZ.run c fl r g bs ≠ none → Roomy c (Raws.of fl).load →
    L1 B c fl g bs ch ∧ L2 B c fl r g bs ch ∧ L3 B c fl r g bs ch) ∧ ∀ c fl r bs, (∀ g κ κ', Fmt c κ → Fmt c κ' → ∀ x ∈ stm c fl g bs κ, κ' <+: x.pre ↔ κ' = κ) ∧
    (∀ g f s, Form.In c f s → Fmt c (f.core s) ∧ (∀ x ∈ stm c fl g bs (f.core s), x.m = s.m) ∧ ∃ ll, coreOf c (f.core s ++ zero 96) =
      ⟨f.n, s.R, f.l, f.ex, f.fee, f.vbal, s.net.drop 32, s.tp, zero 64, zero 32, f.as, f.cms, ll, f.nf⟩) ∧
    (∀ g, B.lax c fl r g bs ≠ none → ∀ ch ∈ parse c bs, ∀ z ∈ ch.txs, Fmt c (z.1.core z.2)) ∧
    (∀ b, ∃ t : Q _, ∀ g, B.owed b c fl r g bs = (t.run g).join) ∧ (∀ z s, ∃ z', B.wrap (bs ++ [z]) s = bs ++ [z']) ∧
    (∀ κ u, (∃ t : Q _, ∀ Φ, let g := some ∘ Φ; t.run g = some (stm c fl g bs κ, redo c fl g bs u)) ∧ ∀ g u', (redo c fl g bs u).take 4 = (redo c fl g bs u').take 4 ∧
      (u.length = 12 → (∀ x ∈ u, x.length < 2 ^ 28) → cols (redo c fl g bs u) = u)) ∧
    (∀ J, ∃ s, ∀ j, (B.pack fl J bs j).Only (Role "q") (·.1 = s)) ∧ (∀ x s, (B.check fl x s).Only (Role "q") (· = true → x.stub.length = 420)) ∧
    (∀ t m i s w, (B.wire fl t m i s bs).Only (Role "q a") (·.1.length = 180) ∧ (B.chap fl t m i s w).Only (Role "q a") (· = true → w.1.length = 180)) ∧
    ∀ o, (B.close c fl o).Only (fun p => Role "q" p ∨ Role "q a" p ∨ 32 ≤ p[0]!) fun _ => True
end ByteValidator
