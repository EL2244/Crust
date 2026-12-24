import WalletProgram.GameLaws
/-! What the once property needs beyond LawC, LawP, LawL, LawN. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
def Alive (p : E.P) (l : Nat) : Prop := (E.till p = 0 ∨ l ≤ E.till p) ∧ E.lives p l = true
/-- the card test of LawP.fits -/
def CardOk (g : Cfg N) (k : E.K) (u : Nat) (d : E.Cd) : Prop := (∃ R, (L.fn g).fit R d = true ∧ k = (L.fn g).keysR R) ∨
  (∃ l, (L.fn g).keys1 l = some k ∧ ∀ e ∈ l, (L.fn g).cdAcct e = (L.fn g).cdAcct d → e = d) ∧ ∃ q s y, Drew U G u q s (.card d, y)
/-- built on distinct notes that the keys found on a true chain -/
def FndA (k : E.K) (p : E.P) : Prop := ∃ g c g' a ch x ins pl co, U.host g k ∧ U.ch c ∧ (L.fn g').build a k ch x ins pl co = some p ∧ (ins.map E.nid).Nodup ∧ ∀ n ∈ ins, ∃ z ∈ chOf L S g c, n ∈ E.scan k z.2
structure LawO (A : LawL U G) : Prop where
  /-- a mined plan carries its account's quorum, credited inputs or not -/
  node : ∀ {g k p c b t s x}, U.host g k → (∀ y ∈ S.ks k, Hon U G y) → U.plan k p → FndA L S U k p → U.ch c → U.blk c b t → N.ok c b t = some s → x ∈ N.txs b → N.txid x = L.up (E.txid p) →
    (mined (b :: c)).count (N.txid x) = 1 ∧ ∃ y ∈ S.ks k, ∃ J : List Nat, J.Nodup ∧ A.t y ≤ J.length ∧ ∀ j ∈ J, j < A.n y ∧ ∃ vk m, (vk, m) ∈ s ∧ A.At y j vk ∧ A.Msg y m (N.txid x)
  /-- the txid fixes inputs and end, under any keys -/
  same : ∀ {k k' p p'}, U.plan k p → U.plan k' p' → E.txid p = E.txid p' → (E.ins p).Perm (E.ins p') ∧ ∀ l, Alive p l → Alive p' l
  /-- the end on the pages of the host's own request is the plan's end, on the row where a plan of this txid was built -/
  till : ∀ {g k p a rd d u r s n y g0 a0 k0 ch x ins pl co p0 l i y' ln lg v x' g' a' ch' ins' pl' co'}, U.act i (.pay y' ln lg v) → Is L k i y' ln lg v.isSome x' → (L.fn g').build a' k ch' x' ins' pl' co' = some p → U.plan k p → CardOk L U G g k u d → (L.fn g).cdAcct d = E.acct p → Drew U G u (g.grp, .press r (E.req a k p rd d)) (.pay s n) y →
    U.plan k0 p0 → (L.fn g0).build a0 k0 ch x ins pl co = some p0 → E.txid p0 = E.txid p → N.row ch.length = N.row l → l ≤ s.till → Alive p l
  /-- a plan that spends notes dies with its row -/
  cross : ∀ {k i y lg v x g a ch ins pl co p g0 a0 k0 ch0 x0 ins0 pl0 co0 p0 l l'}, Is L k i y false lg v x → (L.fn g).build a k ch x ins pl co = some p → U.plan k p →
    U.plan k0 p0 → (L.fn g0).build a0 k0 ch0 x0 ins0 pl0 co0 = some p0 → E.txid p0 = E.txid p → N.row ch0.length = N.row l' → l' ≤ l → N.row l' ≠ N.row l → E.lives p l = false
  /-- inputs credited to the act's account: the plan is of that account -/
  acct : ∀ {g k i y ln lg v x p c}, U.host g k → (∀ y ∈ S.ks k, Hon U G y) → U.ch c → Born S g k c → Is L k i y ln lg v x → U.plan k p → FndA L S U k p → sub ((E.ins p).map L.up) ((ids S k 0 y.src c).map (·.1)) = true → E.acct p = E.src x
  /-- inputs held in the View are credited to the plan's account -/
  held : ∀ {g k i y ln lg v x p c}, U.host g k → (∀ y ∈ S.ks k, Hon U G y) → U.ch c → Born S g k c → Is L k i y ln lg v x → U.plan k p → FndA L S U k p → E.acct p = E.src x →
    (E.ins p).all (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).has = true → sub ((E.ins p).map L.up) ((ids S k 0 y.src c).map (·.1)) = true
  /-- dead in the View: not credited -/
  dead : ∀ {g k c a}, U.host g k → U.ch c → Born S g k c → ∀ e ∈ (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).box, e.dead ≠ 0 → L.up (E.nid e.x) ∉ (ids S k 0 a c).map (·.1)
  /-- a txid of the View is mined -/
  seen : ∀ {g k c t}, U.host g k → U.ch c → ∀ y ∈ keptOf L S g k c, t ∈ E.txids y.2 → L.up t ∈ mined c
end LedgerRules.ConsentProgram
