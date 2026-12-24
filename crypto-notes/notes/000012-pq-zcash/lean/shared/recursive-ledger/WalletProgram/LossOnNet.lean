import WalletProgram.NodeLaw
import WalletProgram.LossGame
import PaymentPages.PageLaw
/-! LOSS on the net, for any program: the node's law (proved), the pages' law, the device's half. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.Safe
variable {S : Setup} {P : Prog (net S)}
/-- LawL without node and page, in the words of the net's message definitions -/
structure DevL (a : Cs) (E : Env (net S)) (U : Univ P) where
  (quo : Key → Quo W4) (Own : Nat → Key → Nat → Prop)
  ok : ∀ {k}, Hon U E k → KeyOk S a k (quo k)
  avk : ∀ {k k'}, Hon U E k → Hon U E k' → k.au = k'.au → k = k'
  one : ∀ {p sd i}, E.seeds[p]? = some sd → i < S.T.cap → (OnceLinks.one S sd i).t = 1 ∧ (quo (OnceLinks.one S sd i)).ks.length = 1 ∧ Own p (OnceLinks.one S sd i) 0
  many : ∀ {p q l x t' n' y}, Drew U E p q (.enrol l x t' n') y → ∃ R, P.ros q = some R ∧ (OnceLinks.many S R).au = x ∧ (OnceLinks.many S R).t = t' ∧ (quo (OnceLinks.many S R)).ks.length = n' ∧ ∃ j, Own p (OnceLinks.many S R) j
  own : ∀ {p p' k j}, Hon U E k → Own p k j → j < (quo k).ks.length ∧ (Own p' k j → p = p') ∧ ∀ vk, At (quo k) k j vk → ∃ sd ∈ E.seeds, mine S sd (E.grps.map (·.label)) vk = true
  sig : ∀ {p p' q s y k j vk m x}, Drew U E p q s y → (vk, m) ∈ y.2 → Hon U E k → Own p' k j → At (quo k) k j vk → Msg S a k m x → Own p k j ∧ P.about q = x ∧ ∃ z r, s = .pay z r ∧ z.src = k.au
  lab1 : ∀ {p q s y x i sd}, Drew U E p q s y → s.acct = some (x, true, (net S).nm i) → i < S.T.cap → E.seeds[p]? = some sd → x = (OnceLinks.one S sd i).au
  labN : ∀ {p q s y x l}, Drew U E p q s y → s.acct = some (x, false, l) → x = l
/-- a discharge whose law names the clean list -/
def GivesA (f : Env (net S) → Lst P → Cs) (Law : Cs → Env (net S) → Univ P → Prop) : Prop :=
  (∀ G Y, (f G Y).Wf S) ∧ ∀ G ms a, G.wf → (f G (.of G ms)).Sub a → Good S a → Law a G (.of G ms)
def hons (E : Env (net S)) (Y : Lst P) : List Key := E.seeds.flatMap (fun s => (range S.T.cap).map (one S s)) ++ (Y.rq.filterMap (P.ros ·.2)).map (net S).many
theorem hon_mem {E Y k} {U : Univ P} (i : U.In Y) : Hon U E k → k ∈ hons E Y
  | .one u v => mem_append_left _ (mem_flatMap.2 ⟨_, u, mem_map_of_mem (mem_range.2 v)⟩) | .many u _ v => mem_append_right _ (mem_map_of_mem (mem_filterMap.2 ⟨_, i.rq u.1.1, v⟩))
def DevL.lawL {F sp a G Y} {U : Univ P} (D : DevL a G U) (ti : Tie S F sp) (lo : LaneOk S) (i : U.In Y) (s : (nodeCs S F sp (hons G Y) Y.blk).Sub a) (g : Good S a) (p : PageLaw G U) : LawL U G :=
  ⟨(·.t), fun k => (D.quo k).ks.length, fun k => At (D.quo k) k, D.Own, Msg S a, D.avk, D.one, D.many, D.own, D.sig, D.lab1, D.labN, fun u v o h => node_law ti lo g i s (hon_mem i h) (D.ok h) u v o, p⟩
theorem lawL_gives {F sp fd fp} (ti : Tie S F sp) (lo : LaneOk S) (d : GivesA (P := P) fd fun a G U => Nonempty (DevL a G U)) (p : Gives fp PageLaw) :
    Gives (fun G Y => .join [nodeCs S F sp (hons G Y) Y.blk, fd G Y, fp G Y]) fun G U => Nonempty (LawL U G) :=
  ⟨fun G Y => .join (by simp [node_wf ti, d.1, p.1]), fun G ms a w s g => let ⟨D⟩ := d.2 G ms a w (s.of_join (by simp)) g; have i := of_in G ms
    ⟨⟨(·.t), fun k => (D.quo k).ks.length, fun k => At (D.quo k) k, D.Own, Msg S a, D.avk, D.one, D.many, D.own, D.sig, D.lab1, D.labN,
      fun u v o h => node_law ti lo g i (s.of_join (.head _)) (hon_mem i h) (D.ok h) u v o, p.2 G ms a w (s.of_join (by simp)) g⟩⟩⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.lawL_gives
