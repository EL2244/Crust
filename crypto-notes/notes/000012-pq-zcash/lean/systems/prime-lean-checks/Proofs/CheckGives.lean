import Proofs.PressGives
import LedgerSpec.DeviceScreen
/-! What check gives. -/
set_option linter.deprecated false
namespace PrimeDesign.ScreenSeen
variable {Q : Kem} {c : Cfg} {E : Env} {C : Ev → Prop}
structure Ck (Q : Kem) (c : Cfg) (E : Env) (C : Ev → Prop) (a : Ask) (z : Shown × Screen) (y : Seed × Acct) (ks : List (Nat × Str)) (n : Nat)
    (cs : List (List W)) (u : List W) (es : List (List W × W)) (key : W) : Prop where
  load : Ok E C (load a.d) y
  tks : All2 (fun j k => Ok E C (tkey a.d y.2 j) k) a.js ks
  press : Ok E C (press { y.1 with tks := ks } true ⟨y.2, a.items, a.ins⟩ a.x []) z.1
  last : z.1.last c = some n
  cms : All2 (fun (i : Item) w => ∃ cm, Ok E C i.o.cm cm ∧ [1, cm] = w) (a.items.filter (·.role = .spend)) cs
  coin : (cs ++ a.ins.map ([0, ·]))[a.coin]? = some u
  hes : All2 (fun (v : Payee) e => Ok E C (v.entry Q ((pack a.x.memo).getD 1 0)) e) a.l es
  built : a.x.on → Ok E C (built Q ⟨y.2, a.items, a.ins⟩ a.x a.l) ()
  own : ∀ i ∈ a.own, a.d.copy.isNone ∧ ∃ o, a.x.outs[i]? = some o ∧ Ok E C (back a.d y.2 a.x) o.1
  order : z.1.words = a.x.links.tail ++ a.x.links.take 1 ∧ a.x.rks.Pairwise (· < ·)
  range : ∀ i ∈ a.items, (i.role = .fee → i.own ≠ none) ∧ (i.role = .spend ∨ i.own.all (2 ^ 128 ≤ ·.toNat))
  perm : ((a.items.filter fun y => y.role = .out ∧ y.own = none).map (·.o.at 0)).Perm ((a.l.zip es).map fun v => ⟨v.1.pk, v.1.v, 0, v.2.2⟩)
  avk : Ok E C y.2.avk z.2.avk
  tx : Ok E C a.x.txid z.2.tx
  paid : All2 (fun (v : Payee) w => ∃ fp, Ok E C (F 0 15 [v.j, v.pk, v.ek]) fp ∧ (fp, v.v, v.text) = w) a.l z.2.paid
  hkey : Ok E C (if a.d.copy.isNone then F a.d.sd 24 else pure 0) key
  name : Ok E C (F key 16 u) z.2.name
  index : z.2.index = a.d.index
  msg : z.2.M = (z.1.signed.headD (0, [], 0)).2.2
  clear : z.2.clear = a.x.outs ∧ z.2.own = a.own
  away : z.2.away = (((a.items.filter (·.role = .fee)).map (·.fm)).sum : Nat) + Group.rest ⟨y.2, a.items, a.ins⟩ a.x + amts a.x.ins - amts (a.x.pick a.ins)
  till : z.2.last = if a.x.exp = 0 then n else min a.x.exp n
theorem check_open {a : Ask} {z} (h1 : Ok E C (check Q c a) z) : ∃ y ks n cs u es key, Ck Q c E C a z y ks n cs u es key := by
  simp only [check, ok_bind, ok_pure, ok_need, ok_get, ok_mapM] at h1
  obtain ⟨y, a1, ks, a2, p, a3, n, a4, cs, a6, u, a7, es, a9, _, a11, us, a12, _, ⟨b1, b2, b4, b5⟩, avk, a13, tx, a14, pd, a15, h1⟩ := h1
  have : ∃ key, Ok E C (if a.d.copy.isNone then F a.d.sd 24 else pure 0) key ∧ ∃ nm, Ok E C (F key 16 u) nm ∧
      (p, Screen.mk a.d.index avk tx (p.signed.headD (0, [], 0)).2.2 pd a.x.outs a.own
        ((((a.items.filter (·.role = .fee)).map (·.fm)).sum : Nat) + Group.rest ⟨y.2, a.items, a.ins⟩ a.x + amts a.x.ins - amts (a.x.pick a.ins))
        (if a.x.exp = 0 then n else min a.x.exp n) nm) = z := by
    split at h1 <;> simp only [*, ite_true, ite_false, ok_bind, ok_pure, Bool.false_eq_true] at h1 ⊢ <;> exact h1
  obtain ⟨key, a16, nm, a17, rfl⟩ := this
  refine ⟨y, ks, n, cs, u, es, key, a1, a2, a3, a4, a6, a7, a9, fun on => by rwa [if_pos on] at a11, fun i hi => ?_, ⟨b1, b2⟩, b4, b5, a13, a14, a15, a16, a17,
    rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, ⟨o, d1, w, d2, d3, d4⟩, _⟩ := a12.left i (Option.mem_toList.mpr hi); exact ⟨d3, o, d1, d4 ▸ d2⟩
theorem press_flds {s wh G x p} (h1 : Ok E C (press s wh G x []) p) : p.seed = s ∧ p.whole = wh ∧ p.grp = G ∧ p.eff = x ∧ p.seen = [] ∧ p.far = [] := by
  simp only [press, ok_bind, ok_pure] at h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem press_links {s wh G x p} (h1 : Ok E C (press s wh G x []) p) : All2 (fun y w => Ok E C (G.link y) w) G.items p.words := by
  simp only [press, ok_bind, ok_pure] at h1
  obtain ⟨_, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
  exact ok_mapM.mp h
end PrimeDesign.ScreenSeen
