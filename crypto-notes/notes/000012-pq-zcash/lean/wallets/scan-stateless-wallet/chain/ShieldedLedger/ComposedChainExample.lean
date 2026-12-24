import ShieldedLedger.ComposedChain
import ShieldedLedger.SanityChains
/-! One chain through the composed model: mint, spend, update item with payout, pruning, spends under raw and node paths. -/
namespace ShieldedLedgerModel.SanityChains
open ShieldedLedgerModel Tm
def dgN : Dig := fun x i => match x with
  | H .nf (_ ∥ a k ∥ _) => Fin.ofNat 8 (k / 8 ^ i)
  | _ => 0
/-- parameters g, G, K; one shard and small items so that pruning happens -/
def PQ : Params := { dig := dgN, c := 0, fin := 0, finMid := 0, big := 2, small := 2 }
theorem PQ_ok : PQ.ok ∧ PQ.g = 8 ∧ 64 ≤ PQ.G := by simp [Params.ok, PQ]
abbrev QScript := List (Led → QEvt)
def qplay (P : Params) (E : Env) : Led × QS → QScript → Option (Led × QS)
  | s, [] => some s
  | s, f :: l => (qrun P E s [f s.1]).bind fun s' => qplay P E s' l
theorem qplay_steps {P E} : ∀ (l : QScript) {s0 s s'}, QSteps P E s0 s → qplay P E s l = some s' → QSteps P E s0 s'
  | [], _, _, _, h, hr => by cases hr; exact h
  | _ :: l, _, _, _, h, hr => by
    obtain ⟨_, h1, h2⟩ := Option.bind_eq_some_iff.1 hr
    exact qplay_steps l (qrun_steps _ h h1) h2
def lift (sc : Script) : QScript := sc.map fun f s => { e := f {} s }
def n0 := v1.nf 7
def n1 := (dummy V 1).nf 7
def rt2 := leafOf [n0, n1]
def it2 : Item := ⟨[], 2, rt2, [n0, n1], [(⟨[], z, z, z⟩, 0), (⟨[], n0, z, z⟩, 0)]⟩
def evZ (h : Nat) : Ev := ⟨h, Zr, .isZ⟩
def evR (h : Nat) : Ev := ⟨h, rt2, .raw ⟨[], n0, n1, z⟩⟩
def evN (h : Nat) : Ev := ⟨h, rt2, .node rt2 ⟨[], n0, n1, z⟩⟩
def qtx (p : Plan) (h : Nat) (evs : List Ev) : Led → QEvt := fun s => { e := p.at h {} s, evs }
/-- p1 in block 11, with the item (burn 8 lowered by 4), then k + 1 empty blocks -/
def pre (k : Nat) : QScript := lift funding ++ [qtx p1 0 [evZ 0, evZ 0]] ++
  [fun s => { e := close [] 8 4 {} s, its := [it2] }] ++ lift (wait (k + 1))
def sL (h : Nat) := sc 0 1 (h + 64) 16
def pw (h : Nat) : Plan := { acts := [ac w1 600 W (sL h) true (some (a 16, 0)), ac (dummy W 5) 0 W (sL h) false none] }
/-- V signs a second spend of v1 -/
def pv (h : Nat) : Plan := { acts := [ac v1 1000 V (sL h) true (some (a 11, 0)), ac (dummy V 6) 0 W (sL h) false none] }
def lq : Log := l1 ++ [64, 8].flatMap fun h => [(a 16, (pw h).msg (sL h)), (a 11, (pv h).msg (sL h))]
def go (P : Params) (sc : QScript) := qplay P (env lq) ({}, QS.init) sc

theorem c_ok : (go PQ (pre 62 ++ [qtx (pw 64) 64 [evR 64, evN 64]])).any (fun s => sound s.1 && spent w1 s.1 &&
    (s.2.sh []).base == 2 && (s.2.sh []).win.length == 2 && s.1.filed.length == 4 && s.1.burnt == 4) = true := by decide +kernel
theorem c_refuse : [pre 62 ++ [qtx (pv 64) 64 [evR 64, evR 64]], pre 62 ++ [qtx (pv 64) 64 [evZ 64, evR 64]],
    pre 62 ++ [qtx (pv 64) 64 [evZ 8, evR 64]], pre 59 ++ [qtx (pv 8) 8 [evZ 8, evZ 8]]].all
    (fun sc => (go PQ sc).isNone) = true := by decide +kernel
/-- control for the last case: an honest spend at the oldest anchor passes -/
theorem c_oldest : (go PQ (pre 59 ++ [qtx (pw 8) 8 [evZ 8, evZ 8]])).isSome = true := by decide +kernel
/-- window cut one block early (K = 63): inflation in the composed model -/
theorem c_neg_K : (go { PQ with K := 63 } (pre 59 ++ [qtx (pv 8) 8 [evZ 8, evZ 8]])).any
    (fun s => decide (s.1.pool < owed s.1)) = true := by decide +kernel
theorem c_neg_cl : (go { PQ with rCl := false } (pre 62 ++ [qtx (pv 64) 64 [⟨64, rt2, .node z ⟨[], z, z, z⟩⟩, evR 64]])).any
    (fun s => decide (s.1.pool < owed s.1)) = true := by decide +kernel

/-- the hypotheses of Acct are satisfiable: the 3-of-5 account with one leaked key -/
def accQ : Acct (env l2) where
  alg := 7
  t := 3
  keys := kQ
  fill i := a (200 + i)
  leaked := [a 1]
  log k m := (k, m) ∈ l2
  nodup := by decide
  euf k hk hl m h := by
    simp only [env, Bool.or_eq_true, decide_eq_true_eq] at h
    refine h.resolve_left ?_
    clear h; revert hl; revert k; decide
theorem accQ_ok : accQ.owns 7 q1 ∧ accQ.leaked.length < accQ.t := ⟨⟨rfl, rfl, rfl⟩, by decide⟩
/-- a repeated key in kr (the requirement "strictly increasing" dropped): one key is a 2-quorum -/
theorem neg_dup_key (m : Tm) : Quorum E0 7 2 (honestKr [a 1, a 1, a 12] a) m :=
  ⟨[(0, a 1), (1, a 1)], rfl, by decide, by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact ⟨by decide +kernel, rfl⟩⟩
/-- a txid seen at anchor 0 is not dead after 1,216 blocks if its signer approves a second scope on the same sh:
    the relation accepts the same effecting data at h = 2,000 -/
def pz (h : Nat) : Plan := { xin := 16, acts := [ac (dummy A 1) 16 A (sL h) true (some (a 2, 0)), ac (dummy A 2) 0 W (sL h) false none] }
def tz (h : Nat) : Tx := (pz h).tx h ((pz h).acts.map fun x => { x with msg := (pz h).msg x.sc })
theorem revive : (tz 0).txid E0 = (tz 2000).txid E0 ∧
    ∀ h ∈ [0, 2000], CellsOK {} E0 ((tz h).P E0 (z, 8)) 1 0 (tz h).cells := by decide +kernel
end ShieldedLedgerModel.SanityChains
