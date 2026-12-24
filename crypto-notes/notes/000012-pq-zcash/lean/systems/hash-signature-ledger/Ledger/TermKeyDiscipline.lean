import Ledger.KeyTable
import Ledger.LeakOffBadTerms
/-! The bound on the ledger's terms: the first game as a tree over terms, and the key discipline. -/
namespace PrunedLedger
open Hide KeyedHops Classical
/-- the key of a call -/
def keyOf : T → Option T | .h t a => if hasKey t then a[keyPos t]? else none | _ => none
def coKind (a : List T) : Nat := match a.getLast? with
  | some (.w n) => if n % 8 = 6 then 7 else if n % 8 = 2 then 10 else if n % 8 = 3 ∨ n = 23 then 11 else 0
  | _ => 0
/-- the order of a term as a key: 1 to 12 for the kinds of key; 13 for z; else 0 -/
def kindT : T → Nat
  | .atom i => if i % 2 = 0 then 1 else 13
  | .h .key [_, .w 4] => 2 | .h .key [_, .w 3] => 3 | .h .key [_, .w 2, _] => 4 | .h .nk _ => 5 | .h .mk _ => 6
  | .h .co a => coKind a | .h .rng _ => 8 | .h .rk _ => 9 | .h .own (.h .. :: _) => 12 | _ => 0
/-- x is a call under a key of kind 1 ≤ · < j -/
def Under (j : Nat) (x : T) : Prop := ∃ k ∈ keyOf x, 1 ≤ kindT k ∧ kindT k < j
inductive Sub : T → T → Prop | refl (x) : Sub x x | arg {y x t a} : x ∈ a → Sub y x → Sub y (.h t a)
/-- At the turn of kind j, x uses terms of kind j only as keys, and only those in ok. -/
inductive Clear (j : Nat) (ok : T → Prop) : T → Prop
  | w (n) : Clear j ok (.w n)
  | atom {i} : kindT (.atom i) ≠ j → Clear j ok (.atom i)
  | done {x} : kindT x ≠ j → Under j x → Clear j ok x
  | args {t a} : kindT (.h t a) ≠ j → (∀ x ∈ a, Clear j ok x) → Clear j ok (.h t a)
  | key {t a k} : kindT (.h t a) ≠ j → keyOf (.h t a) = some k → kindT k = j → ok k →
      (∀ x ∈ a.eraseIdx (keyPos t), Clear j ok x) → Clear j ok (.h t a)
/-- the tags of each kind of key -/
def tagsOf (j : Nat) : List Tag :=
  [[], [.key], [.key], [.co], [.nk, .mk], [.pk], [.nf], [.rng], [.rk], [.cell], [.pad], [.own], [.cm]].getD j []
def Tagged (x : T) : Prop := ∀ t a k, Sub (.h t a) x → keyOf (.h t a) = some k → kindT k ≠ 0 → t ∈ tagsOf (kindT k)
/-- V: terms drawn; W: terms tested; C: pairs found unequal -/
structure Good (V W : List T) (C : List (T × T)) : Prop where
  /-- a key is a seed or an output of an earlier key; the extra points are free -/
  order : ∀ x t a, x ∈ V ++ W → Sub (.h t a) x → (kindT (.h t a) ≠ 0 → Under (kindT (.h t a)) (.h t a)) ∧
    ∀ k ∈ keyOf (.h t a), (t, a.eraseIdx (keyPos t)) ≠ ((vacant (kindT k)).1, [])
  /-- other uses reach only functions already replaced; a drawn key (rcm) is never called -/
  clear : ∀ x j, x ∈ V ++ W → 1 ≤ j → j ≤ 12 → kindT x = j ∨ Clear j (· ∉ V) x
  shown : ∀ x ∈ V, x ∈ W → kindT x = 0
  /-- two calls under one key differ in a number or in a compared argument -/
  apart : ∀ x x' t a a' k, x ∈ V ++ W → x' ∈ V ++ W → Sub (.h t a) x → Sub (.h t a') x' →
    keyOf (.h t a) = some k → keyOf (.h t a') = some k → 1 ≤ kindT k → kindT k ≤ 12 → a = a' ∨
    a.length ≠ a'.length ∨ ∃ (i : Nat) (u u' : T), (a.eraseIdx (keyPos t))[i]? = some u ∧
      (a'.eraseIdx (keyPos t))[i]? = some u' ∧ ((∃ m m', u = .w m ∧ u' = .w m' ∧ m ≠ m') ∨
        kindT u ≠ kindT k ∧ kindT u' ≠ kindT k ∧ ((u, u') ∈ C ∨ (u', u) ∈ C))
  tags : ∀ x ∈ V ++ W, Tagged x
inductive T1 | ret (b : Bool) | val (x : T) (seen : Finset Nat) (k : Nat → T1) | neq (x y : T) (k : T1)
  | pre (p : K Tag Nat) | stop
/-- uniform in the last game -/
def Unif (x : T) : Prop := (∃ i, x = .atom i) ∨ Under 13 x
def T1.Disc : T1 → List T → List T → List (T × T) → Prop
  | .val x s k, V, W, C => Unif x ∧ x ∉ V ∧ Good (x :: V) W C ∧ ∀ v ∉ s, (k v).Disc (x :: V) W C
  | .neq x y k, V, W, C => (Unif x ∧ x ∉ V ∧ x ≠ y ∧ (y.IsW ∨ Unif y)) ∧ Good V (x :: y :: W) C ∧
      k.Disc V (x :: y :: W) ((x, y) :: C)
  | _, _, _, _ => True

/-! The first game: Leak steers (ev1, settle1 are Leak's evaluation for the fixed H) -/
variable (H : Hash Nat)
def look1 (σ : St Tag) (p : K Tag Nat) (k : Nat → St Tag → T1) : T1 :=
  if σ.prog p = none ∧ ans H σ p ∈ σ.drawn then .pre p else k (ans H σ p) (σ.got p (ans H σ p))
def node1 (c : K Tag Ref) (σ : St Tag) (k : Ref → St Tag → T1) : T1 :=
  let σ := σ.see (c.args.filterMap Ref.word)
  match c.plain with
  | some p => look1 H σ p fun v σ => k (.w v) σ
  | none => match σ.tab.lookup c with
    | some r => k r σ
    | none => k (.s σ.next) { σ with tab := (c, .s σ.next) :: σ.tab, sec := σ.next :: σ.sec, next := σ.next + 1 }
mutual
def ev1 : T → St Tag → (Ref → St Tag → T1) → T1
  | .w n, σ, k => k (.w n) σ
  | .atom i, σ, k => node1 H (.atom i) σ k
  | .h t a, σ, k => evs1 a σ fun rs σ => node1 H (.call t rs) σ k
def evs1 : List T → St Tag → (List Ref → St Tag → T1) → T1
  | [], σ, k => k [] σ
  | x :: a, σ, k => ev1 x σ fun r σ => evs1 a σ fun rs σ => k (r :: rs) σ
end
/-- unshown nodes open; stop if a handle opens or two nodes become one -/
def settle1 : Nat → St Tag → (St Tag → T1) → T1
  | 0, σ, k => if (σ.tab.map (·.1)).Nodup then k σ else .stop
  | n + 1, σ, k => match pick σ.tab with
    | none => if (σ.tab.map (·.1)).Nodup then k σ else .stop
    | some (_, .w _, _) => .stop
    | some (p, .s i, l) => if σ.prog p ≠ none then .stop else
        settle1 n ({ σ with tab := l, pts := insert p σ.pts }.put i (ans H σ p)) k
noncomputable section
def sw (L : List (T × Nat)) (x : T) : T := match L.find? (·.1 = x) with | some e => .w e.2 | none => x
/-- mk is looked up by term: a shown rcm and its ψ enter as words -/
def can (L : List (T × Nat)) : T → T
  | .h .nf [.h .mk [nk, ak, r, p], f] =>
    if (sw L r).IsW then .h .nf [.h .mk [nk, ak, sw L r, sw L p], f] else .h .nf [.h .mk [nk, ak, r, p], f]
  | x => x
/-- the argument that is watched for ties: z of a coin, rcm of a nullifier -/
def watch : T → Option T
  | .h .co (_ :: z :: _) => some z | .h .nf (.h .mk [_, _, r, _] :: _) => some r | _ => none
def cmp1 (u u' : T) (k : T1) : T1 := if ¬ u.IsW then .neq u u' k else if ¬ u'.IsW then .neq u' u k else k
/-- a new watched argument is compared with all earlier ones, D -/
def ties1 (x : T) (D : List T) (k : List T → T1) : T1 := match watch x with
  | some u => if u ∈ D then k D else D.foldr (cmp1 u) (k (u :: D))
  | none => k D
def rep (L : List (T × Nat)) (x : T) : Ref → T | .w v => .w v | .s _ => can L x
def gameOne : Play Tag → St Tag → List (T × Nat) → List T → T1
  | .ret b, _, _, _ => .ret b
  | .ask t a k, σ, L, D => look1 H (σ.see a) (.call t a) fun v σ => gameOne (k v) σ L D
  | .shw x k, σ, L, D | .dec x k, σ, L, D => ev1 H x σ fun r σ => match r with
    | .w v => gameOne (k v) σ L D
    | .s i => ties1 (can L x) D fun D => .val (can L x) σ.seen fun v => settle1 H σ.tab.length
        ({ σ with drawn := v :: σ.drawn }.put i v) fun σ => gameOne (k v) σ ((x, v) :: L) D
  | .test x y k, σ, L, D => ev1 H x σ fun r σ => ev1 H y σ fun r' σ =>
      let σ := σ.see ([r, r'].filterMap Ref.word)
      if r = r' then gameOne (k (r = r')) σ L D else
      ties1 (rep L x r) D fun D => ties1 (rep L y r') D fun D =>
        cmp1 (rep L x r) (rep L y r') (gameOne (k (r = r')) σ L D)

/-! Names: kind, and place among the terms of that kind in the list X of terms met -/
mutual
def subs : T → List T | .w _ => [] | .atom i => [.atom i] | .h t a => .h t a :: subss a
def subss : List T → List T | [] => [] | x :: a => subs x ++ subss a
end
variable (Z : Nat)
def nmT (X : List T) : T → Nm Z
  | .atom i => (tbl Z).atom i | x => (.ofNat _ (kindT x), .ofNat _ ((X.filter (kindT · = kindT x)).idxOf x))
mutual
def ann (X : List T) : T → KT Tag (Nm Z)
  | .w n => .w n | .atom i => .atom (nmT Z X (.atom i))
  | .h t a => match hasKey t, (anns X a)[keyPos t]? with
    | true, some k => .k (nmT Z X (.h t a)) t k ((anns X a).eraseIdx (keyPos t))
    | _, _ => .h t (anns X a)
def anns (X : List T) : List T → List (KT Tag (Nm Z)) | [] => [] | x :: a => ann X x :: anns X a
end
def meet (X l : List T) : List T := X ++ (l.filter (· ∉ X)).dedup
/-- Z must bound the terms met and the atoms; else stop -/
def Fits (X : List T) : Prop := X.length ≤ Z ∧ ∀ i, .atom i ∈ X → i / 2 ≤ Z
def T1.named : T1 → List T → G1 Tag (Nm Z)
  | .ret b, _ => .ret b | .pre p, _ => .pre p | .stop, _ => .stop
  | .val x s k, X => let X := meet X (subs x)
      if Fits Z X then .val (ann Z X x) s fun v => (k v).named X else .stop
  | .neq x y k, X => let X := meet X (subss [x, y])
      if Fits Z X then .neq (ann Z X x) (ann Z X y) (k.named X) else .stop
end
/-- counters: Z draws, n words to miss and comparisons, Q comparisons with the node K -/
def _root_.KeyedHops.G1.Count {ν} [DecidableEq ν] (K : ν) : G1 Tag ν → Nat → Nat → Nat → Prop
  | .val _ s k, Q, Z, n => 0 < Z ∧ s.card ≤ n ∧ ∀ v ∉ s, (k v).Count K Q (Z - 1) (n - s.card)
  | .neq x y k, Q, Z, n => 0 < n ∧ if x.name = some K ∨ y.name = some K then 0 < Q ∧ k.Count K (Q - 1) Z (n - 1)
      else k.Count K Q Z (n - 1)
  | _, _, _, _ => True
end PrunedLedger
