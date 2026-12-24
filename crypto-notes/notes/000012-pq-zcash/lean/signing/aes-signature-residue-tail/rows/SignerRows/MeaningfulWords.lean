import LedgerRules.GateRelation
import LedgerRules.SignatureRowOps
import Mathlib.Data.List.GetD
/-! Words with their meaning. A word V is a circuit term t, a plain value d (a function of the variables) and the proof that they agree, for ANY compression function c.
    t is private: a text built on these definitions cannot look at it. To read a text, read the values after 'as' and the statements after 'chk'; the rest is how rows are saved. -/
set_option linter.unusedSimpArgs false
namespace VerifierRows
open TowerField CompiledCircuits List RowChecker
open CompiledCircuits.SignatureRow (eadd emul esq esq_lin)
export Leaf (n64)
class Hc where c : Cf
abbrev A := Nat → K
abbrev L := K × K
variable [Hc]
def env (σ : A) : Env := ⟨σ, Hc.c, fun _ _ => []⟩
structure V where
  private mk ::
  private t : Tm
  d : A → K
  private h : ∀ σ, t.v (env σ) = d σ
abbrev E := V × V
def E.d (e : E) (σ : A) : L := (e.1.d σ, e.2.d σ)
def ds (l : List V) (σ : A) : List K := l.map (·.d σ)
private def V.as (x : V) (d : A → K) (e : ∀ σ, x.d σ = d σ) : V := ⟨x.t, d, fun σ => (x.h σ).trans (e σ)⟩
private def E.as (x : E) (d : A → L) (e : ∀ σ, x.d σ = d σ) : E := (x.1.as (d · |>.1) fun σ => congrArg (·.1) (e σ), x.2.as (d · |>.2) fun σ => congrArg (·.2) (e σ))
private theorem ev (o) (l : List V) (σ) : (ap o (l.map (·.t))).ev (env σ) = sem (env σ) o (ds l σ) := by rw [ev_ap, map_map]; exact congrArg _ (map_congr_left fun x _ => x.h σ)
private def op (o : Opc) (l : List V) : V := ⟨ap o (l.map (·.t)), fun σ => (sem (env σ) o (ds l σ)).getD 0 0, fun σ => by rw [Tm.v, ev]⟩
private def out (o : Opc) (l : List V) (j : Nat) : V := ⟨.out j (ap o (l.map (·.t))), fun σ => (sem (env σ) o (ds l σ)).getD j 0, fun σ => by rw [← ev]; rfl⟩
abbrev fro := SignatureRow.sq
def C (a : K) : V := (op (.cst a) []).as (fun _ => a) fun _ => rfl
def Z : V := C 0
def O : V := C 1
instance : Inhabited V := ⟨Z⟩
private def kv (a : V) : Option K := match a.t with | .app (.cst k) _ => some k | _ => none
private theorem kv_d {a k} (e : kv a = some k) (σ) : a.d σ = k := by
  rw [← a.h]; unfold kv at e; split at e <;> cases e; rename_i q; rw [q]; rfl
private def isZ (a : V) : Bool := kv a = some 0
private theorem isZ_d {a} (e : isZ a = true) (σ) : a.d σ = 0#64 := kv_d (of_decide_eq_true e) σ
def xs (l : List K) : K := l.foldr (· ^^^ ·) 0
private theorem xs_filter (σ) : ∀ l : List V, xs (ds (l.filter (!isZ ·)) σ) = xs (ds l σ)
  | [] => rfl
  | a :: l => by have := xs_filter σ l; cases e : isZ a <;> simp_all [filter, xs, ds, isZ_d]
def X (l : List V) : V := (match l.filter (!isZ ·) with | [] => Z | [a] => a | l => op .xor l).as (fun σ => xs (ds l σ)) fun σ => by
  rw [← xs_filter]; split <;> rename_i e; exacts [by rw [e]; rfl, by rw [e]; simp [xs, ds], rfl]
def S (k : K) (a : V) : V := (if k = 0 ∨ isZ a then Z else if k = 1 then a else match kv a with | some y => C (kmul k y) | none => op (.sc k) [a]).as (fun σ => kmul k (a.d σ)) fun σ => by
  split; · rename_i e; show 0#64 = _; obtain e | e := e <;> simp [e, isZ_d]
  split; · simp [*]
  split; exacts [congrArg _ (kv_d ‹_› σ).symm, kmul_comm ..]
def E0 : E := (Z, Z)
def E1 : E := (O, Z)
def ad (l : List E) : E := (X (l.map (·.1)), X (l.map (·.2)))
/-- times z; times a constant of K -/
def ez (e : E) : E := (S SignatureRow.W e.2, X [e.1, e.2])
def ck (k : K) (e : E) : E := (S k e.1, S k e.2)
private def fx1 (y : V) : V := (if isZ y then Z else op .dot [y]).as y.d fun σ => by split; exacts [(isZ_d ‹_› σ).symm, rfl]
/-- the same value in a word of its own -/
def fx (e : E) : E := E.as (fx1 e.1, fx1 e.2) e.d fun _ => rfl
private def keep (y : V) (a : K) : V := (X [op .dot [X [y, C a]], C a]).as y.d fun σ => by show y.d σ ^^^ (a ^^^ 0#64) ^^^ (a ^^^ 0#64) = _; kr
def ldot (p : List (L × L)) (s : L) : L := p.foldr (fun x s => eadd (emul x.1 x.2) s) s
def dp (p : List (E × E)) (σ : A) : List (L × L) := p.map fun x => (x.1.d σ, x.2.d σ)
local macro "er" : tactic => `(tactic| (simp only [ldot, dp, foldr, map, E.d, eadd, emul, ad, ck, ez, X, S, V.as, xs, ds, Z, C, *]; congr 1 <;> kr))
omit [Hc] in
theorem ldot_add (a s) : ∀ p, ldot p (eadd a s) = eadd a (ldot p s)
  | [] => rfl
  | x :: p => by show eadd _ (ldot p _) = eadd a (eadd _ (ldot p s)); rw [ldot_add a s p]; simp only [eadd]; congr 1 <;> kr
omit [Hc] in
theorem ldot_app (s) : ∀ p q, ldot (p ++ q) s = ldot q (ldot p s)
  | [], _ => rfl
  | x :: p, q => by show eadd _ (ldot (p ++ q) s) = ldot q (eadd _ _); rw [ldot_add, ldot_app s p q]; rfl
omit [Hc] in
private theorem cut8 (p : List α) (f : α → L × L) (s) : ldot ((p.drop 8).map f) (ldot ((p.take 8).map f) s) = ldot (p.map f) s := by rw [← ldot_app, ← map_append, take_append_drop]
private def red (t : T) : L := (t.c0 ^^^ kmul SignatureRow.W t.c2, t.c1 ^^^ t.c2)
private def pk (x : E × E) : List V := [x.1.1, x.1.2, Z, x.2.1, x.2.2, Z]
private theorem fd (a b c : V) (σ) : ∀ g : List (E × E), red (dotF (ds (g.flatMap pk ++ [a, b, c]) σ)) = ldot (dp g σ) (red ⟨a.d σ, b.d σ, c.d σ⟩)
  | [] => rfl
  | x :: g => by
    have := fd a b c σ g; show red (fadd (fmul ⟨_, _, 0#64⟩ ⟨_, _, 0#64⟩) (dotF (ds (g.flatMap pk ++ _) σ))) = eadd _ (ldot (dp g σ) _)
    rw [← this]; simp only [red, fadd, fmul, eadd, emul, E.d]; congr 1 <;> kr
private def big : Nat → List (E × E) → V → V → V → E → List (E × E) × E
  | n + 1, p, a, b, c, s => if p.length ≤ 4 then (p, s) else let q := out .fdot ((p.take 8).flatMap pk ++ [a, b, c]); big n (p.drop 8) (q 0) (q 1) (q 2) (X [q 0, S SignatureRow.W (q 2)], X [q 1, q 2])
  | 0, p, _, _, _, s => (p, s)
private theorem big_d (σ) : ∀ n p a b c s, s.d σ = red ⟨a.d σ, b.d σ, c.d σ⟩ → ldot (dp (big n p a b c s).1 σ) ((big n p a b c s).2.d σ) = ldot (dp p σ) (s.d σ)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, p, a, b, c, s, e => by
    unfold big; split; rfl
    have z : ∀ a b c : V, E.d (X [a, S SignatureRow.W c], X [b, c]) σ = red ⟨a.d σ, b.d σ, c.d σ⟩ := fun a b c => by simp [E.d, X, S, V.as, xs, ds, red]
    dsimp only; rw [big_d σ n _ _ _ _ _ (z ..), z, e, dp, dp, ← cut8 p, ← dp, ← dp, ← fd a b c]; rfl
private def dk (k : List (V × V)) (s : V) : V := (if k.all (isZ ·.2) then s else op .dot (k.flatMap (fun x => [x.1, x.2]) ++ [s])).as (fun σ => k.foldr (fun x s => kmul (x.1.d σ) (x.2.d σ) ^^^ s) (s.d σ)) fun σ => by
  split
  · rename_i e; induction k with | nil => rfl | cons x k ih => rw [all_cons, Bool.and_eq_true] at e; rw [foldr, ← ih e.2, isZ_d e.1]; simp
  · rename_i e; clear e; show dotK _ = _; induction k with | nil => rfl | cons x k ih => exact congrArg (_ ^^^ ·) ih
private def small : Nat → List (V × E) → E → E
  | n + 1, k, s => let g := k.take 8; small n (k.drop 8) (dk (g.map fun x => (x.1, x.2.1)) s.1, dk (g.map fun x => (x.1, x.2.2)) s.2)
  | 0, _, s => s
private def up (σ : A) (x : V × E) : L × L := ((x.1.d σ, 0#64), x.2.d σ)
private theorem small_d (σ) : ∀ n k s, k.length ≤ 8 * n → (small n k s).d σ = ldot (k.map (up σ)) (s.d σ)
  | 0, [], _, _ => rfl
  | n + 1, k, s, e => by
    rw [small, small_d σ n _ _ (by rw [length_drop]; omega), ← cut8 k]; congr 1
    induction k.take 8 with
    | nil => rfl
    | cons x g ih => show _ = eadd _ (ldot _ _); rw [← ih]; simp only [dk, up]; er
private def pre (y : List (E × E) × E) (x : E × E) : List (E × E) × E := let x := if isZ x.2.2 && (!isZ x.1.2 || (kv x.2.1).isSome) then x.swap else x
  if isZ x.1.1 && isZ x.1.2 || isZ x.2.1 && isZ x.2.2 then y else match isZ x.1.2, kv x.1.1 with | true, some k => (y.1, ad [y.2, ck k x.2]) | _, _ => (y.1 ++ [x], y.2)
private theorem pre_d (σ y x) : ldot (dp (pre y x).1 σ) ((pre y x).2.d σ) = eadd (emul (x.1.d σ) (x.2.d σ)) (ldot (dp y.1 σ) (y.2.d σ)) := by
  unfold pre; extract_lets u
  rw [show emul (x.1.d σ) (x.2.d σ) = emul (u.1.d σ) (u.2.d σ) by unfold u; split; (simp only [emul, Prod.swap]; congr 1 <;> kr); rfl]; clear_value u
  split
  · rename_i e; simp only [Bool.or_eq_true, Bool.and_eq_true] at e; obtain e | e := e <;> simp [eadd, emul, E.d, isZ_d e.1, isZ_d e.2]
  split
  · rename_i a b; rw [← ldot_add]; congr 1; have a := isZ_d a σ; have b := kv_d b σ; er
  · rw [dp, map_append, ldot_app]; rfl
/-- the sum of products in L, plus s -/
def dot (p : List (E × E)) (s : E := E0) : E := let y := p.foldl pre ([], s); let q := y.1.filter (!isZ ·.1.2); let z := big q.length q y.2.1 y.2.2 Z y.2
  let k := (y.1.filter (isZ ·.1.2)).map (fun x => (x.1.1, x.2)) ++ z.1.flatMap fun x => [(x.1.1, x.2), (x.1.2, ez x.2)]
  (small ((k.length + 7) / 8) k z.2).as (fun σ => ldot (dp p σ) (s.d σ)) fun σ => by
    have a : ∀ p y, ldot (dp (foldl pre y p).1 σ) ((foldl pre y p).2.d σ) = ldot (dp p σ) (ldot (dp y.1 σ) (y.2.d σ)) := fun p => by
      induction p with | nil => exact fun _ => rfl | cons x p ih => intro y; rw [foldl, ih, pre_d, ldot_add]; rfl
    have b : ∀ (p : List (E × E)) s, ldot ((p.flatMap fun x => [(x.1.1, x.2), (x.1.2, ez x.2)]).map (up σ)) s = ldot (dp p σ) s := fun p s => by
      induction p with | nil => rfl | cons x p ih => show eadd _ (eadd _ (ldot _ _)) = eadd _ (ldot (dp p σ) s); erw [ih]; generalize ldot _ s = u; clear ih a; simp only [up]; er
    have c : ∀ (p : List (E × E)) s, ldot (((p.filter (isZ ·.1.2)).map fun x => (x.1.1, x.2)).map (up σ)) (ldot (dp (p.filter (!isZ ·.1.2)) σ) s) = ldot (dp p σ) s := fun p s => by
      induction p with
      | nil => rfl
      | cons x p ih => show _ = eadd _ (ldot (dp p σ) s); rw [← ih]; cases e : isZ x.1.2 <;> simp only [filter, e, Bool.not_true, Bool.not_false]; exacts [ldot_add .., by rw [E.d, isZ_d e]; rfl]
    rw [small_d σ _ _ _ (by omega), map_append, ldot, foldr_append, ← ldot, ← ldot, b, big_d σ _ _ _ _ _ _ (by simp [red, E.d, Z, C, V.as]), c]; exact a p _
def mu (a b : E) : E := (dot [(a, b)]).as (fun σ => emul (a.d σ) (b.d σ)) fun σ => by show eadd _ (0#64, 0#64) = _; simp [eadd]
private structure Pw (b : Array V) where
  (i k : Nat)
  v : V
  h : ∀ σ, v.d σ = fro k (b[i]!.d σ)
private instance : Inhabited (Pw b) := ⟨⟨0, 0, b[0]!, fun _ => rfl⟩⟩
private def Pw.up (x : Pw b) (y : V) (e : ∀ σ, y.d σ = kmul (x.v.d σ) (x.v.d σ)) : Pw b := ⟨x.i, x.k + 1, y, fun σ => by rw [e, x.h]; rfl⟩
private theorem sq_d (a b c : V) (σ) : let q := out .fdot [a, b, c, a, b, c]; (q 0).d σ = kmul (a.d σ) (a.d σ) ∧ (X [q 1, q 2]).d σ = kmul (b.d σ) (b.d σ) ∧ (q 1).d σ = kmul (c.d σ) (c.d σ) := by
  simp only [out, X, V.as, xs, ds, sem, map, foldr, dotF, fadd, fmul, getD_cons_zero, getD_cons_succ, getD_nil]; and_intros <;> kr
private def sq3 : List (Pw b) → List (Pw b)
  | x :: y :: z :: _ => [x.up _ (sq_d x.v y.v z.v · |>.1), y.up _ (sq_d x.v y.v z.v · |>.2.1), z.up _ (sq_d x.v y.v z.v · |>.2.2)]
  | [x, y] => [x.up _ (sq_d x.v y.v Z · |>.1), y.up _ (sq_d x.v y.v Z · |>.2.1)] | [x] => [x.up _ (sq_d x.v Z Z · |>.1)] | [] => []
private def slow (v : V) : (k : Nat) → {y : V // ∀ σ, y.d σ = fro k (v.d σ)}
  | 0 => ⟨v, fun _ => rfl⟩ | k + 1 => let y := slow v k; ⟨_, fun σ => (sq_d y.1 Z Z σ).1.trans (by rw [y.2]; rfl)⟩
private def Pw.at (r : Array (Array (Pw b))) (i k : Nat) : {y : V // ∀ σ, y.d σ = fro k (b[i]!.d σ)} := let x := (r[i]!)[k]!; if e : x.i = i ∧ x.k = k then ⟨x.v, e.1 ▸ e.2 ▸ x.h⟩ else slow _ k
structure Ch where
  b : Array V
  private r : Array (Array (Pw b))
/-- chains e i k = (element i)^(2^k); the numbers only plan the rows -/
def chains (e : List (E × Nat)) : Ch := let n := (e.flatMap fun x => [x.2, x.2]).toArray; let b := (e.flatMap fun x => [x.1.1, x.1.2]).toArray
  ⟨b, (range n.sum).foldl (fun r _ => (sq3 ((((range r.size).filter fun i => r[i]!.size ≤ n[i]!).mergeSort fun i j => r[i]!.size + n[j]! ≤ r[j]!.size + n[i]!).map (r[·]!.back!))).foldl (fun r x => r.modify x.i (·.push x)) r)
    ((Array.range b.size).map fun i => #[⟨i, 0, b[i]!, fun _ => rfl⟩])⟩
def Ch.get (x : Ch) (i k : Nat) : E := let p := Pw.at x.r (2 * i) k; let q := Pw.at x.r (2 * i + 1) k; let z := esq k (0, 1)
  E.as (X [p.1, S z.1 q.1], S z.2 q.1) (fun σ => esq k (x.b[2 * i]!.d σ, x.b[2 * i + 1]!.d σ)) fun σ => by have a := p.2 σ; have b := q.2 σ; rw [esq_lin]; clear_value p q; simp only [z]; er
instance : CoeFun Ch fun _ => Nat → Nat → E := ⟨Ch.get⟩
/-- the table eq(r, u), lowest variable first -/
def eqL (r : List L) : List L := r.foldl (fun T y => T.map (emul (eadd (1, 0) y)) ++ T.map (emul y)) [(1, 0)]
private def mob (f : α → α → α) : Nat → List α → List α
  | 0, T => T | n + 1, T => let b := mob f n (T.drop (2 ^ n)); (mob f n (T.take (2 ^ n))).zipWith f b ++ b
omit [Hc] in
private theorem mob_map {f g} {φ : α → β} (e : ∀ a b, φ (f a b) = g (φ a) (φ b)) : ∀ n T, (mob f n T).map φ = mob g n (T.map φ)
  | 0, _ => rfl
  | n + 1, T => by simp only [mob, map_append, map_zipWith, e, ← map_drop, ← map_take, ← mob_map e n, zipWith_map]
private theorem mono_d (σ) (r : List E) : let T := r.foldl (fun T y => T ++ T.map (mu y)) [E1]; T.length = 2 ^ r.length ∧ mob eadd r.length (T.map (·.d σ)) = eqL (r.map (·.d σ)) := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton r y ih =>
    simp only [eqL, foldl_append, map_append, foldl, map, length_append, length_map, length_singleton, mob] at ih ⊢
    refine ⟨by omega, ?_⟩
    rw [← ih.2, take_left' (by rw [length_map, ih.1]), drop_left' (by rw [length_map, ih.1]), map_map, show (fun x : E => x.d σ) ∘ mu y = emul (y.d σ) ∘ fun x : E => x.d σ from rfl, ← map_map,
      ← mob_map (f := eadd) (φ := emul (y.d σ)) (fun a b => by simp only [eadd, emul]; congr 1 <;> kr), zipWith_map_right, zipWith_self]
    congr 2; funext a; simp only [eadd, emul]; congr 1 <;> kr
def eqm (r : List E) : List E := let T := mob (ad [·, ·]) r.length (r.foldl (fun T y => T ++ T.map (mu y)) [E1])
  (range (2 ^ r.length)).map fun u => (T.getD u E0).as (fun σ => (eqL (r.map (·.d σ))).getD u (0, 0)) fun σ => by
    rw [← (mono_d σ r).2, ← mob_map (f := (ad [·, ·])) (φ := (E.d · σ)) fun a b => by simp [ad, E.d, X, V.as, xs, ds, eadd]]; exact (getD_map (f := (E.d · σ)) ..).symm
def q4 (l : List V) (o : Nat) : List V := [l.getD o Z, l.getD (o + 1) Z, l.getD (o + 2) Z, l.getD (o + 3) Z]
private theorem gd (l : List V) (σ i) : (l.getD i Z).d σ = (ds l σ).getD i 0 := (getD_map (f := (V.d · σ)) ..).symm
/-- one compression: counter t, length n, flags f, chaining value k, block v padded with 0; both output halves, of which hc keeps 4 words, or 8 if hi -/
def cf (t : K) (k v : List K) (f n : Nat) : List K := let y := Hc.c t (n64 (n + 2 ^ 32 * f)) (dg k 0) (dg v 0) (dg v 4); y.1.l ++ y.2.l
def hc (t : V) (k v : List V) (hi : Bool) (f n : Nat) : List V := (range (if hi then 8 else 4)).attach.map fun j : {x // x ∈ range (if hi then 8 else 4)} => (out (.call n f hi) (t :: q4 k 0 ++ q4 v 0 ++ q4 v 4) j).as (fun σ => (cf (t.d σ) (ds k σ) (ds v σ) f n).getD j 0) fun σ => by
  simp only [cf, dg, ← gd]; cases hi; swap; rfl
  exact (getD_append _ _ _ _ (mem_range.1 j.2)).trans (getD_append _ _ _ _ (mem_range.1 j.2)).symm
structure Xof where
  (cv m : List V)
def Xof.out (H : Xof) (t : V) (hi : Bool) : List V := hc t H.cv H.m hi 10 (8 * H.m.length)
def iv : List K := [0xBB67AE856A09E667, 0xA54FF53A3C6EF372, 0x9B05688C510E527F, 0x5BE0CD191F83D9AB]
def tag (s : String) : List K := (range 4).map fun i => n64 (((s.toList.drop (8 * i)).take 8).foldr (fun x y => x.toNat + 256 * y) 0)
/-- the value of f l; a constant if all that it reads is -/
private def fold (l : List V) (f : List V → V) (e : ∀ a b σ τ, ds a σ = ds b τ → (f a).d σ = (f b).d τ) : V := (if l.all (kv · |>.isSome) then C ((f l).d 0) else f l).as (f l).d fun σ => by
  split; swap; rfl
  refine e _ _ _ _ (map_congr_left fun x m => ?_); obtain ⟨k, z⟩ := Option.isSome_iff_exists.1 (all_eq_true.1 ‹_› x m); rw [kv_d z, kv_d z]
/-- block one = tag, head; then v, 8 words a block -/
def hw (s : String) (hd v : List V) : Xof := let q := (v.length - 1) / 8
  ⟨(range q).foldl (fun k i => hc Z k (v.drop (8 * i)) false 0 64) ((range 4).map fun j => fold ((tag s).map C ++ hd) (fun m => (hc Z (iv.map C) m false 1 64).getD j Z) fun a b σ τ e => by
    rw [gd, gd]; congr 1; simp only [hc, ds, map_map, Function.comp_def, V.as] at e ⊢; rw [e]; rfl), v.drop (8 * q)⟩
structure Bt where
  v : V
  b : A → Bool
  h : ∀ σ, v.d σ = bitK (b σ)
instance : Inhabited Bt := ⟨⟨Z, fun _ => false, fun _ => rfl⟩⟩
/-- the parent of u and its sibling s; b = u is on the right -/
def node (t : V) (k : List V) (b : Bt) (u s : List V) : List V := (finRange 4).map fun j : Fin 4 => (out (.node 10) (t :: q4 k 0 ++ b.1 :: q4 u 0 ++ q4 s 0) j).as
  (fun σ => (cf (t.d σ) (ds k σ) (ds (if b.b σ then q4 s 0 ++ q4 u 0 else q4 u 0 ++ q4 s 0) σ) 10 64).getD j 0) fun σ => by
    have := b.h σ; simp only [cf, dg, ← gd k]; refine .trans ?_ (getD_append _ _ _ _ j.2).symm
    simp only [out, sem, ds, q4, cons_append, nil_append, map, getD_cons_zero, getD_cons_succ, this]; cases b.b σ <;> rfl
/-- words that must vanish, and what that says -/
structure Chk where
  private mk ::
  private z : List V
  P : A → Prop
  private h : ∀ σ, (∀ y ∈ z, y.d σ = 0#64) → P σ
abbrev M := StateM (Nat × Array Chk)
private def chk (z : List V) (P : A → Prop) (h : ∀ σ, (∀ y ∈ z, y.d σ = 0#64) → P σ) : M Unit := modify fun (i, a) => (i, a.push ⟨z, P, h⟩)
/-- n new variables -/
def rd (n : Nat) : M (List V) := modifyGet fun (i, z) => ((range' i n).map fun j => (op (.var j) []).as (· j) fun _ => rfl, i + n, z)
private theorem z2 {e : E} {σ} (h : ∀ y ∈ [e.1, e.2], y.d σ = 0#64) : e.d σ = (0, 0) := Prod.ext (h _ (.head _)) (h _ (.tail _ (.head _)))
def zero (e : E) : M Unit := chk [e.1, e.2] (fun σ => e.d σ = (0, 0)) fun _ => z2
private def AND (a : V) (k : K) : V := (out .alu [a, C k, Z] 2).as (fun σ => a.d σ &&& k) fun _ => rfl
/-- the number that bits write, lowest first -/
def num (s : List Bool) : Nat := s.foldr (fun x n => x.toNat + 2 * n) 0
omit [Hc] in
theorem num_app (r) : ∀ s, num (s ++ r) = num s + 2 ^ s.length * num r ∧ num s < 2 ^ s.length
  | [] => by simp [num]
  | x :: s => by have := num_app r s; have := x.toNat_le; simp only [num, cons_append, foldr, length_cons, Nat.pow_succ'] at *; rw [Nat.mul_assoc]; omega
omit [Hc] in
private theorem msk (a : K) {n} (l : n ≤ 64) : (a &&& n64 (2 ^ n - 1)).toNat = a.toNat % 2 ^ n := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) l; rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
def low (a : V) (n : Nat) : M Unit := chk [AND a (n64 (2 ^ n - 1))] (fun σ => n ≤ 64 → (a.d σ).toNat % 2 ^ n = 0) fun _ h l => (msk _ l).symm.trans (congrArg _ (h _ (.head _)))
def nonce (n : Nat) : M V := do
  let x := (← rd 1)[0]!
  chk [AND x (n64 (2 ^ 64 - 2 ^ n))] (fun σ => (x.d σ).toNat < 2 ^ n) fun σ h => Nat.lt_pow_two_of_testBit _ fun i l => by
    by_cases k : i < 64; swap; exact BitVec.getLsbD_of_ge _ _ (by omega)
    have e : (x.d σ &&& n64 (2 ^ 64 - 2 ^ n)).getLsbD i = false := by rw [show _ &&& _ = _ from h _ (.head _)]; simp
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show n < 64 by omega); have := Nat.two_pow_pos n
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, show 2 ^ 64 - 2 ^ n = 2 ^ 64 - (2 ^ n - 1 + 1) by omega, Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one] at e
    show BitVec.getLsbD _ i = _; simpa [k, Nat.not_lt.2 l] using e
  pure x
omit [Hc] in
private theorem dbl (x : Bool) (n i) : (if x then n64 (2 ^ i) else 0) ^^^ n64 n <<< (i + 1) = n64 (x.toNat + 2 * n) <<< i := BitVec.eq_of_getLsbD_eq fun j h => by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, h, decide_true, Bool.true_and]
  obtain k | rfl | k := Nat.lt_trichotomy j i
  · cases x <;> simp [k, Nat.lt_succ_of_lt k, k.ne', BitVec.getLsbD_ofNat]
  · cases x <;> simp [Nat.testBit_zero, Nat.add_mod, h, BitVec.getLsbD_ofNat]
  · rw [show j - i = j - (i + 1) + 1 by omega, Nat.testBit_succ, show (x.toNat + 2 * n) / 2 = n by have := x.toNat_le; omega]
    cases x <;> simp [k.ne, BitVec.getLsbD_ofNat, Nat.not_lt.2 k, Nat.lt_asymm k, show j - (i + 1) < 64 by omega, show j - (i + 1) + 1 < 64 by omega]
private theorem bsum (σ) : ∀ (b : List Bt) i, xs (ds ((b.zipIdx i).map fun x => S (n64 (2 ^ x.2)) x.1.v) σ) = n64 (num (b.map (·.b σ))) <<< i
  | [], _ => by simp [xs, ds, num]
  | x :: b, i => by
    show kmul _ (x.v.d σ) ^^^ xs (ds _ σ) = _; rw [bsum σ b, x.h]; refine .trans ?_ (dbl (x.b σ) (num _) i); cases x.b σ <;> simp [bitK]
/-- the n low bits of w -/
def bits (w : V) (n : Nat) : M (List Bt) := fun (i, z) => let b := (range' i n).map fun j => Bt.mk (op (.bit j) []) (· j = 1) fun _ => rfl
  (b, i + n, z.push ⟨[X (AND w (n64 (2 ^ n - 1)) :: b.zipIdx.map fun x => S (n64 (2 ^ x.2)) x.1.v)], fun σ => n ≤ 64 → (w.d σ).toNat % 2 ^ n = num (b.map (·.b σ)), fun σ h l => by
    have := (num_app [] (b.map (·.b σ))).2; have := Nat.pow_le_pow_right (by decide : 0 < 2) l
    rw [← msk _ l, show w.d σ &&& _ = _ from (BitVec.xor_eq_zero_iff.1 (h _ (.head _))).trans (bsum σ b 0), BitVec.shiftLeft_zero]; simp only [length_map, b, length_range'] at *; exact Nat.mod_eq_of_lt (by omega)⟩)
private def ad0 (h : Nat) : Nat → (b : List Bt) → {y : V // b.length < 64 → ∀ σ, y.d σ = n64 (num (b.map (·.b σ)))}
  | _, [] => ⟨Z, fun _ _ => rfl⟩
  | v, x :: b => let r := ad0 h (v + 1) b; let y := X [S 2 r.1, x.v]; ⟨if v ≤ h then keep y (n64 (v * 2 ^ 24)) else y, fun l σ => by
      rw [show V.d (ite ..) σ = kmul 2 (r.1.d σ) ^^^ (x.v.d σ ^^^ 0#64) by split <;> rfl, r.2 (Nat.lt_of_succ_lt l), x.h, show ∀ a, kmul 2 a = xt a from fun a => iK_inj (by rw [iK_mul]; unfold iK; rw [io_xt _ k2 (root_adj fK dvd_rfl) a, show (2 : K) = 2#64 from rfl, io_two])]
      have e := (num_app [] (b.map (·.b σ))).2; rw [length_map] at e
      rw [xt, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by simp at l; omega)))]
      refine .trans ?_ ((dbl (x.b σ) (num _) 0).trans (BitVec.shiftLeft_zero _)); cases x.b σ <;> simp [bitK, BitVec.xor_comm]⟩
/-- the number written by the bits from v on (h only plans the rows) -/
def addr (h : Nat) (b : List Bt) (v : Nat) : V := (if (b.drop v).length < 64 then (ad0 h v (b.drop v)).1 else Z).as (fun σ => if (b.drop v).length < 64 then n64 (num ((b.drop v).map (·.b σ))) else 0) fun σ => by
  split; exacts [(ad0 ..).2 ‹_› σ, rfl]
private theorem nz {e v : E} {σ} (h : ∀ y ∈ [(dot [(e, v)] E1).1, (dot [(e, v)] E1).2], y.d σ = 0#64) : e.d σ ≠ (0, 0) := fun q => by
  have : eadd (emul (e.d σ) (v.d σ)) (1#64, 0#64) = (0, 0) := z2 h; rw [q] at this; simp [eadd, emul] at this
def unit (e : E) : M Unit := do let v ← rd 2; chk _ (fun σ => e.d σ ≠ (0, 0)) fun _ => nz (v := (v[0]!, v[1]!))
/-- products in queue order, n times -/
def pr : Nat → List E → List E | n + 1, a :: b :: q => pr n (q ++ [mu a b]) | _, q => q
private theorem pr_nz {σ} : ∀ n q, q.length ≤ n + 1 → ((pr n q).headD E1).d σ ≠ (0, 0) → ∀ x ∈ q, x.d σ ≠ (0, 0)
  | n + 1, a :: b :: q, l, h => have i := forall_mem_append.1 (pr_nz n _ (by simpa using l) h); have j : emul (a.d σ) (b.d σ) ≠ _ := i.2 _ (.head _)
    forall_mem_cons.2 ⟨fun z => j (by simp [z, emul]), forall_mem_cons.2 ⟨fun z => j (by simp [z, emul]), i.1⟩⟩
  | 0, [], _, _ | _ + 1, [], _, _ => nofun
  | 0, [_], _, h | _ + 1, [_], _, h => forall_mem_singleton.2 h
def differ (x : List E) : M Unit := do
  let v ← rd 1; let q := (range x.length).flatMap fun i => (range i).map fun j => ad [x[i]!, x[j]!]
  chk _ (fun σ => ∀ i < x.length, ∀ j < i, x[i]!.d σ ≠ x[j]!.d σ) fun σ h i a j b e => pr_nz q.length q (by omega) (nz (v := (v[0]!, Z)) h) _ (mem_flatMap.2 ⟨i, mem_range.2 a, mem_map_of_mem (mem_range.2 b)⟩)
    (by simpa [ad, E.d, X, V.as, xs, ds] using e)
omit [Hc] in
private theorem hot (s : List Bool) : eqL (s.map (bitK ·, 0)) = (range (2 ^ s.length)).map fun u => (bitK (u = num s), 0) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s y ih =>
    have := num_app [y] s
    simp only [eqL, map_append, foldl_append, foldl, map, length_append, length_singleton, Nat.pow_succ, Nat.mul_two, range_add, map_map, this.1] at ih ⊢; rw [ih, map_map, map_map]
    congr 1 <;> refine map_congr_left fun u m => ?_ <;> have := mem_range.1 m <;> cases y <;> simp [emul, eadd, bitK, show num [true] = 1 from rfl, show num [false] = 0 from rfl, Nat.add_comm (num s)] <;> omega
private theorem hotV (b : List Bt) (σ) {u} (l : u < 2 ^ b.length) : ((eqm (b.map (·.1, Z))).getD u E0).d σ = (bitK (u = num (b.map (·.b σ))), 0) := by
  have e : (b.map (·.1, Z)).map (E.d · σ) = (b.map (·.b σ)).map (bitK ·, 0) := by simp only [map_map]; exact map_congr_left fun x _ => Prod.ext (x.h σ) rfl
  simp [eqm, l, E.as, V.as, E.d, -map_map] at e ⊢; simp [e, ← Prod.ext_iff, -map_map]; erw [hot]; simp [l]
private theorem pick {σ k s} {f g : Nat → E} : ∀ n, (∀ a < n, (f a).d σ = (bitK (a = k), 0)) → (dot ((range n).map fun a => (f a, g a)) s).d σ = eadd (if k < n then (g k).d σ else (0, 0)) (s.d σ)
  | 0, _ => by show s.d σ = _; simp [eadd]
  | n + 1, h => by
    have := pick (s := s) (g := g) n fun a l => h a (by omega); show ldot _ _ = _
    rw [range_succ, dp, map_append, map_append, ldot_app]; show eadd (emul ((f n).d σ) ((g n).d σ)) (E.d (dot _ s) σ) = _; rw [this, h n (by omega)]
    obtain l | rfl | l := Nat.lt_trichotomy k n <;> simp [eadd, emul, bitK, *, Nat.lt_succ_of_lt, Nat.ne_of_gt, Nat.ne_of_lt, Nat.lt_asymm, Nat.not_lt.2, Nat.succ_le_of_lt, Nat.le_of_lt]
private def sel (nc : Nat) (b : List Bt) (g : Nat → V) (u : V) : E := let q := 2 ^ (b.take 3).length; let lo := eqm ((b.take 3).map (·.1, Z)); let hi := eqm ((b.drop 3).map (·.1, Z))
  (dot ((range (2 ^ (b.drop 3).length)).map fun a => (hi.getD a E0, dot ((range (min q (nc - q * a))).map fun i => (fx (lo.getD i E0), g (q * a + i), Z)))) (u, Z)).as
    (fun σ => let i := num (b.map (·.b σ)); ((if i < nc then (g i).d σ else 0) ^^^ u.d σ, 0)) fun σ => by
      have e := num_app ((b.drop 3).map (·.b σ)) ((b.take 3).map (·.b σ)); have f := (num_app [] ((b.drop 3).map (·.b σ))).2; rw [← map_append, take_append_drop, length_map] at e; rw [length_map] at f
      rw [pick _ fun a => hotV _ σ, ite_eq_left f, pick (f := fun i => fx (lo.getD i E0)) _ fun a l => hotV _ σ (Nat.lt_of_lt_of_le l (Nat.min_le_left ..)), e.1, Nat.add_comm]; dsimp only [q]
      split <;> split <;> first | omega | simp [eadd, E.d, E0, Z, C, V.as, q]
/-- the bits b name one of the nc tops, and it is u -/
def top (nc : Nat) (cap : List V) (b : List Bt) (u : List V) : M Unit :=
  chk (((range 4).map (fun j => sel nc b (fun i => cap[4 * i + j]!) u[j]!) ++ if nc = 2 ^ b.length then [] else [sel nc b (fun _ => O) O]).flatMap fun e => [e.1, e.2])
    (fun σ => let i := num (b.map (·.b σ)); i < nc ∧ ∀ j < 4, cap[4 * i + j]!.d σ = u[j]!.d σ) fun σ h => by
      simp only [forall_mem_flatMap, forall_mem_append, forall_mem_map, forall_mem_cons] at h
      have r : num (b.map (·.b σ)) < nc := by
        have := h.2; split at this; (have := (num_app [] (b.map (·.b σ))).2; simp_all)
        have : (if num (b.map (·.b σ)) < nc then 1#64 else 0#64) ^^^ 1#64 = 0#64 := (this _ (.head _)).1
        split at this; assumption; cases this
      exact ⟨r, fun j l => (ite_eq_left r).symm.trans (BitVec.xor_eq_zero_iff.1 (h.1 j (mem_range.2 l)).1)⟩
def toStm (m : M (List V)) : Stm := let y := m.run (0, #[]); ⟨y.2.2.toList.flatMap fun k => (k.z.filter (!isZ ·)).map (·.t), [], y.1.map (·.t)⟩
/-- what a text says in plain values: all its statements hold, and it shows q -/
def Says (m : M (List V)) (q : List K) (σ : A) : Prop := let y := m.run (0, #[]); (∀ k ∈ y.2.2, k.P σ) ∧ ds y.1 σ = q
theorem met_says {m q σ} (h : (toStm m).Met Hc.c q σ) : Says m q σ := ⟨fun k a => k.h σ fun y b => (em (isZ y)).elim (isZ_d · σ) fun z => (y.h σ).symm.trans
  (h.1 _ (mem_flatMap.2 ⟨k, Array.mem_toList_iff.2 a, mem_map_of_mem (mem_filter.2 ⟨b, by simpa using z⟩)⟩)), (map_congr_left fun x _ => (x.h σ).symm).trans (map_map.symm.trans h.2)⟩
end VerifierRows
