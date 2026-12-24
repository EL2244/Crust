import Hiding.Plants.WitnessPrinter
import Acceptance.AcceptanceProofs.WalletWitness
import Planted.KernelFacts
import Witness.PlantsMet
/-! The guard of a request in Hides (Formed and RelFull) can be met, for every answer of G, at any branch, step and capacity on which ok passes.
So the premise ok of PlantedCases.prints holds, and a guard that no request meets breaks this file. -/
namespace ByteValidator.Witness
open Kernel LedgerBytes
def c1 : Cfg := {pid := zero 31, E := 16, lag := 2, life := 8, delay := 0, b0 := ⟨0, zero 32, 1, 10⟩, brs := []}
def a1 : Acct := ⟨1, zero 64, zero 32, fun p => if p = 0 then .key (zero 48) (zero 64) else .pad⟩
def w1 : Wal := ⟨a1, 0, 10, 4, 1, 1, 1, 1, 1, zero 48, zero 64, zero 32, zero 32, zero 12, zero 32, zero 64, zero 64, [], [], zero 32, zero 32, zero 32, zero 32⟩
def t0 : Tables := ⟨0, 0, 0, 0, 0, 0, 0, #[], #[], #[], #[], #[], #[], #[], #[]⟩
def n1 : Nets Unit := ⟨⟨[[(0, zero 32)]]⟩, ⟨⟨(Array.replicate 38 0).set! 7 3 |>.set! 9 2000 |>.set! 10 1 |>.set! 11 1 |>.set! 12 1 |>.set! 15 1⟩, [], [], t0, t0, ()⟩, []⟩
def x1 : Stmt := {w1.stmt c1 n1.net (zero 32) (zero 32, []) (zero 32, []) with pre := [], stub := zero 420}
def nm1 : List Str := w1.names c1 0
fast nm1 x1
theorem fits1 : x1.Fits := by fast_decide
theorem nodup1 : nm1.Nodup := by fast_decide
attribute [local irreducible] H name fmd lk aes sw fldB
theorem ok1 : w1.Ok c1 n1 0 where
  acct := ⟨⟨by decide, rfl, rfl, fun p _ => by
    simp only [w1, a1, Acct.node]
    split
    · exact ⟨by simp [Place.leaf, ExecLedger.H_len], by rintro _ _ ⟨⟩; exact ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [Place.leaf, ExecLedger.H_len], nofun⟩⟩, rfl, by decide, rfl⟩
  len := by decide +kernel
  val := by decide +kernel
  time := by decide +kernel
  net := by decide +kernel
  caps := by decide +kernel
  names := nodup1
  first := nofun
def grp (b t k : Nat) (hm s : Str) : Grp := ⟨{x1 with nx := s, br := b, step := t, K := k}, w1.po c1 hm, w1.wit c1, w1.seat c1, w1.more c1⟩
theorem fits {b t k} (u : k < 1023) (s : Str) (l : s.length = 32) : ({x1 with nx := s, br := b, step := t, K := k} : Stmt).Fits := by
  obtain ⟨⟨-, f, this⟩, y⟩ := fits1
  have e : x1.nx.length = 32 := rfl
  simp only [List.map, e] at y
  exact ⟨⟨u, Nat.le_trans f (Nat.zero_le k), this⟩, by simpa only [List.map, l] using y⟩
theorem met {W : Warden} (B : Prover W.Files) (fl : W.Files) {b t k} (u : k < 1023) (o : B.ok fl [b, t, k] = true) (a : Ans) : let y := grp b t k (W.hm fl) (a.out 32 0)
    y.x.pre = [] ∧ a.out 32 0 = y.x.nx ∧ y.x.Fits ∧ Formed B c1 fl [y] ∧ RelFull c1 (W.hm fl) y.x y.po y.w y.s y.z := by
  have l : (a.out 32 0).length = 32 := by simp [Ans.out, List.range_succ, (a _).2]
  obtain ⟨⟨⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩, u1, u2, u3, u4, u5, u6, u7, u8⟩, ⟨t1, t2, t3, t4⟩, v, -⟩ :=
    has ok1 (W.hm fl) (zero 32) (a.out 32 0, []) (zero 32, [])
  refine ⟨rfl, rfl, fits u _ l, ⟨_, rfl, (show 1 = min 8 ((2 + 1) / 2 - 0) by decide), ?_⟩, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩, u1, u2, u3, u4, u5, u6, u7, u8⟩
  rintro _ (_ | ⟨_, ⟨⟩⟩)
  exact ⟨rfl, (show 0 = 0 / 8 * 8 + 0 by decide), fits u _ l, rfl, o, v, u3, t1, t2, t3, t4⟩
/-- prints, with its premise on the guard cut to one list that ok passes. -/
theorem prints' {W : Warden} {B : Prover W.Files} {fl tag b t k} (u : k < 1023) (o : B.ok fl [b, t, k] = true) (d : PlantedCases.Quick B fl)
    (co : ∀ s τ cs, (B.core c1 fl (grp b t k (W.hm fl) s) τ).2 cs = tag) (si : ∀ x po co τ cs, (B.sim fl x po co τ).2 cs ≠ tag)
    (sm : let X := PlantedCases.spy c1 fl (grp b t k (W.hm fl)) tag; ∀ n ∈ [1, 4], 2 * X.pr B n Play.Shadow + X.pr B n Play.Stall ≤ 1 / 4) : ¬ Hides B :=
  PlantedCases.prints d (met B fl u o) co si sm
/-- Our prover, with one byte for every message. Our check refuses such a proof, so this prover aborts. -/
def printer (cl : Cfg → List ByteArray → Bundle → Pg 0 (List Str)) : Prover theZ.Files := {mkB cl with core := fun c f y τ => (((mkB cl).core c f y τ).1, fun _ => [0])}
theorem prints_ours {cl fl b t k} (u : k < 1023) (o : Mk.okB fl [b, t, k] = true)
    (sm : let X := PlantedCases.spy (W := theZ) c1 fl (grp b t k (theZ.hm fl)) [0]; ∀ n ∈ [1, 4], 2 * X.pr (printer cl) n Play.Shadow + X.pr (printer cl) n Play.Stall ≤ 1 / 4) :
    ¬ Hides (printer cl) := prints' (W := theZ) u o (quick cl fl) (fun _ _ _ => rfl) (sim_ne cl fl) sm
/-- The same with a check that passes all, so the byte is shown. -/
theorem prints_shown {cl fl b t k} (u : k < 1023) (o : Mk.okB fl [b, t, k] = true) : let B := {printer cl with check := fun _ _ _ => .out true}
    (let X := PlantedCases.spy (W := theZ) c1 fl (grp b t k (theZ.hm fl)) [0]; ∀ n ∈ [1, 4], 2 * X.pr B n Play.Shadow + X.pr B n Play.Stall ≤ 1 / 4) → ¬ Hides B :=
  prints' (W := theZ) u o ⟨(quick cl fl).1, fun _ _ _ _ => trivial⟩ (fun _ _ _ => rfl) (sim_ne cl fl)
end ByteValidator.Witness
#print axioms ByteValidator.Witness.met
#print axioms ByteValidator.Witness.prints'
#print axioms ByteValidator.Witness.prints_ours
#print axioms ByteValidator.Witness.prints_shown
