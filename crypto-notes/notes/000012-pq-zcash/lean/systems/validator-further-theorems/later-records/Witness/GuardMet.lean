import NextBlock.Proofs.OrderRelation
import Witness.PlantsMet
/-! The guard of a request in Hides (Formed and RelFull) can be met on these records, for every answer of G, at any branch, step and capacity on which ok passes.
The group is the builder's, for the wish tA. -/
set_option exponentiation.threshold 600
namespace ByteValidator.Witness
open Kernel LedgerBytes PlantedCases
def chA : Chain := (parse c0 tA.1).getD ⟨0, [], [], [], []⟩
def O1 : Ord := ⟨tA.2, [0]⟩
def xr (ρ : Str) : Stmt := ((O1.form c0 chA).kern c0 (O1.R c0 chA) tA.2.parts ρ (zero 32)).st c0 ⟨[[(0, zero 32)]]⟩ ⟨[], (zero 32, []), [], 0⟩ (zero 32, []) 0
def x0 : Stmt := {xr [] with K := 0, rt := zero 64, stub := zero 420}
fast chA x0
theorem fits0 : x0.Fits := by fast_decide
theorem gd : tA.2.Gd c0 chA [zero 32] ⟨0, 0, 2, 901⟩ := by delta Wish.Gd; fast_decide
theorem fit : Fit c0 chA := by
  have : (∀ t < chA.len, (chA.born c0 t).length < 2 ^ 15) ∧ chA.forms.length = 0 := by fast_decide
  have e := List.eq_nil_of_length_eq_zero this.2
  exact ⟨this.1, by simp [e], by simp [Chain.file, e]⟩
attribute [local irreducible] H name fmd lk aes sw fldB tn chA
def grp (b t k : Nat) (hm s : Str) : Grp := ⟨{xr (tn 23 (chA.leaf c0 tA.2.l) 40 0) with nx := s, br := b, step := t, K := k, pre := [], stub := zero 420},
  O1.po c0 chA hm 0, O1.wit c0 chA 0, O1.seat c0 chA 0, O1.more c0 chA 0⟩
theorem fits_at {c net} {f : Form} {R ps zd F y g ρ s b t k} (h : Stmt.Fits {(f.kern c R ps [] zd).st c net F y g with K := 0, rt := zero 64, stub := zero 420}) (u : k < 1023)
    (l : s.length = 32) (r : ρ.length = 64) : Stmt.Fits {(f.kern c R ps ρ zd).st c net F y g with nx := s, br := b, step := t, K := k, pre := [], stub := zero 420} := by
  obtain ⟨⟨-, e, this⟩, x, z⟩ := h
  simp only [List.map, List.cons.injEq] at x
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, -, y9, y10, y11, y12, y13, y14, y15, -, y17⟩ := x
  refine ⟨⟨u, Nat.le_trans e (Nat.zero_le k), this⟩, ?_, z⟩
  simp only [List.map, List.cons.injEq]
  exact ⟨y1, y2, y3, y4, y5, y6, y7, l, y9, y10, y11, y12, y13, y14, y15, r, y17⟩
theorem fits {b t k} (u : k < 1023) (hm s : Str) (l : s.length = 32) : (grp b t k hm s).x.Fits :=
  fits_at (f := O1.form c0 chA) fits0 u l (by rw [tn]; exact H_len _)
theorem met {W : Warden} (B : Prover W.Files) (fl : W.Files) {b t k} (u : k < 1023) (o : B.ok fl [b, t, k] = true) (a : Ans) : let y := grp b t k (W.hm fl) (a.out 32 0)
    y.x.pre = [] ∧ a.out 32 0 = y.x.nx ∧ y.x.Fits ∧ Formed B c0 fl [y] ∧ RelFull c0 (W.hm fl) y.x y.po y.w y.s y.z := by
  have l : (a.out 32 0).length = 32 := by simp [Ans.out, List.range_succ, (a _).2]
  obtain ⟨⟨⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩, u1, u2, u3, u4, u5, u6, u7, u8⟩, ⟨⟨t1, t2, t3, t4⟩, v⟩, -⟩ :=
    rel_any gd fit ⟨by decide, by decide⟩ ⟨[[(0, zero 32)]]⟩ (W.hm fl) [0] (zero 32) (zero 32, []) (F := ⟨[], (zero 32, []), [], 0⟩) nofun 0 Nat.one_pos
  refine ⟨rfl, rfl, fits u _ _ l, ⟨_, rfl, (show 1 = min 8 ((2 + 1) / 2 - 0) by decide), ?_⟩, ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩, u1, u2, u3, u4, u5, u6, u7, u8⟩
  rintro _ (_ | ⟨_, ⟨⟩⟩)
  exact ⟨rfl, (show 0 = 0 / 8 * 8 + 0 by decide), fits u _ _ l, rfl, o, v, u3, t1, t2, t3, t4⟩
/-- prints, with its premise on the guard cut to one list that ok passes. -/
theorem prints' {W : Warden} {B : Prover W.Files} {fl tag b t k} (u : k < 1023) (o : B.ok fl [b, t, k] = true) (d : PlantedCases.Quick B fl)
    (co : ∀ s τ cs, (B.core c0 fl (grp b t k (W.hm fl) s) τ).2 cs = tag) (si : ∀ x po co τ cs, (B.sim fl x po co τ).2 cs ≠ tag)
    (sm : let X := PlantedCases.spy c0 fl (grp b t k (W.hm fl)) tag; ∀ n ∈ [1, 4], 2 * X.pr B n Play.Shadow + X.pr B n Play.Stall ≤ 1 / 4) : ¬ Hides B :=
  PlantedCases.prints d (met B fl u o) co si sm
/-- Our prover, with one byte for every message. Our check refuses such a proof, so this prover aborts. -/
def printer (cl : Cfg → List ByteArray → Bundle → Pg 0 (List Str)) : Prover theN.Files := {mkB cl with core := fun c f y τ => (((mkB cl).core c f y τ).1, fun _ => [0])}
theorem prints_ours {cl fl b t k} (u : k < 1023) (o : Mk.okB fl [b, t, k] = true)
    (sm : let X := PlantedCases.spy (W := theN) c0 fl (grp b t k (theN.hm fl)) [0]; ∀ n ∈ [1, 4], 2 * X.pr (printer cl) n Play.Shadow + X.pr (printer cl) n Play.Stall ≤ 1 / 4) :
    ¬ Hides (printer cl) := prints' (W := theN) u o (quick cl fl) (fun _ _ _ => rfl) (sim_ne cl fl) sm
/-- The same with a check that passes all, so the byte is shown. -/
theorem prints_shown {cl fl b t k} (u : k < 1023) (o : Mk.okB fl [b, t, k] = true) : let B := {printer cl with check := fun _ _ _ => .out true}
    (let X := PlantedCases.spy (W := theN) c0 fl (grp b t k (theN.hm fl)) [0]; ∀ n ∈ [1, 4], 2 * X.pr B n Play.Shadow + X.pr B n Play.Stall ≤ 1 / 4) → ¬ Hides B :=
  prints' (W := theN) u o ⟨(quick cl fl).1, fun _ _ _ _ => trivial⟩ (fun _ _ _ => rfl) (sim_ne cl fl)
end ByteValidator.Witness
#print axioms ByteValidator.Witness.met
#print axioms ByteValidator.Witness.prints'
#print axioms ByteValidator.Witness.prints_ours
#print axioms ByteValidator.Witness.prints_shown
