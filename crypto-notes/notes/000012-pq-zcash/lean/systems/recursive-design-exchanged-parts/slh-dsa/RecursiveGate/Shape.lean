import RecursiveGate.Interface
import RecursiveGate.ListLevels
import WideChildText.WideVerifierRun
import Unseeded.WeightUnpinned
/-! A shape is a FUNCTION of the words under the key (certificates are searched by the test, not supplied), and its test. -/
set_option linter.deprecated false
namespace RecursiveGate
open RecursiveVerifier List NodeText.WideChildren
/-- the largest agreement that the queries allow beside e / 2^192, the list size, the least MCA bound found -/
def crt (x : Lq) (k e : ℕ) : Ln := let t := x.t; let n := t * 2 ^ x.d; let D := k - 1
  let a := (range 33).foldr (fun b a => let c := a + 2 ^ b; if c ≤ n ∧ ((c - 1) ^ t * 2 ^ 192 + e * n ^ t) * 2 ^ 132 ≤ 2 ^ x.g * (n ^ t * 2 ^ 192) then c else a) 0
  let y := rung((range 4000).foldl (fun y i => let m := i / 2 + 1; let B := m * a / D - i % 2
    let H := max ((n * m + 3 * (m * a) * B * (B + 1) - (D * B * (B + 1) * (2 * B + 1) + n * m ^ 3)) / (6 * (B + 1) * (m * a) - (3 * n * m * (m + 1) + 3 * D * B * (B + 1)))) (max B m); let b := CorrAgreeCount.bound n D a B H
    if b < y.1 ∧ CorrAgreeCount.Cert n D a m B H then (b, m, B, H) else y) (2 ^ 64, 0, 0, 0), ((n + 1) * n ^ 3 / (a ^ 3 - D * n ^ 2), 0, 0, 0))
  ⟨x.R, x.d, t, x.g, k, x.m, a, n * (a - D) / (a ^ 2 - n * D), y.1, y.2.1, y.2.2.1, y.2.2.2⟩
/-- k, z = dimension and position bits of the fixed level -/
def lvOf (k z : ℕ) : List Lq → List Ln
  | [] => []
  | x :: l => let r := lvOf k z l; crt x (k * 2 ^ (x.m - z)) (r.head?.elim x.t (·.L * (x.t + 1))) :: r
def shP (e : Array ℕ) : Shw := let p := spOf e; let L := lvOf (e[6]! % 2 ^ 32) (mJ e) (lqOf e); let a := L.headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  ⟨⟨p.zk, p.nb, p.R, p.ns, p.H, p.k0, p.d0, p.t0, p.g0, p.kk, p.d1, p.t1, p.g1, p.r, e[lastE e + 5]!, p.mm, p.mh, p.mq, p.li, a.a, a.L, a.B, a.cm, a.cb, a.cH, 0, [], .empty⟩, a, L.tail⟩
def shU (e : Array ℕ) : Shw := let L := lvOf (e[6]! % 2 ^ 32) (mJ e) (lqU e)
  ⟨⟨e[3]! % 2 = 1, e[0]!, e[1]!, e[4]!, 0, e[8]!, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gfOf e, L, .empty⟩, L.headD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, L.tail⟩
def shOf (e : Array ℕ) : Shp ⊕ Shw := let w := if e[3]! / 2 % 2 = 1 then shP e else shU e; if e[8]! = 7 then .inr w else .inl w.s
/-- elements of the last message -/
def qU (w : Shw) : ℕ := (w.ls.getLastD w.l0).k
/-- the words of a shape -/
def code (dm : ℕ) (x : Shp ⊕ Shw) : List ℕ := let s := Sx.s x; let f := fun w : Shw => (w.l0 :: w.ls).flatMap fun n => [n.R, n.d, n.t, n.g]; let h := fun p k n => [s.nb, s.R, 1, 2 * p + s.zk.toNat, 8 * s.zk.toNat, 1 + 256 * s.gf, dm * 2 ^ 32 + k, n]
  (Sx.un x).elim (let l := x.elim (fun s => [s.k0, s.d0, s.t0, s.g0]) f; h 1 (2 ^ s.mm * s.H) (l.length / 4 + 1) ++ l ++ [s.kk, s.d1, s.t1, s.g1, s.r + 1, s.As, s.mm]) fun w => h 0 (qU w) (w.ls.length + 1) ++ f w
/-- sizes that the verifiers' texts rely on -/
def SzU (w : Shw) : Prop := if w.s.k0 = 7 then 0 < w.s.R ∧ w.s.R ≤ 2 ^ w.l0.R ∧ w.s.ns = 0 ∧ w.s.gf = 0 else NodeText.FitU w.s ∧ w.s.gf < 64 ∧ (w.s.zk → w.s.gf = 0)
def SzR (w : Shw) : Prop := 0 < w.s.H ∧ 0 < w.s.R ∧ w.s.R ≤ 2 ^ w.l0.R
def Sz (x : Shp ⊕ Shw) : Prop := (Sx.un x).elim (x.elim NodeText.Fit SzR) fun w => if w.s.rg then SzR w else SzU w
instance (w) : Decidable (SzR w) := inferInstanceAs (Decidable (_ ∧ _))
instance (w) : Decidable (SzU w) := by unfold SzU NodeText.FitU; infer_instance
instance (x) : Decidable (Sz x) := by unfold Sz; cases Sx.un x; cases x; exacts [inferInstanceAs (Decidable (NodeText.Fit _)), inferInstanceAs (Decidable (_ ∧ _)), inferInstanceAs (Decidable (ite ..))]
instance : ∀ x : Shp ⊕ Shw, Decidable (x.elim Shp.ok Shw.ok)
  | .inl s => by unfold Sum.elim Shp.ok Shp.qk; dsimp only; infer_instance
  | .inr w => by unfold Sum.elim Shw.ok Shp.qk; dsimp only; infer_instance
instance (w : Shw) : Decidable w.okR := by unfold Shw.okR; have : ∀ w : Shw, Decidable w.ok := fun w => inferInstanceAs (Decidable ((Sum.inr w).elim Shp.ok Shw.ok)); infer_instance
/-- a narrow seeded shape with the region d -/
def addR (d : ByteArray) (x : Shp ⊕ Shw) : Shp ⊕ Shw := if d.size = 0 then x else x.map (fun s => { s with lv := [⟨s.k0, s.d0, s.t0, s.g0, 2 ^ s.kk * (2 ^ s.mm * s.H), 8 - s.k0 + s.nb, s.a, s.L, s.B, s.cm, s.cb, s.cH⟩], rx := d }) id
instance (x) : Decidable (Sx.Ok x) := by unfold Sx.Ok; cases Sx.un x; exacts [inferInstanceAs (Decidable (x.elim Shp.ok Shw.ok)), inferInstanceAs (Decidable (_ ∧ _))]
/-- THE TEST: every word is read back, every round errs by 2^-132 at most (the first part bounds the time and the range of mp) -/
def shB (e : Array ℕ) : Bool := (e.all (· % 2 ^ 32 ≤ 16384) && (lqU e).all fun x => x.d ≤ 24 ∧ x.t ≤ 256 ∧ x.m ≤ 28) && let x := shOf e; (Sx.s x).mq ≤ (Sx.s x).mh + 1 ∧ code (e[6]! / 2 ^ 32) x = e.toList ∧ Sx.Ok x ∧ Sz x
variable {e : Array ℕ}
theorem shB_ok (h : shB e = true) : code (e[6]! / 2 ^ 32) (shOf e) = e.toList ∧ Sx.Ok (shOf e) ∧ Sz (shOf e) := (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2).2
theorem shOf_s (e) : let s := Sx.s (shOf e); (shOf e).isRight = decide (e[8]! = 7) ∧ NodeText.sp s (e[6]! / 2 ^ 32) = (if e[3]! / 2 % 2 = 1 then spOf e else spU e) ∧ s.nb = e[0]! ∧ (e[8]! ≤ 8 → s.zb = zbE e) := by
  have : e[8]! ≤ 8 → (if decide (e[3]! % 2 = 1) = true then 2 ^ e[8]! else 0) = zbE e := fun l => by
    unfold zbE; generalize e[8]! = a at l; rcases Nat.mod_two_eq_zero_or_one e[3]! with u | u <;> rw [u] <;> interval_cases a <;> rfl
  unfold shOf; dsimp only; split_ifs <;> exact ⟨by simp [*], rfl, rfl, this⟩
theorem shOf_rg (e) : (Sx.s (shOf e)).rg = false := by unfold shOf; dsimp only; split_ifs <;> exact Bool.and_false _
theorem lq_lv (k z) : ∀ l, (lvOf k z l).map lq = l | [] => rfl | _ :: l => congrArg _ (lq_lv k z l)
theorem shOf_p (p : e[3]! / 2 % 2 = 1) : (Sx.s (shOf e)).lv = [] := by unfold shOf; rw [if_pos p]; dsimp only; split <;> rfl
theorem shOf_w {w} (p : e[3]! / 2 % 2 = 1) (h : shOf e = .inr w) : lq w.l0 = (lqOf e).headD ⟨0, 0, 0, 0, 0⟩ ∧ w.ls.map lq = (lqOf e).tail := by
  unfold shOf at h; rw [if_pos p] at h; dsimp only at h; split at h <;> cases h; unfold shP; cases lqOf e; exacts [⟨rfl, rfl⟩, ⟨rfl, lq_lv ..⟩]
theorem shOf_u (p : ¬ e[3]! / 2 % 2 = 1) (h : shB e = true) : ∃ w, Sx.un (shOf e) = some w ∧ NodeText.sp w.s (e[6]! / 2 ^ 32) = spU e ∧ lq w.l0 :: w.ls.map lq = lqU e ∧ qU w = e[6]! % 2 ^ 32 ∧ w.s.gf = gfOf e := by
  have c := (shB_ok h).1; have s : Sx.s (shOf e) = (shU e).s := by unfold shOf; rw [if_neg p]; dsimp only; split <;> rfl
  unfold code at c; cases u : Sx.un (shOf e) <;> rw [u] at c
  · have : 2 * 1 + _ = e[3]! := (congrArg (·[3]!) c).trans Array.getElem!_toList; have := Bool.toNat_le (Sx.s (shOf e)).zk; omega
  · have : e[6]! / 2 ^ 32 * 2 ^ 32 + qU _ = e[6]! := (congrArg (·[6]!) c).trans Array.getElem!_toList
    obtain ⟨a, b⟩ := Sx.un_s u; rw [s] at a b; exact ⟨_, rfl, a ▸ rfl, (congrArg (map lq) b).trans (lq_lv ..), by omega, a ▸ rfl⟩
/-- rows and mask words, any narrow kind -/
theorem shB_nk (h : shB e = true) {s} (u : shOf e = .inl s) : s.R ≤ 64 ∧ s.ns ≤ 8 := by
  obtain ⟨c, o, z⟩ := shB_ok h; have n : (Sx.s (shOf e)).ns = e[4]! := by have := congrArg (·.ns) (shOf_s e).2.1; split at this <;> exact this
  have : 8 * (Sx.s (shOf e)).zk.toNat = e[4]! := by unfold code at c; cases v : Sx.un (shOf e) <;> rw [v] at c <;> exact (congrArg (·[4]!) c).trans Array.getElem!_toList
  have := Bool.toNat_le (Sx.s (shOf e)).zk; refine ⟨?_, by rw [show s = Sx.s (shOf e) by rw [u]; rfl]; omega⟩
  have g := shOf_rg e; rw [u] at o z g; unfold Sz at z; obtain ⟨v, -⟩ | ⟨w, v, -, r, y⟩ | ⟨w, v, -, -, y⟩ := o.cases <;> rw [v] at z; exact z.2.2.1
  exacts [(show w.s = s from (Sx.un_s v).1) ▸ ((if_neg (of_decide_eq_false r.symm)).mp ((if_neg y).mp z)).1.2.2.1, absurd ((Sx.un_s v).1 ▸ y) (Bool.eq_false_iff.1 g)]
#print axioms shB_ok
#print axioms shOf_u
end RecursiveGate
