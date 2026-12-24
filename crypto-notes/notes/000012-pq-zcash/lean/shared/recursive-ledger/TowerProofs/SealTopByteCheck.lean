import TowerProofs.SealTopCheckSound
import TowerProofs.Blake2bInstance
import TowerProofs.OracleFieldWords
import TowerProofs.ShortTower
import TowerBytes.ImageLayout
/-! The check of a seal or a top on (format, ep, list, proof bytes) gives PassShort. -/
namespace TowerProofs.GSeal.ImagePinning
open Rows SlotProgramsModel ReferenceVerifier SliceQuantum Leaf
def lyShort (fd : Rows.D) (id skip : ℕ) (lv : List ReferenceVerifier.Lv) (ep : Rows.D) (L : List Dg) (S : List Q) : Ly := let n := L.length; let q := fun l => lv.getD l ⟨0, 0, 0, 0, 0, 0, 0⟩
  ⟨fun d => ⟨fd, ⟨0, ep.d, 0, 0⟩, d, ⟨.ofNat 64 (n + 2 ^ 32 * (id % 2 ^ 32)), ep.a, ep.b, ep.c⟩⟩, lg ((n + 2) / 3), flat L ++ List.replicate (12 * ((n + 2) / 3) - 4 * n) 0, fl S, skip,
    fun l => (q l).lk + lg (q l).nco, fun l => if l = 0 then 64 else 2 * 2 ^ (q l).fb⟩
def wr (nb : ℕ → ℕ) (esc : Bool) (lv : List ReferenceVerifier.Lv) : Wr := ⟨nb, esc, fun l => let q := lv.getD l ⟨0, 0, 0, 0, 0, 0, 0⟩; q.nco * 2 ^ q.lk⟩
/-- the statement S with the list in an array and the fast compression -/
def stmF (top : Bool) (gg bs rk : ℕ) (pad : ℕ → Dg) (L : List Dg) : List Q := let a := L.toArray; let s := fun J => if h : J < a.size then a[J] else pad J
  if top then wds ((List.range (2 ^ gg)).map fun k => let S := wds ((List.range bs).map fun J => s (bs * k + J)); BlakeCipher.cvD ((BlakeCipher.digP (ctr rk 6 0) (((fl S).length + 7) / 8) (ivD S.length) (fl S)).run Rows.E))
  else wds ((List.range (2 ^ (gg + 3))).map s)
/-- what is computed once a format: instructions, their straight-line program, the table on machine words; ptr, pa only choose memo slots -/
structure Pre where
  rf : List ReferenceVerifier.Ins
  sl : Array Op × List (ℕ × Bool)
  pw : W.PW
variable (t : TShort) (ptr : Tm → ℕ) (pa : Array Q → ℕ)
def pre (i : Fin t.m) : Pre := let r := t.ref i; ⟨r, cps ptr pa r {} [], W.pw (t.PT i)⟩
/-- The check; items are nonzero -/
def chkSlot (p : Pre) (x : t.St) (b : ByteArray) : P := let u := t.gf x.i
  gd (x.L.length ≤ t.capSlot x.i ∧ x.L ≠ [] ∧ ⟨0, 0, 0, 0⟩ ∉ x.L) <| checkRef (lyShort u.fd u.id u.skip u.vk.f.lv x.ep x.L (stmF u.top u.vk.f.gg (t.bs x.i) (t.rk u.ch) (t.pad x.i x.L) x.L)) t.tv (wr nbA false u.vk.f.lv)
    (test (W.tw fun j => if j = u.vk.f.tab then p.pw else W.pw (t.T j)) · p.sl) p.rf b
variable {t ptr pa}
theorem chkSlot_ok {B} {x : t.St} {b} (h : (chkSlot t (pre t ptr pa x.i) x b).Runs B true) : t.PassShort B x := by
  obtain ⟨a, h⟩ := gd_ok h
  have w : (fun j => if j = (t.F x.i).tab then (pre t ptr pa x.i).pw else W.pw (t.T j)) = fun j => W.pw (t.T j) := funext fun j => by split; exacts [‹_ = _› ▸ rfl, rfl]
  have e : stmF (t.gf x.i).top (t.F x.i).gg (t.bs x.i) (t.rk (t.gf x.i).ch) (t.pad x.i x.L) x.L = t.S x.i x.L := by
    have : (fun J => if h : J < x.L.toArray.size then x.L.toArray[J] else t.pad x.i x.L J) = t.slot x.i x.L := funext fun J => by
      unfold TShort.slot; split
      · exact (List.getD_eq_getElem _ _ ‹_›).symm
      · exact (List.getD_eq_default _ _ (Nat.not_lt.mp ‹_›)).symm
    unfold stmF; dsimp only; rw [this]; simp only [congrFun this]; rfl
  rw [e, w] at h
  exact have ⟨ρ, r⟩ := checkRef_ok (N := t.NShort) (x := x) (fun _ => test_ok (W.φ_tw t.toNt)) h; ⟨a.1, ρ, fun p o => r p o⟩
/-- the compiled check under BLAKE2b -/
theorem chkSlot_run {x : t.St} {b} (h : (chkSlot t (pre t ptr pa x.i) x b).run gB = true) : t.PassShort (fun g => g.2 = gB g.1) x := chkSlot_ok (h ▸ run_runs gB _)
#print axioms chkSlot_run
/-! loaders: pure functions of the bytes of the image; m = section 1 -/
open ByteImages in
def fmtT (m : ByteArray) (R : Raw) (i : ℕ) : ReferenceVerifier.Fmt := let u := fun j => r32 m (448 * i + 4 * j); let h := (R.hd.getD · 0); let g := min (u 0) 16
  ⟨g, u 4, max (max g 1) (lg (h 0 * 2 ^ g) - 4) + 4, u 7, h 0, 4 * h 0 + h 1, u 9, 2 * 2 ^ g, 15, true, (List.range (min (u 8) 9)).map fun l => let q := fun j => u (12 + 8 * l + j); ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6⟩,
    cbQ, fun i => Q.of (rvL.getD i 0), fun i => Q.of (thL.getD i 0), h 0, h 1, h 3, h 4, h 5, h 20, h 44, h 13 - 1 - h 44, (R.P.cls.getD · 0), fun i => h (36 + i), ctOf R.P, [], [], []⟩
open ByteImages in
/-- m = section 0, nc = calls of the leaf program -/
def fmtS (m : ByteArray) (nc i : ℕ) : ReferenceVerifier.Fmt := let u := fun j => r32 m (240 * i + 4 * j); let g := min (lg (u 3) - 3) 16; let LN := max 8 (lg (u 7 * 2 ^ g) - 1); let n := min (u 5) 6
  let s := fun l => ((List.range' 1 l).map fun j => u (12 + 8 * j)).sum; let k := 2 ^ min (s (n - 1)) 40
  ⟨g, u 2, 0, LN, (nc + 63) / 64, u 7, (u 7 * 2 ^ (g + 8) + k - 1) / k, 2 ^ (g + 4), 0, false, (List.range n).map fun l => let q := fun j => u (12 + 8 * l + j); ⟨q 0, q 1, LN + 5 - s l, q 2, q 3, q 4, q 5⟩,
    cbQ, fun i => Q.of (rvL.getD i 0), fun i => Q.of (thL.getD i 0), 0, 0, 0, 0, 0, 0, 0, 0, id, id, id, [], [], []⟩
def items (b : ByteArray) : List Dg := (List.range (b.size / 32)).map fun i => BlakeCipher.cvD (d32 b (32 * i))
/-- a run is filled with the last item, idle clients repeat run 0 -/
def padT (bs : ℕ) (L : List Dg) (J : ℕ) : Dg := let z := L.getLastD ⟨0, 0, 0, 0⟩; if J / bs * bs < L.length then z else L.getD (J % bs) z
end TowerProofs.GSeal.ImagePinning
