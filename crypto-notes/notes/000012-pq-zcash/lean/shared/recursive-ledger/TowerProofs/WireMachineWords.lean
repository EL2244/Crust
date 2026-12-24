import TowerProofs.CircuitPrograms
import TowerProofs.ProgramField
/-! Wires on machine words, proved equal to KeccakPrograms.wv. -/
namespace TowerProofs.KeccakPrograms.ByteWires
open TowerProofs.SlotProgramsModel
structure U where (h l : UInt64) deriving DecidableEq
def U.q (a : U) : Q := Q.jn a.h a.l
def U.of (x : Q) : U := ⟨Q.hi x, Q.lo x⟩
def U.z : U := ⟨0, 0⟩
@[inline] def U.add (a b : U) : U := ⟨a.h ^^^ b.h, a.l ^^^ b.l⟩
@[specialize] def goV {α} (b : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → α) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → α
  | 0, _, h, l, s, r => k h l s r
  | n+1, i, h, l, s, r => let m : UInt64 := if (b >>> i) &&& 1 == 1 then 0xffffffffffffffff else 0
      goV b k n (i + 1) (h <<< 1 ||| l >>> 63) (l <<< 1 ^^^ (if h >>> 63 == 1 then 0x87 else 0)) (s ^^^ (h &&& m)) (r ^^^ (l &&& m))
def U.mul (a b : U) : U := if a.h = 0 ∧ a.l = 1 then b else goV a.l (fun h l s r => goV a.h (fun _ _ s r => ⟨s, r⟩) 64 0 h l s r) 64 0 b.h b.l 0 0
def apU (m : Array U) (a b : UInt64) : Nat → UInt64 → UInt64 → U
  | 0, h, l => ⟨h, l⟩
  | n + 1, h, l => if ((if n < 64 then a else b) >>> n.toUInt64) &&& 1 == 1 then let y := m.getD n .z; apU m a b n (h ^^^ y.h) (l ^^^ y.l) else apU m a b n h l
inductive WU | view (m : Array U) (lo hi : List Nat) | sum (c : U) (ls : List (U × Nat)) (ps : List (Nat × Nat)) | pub (k : Nat)
def wu (mp : Array (Array U)) : Wire → WU
  | .view m a b => .view (mp.getD m #[]) a b | .sum c ls ps => .sum (.of c) (ls.map fun t => (.of t.1, t.2)) ps | .pub k => .pub k
def wus (P : Prog) : Array WU := let mp := P.mp.map (·.map U.of); P.w.map (wu mp)
def wvU (ln pub : Nat → K) (val : Array U) : WU → U
  | .view m a b => apU m ⟨xs ln a⟩ ⟨xs ln b⟩ 128 0 0
  | .sum c ls ps => ps.foldl (fun s p => s.add ((val.getD p.1 .z).mul (val.getD p.2 .z))) (ls.foldl (fun s p => s.add (p.1.mul (val.getD p.2 .z))) c)
  | .pub k => ⟨0, ⟨pub k⟩⟩
theorem q_of (x) : (U.of x).q = x := Q.jn_hl x
theorem of_q (a : U) : U.of a.q = a := congrArg₂ U.mk (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_left) (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_right)
theorem q_add (a b : U) : (a.add b).q = a.q + b.q := BitVec.xor_append.symm
theorem go_eq {α} (φ : α → Q) (b k k') (e : ∀ h l s r, φ (k h l s r) = k' h l s r) : ∀ n i h l s r, φ (goV b k n i h l s r) = Q.goU b k' n i h l s r
  | 0, _, _, _, _, _ => e ..
  | n + 1, _, _, _, _, _ => go_eq φ b k k' e n ..
theorem q_mul (a b : U) : (a.mul b).q = a.q * b.q := by
  have x := of_q a; have y := of_q b
  show _ = Q.fast _ _
  unfold Q.fast; rw [U.mul, show Q.lo a.q = a.l from congrArg U.l x, show Q.hi a.q = a.h from congrArg U.h x, show Q.lo b.q = b.l from congrArg U.l y, show Q.hi b.q = b.h from congrArg U.h y]
  by_cases c : a.h = 0 ∧ a.l = 1
  · rw [if_pos c]; exact (if_pos (show Q.jn a.h a.l = 1#128 by rw [c.1, c.2]; rfl)).symm
  · rw [if_neg c]; exact (go_eq _ _ _ _ (go_eq _ _ _ _ (fun _ _ _ _ => rfl) _ _) ..).trans (if_neg fun d => c (x.symm.trans (congrArg U.of d) ▸ ⟨rfl, rfl⟩)).symm
theorem ap_eq (m : Array Q) (a b : K) : ∀ n ≤ 128, ∀ h l, (apU (m.map U.of) ⟨a⟩ ⟨b⟩ n h l).q = Q.apl (m.getD · 0) (q2 a b) n + U.q ⟨h, l⟩
  | 0, _, _, _ => (zero_add _).symm
  | n + 1, u, h, l => by
    have t : ∀ x : K, ((⟨x⟩ : UInt64) >>> n.toUInt64 &&& 1 == 1) = x.getLsbD (n % 64) := fun x => by
      rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]; simp [Nat.shiftRight_eq_div_pow]
    have c : (((if n < 64 then (⟨a⟩ : UInt64) else ⟨b⟩) >>> n.toUInt64) &&& 1 == 1) = (q2 a b).bit n := by
      show _ = (b ++ a).getLsbD n
      rw [BitVec.getLsbD_append]; split <;> rw [t] <;> congr 1 <;> omega
    have g : ((m.map U.of).getD n .z).q = m.getD n 0 := by simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases m[n]?; exacts [rfl, q_of _]
    rw [apU, Q.apl, c]; split
    · rw [ap_eq m a b n (by omega), ← g, add_assoc, add_comm (U.q _), ← q_add]; rfl
    · exact ap_eq m a b n (by omega) _ _
theorem fold_eq {α} (f : α → U × U) : ∀ (l : List α) c, (l.foldl (fun s p => U.add s ((f p).1.mul (f p).2)) c).q = dotV c.q (l.map fun p => ((f p).1.q, (f p).2.q))
  | [], _ => rfl
  | p :: l, c => by
    have : ∀ (l : List (Q × Q)) c d, dotV (c + d) l = d + dotV c l := fun l c d => by induction l <;> simp only [dotV, *] <;> ring
    rw [List.foldl_cons, fold_eq f l, q_add, q_mul, this]; rfl
theorem wv_eq (P : Prog) (ln pub val x) : (wvU ln pub val (wu (P.mp.map (·.map U.of)) x)).q = wv P ln pub (fun i => (val.getD i .z).q) x := by
  cases x with
  | view m a b =>
    rw [wu, wvU, show (P.mp.map (·.map U.of)).getD m #[] = (P.mp.getD m #[]).map U.of by simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases P.mp[m]? <;> simp, ap_eq _ _ _ _ le_rfl]; exact add_zero _
  | sum c ls ps =>
    rw [wu, wvU, fold_eq fun p : Nat × Nat => (val.getD p.1 .z, val.getD p.2 .z), fold_eq fun p : U × Nat => (p.1, val.getD p.2 .z), q_of, List.map_map]; simp only [Function.comp_def, q_of]; rfl
  | pub => rfl
#print axioms wv_eq
end TowerProofs.KeccakPrograms.ByteWires
