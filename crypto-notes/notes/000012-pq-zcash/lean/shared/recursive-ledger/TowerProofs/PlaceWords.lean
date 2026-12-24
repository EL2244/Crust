import TowerProofs.LiftConverse
/-! Places lose nothing: lanes that meet the fixed rows are a constant plus the word of their place. -/
namespace TowerProofs.KeccakPrograms.Prog
open SlotProgramsModel
variable (U : Prog) (PS : ℕ → Option ℕ) (KA : ℕ → K) (n N : ℕ) (rd : ℕ → Bool) (fst : ℕ → ℕ) (ad : ℕ → ℕ × ℕ × Option ℕ × List ℕ)
/-- half a of the fixed rows -/
def hf (F : Array (List ℕ × List ℕ × Q)) (a : ℕ) : List ℕ × K := match F[a / 2]? with | some r => if a % 2 = 0 then (r.1, lo r.2.2) else (r.2.1, hi r.2.2) | none => ([], 0)
/-- rd = In lanes that are read; each is the first of its place, or two half rows tie it to an earlier lane or a constant -/
def plc : Bool := let F := U.fx.toArray; U.only (fun l => if l % 2 = 0 then l / 2 < n ∧ rd (l / 2) else l / 50 < U.ncall) && (List.range n).all fun i => !rd i || (PS i).all (· < N) && ((PS i).any (fst · = i) ||
  let y := ad i; let A := hf F y.1; let B := hf F y.2.1; let s := y.2.2.1; (A.1 ++ B.1).Perm (2 * i :: (s.map (2 * ·)).toList ++ (y.2.2.2 ++ y.2.2.2)) ∧ A.2 ^^^ B.2 = KA i ^^^ s.elim 0 KA ∧ PS i = s.bind PS ∧ ∀ j ∈ s, j < i ∧ rd j)
/-- advice, as in places -/
def plcAd : Array (ℕ × ℕ × Option ℕ × List ℕ) := Id.run do
  let F := U.fx.toArray; let z := 2 * F.size; let mut r := Array.replicate n (z, z, none, []); let mut fo : Array (Option (ℕ × ℕ)) := .replicate n none
  for h in [0:z] do
    let l := (hf F h).1; let mut a := (l.filter (· % 2 = 0)).map (· / 2); let mut o := l.filter (· % 2 = 1); let mut b := z; let mut e := []
    if let ([u], [q]) := (a, o) then match fo.getD (q / 2) none with
      | none => fo := fo.setIfInBounds (q / 2) (some (u, h))
      | some y => a := [u, y.1]; b := y.2; e := o; o := []
    let t := a.foldl max 0; let s := if a.length = 2 then some (a.foldl min t) else none
    if o = [] ∧ 0 < a.length ∧ a.length ≤ 2 ∧ (r.getD t default).1 = z ∧ s ≠ some t then r := r.setIfInBounds t (h, b, s, e)
  return r
variable {U PS KA n N rd fst ad} {ln ln' pub : ℕ → K} {val : ℕ → Q}
theorem xs_app : ∀ a b, xs ln (a ++ b) = xs ln a ^^^ xs ln b
  | [], _ => BitVec.zero_xor.symm
  | _ :: a, b => (congrArg _ (xs_app a b)).trans (BitVec.xor_assoc ..).symm
theorem xs_perm {a b} (p : a.Perm b) : xs ln a = xs ln b := by
  induction p with
  | nil => rfl
  | cons _ _ i => exact congrArg (_ ^^^ ·) i
  | swap => simp only [xs, ← BitVec.xor_assoc]; rw [BitVec.xor_comm (ln _)]
  | trans _ _ i j => exact i.trans j
theorem plc_ok (h : U.plc PS KA n N rd fst ad = true) (s : ∀ r ∈ U.fx, SlotProgramsModel.q2 (xs ln r.1) (xs ln r.2.1) = r.2.2) : ∀ i < n, rd i → (∀ p ∈ PS i, p < N) ∧ ln (2 * i) = KA i ^^^ (PS i).elim 0 fun p => KA (fst p) ^^^ ln (2 * fst p) := fun i => Nat.strong_induction_on i fun i ih l r => by
  have f : ∀ a, xs ln (hf U.fx.toArray a).1 = (hf U.fx.toArray a).2 := fun a => by
    unfold hf; split; swap; rfl
    rw [← s _ (List.mem_toArray.1 (Array.mem_of_getElem? ‹_›))]; split; exacts [(lo_q2 ..).symm, (hi_q2 ..).symm]
  have c : ∀ a b : K, a ^^^ (a ^^^ b) = b := fun a b => by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 i (List.mem_range.2 l)
  simp only [r, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.all_eq_true, Option.any_eq_true] at this
  refine ⟨this.1, ?_⟩
  obtain ⟨p, e, rfl⟩ | ⟨a, b, e, d⟩ := this.2; rw [e]; exact (c ..).symm
  have := xs_perm (ln := ln) a
  rw [xs_app, f, f, b, List.cons_append, xs, xs_app, xs_app, BitVec.xor_self, BitVec.xor_zero] at this
  rw [e]; generalize (ad i).2.2.1 = y at this d; cases y; exact (this.trans BitVec.xor_zero).symm
  have k := (ih _ (d _ rfl).1 ((d _ rfl).1.trans l) (d _ rfl).2).2
  simp only [Option.map_some, Option.toList_some, xs, k, Option.elim_some, Option.bind_some] at this ⊢
  rw [← c (KA _) (Option.elim ..), ← BitVec.xor_assoc (KA i), this, show ∀ a : K, a ^^^ 0 = a from fun _ => BitVec.xor_zero, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem only_re {p g} (o : U.only p = true) : (U.re g).only p = true := by
  simp only [only, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at o ⊢; simp only [re, Array.size_mapIdx]
  refine ⟨⟨⟨fun x m => ?_, o.1.1.2⟩, o.1.2⟩, o.2⟩
  obtain ⟨i, l, rfl⟩ := Array.mem_mapIdx.1 m; have := o.1.1.1 _ (Array.getElem_mem l); generalize U.w[i] = y at this
  cases g i <;> cases y <;> try exact this
  simp only [Wire.re, Bool.and_eq_true, List.all_eq_true] at this ⊢
  exact ⟨fun t m => by obtain ⟨_, l, rfl⟩ := List.mem_mapIdx.1 m; exact (this.1 _ (List.getElem_mem l) :), this.2⟩
theorem sat_wval {k : ReferenceVerifier.Vk} (S : k.Sched) (s : k.P.Sat ln pub val) : k.P.Sat ln pub (k.wval ln pub) := by
  have q : ∀ i, i < k.P.w.size → k.wval ln pub i = val i := fun i => Nat.strong_induction_on i fun i ih m => by
    obtain ⟨y, u⟩ : ∃ y, k.P.w[i]? = some y := ⟨_, Array.getElem?_eq_getElem m⟩
    rw [ReferenceVerifier.Vk.wval_eq S _ _ u, s.1 i y u]; rcases y with _ | _ | _; rfl; swap; rfl
    have := S.refs _ _ _ _ u; simp only [wv]; congr 1; congr 1
    exacts [List.map_congr_left fun t b => have := this.1 t b; Prod.ext rfl (ih _ this (by omega)), List.map_congr_left fun t b => have := this.2 t b; Prod.ext (ih _ this.1 (by omega)) (ih _ this.2 (by omega))]
  exact ⟨fun _ _ => ReferenceVerifier.Vk.wval_eq S _ _, fun i m => (lt_or_ge i _).elim (fun l => (q i l).trans (s.2.1 i m)) fun l => by rw [ReferenceVerifier.Vk.wval, Array.getElem?_eq_none l]; rfl, s.2.2⟩
end TowerProofs.KeccakPrograms.Prog
