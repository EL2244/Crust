import RecursiveNode.ManySeats
import RecursiveNode.LaidOutNatural
import RecursiveNode.TruthSoundness
/-! rl with g seats is natural and gives the one-seat step on g rows; the tally. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness.Many
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits List
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (P : Par) (v : Vars W N B) {d g : Nat} {alg : U}
include h
theorem out_hom (i) : outA A' P (after f v) d g i = f.w (outA A P v d g i) := by
  have e := (s_nat P box_nat h (sv P v d g i)).2.1
  simp only [outA, apply_ite f.w, h.sel, h.H, map_cons, map_nil, ← e]; rfl
theorem lf_hom (i) : lfK A' P (after f v) d g alg i = mapC f (lfK A P v d g alg i) := by
  have e := s_nat P box_nat h (sv P v d g i); have r := run_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) (seats d g)
  simp only [lfK, mapC, map_cons, Chk.map, h.cN, show ∀ k, sh (after f v) k = after f (sh v k) from fun _ => rfl, show sv P (after f v) d g i = after f (sv P v d g i) from rfl, e.1, e.2.2, r]; rfl
end
theorem rl_nat (P d g alg n) : (rlR P d g alg n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jn P (after f v) d g n = (jn P v d g n).map f.b := by simp only [jn, map_map]; rfl
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    have c := core_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) (v.w (P.lgE + 9)) (seats d g)
    simp only [mapC, Chk.map] at c
    simp only [rlR, rlK, kid_hom P h, slot_hom h, funext (lf_hom h P v), mapC, map_append, map_flatMap, map_cons, Chk.map, h.tt, ← tree_hom h, j, map_map, ← c]; rfl
  · simp only [rlR, map_cons, map_nil, h.H, ← tree_hom h, j, map_map, funext (out_hom h P v)]; rfl
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (d g : Nat) {alg : U} {sg lk rr : W → W → Bool} {Hs : Hist}
def lfW (i : Nat) : Lf W := let a := lf P d g i; let s := Tr.sin.ofVars (.blank P box) (sv P v d g i); ⟨v.w a, v.w (a + 1), v.b a, i = 0 && v.b 0, false, s.1, s.2⟩
def rlW (n : Nat) : Rl W := ⟨⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 1, v.w 1, v.n 0, [kidW P v 5], [], false, false, false, [], [], []⟩, v.w 5, v.w 1, slW v (P.lgE + 9), slW v (P.lgE + 9 + 17),
  gw (sh v (P.lgE + 43)) d true (v.w (P.lgE + 9)) (seats d g), (range n).map (lfW P v d g), jn P v d g n⟩
variable {o P v d g}
theorem rl_ok {n y q} (h : (rlR P d g alg n).Holds o v y q) : let k := o.H DomainTagNumber.it [v.w 5, v.w 6]; let z := (runA (val o) (sh v (P.lgE + 43)) d alg (seats d g)).2; let os := (seats d g).map (P.lgE + 43 + ·)
    ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → (rlW P v d g n).ok o P Hs sg d alg k z) ∧ q = (StStep.r k (rlW P v d g n) z).root o :: k :: os.map fun i => o.H 1033 [v.w i, v.w (i + 2)] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [rlR, rlK, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap] at h
  obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have c := coreK_ok (sg := sg) (k := true) h4
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Rl.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, beq_self_eq_true _⟩, sl_ok h2⟩, sl_ok h3⟩, beq_self_eq_true _⟩, beq_iff_eq.2 (c.1 (forall_mem_map.1 s))⟩, ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h1 rfl rfl, rfl⟩⟩, rfl⟩
    · simp only [Rl.inn, rlW, length_map, length_range, map_map, ← tree_val]; exact h0
    · have k := h5 i m
      simp only [lfK, forall_mem_cons, Chk.ok] at k
      refine Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P box _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 k.2.2.2⟩))⟩, ?_⟩
      obtain ⟨a, b, c, -⟩ := k
      cases e : v.b (lf P d g i) <;> rw [e] at a b c <;> simp only [lfW, e]
      · rfl
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, c⟩
  · simp only [rlR, StStep.root, Rl.out, rlW, length_map, length_range, map_map, ← tree_val]
    rw [show map (fun o => v.w (P.lgE + 43 + o + 3)) _ = _ from map_congr_left c.2, show outA (val o) P v d g = (fun x => Lf.out o x) ∘ lfW P v d g from funext fun i => by cases i <;> rfl]; rfl
omit v g in
/-- TALLY, for any number of seats and any state (need n, mask l) handed on by earlier steps: need falls by the number of active seats; active seats carry THE message, climb to THE root and stand at places that differ from each other and from all places in l; idle seats change nothing -/
theorem tally {kr msg y} : ∀ (rs : List (Bool × Rb W × W)) n l, rows o sg d kr msg rs n l = some y → let a := rs.filter (·.1); let p := fun x : Bool × Rb W × W => (x.2.1.place (val o)).toNat
    n.toNat = y.1.toNat + a.length ∧ (a.map p).Nodup ∧ (∀ x ∈ a, sg (x.2.1.key (val o)) msg ∧ (x.2.1.under (val o) kr).2.ok ∧ l.toNat.testBit (p x) = false) ∧ ∀ j, y.2.toNat.testBit j = (l.toNat.testBit j || (a.map p).contains j)
  | [], _, _, e => by cases e; simp
  | (b, r, m) :: rs, n, l, e => by
    simp only [rows, Option.ite_none_right_eq_some, Bool.and_eq_true] at e
    have ih := tally rs _ _ e.2
    cases b
    · exact ih
    obtain ⟨⟨⟨-, e2⟩, e3⟩, -⟩ := e
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at e3
    obtain ⟨⟨⟨u, rfl⟩, p⟩, b, q⟩ := e3
    simp only [ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.or_lt_two_pow l.toNat_lt (Nat.pow_lt_pow_right (by decide) b)), UInt64.toNat_sub_of_le _ _ p, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ih
    obtain ⟨i1, i2, i3, i4⟩ := ih; rw [UInt64.le_iff_toNat_le] at p
    simp only [filter_cons_of_pos, length_cons, map_cons, nodup_cons, forall_mem_cons, mem_map, contains_cons]
    refine ⟨by simp at i1 p; omega, ⟨fun ⟨x, k, z⟩ => (i3 x k).2.2.2 z.symm, i2⟩, ⟨⟨e2, u, q⟩, fun x k => ⟨(i3 x k).1, (i3 x k).2.1, (i3 x k).2.2.1⟩⟩, fun j => ?_⟩
    rw [i4, Bool.or_assoc, Bool.beq_eq_decide_eq, decide_eq_decide.2 eq_comm]
end LedgerRules.RecursiveRows.RecursiveSoundness.Many
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.Many.one_seat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.Many.rl_nat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.Many.rl_ok
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.Many.tally
