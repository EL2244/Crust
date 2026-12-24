import CommitFirst.AdmissionCheck
import LayoutCheckers.GateTableBlake3Soundness
/-! Soundness of the gate check: a dump that passes gateF makes every carry true and o the output of BLAKE3, with the adder rows. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField CompiledCircuits BlakeCompression Bits LayoutChecks
variable {b : ByteArray} {d : Dp} {Wk : Nat → K} {e : Nat → Bool}
theorem xr_false : ∀ l : List Bool, (∀ a ∈ l, a = false) → xr l = false
  | [], _ => rfl
  | a :: l, e' => by rw [xr, List.foldr_cons, ← xr, xr_false l fun c m => e' c (by simp [m]), e' a (by simp)]; rfl
theorem outF_bit (t) {z} (c : z < 64) : (outF b d Wk t).getLsbD z = rowF b d Wk (OPF t z) := by
  rw [outF, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some]
theorem bitF_io {j i} (a1 : 166 ≤ j) (a2 : j < 193) (a3 : i < 64) (a4 : j < 180 ∨ 188 ≤ j) : bitF b d Wk (64 * (j - 122) + i) = (Wk (vwd (j - 122))).getLsbD i := by
  have w : ∀ j < 193, 166 ≤ j → j < 180 ∨ 188 ≤ j → vwd (j - 122) < 64 := by decide +kernel
  rw [bitF, xr_false _ fun a m => by
      obtain ⟨k, p, rfl⟩ := List.mem_map.1 m
      rw [decide_eq_false (by omega)]; rfl,
    show (64 * (j - 122) + i) / 64 = j - 122 by omega, show (64 * (j - 122) + i) % 64 = i by omega, decide_eq_true ⟨by omega, by omega, w j a2 a1 a4⟩]; simp
variable (b d Wk) in
structure Val (e : Nat → Bool) : Prop where
  x : ∀ a c, e (a ^^^ c) = (e a ^^ e c)
  z : e 0 = false
  t : ∀ {l p}, l < 4 → p < 4096 → e (tv l p) = (isO p && rowF b d Wk (plc l p))
  b : ∀ {c}, 4096 < c → c ≤ 21248 → e (2 ^ (if c < 10497 then c - 4097 else c + 12287)) = bitF b d Wk (c - 4097)
variable (b d Wk) in
theorem val_ex : ∃ e, Val b d Wk e := by
  obtain ⟨n, h⟩ : ∃ n, 40000 ≤ n := ⟨_, Nat.le_refl _⟩
  refine ⟨(evN (fun j => if j < 6400 then bitF b d Wk j else if j < 22784 then isO ((j - 6400) % 4096) && rowF b d Wk (plc ((j - 6400) / 4096) ((j - 6400) % 4096)) else bitF b d Wk (j - 16384)) · n),
    fun _ _ => evN_xor .., by simpa using evN_xor _ 0 0 n, fun {l p} a c => ?_, fun {c} a k => ?_⟩
  · rw [tv, evN_pow, if_neg (by omega), if_pos (by omega), decide_eq_true (by omega), show (6400 + 4096 * l + p - 6400) / 4096 = l by omega,
      show (6400 + 4096 * l + p - 6400) % 4096 = p by omega, Bool.true_and]
  · rw [evN_pow]
    by_cases p : c < 10497
    · rw [if_pos p, if_pos (by omega), decide_eq_true (by omega), Bool.true_and]
    · rw [if_neg p, if_neg (by omega), if_neg (by omega), decide_eq_true (by omega), Bool.true_and, show c + 12287 - 16384 = c - 4097 by omega]
theorem masksF_ok (V : Val b d Wk e) : ∀ n, (masksF b d n).size = n ∧ ∀ c, e (nmF (masksF b d n) c) = if c < 21249 + n then nodeF b d Wk c else false
  | 0 => ⟨rfl, fun c => by
    rw [nmF, nodeF]
    by_cases p : c ≤ 21248
    · rw [if_pos p, if_pos (show c < 21249 + 0 by omega)]
      by_cases q : c ≤ 4096
      · rw [if_pos q, if_pos q]; exact V.z
      · rw [if_neg q, if_neg q, if_pos p]; exact V.b (by omega) p
    · rw [if_neg p, if_neg (show ¬ c < 21249 + 0 by omega), show ∀ i, (masksF b d 0).getD i 0 = 0 from fun _ => rfl]; exact V.z⟩
  | n + 1 => by
    obtain ⟨s, h⟩ := masksF_ok V n
    refine ⟨by simp [masksF, s], fun c => ?_⟩
    by_cases k : c = 21249 + n
    · rw [if_pos (by omega), nodeF, if_neg (by omega), if_neg (by omega), nmF, if_neg (by omega), masksF,
        Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (by omega), Option.getD_some, V.x, V.x, h, h, h, k,
        show d.DG[0]! + (21249 + n) - 21248 = d.DG[0]! + n + 1 by omega]
    · rw [show nmF (masksF b d (n + 1)) c = nmF (masksF b d n) c by
        unfold nmF; split; rfl
        rw [masksF, Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg (by omega), Array.getD_eq_getD_getElem?], h]
      exact if_congr (by omega) rfl rfl
theorem om_ok (V : Val b d Wk e) {t i} (a : t < 8) (c : i < 64) : e (om b d t i) = rowF b d Wk (OPF t i) := by
  have x : ∀ l : List Nat, (∀ k ∈ l, k < 32) → e ((l.map fun k => if wd b (d.o + 2768 + k) = 64 * t + i then tv 3 (3520 + k) else 0).foldr (· ^^^ ·) 0) = false := fun l e' => by
    induction l with
    | nil => exact V.z
    | cons a l ih =>
      have := e' a (by simp)
      rw [List.map_cons, List.foldr_cons, V.x, ih fun c m => e' c (by simp [m]), apply_ite (e), V.z,
        V.t (by omega) (by omega), isO, decide_eq_false (by omega)]
      simp
  have w : ∀ t < 8, ∀ i < 64, OP t (i / 4) < 4096 ∧ isO (OP t (i / 4)) = true ∧ plc (i % 4) (OP t (i / 4)) = OPF t i := by decide +kernel
  rw [om, V.x, x _ (by simp), V.t (by omega) (w t a i c).1, (w t a i c).2.1, (w t a i c).2.2]; simp
/-- **soundness of gateF** -/
theorem gateF_sound (h : gateF b d = true) (G : GatesF b d Wk) : GateSpec false Wk (outF b d Wk) := by
  obtain ⟨e, V⟩ := val_ex b d Wk
  simp only [gateF, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine spec_of (e := e) ⟨V.x, fun l p => ?_⟩ (fun j i a1 a2 a3 a4 => ?_) (fun t a i c => by rw [om_ok V a c, outF_bit t c]) h.2
  · generalize plc l p = p
    have n : p < 11584 → ∀ k < 3, e (nmF (masksF b d (min (wd b d.DG[0]!) 100000)) (dg b d 0 k p) ^^^ nmF (masksF b d (min (wd b d.DG[0]!) 100000)) (dg b d 0 3 p)) = frm b d Wk k p := fun c k q => by
      rw [V.x, (masksF_ok V _).2, (masksF_ok V _).2, if_pos (by have := h.1 k (by omega) p c; omega), if_pos (by have := h.1 3 (by omega) p c; omega), frm]
    have y : ∀ x y : Bool, x = (y ^^ (x ^^ y)) := by decide
    unfold factF; dsimp only
    split
    · next r =>
      have c : p < 11584 := (of_decide_eq_true r).1
      have := G p r
      rw [n c 0 (by omega), n c 1 (by omega), n c 2 (by omega)]; exact bne_eq_false_iff_eq.1 this
    split
    · have c : p < 11584 := by omega
      rw [n c 0 (by omega), n c 1 (by omega), V.x, n c 2 (by omega), om_ok V (by omega) (by omega), show OPF _ _ = p by unfold OPF; split <;> omega]; exact y ..
    split
    · have c : p < 11584 := by omega
      rw [n c 0 (by omega), n c 1 (by omega), V.x, n c 2 (by omega), om_ok V (by omega) (by omega), show OPF _ _ = p by unfold OPF; split <;> omega]; exact y ..
    · simp [V.z]
  · have a4 : j < 180 ∨ 188 ≤ j := by simpa using a4
    have := V.b (c := 64 * (j - 122) + i + 4097) (by omega) (by omega)
    rw [if_pos (by omega), Nat.add_sub_cancel] at this
    rw [LayoutChecks.io.eq_1, this, bitF_io a1 a2 a3 a4, zOf, if_neg (by omega)]
end CommitFirst
#print axioms CommitFirst.gateF_sound
