import Validator.ValidatorProofs.Fld
import Validator.ValidatorProofs.Sponge
/-! Four rows are one call; boxes, AND rows, paths, reads. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator
/-- The call with input I and 64 bytes of output at bit o of O. -/
def Call (Kn : Str → Prop) (I O : ℕ → F2) (o : ℕ) : Prop := ∀ t i d, d.length ≤ 128 → val d = fld I 0 1024 → fld I 1024 64 = padw t i →
  i + 2 ^ 51 * t < 2 ^ 56 → Kn (frame t i d) ∧ H (frame t i d) = bs O o 64
variable {Kn : Str → Prop} {I O I' O' : ℕ → F2} {o o' : ℕ}
theorem Call.two (h : Call Kn I O o) {t i a b} (la : a.length ≤ 64) (lb : b.length ≤ 64) (ea : val a = fld I 0 512) (eb : val b = fld I 512 512)
    (e : fld I 1024 64 = padw t i) (l : i + 2 ^ 51 * t < 2 ^ 56) : Kn (two t i a b) ∧ H (two t i a b) = bs O o 64 :=
  h t i _ (by simp; omega) (val_cat (m := 512) (n := 512) (by simp; omega) (by rw [val_append, val_zero]; exact ea) eb) e l
theorem Call.move (h : Call Kn I O o) (a : fld I 0 512 = fld I' 0 512) (b : fld I 512 512 = fld I' 512 512) (c : fld I 1024 64 = fld I' 1024 64)
    (d : fld O o 512 = fld O' o' 512) : Call Kn I' O' o' := fun t i s l e e' g =>
  (h t i s l (by rw [e, fld_add I' 0 512 512, ← a]; exact (congrArg _ (congrArg _ b.symm)).trans (fld_add I 0 512 512).symm) (c.trans e') g).imp_right
    (·.trans (bs_ext d))
theorem chi_inv (y : Ix → F2) : Seal.chi (Seal.chiInv y) = y := _root_.funext fun n => (Seal.chi5 (fun i => y (i, n.2)) n.1).2
theorem addRc_eq {s j} (hs : s < 4) (S : Ix → F2) : addRc (rcw s) j S = S + kp.RC (3 * s + j) := _root_.funext fun n => by
  rw [addRc, Pi.add_apply, kp_RC, rcw, Nat.mod_eq_of_lt hs, show (64 * j + n.2.2.1) / 64 = j by omega, show (64 * j + n.2.2.1) % 64 = n.2.2 by omega]
  split <;> simp [*, b2]
theorem fwd_eq {s} (hs : s < 4) {a : Ix → F2} {R : ℕ → F2} (e : (fun n => R (ixN n)) = Seal.chi (kp.L (kp.st a (3 * s)))) :
    fwd kp R (rcw s) = kp.st a (3 * (s + 1)) := by
  simp only [fwd, addRc_eq hs, rnd, Seal.lin_F2, e]; rfl
theorem bits_at (a : St) {l z} (hl : l < 25) (hz : z < 64) : b2 (ubit a[l]! z) = bits a (nIx (64 * l + z)) := by
  rw [bits]; congr 3 <;> simp only [lno, nIx, Fin.val_ofNat] <;> omega
theorem rowsRounds {R : ℕ → ℕ → F2} (j : ∀ s < 3, ∀ n < 1600, view kp (R s) (rcw s) n 1 = view kp (R (s + 1)) (rcw (s + 1)) n 2) :
    ∀ s < 4, (fun n => R s (ixN n)) = Seal.chi (kp.L (kp.st (kp.Bk fun n => R 0 (ixN n)) (3 * s)))
  | 0, _ => by simp [Seal.Kp.st, Seal.Kp.Bk, Seal.lin_F2, chi_inv]
  | s + 1, h => by
    rw [← fwd_eq (by omega) (rowsRounds j s (by omega)), ← chi_inv fun n => R (s + 1) (ixN n)]
    refine congrArg _ (_root_.funext fun n => ?_)
    simpa only [view, nIx_ixN, Seal.lin_F2, LinearEquiv.coe_coe] using (j s (by omega) _ (ixN_lt n)).symm
theorem one_call {a : St} (ha : ∀ n, bits a (nIx n) = I n) (c : ∀ n, 1088 ≤ n → n < 1600 → I n = 0) {t i} {d : Str} (l : d.length ≤ 128)
    (e : val d = fld I 0 1024) (e' : fld I 1024 64 = padw t i) (g : i + 2 ^ 51 * t < 2 ^ 56) : sponge (frame t i d) = ([a], perm a) :=
  frame_one t i l a fun l hl => ubit_ext fun z hz => b2_inj (by
    rw [bits_at a hl hz, ha]
    split
    · rw [ubit_lane _ _ hz, e, ← tb, tb_fld (by omega), zero_add]
    split
    · subst l
      rw [PAD, ubit_ofNat, decide_eq_true hz, Nat.mod_eq_of_lt g, mul_comm (2 ^ 56), Bool.true_and, ← padw, ← e', ← tb, tb_fld hz]
    · rw [ubit_zero]; exact c _ (by omega) (by omega))
theorem out_eq {s : Str} {b : St} (sp : (sponge s).2 = b) (hb : ∀ n, bits b (nIx n) = O n) : H s = bs O 0 64 :=
  lane_ext (by simp) fun i l => ubit_ext fun z hz => b2_inj (by
    rw [H_len] at l
    rw [lane_H _ (by omega), sp, bits_at _ (by omega) hz, ubit_lane _ _ hz, val_bs, hb, ← tb, tb_fld (by omega), zero_add])
theorem call_of {R : ℕ → ℕ → F2} {P : St → Prop} (j : ∀ s < 3, ∀ n < 1600, view kp (R s) (rcw s) n 1 = view kp (R (s + 1)) (rcw (s + 1)) n 2)
    (c : ∀ n, 1088 ≤ n → n < 1600 → bwd kp (R 0) n = 0) (p : ∀ a, (bits a = fun n => R 0 (ixN n)) → P a) :
    Call (fun s => ∀ a ∈ (sponge s).1, P (mid a 0)) (bwd kp (R 0)) (fun n => fwd kp (R 3) (rcw 3) (nIx n)) 0 := by
  intro t i d l e e' g
  obtain ⟨a, ha⟩ := bitsE.surjective (kp.Bk fun n => R 0 (ixN n))
  rw [bitsE_apply] at ha
  have sp := one_call (a := a) (fun n => by rw [ha, bwd]) c l e e' g
  refine ⟨fun b m => ?_, out_eq (congrArg Prod.snd sp) fun n => ?_⟩
  · rw [sp, List.mem_singleton] at m
    exact p _ (by rw [m, bits_mid, ha, ← rowsRounds j 0 (by omega)])
  · show bits (perm a) _ = _
    rw [bits_perm, Seal.Kp.perm, fwd_eq (by omega) (rowsRounds j 3 (by omega)), ha]
theorem mux {D : ℕ → F2} {d} {s : F2} (h : ∀ j < 512, I j + (s * (I j + I (512 + j)) + D (d + j)) = 0) : bs D d 64 = bs I 0 64 ∨ bs D d 64 = bs I 512 64 := by
  have k : ∀ a b c : F2, (a + (0 * (a + b) + c) = 0 → c = a) ∧ (a + (1 * (a + b) + c) = 0 → c = b) := by decide
  rcases (by decide : ∀ p : F2, p = 0 ∨ p = 1) s with rfl | rfl
  exacts [.inl (bs_ext (fld_ext fun j l => ((k ..).1 (h j l)).trans (by rw [zero_add]))), .inr (bs_ext (fld_ext fun j l => (k ..).2 (h j l)))]
theorem climbs {τ} {I O : ℕ → ℕ → F2} {y : ℕ → Str} (hτ : τ < 31) : ∀ n < 64, (∀ t < n, Call Kn (I t) (O t) o ∧ fld (I t) 1024 64 = padw τ (t + 1) ∧
    (y t = bs (I t) 0 64 ∨ y t = bs (I t) 512 64) ∧ y (t + 1) = bs (O t) o 64) → Climbs Kn τ (y 0) n (y n)
  | 0, _, _ => rfl
  | n + 1, l, h => by
    obtain ⟨a, b, c, d⟩ := h n n.lt_succ_self
    have ih := climbs hτ n (by omega) fun t m => h t (by omega)
    obtain ⟨e, f⟩ := a.two (bs_len ..).le (bs_len ..).le (val_bs (I n) 0 64) (val_bs (I n) 512 64) b (by omega)
    exact ⟨_, _, bs_len .., bs_len .., e, d.trans f.symm, by rcases c with q | q <;> rw [q] at ih <;> simp only [ih, true_or, or_true]⟩
theorem Holds.at {ν n r s r' t} (h : Holds ν (cpy n r s r' t)) {j} (l : j < n) : ν r (s + j) = ν r' (t + j) := fld_bit h.cp l
theorem Holds.pad {ν r t i} (h : Holds ν (64, [.cp r 1024, .k (padw t i)])) (l : i + 2 ^ 51 * t < 2 ^ 56) : fld (ν r) 1024 64 = padw t i :=
  h.k.trans (Nat.mod_eq_of_lt (by unfold padw; omega))
namespace Tables
variable {T : Tables} {x : Stmt} {po : ℕ} {w : Fin T.nw → Fin 64 → F2[X]} (k : T.Ok) (sl : ∀ n < T.g.size, T.slot[T.g[n]!]! = n) {h a i : ℕ}
  (ha : a < 64) (hi : i < 32) (has : T.has (128 * h + i) = true)
abbrev Known (T : Tables) (w : Fin T.nw → Fin 64 → F2[X]) (s : Str) : Prop := ∀ a ∈ (sponge s).1, IsRow T w (mid a 0)
include k sl ha hi has
theorem isRow {A : St} (e : bits A = fun n => T.bit w (a, i, 4 * h + 0) (ixN n)) : IsRow T w A := by
  simp only [Tables.has, Bool.and_eq_true, decide_eq_true_eq] at has
  have nb := k.n.2.2.2.1
  have u : ∀ j b, T.cel j b = some (a, i, 4 * h + 0) ↔ j.1 = 56 + T.slot[128 * h + i]! ∧ b.1 = a := fun j b => by
    unfold cel; split
    · rename_i m
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨fun q => ⟨?_, q.1⟩, fun q => ?_⟩
      · rw [← show T.g[j.1 - 56]! = 128 * h + i by omega, sl _ m.2]; omega
      · rw [show j.1 - 56 = T.slot[128 * h + i]! by omega, has.2]; omega
    · simp only [reduceCtorEq, false_iff]; omega
  have lt : 56 + T.slot[128 * h + i]! < T.nw := by unfold nw; omega
  refine ⟨⟨_, lt⟩, ⟨a, ha⟩, by simp [has.1], fun n l => ?_⟩
  rw [bits_at A (by omega) (by omega), Nat.div_add_mod, e]
  simp only [ixN_nIx l, bit, u, show entIx n = some (if n < 1560 then n + 64 else n - 1539) by unfold entIx; split <;> simp [*], Option.elim]
  rw [Fintype.sum_eq_single ⟨_, lt⟩ fun j m => sum_eq_zero fun b _ => if_neg fun q => m (Fin.ext q.1),
    Fintype.sum_eq_single ⟨a, ha⟩ fun b m => if_neg fun q => m (Fin.ext q.2), if_pos ⟨rfl, rfl⟩]
theorem call (f : ∀ f ∈ callL i, Holds (T.nu x po w h a) f.2) :
    Call (T.Known w) (T.nu x po w h a (.loc i 0 3)) (T.nu x po w h a (.loc i 3 4)) 0 := by
  have J : ∀ s, (∀ f ∈ jn i s, Holds (T.nu x po w h a) f.2) → ∀ n < 1600, T.nu x po w h a (.loc i s 1) n = T.nu x po w h a (.loc i (s + 1) 2) n := by
    intro s f n l
    simp only [jn, List.forall_mem_cons] at f
    obtain ⟨j, e⟩ : ∃ j, j < 512 ∧ (n = 0 + j ∨ n = 512 + j ∨ n = 1024 + j) ∨ j < 64 ∧ n = 1536 + j := ⟨n % 512, by omega⟩
    rcases e with ⟨b, rfl | rfl | rfl⟩ | ⟨b, rfl⟩
    exacts [f.1.at b, f.2.1.at b, f.2.2.1.at b, f.2.2.2.1.at b]
  simp only [callL, List.forall_mem_append, List.forall_mem_cons] at f
  refine call_of (R := fun s => T.bit w (a, i, 4 * h + s)) (fun s l => J s ?_) (fun n l l' => ?_) fun A => isRow k sl ha hi has
  · interval_cases s; exacts [f.1, f.2.1, f.2.2.1]
  · obtain ⟨j, e⟩ : ∃ j, j < 448 ∧ n = 1088 + j ∨ j < 64 ∧ n = 1536 + j := ⟨if n < 1536 then n - 1088 else n - 1536, by split <;> omega⟩
    rcases e with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(add_zero _).symm.trans (f.2.2.2.1 j b), (add_zero _).symm.trans (f.2.2.2.2.1 j b)]
end Tables
theorem gap {G0 G1 : ℕ → F2} {s1 s2 : F2} (g : And8 G1) (c1 : s1 * s2 = 0)
    (c2 : ∀ j < 256, I j + (s1 * (I j + I (512 + j)) + (s2 * (I j + I (256 + j)) + (G1 j + (∑ i ∈ range j, G1 (1024 + i) + tb (2 ^ 256 - 1) j)))) = 0)
    (c3 : ∀ j < 256, I (256 + j) + (s1 * (I (256 + j) + I (512 + (256 + j))) + (s2 * (I (256 + j) + I (256 + (256 + j))) +
      (G1 (768 + j) + ∑ i ∈ range j, G1 (1280 + i)))) = 0)
    (d0 : ∀ j < 256, G1 (512 + j) + (∑ i ∈ range j, G1 (1024 + i) + (G0 (1024 + max j 1) + tb 1 j)) = 0)
    (d1 : ∀ j < 256, G1 (256 + j) + (∑ i ∈ range j, G1 (1280 + i) + (G0 (1024 + max j 1) + tb (2 ^ 256 - 2) j)) = 0)
    (d2 : G1 767 + (G1 1279 + (G0 1279 + tb 1 0)) = 0) (d3 : G0 1279 + (G1 511 + G1 1535) = 0) :
    ∃ i < 3, fld I (256 * i) 256 < fld (fun j => G0 (1024 + max j 1) + tb 1 j) 0 256 ∧
      fld (fun j => G0 (1024 + max j 1) + tb 1 j) 0 256 < fld I (256 * (i + 1)) 256 := by
  obtain ⟨i, l, q⟩ : ∃ i < 3, ∀ n, I n + (s1 * (I n + I (512 + n)) + s2 * (I n + I (256 + n))) = I (256 * i + n) := by
    have k : ∀ a b : F2, a + (a + b) = b := by decide
    rcases (by decide : ∀ a b : F2, a * b = 0 → a = 0 ∧ b = 0 ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) _ _ c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨0, by omega, by simp⟩, ⟨1, by omega, by simp [k]⟩, ⟨2, by omega, by simp [k]⟩]
  have t : ∀ j < 256, tb (2 ^ 256 - 2) j = tb 1 j + 1 := by decide +kernel
  have u : tb 1 255 = 0 ∧ tb 1 0 = 1 := by decide +kernel
  have k1 : ∀ a b c d e : F2, (a + (b + (c + (d + (e + 1)))) = 0 → a + (b + c) + 1 = d + e) ∧ (a + (b + (c + (d + e))) = 0 → a + (b + c) = d + e) := by decide
  have k2 : ∀ a b c d : F2, (a + (b + c) = 0 → c = a + b) ∧ (a + (b + (c + (d + 1))) = 0 → c + d + 1 = a + b) ∧
    (a + (b + (c + 0)) = 0 → a + (d + (c + 1)) = 0 → b + d = 1) ∧ (a + (b + (c + (0 + 1))) = 0 → c + (a + d) = 0 → b + d = 1) := by decide
  refine ⟨i, l, ?_, ?_⟩
  · rw [fld_ext (y' := fun j => I (256 * i + j)) (t := 0) fun j _ => by rw [zero_add]]
    refine (less (P := G1) (Q := fun j => G1 (512 + j)) (G := fun j => G1 (1024 + j)) fun j m => ⟨g j (by omega),
      q j ▸ (k1 ..).1 (tb_ones m ▸ c2 j m), (k2 _ _ _ 0).1 (d0 j m)⟩).mp ?_
    rw [sum_range_succ _ 255]
    exact (k2 ..).2.2.1 (u.1 ▸ d0 255 (by omega)) (u.2 ▸ d2)
  · rw [fld_ext (y := I) (y' := fun j => I (256 * i + (256 + j))) (t := 0) fun j _ => by congr 1; omega]
    refine (less (P := fun j => G1 (256 + j)) (Q := fun j => G1 (768 + j)) (G := fun j => G1 (1280 + j)) fun j m => ⟨by
      simpa only [← add_assoc] using g (256 + j) (by omega), (k2 ..).2.1 (t j m ▸ d1 j m), q _ ▸ (k1 ..).2 (c3 j m)⟩).mp ?_
    rw [sum_range_succ _ 255]
    have := d1 255 (by omega)
    rw [t 255 (by omega), u.1] at this
    exact (k2 ..).2.2.2 this d3
theorem top {G0 G2 : ℕ → F2} {f β} (g : And8 G2) (hf : fld G0 1280 64 = f) (hβ : fld G0 1344 64 = β) (le : β ≤ f) (lt : f < 1024)
    (e1 : ∀ j < 64, G2 j + (∑ i ∈ range j, G2 (1024 + i) + (G0 (1280 + j) + tb (2 ^ 64 - 1) j)) = 0)
    (e2 : ∀ j < 64, G2 (512 + j) + (∑ i ∈ range j, G2 (1024 + i) + G0 (1344 + j)) = 0)
    (e3 : ∀ j < 343, ∑ i ∈ range j, G2 (64 + i) + G2 (576 + j) = 0) (e4 : ∀ j < 342, G2 (1088 + j) = 0) (e5 : G2 (918 + 0) = G2 (63 + 0)) :
    ∃ i < 342, ∀ y : ℕ → F2, ∑ i ∈ range 342, y i * G2 (64 + i) = y i := by
  have k : ∀ a b c : F2, (a + (b + (c + 1)) = 0 → c + 1 = a + b) ∧ (a + (b + c) = 0 → c = a + b) ∧ (a + (b + (0 + 1)) = 0 → b ≠ 1 → a = 1) := by decide
  refine (onehot (e := fun i => G2 (64 + i)) fun i l => ?_).2 ((c2 (e3 342 (by omega))).trans (e5.trans ((k _ (∑ i ∈ range 63, G2 (1024 + i)) 0).2.2 ?_ fun q => ?_)))
  · rw [c2 (e3 i (by omega)), ← e4 i l]; simpa only [← add_assoc] using (g (64 + i) (by omega)).symm
  · have := e1 63 (by omega)
    rwa [tb_ones (by omega), ← tb_fld (y := G0) (by omega : 63 < 64), hf, tb, Nat.testBit_lt_two_pow (by omega)] at this
  · have := (less (P := G2) (Q := fun j => G2 (512 + j)) (x := fun j => G0 (1280 + j)) (y := fun j => G0 (1344 + j)) fun j m =>
      ⟨g j (by omega), (k ..).1 (tb_ones (by omega : j < 64) ▸ e1 j (by omega)), (k ..).2.1 (e2 j (by omega))⟩).mp q
    rw [fld_ext (y' := G0) (t := 1280 + 0) fun j _ => by simp, fld_ext (s := 0) (y' := G0) (t := 1344 + 0) fun j _ => by simp,
      fld_sub (s := 1280) (n := 64) 0 (by omega), fld_sub (s := 1344) (n := 64) 0 (by omega), hf, hβ] at this
    omega
/-- A box: the call on row y, and the half D of its input. -/
def Box (Kn : Str → Prop) (y D : ℕ → F2) : Prop := Call Kn y y 1088 ∧ (bs D 0 64 = bs y 0 64 ∨ bs D 0 64 = bs y 512 64)
variable {ν : Row → ℕ → F2} (vw : ∀ i s n, ν (.loc i s 5) n = ν (.loc i s 0) 1663 * (ν (.loc i s 3) n + ν (.loc i s 3) (512 + n)) ∧
  ν (.loc i s 6) n = ν (.loc i s 0) 1662 * (ν (.loc i s 3) n + ν (.loc i s 3) (256 + n)) ∧ ν (.loc i s 7) n = ν (.loc i s 0) 1663 * ν (.loc i s 0) 1662 ∧
  ν (.loc i s 8) n = ν (.loc i s 0) n * ν (.loc i s 0) (512 + n))
include vw
theorem mux' {i r} (h : Holds ν (512, [.cp (.loc i 0 3) 0, .cp (.loc i 0 5) 0, .cp r 0])) :
    bs (ν r) 0 64 = bs (ν (.loc i 0 3)) 0 64 ∨ bs (ν r) 0 64 = bs (ν (.loc i 0 3)) 512 64 :=
  mux (s := ν (.loc i 0 0) 1663) fun j l => by simpa [Src.ev, vw] using h j l
theorem box {i} (c : Call Kn (ν (.loc (i + 1) 0 3)) (ν (.loc (i + 1) 3 4)) 0) (f : ∀ f ∈ boxL i, Holds ν f.2) : Box Kn (ν (.loc i 0 0)) (ν (.loc i 3 0)) := by
  simp only [boxL, List.forall_mem_append, List.forall_mem_cons] at f
  obtain ⟨-, a, b, d, e, g, -⟩ := f
  exact ⟨c.move a.cp b.cp d.cp e.cp, (mux' vw g).imp (·.trans (bs_ext a.cp)) (·.trans (bs_ext b.cp))⟩
theorem and8 {i s} (f : Holds ν (andL i s).2) : And8 (ν (.loc i s 0)) := fun n l => (f.at l).symm.trans (by rw [zero_add, (vw ..).2.2.2])
/-- A read: if the note was born by era f, its name lies in a gap below one of the tops. -/
theorem read {e0 f β : ℕ} {tw : ℕ → ℕ} {A B : Str} (c : ∀ i < 22, Call Kn (ν (.loc i 0 3)) (ν (.loc i 3 4)) 0) (F : ∀ f ∈ readL, Holds ν f.2)
    (root : ∀ j < 512, ν (.loc 21 3 4) j + tb e0 j = ∑ i ∈ range 342, tb (e0 ^^^ tw i) j * ν (.loc 22 2 0) (64 + i))
    (hf : fld (ν (.loc 22 0 0)) 1280 64 = f) (hβ : fld (ν (.loc 22 0 0)) 1344 64 = β) (le : β ≤ f) (lt : f < 1024) (lA : A.length ≤ 64) (lB : B.length ≤ 64)
    (eA : val A = fld (ν (.loc 22 0 0)) 0 512) (eB : val B = fld (ν (.loc 22 0 0)) 512 512) :
    ∃ k : ℕ → Str, (∀ i < 4, (k i).length = 32) ∧ (∃ i < 3, val (k i) < val (name (H (two 10 f A B))) ∧ val (name (H (two 10 f A B))) < val (k (i + 1))) ∧
      Kn (frame 24 0 (k 0 ++ k 1 ++ k 2 ++ k 3)) ∧ ∃ i < 342, Climbs Kn 25 (H (frame 24 0 (k 0 ++ k 1 ++ k 2 ++ k 3))) 19 (bs (tb (tw i)) 0 64) := by
  simp only [readL, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, upL, List.mem_range] at F
  obtain ⟨⟨a0, a1, a2, b0, b1, b2, b3, c0, c1, c2', c3, g1, g2, d0, d1, d2, d3, e1, e2, e3, e4, e5, -⟩, -, up⟩ := F
  replace g1 := and8 vw g1; replace g2 := and8 vw g2
  have n0 := ((c 0 (by omega)).two (t := 10) (i := f) lA lB (eA.trans a0.cp.symm) (eB.trans a1.cp.symm) (by
    rw [a2.ck, hf]; revert lt; clear * -; revert f; decide +kernel) (by omega)).2
  have n1 := ((c 1 (by omega)).two (t := 12) (i := 0) (a := H (two 10 f A B)) (b := []) (H_len _).le (by simp) (by rw [n0, val_bs]; exact b0.cp.symm)
    b1.z.symm (b2.pad (by omega)) (by omega)).2
  have nm := val_nmf (X := H (two 12 0 (H (two 10 f A B)) [])) (y := ν (.loc 22 0 0)) (s := 1024) (by rw [n1, take_bs 32 (by omega), val_bs]; exact b3.cp)
  rw [name, nm]
  simp only [Holds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero, zero_add, vw, Nat.lt_one_iff, forall_eq]
    at c1 c2' c3 d0 d1 d2 d3 e1 e2 e3 e4
  have e5 := e5.at one_pos
  have c2 := c 2 (by omega)
  have cl := climbs (Kn := Kn) (o := 0) (τ := 25) (I := fun t => ν (.loc (t + 3) 0 3)) (O := fun t => ν (.loc (t + 3) 3 4)) (y := fun t => bs (ν (.loc (t + 2) 3 4)) 0 64)
    (by omega) 19 (by omega) fun t l => ⟨c _ (by omega), (up t l).1.pad (by omega), mux' vw (up t l).2.1, rfl⟩
  obtain ⟨k1, k2⟩ := c2 24 0 (bs (ν (.loc 2 0 3)) 0 32 ++ bs (ν (.loc 2 0 3)) 256 32 ++ bs (ν (.loc 2 0 3)) 512 32 ++ bs (ν (.loc 2 0 3)) 768 32) (by simp)
    (val_cat (m := 768) (n := 256) (by simp) (val_cat (m := 512) (n := 256) (by simp) (val_cat (m := 256) (n := 256) (by simp) (val_bs ..) (val_bs ..))
      (val_bs ..)) (val_bs ..)) (c0.pad (by omega)) (by omega)
  refine ⟨fun i => bs (ν (.loc 2 0 3)) (256 * i) 32, fun _ _ => bs_len .., ?_, k1, ?_⟩
  · simp only [val_bs]; exact gap g1 c1 c2' c3 d0 d1 d2 d3
  · obtain ⟨i, l, q⟩ := top g2 hf hβ le lt e1 e2 e3 e4 e5
    refine ⟨i, l, ?_⟩
    rw [← show bs (ν (.loc 21 3 4)) 0 64 = _ from bs_ext (fld_ext fun j m => by
      have := root j m
      rw [q, tb_xor, add_comm] at this
      simpa using this)]
    exact k2 ▸ cl
end ByteValidator
