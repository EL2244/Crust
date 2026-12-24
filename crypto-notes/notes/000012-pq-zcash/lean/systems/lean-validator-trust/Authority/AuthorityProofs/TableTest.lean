import Authority.AuthorityProofs.ByteField
import Authority.ApprovalTables.AesTable
import Validator.Spec
/-! A table that passes its test holds iff the port is the link of the keys on its wires. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.ApprovalWords
open Fast
attribute [local irreducible] tab ByteValidator.sum S8 ZE sbox inv8 gm
theorem lift_cons (b : V) (z f) : lift b (z :: f) = S8[z.2]! * b[z.1]! + lift b f := by simp [lift, lsum_sum]
theorem lift_add (b : V) : ∀ n (x y : Fm), lift b (addF n x y).toN = lift b x.toN + lift b y.toN := by
  intro n x y
  fun_induction addF n x y with
  | case1 n x a y c _ ih => simp only [Fm.toN, List.map_cons, lift_cons] at ih ⊢; rw [ih]; ring
  | case2 n x a y c _ _ ih => simp only [Fm.toN, List.map_cons, lift_cons] at ih ⊢; rw [ih]; ring
  | case3 n x a y c _ _ e ih =>
    simp only [Fm.toN, List.map_cons, lift_cons] at ih ⊢
    rw [ih, e, show x.1 = y.1 by omega, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  | case4 n x a y c _ _ _ ih =>
    simp only [Fm.toN, List.map_cons, lift_cons] at ih ⊢
    rw [ih, S8_b, S8_b, S8_b, s8_xor, show x.1 = y.1 by omega]; ring
  | case5 => simp [lift, lsum_sum, Fm.toN]
theorem ckw_bytes (s : Str) (i) : ckw s i = ∑ p ∈ range 16, ZE[8 * p]! * s8 s[16 * i + p]! := by
  rw [ckw, phi, linMap, linN_eq, sum_blk 8 _ 16]
  refine sum_congr rfl fun p m => ?_
  rw [s8, span_eq, mul_sum]
  refine sum_congr rfl fun u l => ?_
  have m := mem_range.1 m; have l := mem_range.1 l
  rw [mul_smul_comm, ze_mul8 m l, bit_word _ _ (by omega), show 128 * i + (8 * p + u) = 8 * (16 * i + p) + u by omega]
  exact congrArg (· • _) (tb_get s _ l).symm
theorem flat_get (f : ℕ → Str) (h : ∀ j, (f j).length = 16) : ∀ n, ((List.range n).flatMap f).length = 16 * n ∧
    ∀ {j p}, j < n → p < 16 → ((List.range n).flatMap f)[16 * j + p]? = (f j)[p]?
  | 0 => ⟨rfl, nofun⟩
  | n + 1 => by
    obtain ⟨l, ih⟩ := flat_get f h n
    rw [List.range_succ, List.flatMap_append, List.length_append, l, List.flatMap_singleton, h]
    refine ⟨rfl, fun {j p} a b => ?_⟩
    rw [List.getElem?_append, l]
    split
    · exact ih (by omega) b
    · rw [show j = n by omega, Nat.add_sub_cancel_left]
theorem ckw_lk (hm k Y : Str) {j} (h : j < 7) : ckw (lk hm k Y) j = ckw (aes k (blk j)) 0 + ∑ i ∈ range 3, ckw hm (i + j) * ckw Y i := by
  have : ∀ x : F, ckw x.bytes 0 = phi x := fun x => congrArg phi (wordEquiv.right_inv x)
  rw [ckw_bytes, sum_congr rfl fun p m => by rw [lk, List.getElem!_eq_getElem?_getD, (flat_get _ (fun _ => bytes_len _) 7).2 h (mem_range.1 m),
    ← List.getElem!_eq_getElem?_getD]]
  have e := fun s => ckw_bytes s 0
  simp only [mul_zero, zero_add] at e
  rw [← e, this, ← phiE_apply, map_add, ← phiE_symm, LinearEquiv.apply_symm_apply, sum_eq, phiE_apply]; rfl
theorem vk_get (z : Str) {j p} (h : j < 3) (l : p < 16) : (vk z)[16 * j + p]! = if j = 2 ∧ p = 15 then 0 else (aes z (blk j))[p]! := by
  have := flat_get (fun j => aes z (blk j)) (fun _ => aes_len _ _) 3
  rw [vk, List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_take, this.1]
  split
  · rw [if_neg (by omega), List.getElem?_take_of_lt (by omega), this.2 h l, List.getElem!_eq_getElem?_getD]
  · rw [if_pos (by omega), show 16 * j + p - min 47 (16 * 3) = 0 by omega]; rfl
section
variable {T : ApTab} {b : V} {v : ℕ → Byte} (hb : ∀ i < 2176, b[i]! = s8 (v i)) (h1 : b[2176]! = 1) (g : ∀ u < 2112, linv b[u]! = (lift b T.forms[u]!)⁻¹)
  (ix : List (ℕ × ℕ) → ℕ)
def R (b : V) (f : Option Fm) (y : Byte) : Prop := ∀ x ∈ f, lift b x.toN = s8 y
local notation "o" => T.sym ix
def RL (T : ApTab) (ix : List (ℕ × ℕ) → ℕ) (b : V) (a : List (Option Fm)) (s : Str) : Prop := ∀ i, R b ((T.sym ix).nth a i) s[i]!
theorem R.xor {f f' y y'} (h : R b f y) (h' : R b f' y') : R b ((o).xor f f') (y ^^^ y') := by
  rcases f with _ | f <;> rcases f' with _ | f' <;> rintro _ ⟨⟩
  rw [lift_add, h _ rfl, h' _ rfl, s8_xor]
theorem R.xt {f y} (h : R b f y) : R b ((o).xt f) (xt y) := by
  rcases f with _ | f <;> rintro _ ⟨⟩
  rw [s8_xt, ← h _ rfl]
  simp only [lift, lsum_sum, Fm.toN, List.map_map, Function.comp_def, S8_b, s8_xt, mul_assoc, List.sum_map_mul_left]
theorem R.nil : R b ((o).cst 0) 0 := by rintro _ ⟨⟩; exact s8_zero.symm
theorem RL.map {f : ℕ → Option Fm} {y : ℕ → Byte} {n} (h : ∀ i < n, R b (f i) (y i)) : RL T ix b ((List.range n).map f) ((List.range n).map y) := fun i => by
  by_cases l : i < n
  · simpa [Ops.nth, l] using h i l
  · simpa [Ops.nth, l] using R.nil ix
include h1
theorem R.cst (c) : R b ((o).cst c) c := by
  rintro _ ⟨⟩
  split
  · rw [‹c = 0›]; exact s8_zero.symm
  · simp [Fm.toN, lift, lsum_sum, h1, S8_b]
include hb g
theorem R.sub {f y} (h : R b f y) : R b ((o).sub f) (sbox y) := by
  rcases f with _ | f <;> intro x m
  · cases m
  obtain ⟨⟨l, e⟩, rfl⟩ := Option.ite_none_right_eq_some.1 m |>.imp_right Option.some.inj
  have := g _ l
  rw [e, h _ rfl, hb _ (by omega), gate_iff] at this
  simp only [Fm.toN, List.map_cons, lift_cons, S8_b, s8_one, h1]
  rw [← Fm.toN, hb _ (by omega), this, s8_xor, one_mul, mul_one, add_assoc, ← add_assoc (s8 (99 : Byte).1), CharTwo.add_self_eq_zero, zero_add]
  exact add_zero _
omit hb g h1 in
theorem R.kcol {a s t y w} (h : RL T ix b a s) (k : R b t y) : ∀ c, R b ((o).kcol a t w c) (Fast.kcol s y w c)
  | 0 => (h _).xor ix k
  | c + 1 => (h _).xor ix (R.kcol h k c)
variable {a : List (Option Fm)} {k : Str} (h : RL T ix b a k)
include h
theorem RL.keys : ∀ r, RL T ix b ((o).keys a r).1 (Fast.keys k r).1 ∧ RL T ix b ((o).keys a r).2 (Fast.keys k r).2
  | 0 => ⟨fun i => by
      by_cases l : i < 16
      · simpa [Ops.keys, Fast.keys, Ops.nth, l, List.getElem?_take] using h i
      · simpa [Ops.keys, Fast.keys, Ops.nth, l, List.getElem?_take] using R.nil ix, fun i => by simpa [Ops.keys, Fast.keys, Ops.nth] using h (16 + i)⟩
  | r + 1 => ⟨(RL.keys r).2, .map ix fun _ _ => R.kcol ix (RL.keys r).1 ((((RL.keys r).2 _).sub hb h1 g ix).xor ix (.cst h1 ix _)) _⟩
attribute [local irreducible] Ops.keys Fast.keys ApTab.sym List.range Ops.nth in
theorem RL.ast (x : Str) : ∀ r, RL T ix b ((o).ast a x r) (Fast.ast k x r)
  | 0 => .map ix fun _ _ => (h _).xor ix (.cst h1 ix _)
  | r + 1 => by
    have s := RL.map ix (T := T) (n := 16) fun i _ => (RL.ast x r ((i + 4 * (i % 4)) % 16)).sub hb h1 g ix
    rw [Ops.ast, Fast.ast]
    refine RL.map ix fun i _ => ((h.keys hb h1 g ix (r + 1)).1 _).xor ix ?_
    split
    exacts [s _, (((s _).xor ix (s _)).xt ix).xor ix ((s _).xor ix ((s _).xor ix (s _)))]
end
def keyAt (v : ℕ → Byte) (n : ℕ) : Str := (List.range 32).map fun i => v (n + i)
variable {T : ApTab} {hm : Str} (t : T.test hm)
include t
theorem test_ok : Ok T ∧ T.cl.size = 28 ∧ T.hm.take 144 = hm.take 144 ∧ (∀ u : ℕ, ∀ z ∈ T.forms[u]!, z.1 ≤ 2176 ∧ z.2 < 256) ∧
    (∃ ix, T.groups ix) ∧ (T.known 16).all id := by
  simp only [ApTab.test, Bool.and_eq_true, beq_iff_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := t
  refine ⟨⟨a, b, fun i l => ?_⟩, c, d, fun u => by simpa using all_get e rfl u, ⟨_, f⟩, g⟩
  have := of_all f (c ▸ l)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  omega
attribute [local irreducible] Ops.ast aes in
/-- On bytes that meet the gates, the claims are the words of the link. -/
theorem holds_iff {b : V} {v : ℕ → Byte} (hb : ∀ i < 2176, b[i]! = s8 (v i)) (h1 : b[2176]! = 1) (g : ∀ u < 2112, linv b[u]! = (lift b T.forms[u]!)⁻¹) (c) :
    Holds T b c ↔ ∀ i < 7, c i = ckw (lk hm (keyAt v 2144) (vk (keyAt v 2112))) i := by
  obtain ⟨-, n, e, -, ⟨ix, f⟩, -⟩ := test_ok t
  refine (and_iff_right g).trans (forall₂_congr fun i l => Eq.congr_right ?_)
  have k : ∀ n ≤ 2144, ∀ x p, R b ((T.sym ix).nth ((T.sym ix).ast (ApTab.key n) x 14) p) (aes (keyAt v n) x)[p]! := fun n m x => by
    rw [aes_eq_fast]; unfold Fast.aes
    refine RL.ast hb h1 g ix (.map ix fun i l => ?_) x 14
    rintro _ ⟨⟩
    simp only [Fm.toN, List.map_cons, lift_cons, S8_b, s8_one, one_mul, hb (n + i) (by omega)]
    exact add_zero _
  have q : ∀ q < 28, T.cl[q]! = q / 4 ∧ mu T q * (ByteValidator.sum 16 fun p => ZE[8 * p]! * lift b T.forms[2112 + 16 * q + p]!) =
      if q % 4 = 0 then ckw (aes (keyAt v 2144) (blk (q / 4))) 0 else ckw hm (q % 4 - 1 + q / 4) * ckw (vk (keyAt v 2112)) (q % 4 - 1) := fun q m => by
    have := of_all f m
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at this
    obtain ⟨⟨a, u⟩, w⟩ := this
    refine ⟨a, ?_⟩
    rw [mu, u, sum_eq]
    split
    · rw [if_pos rfl, one_mul, ckw_bytes]
      refine sum_congr rfl fun p m => ?_
      have := w p (mem_range.1 m)
      rw [if_neg (by omega), if_pos ‹_›] at this
      obtain ⟨x, y, z⟩ := Option.map_eq_some_iff.1 this.symm
      rw [← z, k _ le_rfl _ _ x y, mul_zero, zero_add]
    · rw [if_neg (by unfold NOL; omega), ckw_bytes (vk _)]
      refine congrArg₂ _ (congrArg phi ?_) (sum_congr rfl fun p m => ?_)
      · have : ∀ s : Str, ∀ j < 9, F.word s j = F.word (s.take 144) j := fun s j l => by rw [F.word, F.word, lane_take _ (by omega), lane_take _ (by omega)]
        rw [this _ _ (by omega), e, ← this _ _ (by omega)]
      have := w p (mem_range.1 m)
      rw [vk_get _ (by omega) (mem_range.1 m)]
      split
      · rw [if_pos (by omega)] at this
        rw [Option.some.inj this, s8_zero]; rfl
      · rw [if_neg (by omega), if_neg ‹_›] at this
        obtain ⟨x, y, z⟩ := Option.map_eq_some_iff.1 this.symm
        rw [← z, k _ (by omega) _ _ x y]
  rw [n, sum_eq, sum_congr rfl fun j m => by rw [(q j (mem_range.1 m)).1, (q j (mem_range.1 m)).2], ckw_lk _ _ _ l]
  interval_cases i <;> simp [sum_range_succ, add_assoc]
end ByteValidator.ApprovalWords
