import WalletProgram.SetupOneRow
import WalletProgram.PureBlocks
/-! The header codec, from putN's own equation. -/
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits List Codec
attribute [local irreducible] put64 at64
/-- putN's equation -/
theorem putN_eq (n b) : putN n b = if n < 128 then b.push n.toUInt8 else putN (n / 128) (b.push (n % 128 + 128).toUInt8) := by rw [putN]
abbrev bl (b : ByteArray) := b.data.toList
theorem bl_push (b x) : bl (ByteArray.push b x) = bl b ++ [x] := by cases b; simp [bl, ByteArray.push]
theorem bl_n (n) : ∀ b, bl (putN n b) = bl b ++ nB n := by
  induction n using Nat.strongRecOn with | _ n i => intro b; rw [putN_eq, nB]; split; exact bl_push ..; rw [i _ (by omega), bl_push, append_assoc]; rfl
theorem bl_64 (x b) : bl (put64 x b) = bl b ++ toLE 8 x.toNat := by
  simp only [put64, bl_push, append_assoc, toLE, cons_append, nil_append, append_cancel_left_eq, cons.injEq, ← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.mod_mod]
  simp
theorem le_app (b m) : ∀ a n, n < 256 ^ a → toLE (a + b) (n + 256 ^ a * m) = toLE a n ++ toLE b m
  | 0, n, h => by simp [show n = 0 by omega, toLE]
  | a + 1, n, h => by
    rw [Nat.add_right_comm, toLE, toLE, Nat.pow_succ, Nat.mul_right_comm, show (n + 256 ^ a * m * 256) / 256 = n / 256 + 256 ^ a * m by omega, le_app b m a _ (by omega), show (n + 256 ^ a * m * 256) % 256 = n % 256 by omega]; rfl
def w4 (w : W) : Bytes := toLE 8 w.a.toNat ++ (toLE 8 w.b.toNat ++ (toLE 8 w.c.toNat ++ toLE 8 w.d.toNat))
theorem w4_eq (w : W) : toLE 32 w.toNat = w4 w := by
  rw [w4, ← le_app 8 _ 8 _ w.c.toNat_lt, ← le_app _ _ 8 _ w.b.toNat_lt, ← le_app _ _ 8 _ w.a.toNat_lt]; congr 1; simp only [W4.toNat, limbs]; omega
theorem bl_w (w b) : bl (putW w b) = bl b ++ w4 w := by simp only [putW, bl_64, w4, append_assoc]
theorem bl_hdr (h : WalletNet.Hdr) : bl (enc h) = w4 h.parent ++ (nB h.height ++ (nB h.miner.toUTF8.size ++ (bl h.miner.toUTF8 ++ (w4 h.nonce ++ (w4 h.wtx ++ (w4 h.anc ++ w4 h.laneH)))))) := by
  cases h; simp only [enc, Cod.put, putHdr]
  simp only [bl_w]; simp only [bl, ByteArray.data_append, Array.toList_append]; simp only [bl_n, bl_w, append_assoc]; rfl
/-- r reads l as x, wherever it stands -/
def Rds {α} (r : WalletNet.Rd α) (l : Bytes) (x : α) : Prop := ∀ p s : Bytes, r ⟨(p ++ (l ++ s)).toArray⟩ p.length = some (x, p.length + l.length)
theorem Rds.bind {α β} {r : WalletNet.Rd α} {f : α → WalletNet.Rd β} {l m x y} (a : Rds r l x) (b : Rds (f x) m y) : Rds (r >>= f) (l ++ m) y := fun p s => by
  have := b (p ++ l) s; show (r _ _ >>= fun z => f z.1 _ z.2) = _; rw [append_assoc, a]; simpa [Nat.add_assoc] using this
theorem get_at (p l : Bytes) (i) : ByteArray.get! ⟨(p ++ l).toArray⟩ (p.length + i) = l[i]! := by simp [ByteArray.get!, getElem?_append_right]
theorem rd_byte (x) : Rds byte [x] x := fun p s => by have := get_at p ([x] ++ s) 0; simp_all [byte, ByteArray.size, at8_eq]
theorem rd_n : ∀ f n, n < 128 ^ f → 0 < f → Rds (getN f) (nB n) n
  | f + 1, n, h, _ => by
    intro p s; rw [nB]; split
    · have g := get_at p ([.ofNat n] ++ s) 0; rw [Nat.add_zero, ← at8_eq] at g
      unfold getN; rw [if_neg (by simp [ByteArray.size]), g]; simp [Nat.mod_eq_of_lt (show n < 256 by omega), *]
    · have g := get_at p (.ofNat (n % 128 + 128) :: nB (n / 128) ++ s) 0; rw [Nat.add_zero p.length, ← at8_eq] at g
      have r := rd_n f (n / 128) (by omega) (by cases f; omega; omega) (p ++ [.ofNat (n % 128 + 128)]) s
      rw [append_assoc, length_append, length_singleton, singleton_append] at r
      obtain ⟨k, e⟩ : ∃ k, n / 128 = k + 1 := ⟨n / 128 - 1, by omega⟩
      unfold getN; rw [if_neg (by simp [ByteArray.size]), g]; simp only [cons_append, getElem!_cons_zero, UInt8.toNat_ofNat']
      rw [if_neg (by omega), r, e]; simp only [length_cons]; congr 2 <;> omega
theorem or_sh (a : UInt64) (y : UInt8) (k : UInt64) (l : k.toNat ≤ 56) (h : a.toNat < 2 ^ k.toNat) : (a ||| y.toUInt64 <<< k).toNat = a.toNat + 2 ^ k.toNat * y.toNat := by
  have : y.toNat * 2 ^ k.toNat < 2 ^ 8 * 2 ^ 56 := Nat.mul_lt_mul_of_lt_of_le y.toNat_lt (Nat.pow_le_pow_right (by decide) l) (by decide)
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by omega : k.toNat < 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]
theorem at_le (x : UInt64) (p s) : at64 ⟨(p ++ (toLE 8 x.toNat ++ s)).toArray⟩ p.length = x := by
  have := x.toNat_lt; have z := get_at p (toLE 8 x.toNat ++ s) 0; rw [Nat.add_zero] at z
  simp only [at64, at8_eq, get_at, z]; simp only [toLE, cons_append, getElem!_cons_zero, getElem!_cons_succ]; rw [← UInt64.toNat_inj]
  repeat' first | rw [or_sh] | decide
  all_goals simp only [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.mod_mod]; omega
theorem rd_w (w : W) : Rds getW (w4 w) w := fun p s => by
  have n (k) : (toLE 8 k).length = 8 := rfl
  have a := at_le w.a p; have b := at_le w.b (p ++ toLE 8 w.a.toNat); have c := at_le w.c (p ++ toLE 8 w.a.toNat ++ toLE 8 w.b.toNat); have d := at_le w.d (p ++ toLE 8 w.a.toNat ++ toLE 8 w.b.toNat ++ toLE 8 w.c.toNat)
  simp only [length_append, n, append_assoc, Nat.add_assoc, Nat.reduceAdd] at a b c d; simp only [getW, w4, append_assoc, a, b, c, d]; rw [if_pos (by simp [ByteArray.size, n]; omega)]; rfl
theorem rd_s : Rds (Cod.get : WalletNet.Rd String) (nB 0) "" := by
  rw [← append_nil (nB 0)]; refine Rds.bind (r := getB) (x := .empty) (fun p s => ?_) fun _ _ => rfl
  unfold getB; rw [rd_n 8 0 (by decide) (by decide) p s]; simp [ByteArray.size]
theorem codH : CodH := by
  refine ⟨fun h m l => ?_, fun h w m => ?_⟩
  · obtain ⟨a, n, _, b, d, e, f⟩ := h; cases m; have q := bl_hdr ⟨a, n, "", b, d, e, f⟩
    have r : Rds getHdr (w4 a ++ (nB n ++ (nB 0 ++ (w4 b ++ (w4 d ++ (w4 e ++ (w4 f ++ []))))))) ⟨a, n, "", b, d, e, f⟩ := by
      unfold getHdr; refine (rd_w a).bind ((rd_n 80 n (by dsimp only at l; omega) (by decide)).bind (rd_s.bind ?_)); iterate 4 refine (rd_w _).bind ?_
      exact fun _ _ => rfl
    replace r := r [] []; rw [append_nil, append_nil, nil_append, ← show bl _ = w4 a ++ (nB n ++ (nB 0 ++ (w4 b ++ _))) from q] at r
    generalize enc (α := WalletNet.Hdr) _ = x at r; unfold dec; rw [show Cod.get x 0 = Option.filter _ (getHdr x 0) from rfl, show getHdr x 0 = _ from r, Option.filter_some, if_pos (by simpa using l)]; exact if_pos (Nat.zero_add _)
  · rw [w4_eq, show (enc h).data.toList = _ from bl_hdr h]; simp only [mem_cons, not_mem_nil, or_false] at m
    have u {x r : Bytes} : x <:+: x ++ r := (prefix_append ..).isInfix
    have v {x r t : Bytes} (h : x <:+: r) : x <:+: t ++ r := h.trans (suffix_append ..).isInfix
    rcases m with rfl | rfl | rfl | rfl; exact u; exact v (v (v (v (v (v u))))); exact v (v (v (v (v u)))); exact v (v (v (v (v (v (v infix_rfl))))))
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.codH
