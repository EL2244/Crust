import FlatLedger.SignatureRows
import FlatLedger.WordLevelRows
/-! The one-call layout of the format meets the affine fields of Fmt. -/
namespace FlatLedger.Gate.OneCallLayout
abbrev Bv (n : ℕ) := Fin n → F
def ex {n : ℕ} (x : Bv n) : Lane := fun i => if h : i < n then x ⟨i, h⟩ else 0
def res (n : ℕ) (l : Lane) : Bv n := fun i => l i
def cat (n : ℕ) (a b : Lane) : Lane := fun i => if i < n then a i else b (i - n)
/-- The bits of a note commitment. -/
class CmWidth where
  w : ℕ
  lo : 64 ≤ w
  hi : w ≤ 488
/-- The flat ledger's 57 bytes. -/
instance bytes57 : CmWidth := ⟨456, by omega, by omega⟩
open CmWidth (w)
/-- The commitment, zeros, and a 1 at bit 504. -/
def cwd [CmWidth] (c : Bv w) : Lane := cat w (ex c) (bits (2 ^ (504 - w)))
/-- One call: two words, 51 bits of number, 5 of tag, the byte 0x9F; state bits in order. -/
def blk (y y' : Lane) (ι t : ℕ) : Lane := cat 512 y (cat 512 y' (cat 51 (bits ι) (cat 5 (bits t) (bits 0x9F))))
def hh (l : Lane) : Bv 512 := res 512 (store (perm 3 (load l)))
section
variable [CmWidth]
abbrev Cl := Call (Bv 512) (Bv 256) (Bv w) (Bv 256) (Bv 512) (List F) (List F) (List F)
/-- The format; long gives tx and en. -/
def h (pid : Bv 248) (long : Cl → Bv 512) : Cl → Bv 512
  | .vk v => hh (blk (ex v) 0 32 1) | .kd x r => hh (blk (ex x) (ex r) 0 2) | .ak b k => hh (blk (ex b) (ex k) 0 3)
  | .nk k => hh (blk (ex k) (ex pid) 0 4) | .pk a x => hh (blk (ex a) (ex x) 0 5) | .ow r p => hh (blk (ex r) (ex p) 0 6)
  | .cm o a j v => hh (blk (ex o) (cat 256 (bits a) (cat 8 (bits j) (ex pid))) v 7)
  | .k1 k c => hh (blk (ex k) (cwd c) 0 8) | .k2 k c => hh (blk (ex k) (cwd c) 0 9)
  | .nf k c f => hh (blk (cat 256 (ex k) (ex pid)) (cwd c) f 10) | .dm s f => hh (blk (cat 256 (ex s) (ex pid)) 0 f 11)
  | .nm y => hh (blk (ex y) 0 0 12) | .B t d n => hh (blk (ex t) (ex d) n 13)
  | .D p c i => hh (blk (ex p) (c.elim 0 cwd) i 14)
  | .fe0 o w k l => hh (blk (ex o) (cat 64 (bits w) (cat 64 (bits k) (bits l))) 0 15)
  | .fe1 x i => hh (blk (ex x) (i.elim 0 ex) 1 15) | .tx s => long (.tx s) | .en d => long (.en d)
  | .ch k e => hh (blk (ex k) (ex e) 0 18) | .pd k a => hh (blk (ex k) (bits a) 0 19)
  | .w1 k n i => hh (blk (ex k) (ex n) (i + 1) 20) | .w2 k n i => hh (blk (ex k) (ex n) (i + 1) 21)
  | .nd f t l r => hh (blk (ex l) (ex r) t (if f then 25 else 23))
  | .fl a b d e => hh (blk (cat 256 (bits a) (bits b)) (cat 256 (bits d) (bits e)) 0 24)
/-- The affine facts that Fmt asks: the word c and the tag enter In by addition. -/
def cwI (c : Bv w) : Lane := cat 512 0 (cat 512 (cwd c) 0)
def td : Lane := cat 512 0 (cat 512 0 (cat 51 0 (cat 5 (bits 11 + bits 10) 0)))
theorem blk_cw (y : Lane) (c ι t) : blk y (cwd c) ι t = blk y 0 ι t + cwI c := by
  funext i; simp only [blk, cwI, Pi.add_apply]; generalize cwd c = z; simp only [cat]; split_ifs <;> simp
theorem blk_nf (y : Lane) (c f) : blk y (cwd c) f 10 = blk y 0 f 11 + cwI c + td := by
  funext i; simp only [blk, cwI, td, Pi.add_apply]; generalize cwd c = z; simp only [cat]
  split_ifs <;> simp [← add_assoc, add_self']
theorem fmt_facts (pid long) :
    (∀ k c f, h pid long (.nf k c f) = hh (blk (cat 256 (ex k) (ex pid)) 0 f 11 + cwI c + td)) ∧
    (∀ k f, h pid long (.dm k f) = hh (blk (cat 256 (ex k) (ex pid)) 0 f 11)) ∧
    (∀ x i, h pid long (.D x none i) = hh (blk (ex x) 0 i 14)) ∧
    ∀ x c i, h pid long (.D x (some c) i) = hh (blk (ex x) 0 i 14 + cwI c) :=
  ⟨fun _ _ _ => congrArg hh (blk_nf _ _ _), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => congrArg hh (blk_cw _ _ _ _)⟩
end
/-- Four rows make one call. -/
theorem hh_rows (l : Lane) (y : Bv 512) :
    (∃ r, Junction kL (rcs 3) 3 r ∧ In kL (r 0) = load l ∧ y = res 512 (store (Fw kL (rcs 3) 3 (r 3)))) ↔ y = hh l := by
  constructor
  · rintro ⟨r, a, b, c⟩; rw [c, (call_iff kL (rcs 3) 3 _ _).mp ⟨r, a, b, rfl⟩, hh, perm_eq_run (by omega)]
  · intro e
    obtain ⟨r, a, b, c⟩ := (call_iff kL (rcs 3) 3 (load l) _).mpr rfl
    exact ⟨r, a, b, by rw [c, e, hh, perm_eq_run (by omega)]⟩
end FlatLedger.Gate.OneCallLayout
