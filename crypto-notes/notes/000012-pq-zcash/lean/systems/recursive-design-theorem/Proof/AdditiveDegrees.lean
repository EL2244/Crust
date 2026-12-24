import Statement.KeyedStatement
/-! Degrees: sums, additive maps, biadditive maps. -/
namespace ReadStatement
def Lin (L : U → U) : Prop := ∀ a b, L (a ^^^ b) = L a ^^^ L b
namespace Deg
variable {r s : (ℕ → U) → U}
theorem cg {d} (e : ∀ x, r x = s x) (h : Deg d s) : Deg d r := funext e ▸ h
theorem const (c) : ∀ {d}, Deg d fun _ => c
  | 0 => fun _ _ => rfl
  | _ + 1 => fun _ => const _
theorem xor : ∀ {d r s}, Deg d r → Deg d s → Deg d fun x => r x ^^^ s x
  | 0, _, _, a, b => fun x y => by simp only [a x y, b x y]
  | _ + 1, _, _, a, b => fun z => cg (fun x => by beta_reduce; ac_rfl) (xor (a z) (b z))
theorem map {L} (l : Lin L) : ∀ {d r}, Deg d r → Deg d fun x => L (r x)
  | 0, _, a => fun x y => by simp only [a x y]
  | _ + 1, _, a => fun z => cg (fun _ => (l ..).symm) (map l (a z))
theorem succ : ∀ {d r}, Deg d r → Deg (d + 1) r
  | 0, r, a => fun z x y => by simp only [a _ x]
  | _ + 1, _, a => fun z => succ (a z)
theorem le {d e} (l : d ≤ e) (h : Deg d r) : Deg e r := by induction l with | refl => exact h | step _ i => exact i.succ
theorem proj (j) : Deg 1 (· j) := fun a x y => by simp only [UInt64.xor_comm _ (a j), UInt64.xor_assoc, UInt64.xor_self]
theorem shift (z : ℕ → U) : ∀ {d r}, Deg d r → Deg d fun x => r fun j => x j ^^^ z j
  | 0, _, a => fun _ _ => a _ _
  | _ + 1, _, a => fun y => cg (fun x => by simp only [UInt64.xor_assoc, UInt64.xor_comm (y _)]) (shift z (a y))
theorem re (g : ℕ → ℕ) : ∀ {d r}, Deg d r → Deg d fun x => r fun j => x (g j)
  | 0, _, a => fun _ _ => a _ _
  | _ + 1, _, a => fun y => re g (a fun j => y (g j))
theorem bil {B : U → U → U} (p : ∀ b, Lin (B · b)) (q : ∀ a, Lin (B a)) : ∀ {m n r s}, Deg m r → Deg n s → Deg (m + n) fun x => B (r x) (s x)
  | 0, n, r, s, a, b => cg (fun x => by rw [a x 0]) ((Nat.zero_add n).symm ▸ b.map (q _))
  | m + 1, 0, r, s, a, b => cg (fun x => by rw [b x 0]) (a.map (p _))
  | m + 1, n + 1, r, s, a, b => fun z => cg (fun x => by have := p; simp only [Lin] at this; rw [this, q, UInt64.xor_assoc, ← UInt64.xor_assoc (B (r x) _), UInt64.xor_self, UInt64.zero_xor])
    (xor (show m + (n + 1) = m + 1 + n by omega ▸ bil p q (a z) (b.shift z)) (bil p q a (b z)))
theorem ite {d} (c : Prop) [Decidable c] (a : Deg d r) (b : Deg d s) : Deg d fun x => if c then r x else s x := by split <;> assumption
theorem foldr {α d} {f : α → (ℕ → U) → U} : ∀ {l : List α}, (∀ a ∈ l, Deg d (f a)) → Deg d fun x => l.foldr (fun a s => f a x ^^^ s) 0
  | [], _ => const _
  | _ :: _, h => (h _ (.head _)).xor (foldr fun a m => h a (.tail _ m))
end Deg
theorem lin_and (c) : Lin (· &&& c) := fun _ _ => UInt64.toNat_inj.1 (by simp [Nat.and_xor_distrib_right])
theorem and_lin (c) : Lin (c &&& ·) := fun _ _ => UInt64.toNat_inj.1 (by simp [Nat.and_xor_distrib_left])
theorem lin_shl (c) : Lin (· <<< c) := fun _ _ => UInt64.shiftLeft_xor ..
theorem lin_shr (c) : Lin (· >>> c) := fun _ _ => UInt64.shiftRight_xor ..
theorem lin_bit (n) (c : U) : Lin fun x => if x.toNat.testBit n then c else 0 := fun a b => by
  simp only [UInt64.toNat_xor, Nat.testBit_xor]; cases a.toNat.testBit n <;> cases b.toNat.testBit n <;> simp
theorem Deg.and {r s} (a : Deg 1 r) (b : Deg 1 s) : Deg 2 fun x => r x &&& s x := .bil lin_and and_lin a b
end ReadStatement
