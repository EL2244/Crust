import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Theorems.Rfc9605.Header

/-! Section 5: the fields of a KID, and the epochs of a receiver. -/
namespace Standards.Rfc9605

private theorem fields (a n : ℕ) {b} (h : b < 2 ^ n) : (a <<< n + b) / 2 ^ n = a ∧ (a <<< n + b) % 2 ^ n = b := by
  simp [Nat.shiftLeft_eq, Nat.add_comm _ b, Nat.add_mul_div_right, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem SenderKeys.KID_fields (R key_generation ratchet_step h) :
    let kid := (KID R key_generation ratchet_step h).toNat
    kid / 2 ^ R = key_generation ∧ kid % 2 ^ R = ratchet_step % 2 ^ R := by
  simpa [KID, Nat.one_shiftLeft] using fields key_generation R (mod_shift_lt ratchet_step R)

/-- Steps that are fewer than `2^R` apart have different KIDs, and those that are `2^R` apart do not. -/
theorem SenderKeys.KID_window (R g s g' s' h h') : KID R g s h = KID R g' s' h' ↔ g = g' ∧ s ≡ s' [MOD 2 ^ R] := by
  refine ⟨fun e => ?_, fun ⟨e, e'⟩ => by simp [KID, Nat.one_shiftLeft, e, show s % _ = s' % _ from e']⟩
  have := KID_fields R g s h
  have := KID_fields R g' s' h'
  simp_all [Nat.ModEq]

namespace MLS

theorem S_isLeast (group_size : ℕ) : IsLeast {S | group_size ≤ 1 <<< S} (S group_size) := by
  suffices ∀ s, IsLeast {S | s ≤ S ∧ group_size ≤ 1 <<< S} (S group_size s) by simpa using this 0
  intro s
  fun_induction S group_size s with
  | case1 s h => exact ⟨⟨le_rfl, h⟩, fun _ h => h.1⟩
  | case2 s h ih =>
    exact ⟨⟨ih.1.1.trans' (by omega), ih.1.2⟩, fun t ht => ih.2 ⟨ht.1.lt_of_ne (by rintro rfl; exact h ht.2), ht.2⟩⟩

theorem index_lt {group_size sender_index : ℕ} (h : sender_index < group_size) : sender_index < 2 ^ S group_size :=
  h.trans_le (Nat.one_shiftLeft _ ▸ (S_isLeast group_size).1)

theorem KID_fields (S E context sender_index epoch h) :
    let kid := (KID S E context sender_index epoch h).toNat
    kid / 2 ^ (S + E) = context ∧ kid % 2 ^ (S + E) / 2 ^ E = sender_index ∧ kid % 2 ^ E = epoch % 2 ^ E := by
  have low := fields sender_index E (mod_shift_lt epoch E)
  have high := fields context (S + E) (shift_add_lt h.2.2 (mod_shift_lt epoch E))
  simp only [KID, BitVec.toNat_ofNatLT, Nat.add_assoc, high, low, true_and]
  rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_left E S)), high.2, low.2, Nat.one_shiftLeft]

/-- Members have different KIDs. -/
theorem KID_window (S E c i e c' i' e' h h') :
    KID S E c i e h = KID S E c' i' e' h' ↔ c = c' ∧ i = i' ∧ e ≡ e' [MOD 2 ^ E] := by
  refine ⟨fun same => ?_, fun ⟨_, _, same⟩ => by simp [KID, Nat.one_shiftLeft, show e % _ = e' % _ from same, *]⟩
  have := KID_fields S E c i e h
  have := KID_fields S E c' i' e' h'
  simp_all [Nat.ModEq]

theorem PermittedKID_KID (group_size E context sender_index epoch h) :
    PermittedKID group_size E sender_index epoch (KID (S group_size) E context sender_index epoch h) := by
  have := KID_fields _ E context sender_index epoch h
  dsimp only at this
  rw [Nat.add_comm, Nat.pow_add, Nat.mod_mul_right_div_self] at this
  simp [PermittedKID, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, this]

theorem KID_shortest (S E context sender_index epoch h h' CTR) :
    (encode_sframe_header CTR (KID S E 0 sender_index epoch h')).length ≤
      (encode_sframe_header CTR (KID S E context sender_index epoch h)).length := by
  have le : (KID S E 0 sender_index epoch h').toNat ≤ (KID S E context sender_index epoch h).toNat := by simp [KID]
  generalize KID S E 0 .. = x, KID S E context .. = y at *
  have := fun h => (minimum_isLeast x h).2 (le.trans_lt (minimum_bounds y).1)
  simp only [encode_sframe_header, compact]
  split_ifs <;> simp <;> first | omega | exact this (by rintro rfl; simp_all)

namespace Epochs
variable {suite : CipherSuite} {epochs : Epochs suite} {E : ℕ}

def Distinct (epochs : Epochs suite) (E : ℕ) : Prop := epochs.Pairwise fun x y => ¬x.1 ≡ y.1 [MOD 2 ^ E]

theorem Distinct.introduce (d : epochs.Distinct E) (epoch base_key) : (epochs.introduce E epoch base_key).Distinct E :=
  List.pairwise_cons.2 ⟨fun _ m e => by simpa [Nat.one_shiftLeft, show epoch % _ = _ from e] using (List.mem_filter.1 m).2,
    d.filter _⟩

/-- No more than `2^E` epochs are active. -/
theorem Distinct.length_le (d : epochs.Distinct E) : epochs.length ≤ 2 ^ E := by
  simpa using (List.subperm_of_subset (l₂ := .range (2 ^ E)) (List.pairwise_map.2 d : (epochs.map (·.1 % 2 ^ E)).Nodup)
    (List.forall_mem_map.2 fun _ _ => List.mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos E)))).length_le

/-- A KID selects the epoch in which it was formed, while that epoch is active. -/
theorem Distinct.select_KID (d : epochs.Distinct E) {epoch base_key} (m : (epoch, base_key) ∈ epochs) (S c i h) :
    epochs.select E (KID S E c i epoch h) = some (epoch, base_key) := by
  simp only [select, Nat.one_shiftLeft, (KID_fields S E c i epoch h).2.2]
  induction m with
  | head => simp
  | tail _ m ih =>
    rw [List.find?_cons_of_neg (by simpa [Nat.ModEq] using (List.pairwise_cons.1 d).1 _ m), ih (List.pairwise_cons.1 d).2]

theorem mem_introduce {epoch base_key x} :
    x ∈ epochs.introduce E epoch base_key ↔ x = (epoch, base_key) ∨ x ∈ epochs ∧ ¬x.1 ≡ epoch [MOD 2 ^ E] := by
  simp [introduce, Nat.one_shiftLeft, Nat.ModEq]

end Epochs
end MLS

theorem figure9 : MLS.S 64 = 6 ∧
    [MLS.KID 6 4 0 3 14, MLS.KID 6 4 0 7 14, MLS.KID 6 4 0 20 14, MLS.KID 6 4 0 3 15, MLS.KID 6 4 0 5 15,
      MLS.KID 6 4 2 2 16, MLS.KID 6 4 3 2 16, MLS.KID 6 4 0 33 17, MLS.KID 6 4 0 51 17] =
    [0x3e, 0x7e, 0x14e, 0x3f, 0x5f, 0x820, 0xc20, 0x211, 0x331] := ⟨by simp [MLS.S], by decide⟩

end Standards.Rfc9605
