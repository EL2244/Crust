import TowerProofs.StepBounds
import TowerProofs.FingerprintLemma
/-! Sizes up to which the counts in the checks of a tower's circuits are enough, and the count of the reader of cuts. -/
namespace StepBounds
open TowerProofs ReferenceVerifier

/-- A sum of up to 1,024 products loses at least half of them at each cut. -/
theorem split_short (k) : ∀ j n m (r : SlotProgramsModel.Row), j ≤ 10 → r.ps.length ≤ 2 ^ j → j < n → j < m → ReferenceVerifier.split k n r = ReferenceVerifier.split k m r
  | j, n + 1, m + 1, r, a, f, b, c => by
    simp only [ReferenceVerifier.split]; split
    · next h =>
      have lo := Nat.log2_self_le (show r.ps.length - 1 ≠ 0 by omega)
      have hi := Nat.lt_log2_self (n := r.ps.length - 1)
      have lt : (r.ps.length - 1).log2 < j := (Nat.log2_lt (by omega)).2 (by omega)
      have le := Nat.pow_le_pow_right Nat.two_pos (show (r.ps.length - 1).log2 ≤ 10 by omega)
      refine Option.bind_congr fun q _ => split_short k (r.ps.length - 1).log2 n m _ (by omega) ?_ (by omega) (by omega)
      rw [List.length_take]; rw [Nat.pow_succ] at hi; omega
    · rfl
/-- A longer sum loses 1,024 products at each cut. -/
theorem split_long (k) : ∀ a n m (r : SlotProgramsModel.Row), r.ps.length ≤ 1024 * (a + 1) → a + 10 < n → a + 10 < m → ReferenceVerifier.split k n r = ReferenceVerifier.split k m r
  | 0, n, m, r, f, b, c => split_short k 10 n m r (by omega) (by omega) (by omega) (by omega)
  | a + 1, n + 1, m + 1, r, f, b, c => by
    rcases Nat.lt_or_ge 1024 r.ps.length with l | l
    · have lo : 10 ≤ (r.ps.length - 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
      have le := Nat.pow_le_pow_right Nat.two_pos lo
      simp only [ReferenceVerifier.split]; rw [if_pos ⟨by omega, .inr l⟩, if_pos ⟨by omega, .inr l⟩]
      refine Option.bind_congr fun q _ => split_long k a n m _ ?_ (by omega) (by omega)
      rw [List.length_take]; omega
    · exact split_short k 10 _ _ r (by omega) (by omega) (by omega) (by omega)
/-- The count 99 is enough for sums of up to 89 · 1,024 products. -/
theorem split_count (k) {r : SlotProgramsModel.Row} (f : r.ps.length ≤ 89 * 1024) {n} (l : 99 ≤ n) : ReferenceVerifier.split k n r = ReferenceVerifier.split k 99 r :=
  split_long k 88 n 99 r (by omega) (by omega) (by omega)

open KeccakPrograms in
/-- A product of j bits is found at depth j + 1, and a bit that is not negated at depth 1. -/
theorem mon_depth (U : Prog) (x) : ∀ n i s, U.mon x n i = some s → 0 < s.length ∧ U.mon x (s.length + 1) i = some s ∧ ∀ z, s = [(z, true)] → U.mon x 1 i = some s
  | n + 1, i, s, h => by
    rw [Prog.mon] at h; split at h
    · next e =>
      have : ∀ m, U.mon x (m + 1) i = some s := fun m => by rw [Prog.mon, e]; exact h
      refine ⟨?_, this _, fun _ _ => this 0⟩
      obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 h |>.imp id Option.some.inj; exact Nat.one_pos
    · next e =>
      split at h
      · next z p =>
        obtain ⟨c, rfl⟩ := Option.ite_none_right_eq_some.1 h |>.imp id Option.some.inj
        refine ⟨Nat.one_pos, ?_, fun _ q => by simp at q⟩
        rw [Prog.mon, e]; dsimp only; rw [show [(z, false)].length = 1 from rfl, (mon_depth U x n _ _ p).2.2 z rfl]; exact if_pos c
      · cases h
    · next e =>
      split at h
      · next a b p q =>
        obtain ⟨c, rfl⟩ := Option.ite_none_right_eq_some.1 h |>.imp id Option.some.inj
        have ⟨a0, a1, _⟩ := mon_depth U x n _ _ p; have ⟨b0, b1, _⟩ := mon_depth U x n _ _ q
        refine ⟨by rw [List.length_append]; omega, ?_, fun _ q => by have := congrArg List.length q; simp at this; omega⟩
        rw [Prog.mon, e]; dsimp only
        rw [mon_more U x _ _ _ _ a1 (by rw [List.length_append]; omega), mon_more U x _ _ _ _ b1 (by rw [List.length_append]; omega)]; exact if_pos c
      · cases h
    · cases h
/-- The test of a lift asks for products of at most eight bits, since it admits indices of at most 15 bits (bdOk). For these, depth 9 is as good as any larger depth. -/
theorem mon_count (U : KeccakPrograms.Prog) (x i) {s} (f : s.length ≤ 8) {n} (l : 9 ≤ n) : U.mon x n i = some s ↔ U.mon x 9 i = some s :=
  ⟨fun h => mon_more U x _ _ _ _ (mon_depth U x n i s h).2.1 (by omega), fun h => mon_more U x _ _ _ _ h l⟩

open BlakeCipher in
theorem each_congr {π β γ} {f g : β → RD π γ} : ∀ l, (∀ d ∈ l, f d = g d) → BlakeCipher.each f l = BlakeCipher.each g l
  | [], _ => rfl
  | d :: l, h => by rw [BlakeCipher.each, BlakeCipher.each, h d (.head _), each_congr l fun x m => h x (.tail _ m)]
open BlakeCipher in
/-- The reader of a cut is the same at every count above the height of its state. -/
theorem cut_count {π A} (o : A.OK) : ∀ n m κ d, A.ht κ < n → A.ht κ < m → rdCut π A n κ d = rdCut π A m κ d
  | n + 1, m + 1, κ, d, a, b => by
    rw [rdCut, rdCut]; congr 1; funext hs; congr 1
    refine each_congr _ fun p q => ?_
    have := (o.ch κ _ p q).1
    rw [show rdCut π A n p.1 = rdCut π A m p.1 from funext fun d => cut_count o n m _ d (by omega) (by omega)]
#print axioms split_count
#print axioms mon_count
#print axioms cut_count
end StepBounds
