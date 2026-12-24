import PaidCells.HashCheck
/-! No pair on 255 bits among the calls that the finder on names lists. -/
set_option exponentiation.threshold 2000
set_option linter.deprecated false
namespace PaidCells
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems PayingToy LoggedLedger.NarrowNodeRig.Mixed
/-- strict on a list of values g n, with w n in the place of v (g n) -/
private def strictAt {α} (g w : α → ℕ) : List α → List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], acc, k => k acc
  | n :: l, acc, k => force (g n) fun x => force (w n) fun y => strictAt g w l ((x, y) :: acc) k
private theorem strict_map {α} (v) (g : α → ℕ) : ∀ l r acc k, strict v (l.map g ++ r) acc k = strictAt g (fun n => v (g n)) l acc (strict v r · k)
  | [], _, _, _ => rfl
  | n :: l, _, _, _ => by
    have f : ∀ n k, force n k = k n := fun n _ => by cases n <;> rfl
    simp only [List.map_cons, List.cons_append, strict, strictAt, f, strict_map v g l]
/-- mix after gn; the two permutations are taken in parts together -/
private def mixTwice (n : ℕ) : ℕ := if n / 2 ^ 1080 = 1 ∧ gn n / 2 ^ 1080 = 1 then
  (now (blk1 (gn n) ^^^ mix n) pN ^^^ inParts (fun x => pN (pN x % 2 ^ 512)) (blk1 n)) % 2 ^ 512 else mix (gn n)
private theorem mix_twice (n) : mix (gn n) = mixTwice n := by
  unfold mixTwice; split; swap; rfl
  rename_i h
  have e : ∀ n, n / 2 ^ 1080 = 1 → mix n = pN (blk1 n) % 2 ^ 512 := fun n c => by rw [mix_parts, mixParts, if_pos c, inParts_eq pN_xor]
  rw [inParts_eq fun a b => by rw [pN_xor, Nat.xor_mod_two_pow, pN_xor], now_eq, ← e n h.1, ← pN_xor, Nat.xor_xor_cancel_right, e _ h.2]
set_option maxRecDepth 100000 in
theorem c1 : chk vs (short0 spH a0 y0) gn (n0 (oc spH a0 y0)) (n0 (op spH a0 y0)) = true := by
  have f : ∀ x y, fam gn x ++ fam gn y = (fam id x ++ fam id y).map gn ++ [] := fun x y => by simp [fam, Function.comp_def]
  simp only [chk, f, strict_map, vs, mix_twice]
  unfold mixTwice gn vs; rw [mix_parts]; decide +kernel
end PaidCells
