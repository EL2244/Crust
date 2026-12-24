import Recursion.Program
import CellSpec.AbsenceGadgets
/-! Comparisons, and the words that pick one of several children. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Recursion
open TowerField RowChecker Leaf Cell ClearedLeafRows
variable [X : Ctx]
omit X in theorem toNat64 {k : Nat} (h : k < 2 ^ 64) : (n64 k).toNat = k := by simp only [BitVec.toNat_ofNat]; omega
omit X in theorem lt_step (a b n : Nat) : a % 2 ^ (n + 1) < b % 2 ^ (n + 1) ↔ if a.testBit n ^^ b.testBit n then b.testBit n = true else a % 2 ^ n < b % 2 ^ n := by
  have := Nat.mod_lt a (Nat.two_pow_pos n); have := Nat.mod_lt b (Nat.two_pow_pos n)
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ n) with p | p <;> rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ n) with q | q <;> simp [p, q] <;> omega
/-- comparison of words of k bits without the adder -/
def ltBits (k : Fin 65) (x y : Kv) : G Bit fun r w => r.b w = decide (nn x w < nn y w) := do
  let ⟨a, ha⟩ ← wbits x 0 k; let ⟨b, hb⟩ ← wbits y 0 k
  let ⟨l, hl⟩ ← fold (fun n (l : Bit) w => n ≤ 64 → l.b w = decide (nn x w % 2 ^ n < nn y w % 2 ^ n)) bz (fun n l => do
    let ⟨r, h⟩ ← selk ((a n).xor (b n)) l.v (b n).v
    pure ⟨⟨r, fun w => if ((a n).xor (b n)).b w then (b n).b w else l.b w, fun w hw => by rw [h w hw, l.h w hw, (b n).h w hw]; split <;> rfl⟩, fun w hw ih hn => by
      simp only [lt_step, xor_b, (ha w hw n (by omega)).1, (hb w hw n (by omega)).1, ih (by omega), nn, BitVec.testBit_toNat]; split <;> simp⟩) k
  pure ⟨l, by
    sp; have small : ∀ (v : K) (c : Nat → Bit), (∀ t < 64, (c t).b w = v.getLsbD t ∧ (t < 0 ∨ k ≤ t → (c t).b w = false)) → v.toNat % 2 ^ k.1 = v.toNat := fun v c h =>
      Nat.mod_eq_of_lt (Nat.lt_pow_two_of_testBit _ fun i hi => by
        rw [BitVec.testBit_toNat]; by_cases g : i < 64
        · rw [← (h i g).1]; exact (h i g).2 (.inr hi)
        · exact BitVec.getLsbD_of_ge _ _ (by omega))
    rw [hl (by simp [Nat.mod_one]) (by omega), nn, nn, small _ a ha, small _ b hb]⟩
def less (k : Fin 65) (x y : Kv) : G Bit fun r w => r.b w = decide (nn x w < nn y w) := if X.alu then ltN x y else ltBits k x y
def atMost (k : Fin 65) (x y : Kv) : C fun w => nn x w ≤ nn y w := do let ⟨r, h⟩ ← less k y x; let ⟨e⟩ ← isB r false; pure ⟨by sp; simpa [h] using e⟩
def Hot (s : Nat → Kv) (n j : Nat) (w : Wv) : Prop := j < n ∧ ∀ i < n, (s i).e w = if i = j then 1 else 0
/-- n fresh words: after the first nonzero one all are zero, and the sum is 1 -/
def oneHot (n : Nat) : G (Nat → Kv) fun s w => ∃ j, Hot s n j w := do
  let s ← many nw n
  let ⟨t, ht⟩ ← fold (fun k (t : Kv) w => (t.e w = 0 ∧ ∀ i < k, (s i).e w = 0) ∨ ∃ j < k, t.e w ≠ 0 ∧ ∀ i < k, (s i).e w = if i = j then t.e w else 0) (ck 0) (fun k t => do
    let ⟨h⟩ ← enf t (s k) (ck 0)
    pure ⟨t ^^^ s k, fun w hw ih => by
      have h : kmul (t.e w) ((s k).e w) = 0 := (h w hw).trans (e_ck ..); rw [e_xor]
      rcases ih with ⟨z, a⟩ | ⟨j, hj, z, a⟩
      · rw [z]; by_cases c : (s k).e w = 0
        · exact .inl ⟨by simp [c], fun i hi => if e : i = k then e ▸ c else a i (by omega)⟩
        · refine .inr ⟨k, by omega, by simpa using c, fun i hi => ?_⟩; split
          · next e => simp [e]
          · exact a i (by omega)
      · have c : (s k).e w = 0 := ((kmul_eq_zero ..).1 h).resolve_left z
        refine .inr ⟨j, by omega, by simpa [c] using z, fun i hi => if e : i = k then ?_ else ?_⟩
        · rw [e, c, if_neg (by omega)]
        · rw [a i (by omega), c]; simp⟩) n
  let ⟨e⟩ ← eqk t (ck 1)
  pure ⟨s, by
    sp; rw [e_ck] at e; rcases ht (.inl ⟨e_ck .., nofun⟩) with ⟨z, _⟩ | ⟨j, hj, _, a⟩
    · rw [e] at z; cases z
    · exact ⟨j, hj, e ▸ a⟩⟩
def mixK (s : Nat → Kv) (f : Nat → K) : Nat → Kv
  | 0 => ck 0
  | n+1 => mixK s f n ^^^ (s n).sc (f n)
omit X in theorem mix_hot {s f n j w} (h : Hot s n j w) : ∀ k ≤ n, (mixK s f k).e w = if j < k then f j else 0
  | 0, _ => e_ck ..
  | k+1, hk => by
    rw [mixK, e_xor, e_sc, mix_hot h k (by omega), h.2 k (by omega)]
    by_cases c : k = j
    · simp [c]
    · have : j < k + 1 ↔ j < k := by omega
      simp [c, this]
def unitVec (n j : Nat) : List K := (List.range n).map fun i => if i = j then 1 else 0
/-- the child's id, and the words that pick it -/
def pickId (ids : List Nat) : G (Kv × List Kv) fun r w => ∃ j < ids.length, r.1.e w = n64 (ids.getD j 0) ∧ Leaf.ev w r.2 = unitVec ids.length j :=
  match ids with
  | [i] => pure ⟨(ck (n64 i), [ck 1]), fun _ _ => ⟨0, by simp, e_ck .., by rw [ev_cons, e_ck]; rfl⟩⟩
  | ids => do
    let ⟨s, h⟩ ← oneHot ids.length
    pure ⟨(mixK s (fun i => n64 (ids.getD i 0)) ids.length, (List.range ids.length).map s), by
      sp; obtain ⟨j, h⟩ := h; refine ⟨j, h.1, by rw [mix_hot h _ le_rfl, if_pos h.1], ?_⟩
      simp only [Leaf.ev, List.map_map]; exact List.map_congr_left fun i m => h.2 i (List.mem_range.1 m)⟩
/-- message words from block b on -/
def wordsAt (b n : Nat) : List Kv := (List.range n).map fun i => vr (256 * (b + i / 8) + 168 + i % 8)
def here : M (Nat × Nat × Nat) := do let s ← get; pure (s.i, s.nh, s.na)
end Recursion
