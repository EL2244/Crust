import Statement.KeyedStatement
import Validator.OuterCodes
import LedgerRules.StepBounds
import LedgerRules.FactorDepth
/-! The counts under MainClaim do not run out. The validator's are treated in the imported files, here compiled against this variant. -/
namespace ReadStatement.StepBounds
open _root_.StepBounds (settle pow_le halves least_fits)
/-- Each leaf is the root, or is hashed in one of the listed messages. -/
theorem tree_reads (c t) : ∀ d (l : List W) x, l.length ≤ 2 ^ d → x ∈ l → (tree c t d l).1 = x ∨ ∃ m ∈ (tree c t d l).2, x ∈ m.2
  | 0, [_], _, _, m => .inl (List.mem_singleton.1 m).symm
  | 0, _ :: _ :: _, _, f, _ => by simp at f
  | d + 1, a :: l, x, f, m => by
    have ⟨u, p, q⟩ := halves f m
    rw [tree]; swap; nofun
    rcases u with u | u
    · rcases tree_reads c t d _ x p u with e | ⟨m, v, w⟩
      exacts [.inr ⟨_, .head _, by simp [e]⟩, .inr ⟨m, .tail _ (List.mem_append_left _ v), w⟩]
    · rcases tree_reads c t d _ x q u with e | ⟨m, v, w⟩
      exacts [.inr ⟨_, .head _, by simp [e]⟩, .inr ⟨m, .tail _ (List.mem_append_right _ v), w⟩]
theorem least_reads (c t) {l : List W} {x} (m : x ∈ l) : (least c t l).1 = x ∨ ∃ m ∈ (least c t l).2, x ∈ m.2 := tree_reads c t _ l x (least_fits _) m
/-- An account of Claims.Fits has at most 16 keys, and its tree has depth 4. -/
theorem keys_read (c) {N : Claims} (f : N.Fits) {a} (m : a ∈ N.accts) {k} (u : k ∈ a.ks) : ∃ m ∈ a.msgs c, H c 194 [k.1, k.2] ∈ m.2 := by
  have := tree_reads c 193 4 ((a.ks.map fun k => (194, [k.1, k.2])).map fun m : Msg => H c m.1 m.2) (H c 194 [k.1, k.2]) (by simpa using (f.2.2.2 a m).2)
    (List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, u, rfl⟩, rfl⟩)
  rcases this with e | ⟨m, v, w⟩
  · exact ⟨_, .tail _ (.head _), .tail _ (e ▸ .head _)⟩
  · exact ⟨m, .tail _ (.tail _ (List.mem_append_right _ v)), w⟩
theorem long_height {b : ByteArray} {a h t r} (f : b.size ≤ 1024 * (t + 2 ^ a)) (l : a ≤ h) : long b h t r = long b a t r :=
  settle (T := (long b · t r)) (fun h l => by have := pow_le l; rw [long, if_pos (by omega)]) l
/-- The height 54 holds files of up to 2^64 bytes. -/
theorem key_height {b : ByteArray} (f : b.size ≤ 2 ^ 64) {h} (l : 54 ≤ h) : long b h 0 8 = long b 54 0 8 := long_height (by omega) l
theorem route_height {e b a h n} (u : n ≤ 16) (l : 4 ≤ h) : toB e b h a n = toB e b 4 a n :=
  settle (T := (toB e b · a n)) (fun h l => by have := pow_le l; rw [toB, if_pos (by omega)]) l
/-- The levels of the sixteen shapes have at most 256 strata, so the routes of their codes meet the premise of route_height. -/
theorem strata : ∀ i ∈ CompiledCircuits.DerivationTables.ids, ∀ n ∈ (shw i).l0 :: (shw i).ls, (n.t + 15) / 16 ≤ 16 := by decide +kernel
/-- Q counts queries: a program that ends within Q of them has the same log and result at any larger Q. -/
theorem log_more {α} (E : Ciph) : ∀ n m (P : Pg α) o, (P.log E n).2 = some o → n ≤ m → P.log E m = P.log E n
  | n, m, .done _, _, _, _ => by cases n <;> cases m <;> rfl
  | n + 1, m + 1, .ask _ _, o, h, l | n + 1, m + 1, .inv _ _ _, o, h, l => by simp only [Pg.log] at h ⊢; rw [log_more E n m _ o h (by omega)]
#print axioms least_reads
#print axioms keys_read
#print axioms key_height
#print axioms route_height
#print axioms strata
#print axioms log_more
end ReadStatement.StepBounds
