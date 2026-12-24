import Validator.ParserCount
import Validator.ValidatorParts.Ledger
import Validator.ValidatorParts.Front
import Validator.ValidatorParts.SealItems
/-! The loops with a bound on their steps that both validators have. Each bound suffices, or reaching it refuses. -/
namespace ByteValidator.LoopCounts
open ParserCount
variable {α β : Type} {c : Cfg} {t : Nat}
/-- After a reader that makes no column longer, any count from the block's length on reads the same forms, whatever follows. -/
theorem forms_after {b u n} {p : Rd α} {k : α → List Form → Rd β} (h : cols b = some u) (x : Cuts p) (l : b.length ≤ n) :
    (p >>= fun a => forms c t n >>= k a) u = (p >>= fun a => forms c t b.length >>= k a) u :=
  Option.bind_congr fun _ e => congrArg (Option.bind · _) ((never_out h x e).1 n l)
theorem rdBlk_count {b u n} (h : cols b = some u) (l : b.length ≤ n) : rdBlk c t n u = rdBlk c t b.length u :=
  forms_after h before.1 l

/-! Numbers in base 128. -/
theorem leb_out (k s) : leb k 0 s = none := rfl
/-- A larger bound reads the same number: the bound only refuses. -/
theorem leb_more {k} : ∀ f g s {z}, f ≤ g → leb k f s = some z → leb k g s = some z
  | 0, _, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, l, _ => nomatch l
  | f + 1, g + 1, s, z, l, h => by
    obtain ⟨b, u, x, y⟩ := bind_inv h
    refine (congrArg (Option.bind · _) x).trans ?_
    by_cases q : b < 128
    · simp only [if_pos q] at y; simpa only [Option.bind_some, if_pos q] using y
    · simp only [if_neg q] at y
      obtain ⟨a, v, i, j⟩ := bind_inv y
      simp only [Option.bind_some, if_neg q]
      exact (congrArg (Option.bind · _) (leb_more f g u (by omega) i)).trans j
/-- What f bytes give is below 128^f. -/
theorem leb_lt {k} : ∀ f s {x u}, leb k f s = some (x, u) → x < 128 ^ f
  | 0, _, _, _, h => nomatch h
  | f + 1, s, x, u, h => by
    obtain ⟨b, v, i, y⟩ := bind_inv h
    obtain ⟨w, _, i, ⟨⟩⟩ := bind_inv (f := fun x => pure (val x)) i
    have : val w < 256 := by
      match w, (get_inv i).1 with
      | [a], _ => simpa [val] using a.2
    have p : 0 < 128 ^ f := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    split at y
    · cases y; omega
    · obtain ⟨a, _, i, ⟨⟩⟩ := bind_inv y
      have := leb_lt f _ i; omega
/-- A number below 128^(f+1) is written in full. -/
theorem lebE_count : ∀ f g x, x < 128 ^ (f + 1) → f ≤ g → lebE (g + 1) x = lebE (f + 1) x
  | 0, _, x, h, _ => by have : x < 128 := by simpa using h
                        simp only [lebE, if_pos this]
  | _ + 1, 0, _, _, l => nomatch l
  | f + 1, g + 1, x, h, l => by
    rw [lebE.eq_2 x (g + 1), lebE.eq_2 x (f + 1), lebE_count f g (x / 128) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact h)) (by omega)]

/-! Trees. -/
theorem up_len (k ht) : ∀ i l, (Tm.up k ht i l).length = (l.length + 1) / 2
  | _, [] | _, [_] => by simp [Tm.up]
  | i, _ :: _ :: l => by simp only [Tm.up, List.length_cons, up_len k ht (i + 1) l]; omega
/-- All counts from the number of nodes on give the same root. -/
theorem top_count (k) : ∀ f g ht l, l.length ≤ f → l.length ≤ g → Tm.top k f ht l = Tm.top k g ht l
  | _, _, _, [], _, _ => by rw [Tm.top, Tm.top]
  | _, _, _, [_], _, _ => by rw [Tm.top, Tm.top]
  | 0, _, _, _ :: _ :: _, a, _ | _ + 1, 0, _, _ :: _ :: _, _, a => nomatch a
  | f + 1, g + 1, ht, x :: y :: l, a, b => by
    have := up_len k ht 0 (x :: y :: l)
    simp only [List.length_cons] at a b this
    simp only [Tm.top]
    exact top_count k f g _ _ (by omega) (by omega)
theorem tree_count (k l n) (h : (Tm.leaves k 0 l).length ≤ n) : Tm.tree k l = Tm.top k n 1 (Tm.leaves k 0 l) := top_count k _ _ _ _ (Nat.le_refl _) h
theorem up_len' (t h p) : ∀ l, (up t h p l).length = (l.length + 1) / 2
  | [] | [_] => by simp [up]
  | _ :: _ :: l => by simp only [up, List.length_cons, up_len' t h p l]; omega
/-- h levels take up to 2^h leaves to one node. -/
theorem ups_len (t p xs) : ∀ h n, xs.length ≤ 2 ^ h * n → (ups t p xs h).length ≤ n
  | 0, _, l => by simpa [ups] using l
  | h + 1, n, l => by
    have := ups_len t p xs h (2 * n) (by rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact l)
    rw [ups, up_len']; omega
/-- The 15 levels over a block's leaves end in one node for up to 2^15 leaves. -/
theorem leaves_fit {t p xs} (l : xs.length ≤ 2 ^ 15) : (ups t p xs 15).length ≤ 1 := ups_len t p xs 15 1 (by omega)

/-! The number of cross rounds. -/
open SealFront in
/-- For lengths up to 2^f, all counts from f on give the same number of halvings. -/
theorem halvings_count {stop} (s : 0 < stop) : ∀ f g n, n ≤ 2 ^ f → f ≤ g → halvings stop g n = halvings stop f n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h, _ => if_pos (by simp at h; omega)
  | _ + 1, 0, _, _, l => nomatch l
  | f + 1, g + 1, n, h, l => by
    rw [halvings, halvings, halvings_count s f g _ (by rw [Nat.pow_succ] at h; omega) (by omega)]

/-! The search for the nonce of a round. -/
open SealLevels in
theorem grind_out (g b n f0 f1 ix st buf c) : grind g b n f0 f1 ix st buf 0 c = none := rfl
open SealLevels in
/-- A wider search finds the same answer: the bound only refuses. -/
theorem grind_more {g b n f0 f1 ix st buf a} : ∀ m m' c, m ≤ m' → grind g b n f0 f1 ix st buf m c = some a → grind g b n f0 f1 ix st buf m' c = some a
  | 0, _, _, _, h => nomatch h
  | _ + 1, 0, _, l, _ => nomatch l
  | m + 1, m' + 1, c, l, h => by
    obtain ⟨y, u, v⟩ := Option.bind_eq_some_iff.1 h
    rw [grind, u, Option.bind_some]
    split at v
    · rw [if_pos ‹_›]; exact v
    · rw [if_neg ‹_›]; exact grind_more m m' _ (by omega) v
end ByteValidator.LoopCounts
