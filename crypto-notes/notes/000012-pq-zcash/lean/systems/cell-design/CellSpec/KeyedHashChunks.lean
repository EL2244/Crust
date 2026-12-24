import CellSpec.SignatureGadget
import CellSpec.UpdateRelation
/-! The keyed hash of any length, over a supplier of chunk compressions. -/
set_option linter.unusedVariables false
namespace ClearedLeafRows
open TowerField RowChecker Leaf Cell
theorem ccv0 (k m i) : ccv k 0 m i = cv k m i := by induction i with
  | zero => rfl
  | succ i ih => rw [ccv, cv, ih]; rfl
variable [X : Ctx] {Pre : Wv → Prop}
abbrev CP (Pre : Wv → Prop) := (q t len fl : Nat) → (k : D Kv) → (m : List Kv) → G (D Kv) fun r w => Pre w → r.e w = cmp (n64 t) len fl (k.e w) (ev w m)
def newCP : CP fun _ => True := fun _ t len fl k m => do let ⟨r, h⟩ ← cmpG (ck (n64 t)) len fl k m; pure ⟨r, by sp; intro _; rw [h, e_ck]⟩
def ccvG (cp : CP Pre) (k : D Kv) (t : Nat) (m : List Kv) : (n : Nat) → G (D Kv) fun r w => Pre w → r.e w = ccv (k.e w) t (ev w m) n
  | 0 => pure ⟨k, fun _ _ _ => rfl⟩
  | i+1 => do
    let ⟨s, hs⟩ ← ccvG cp k t m i
    let ⟨r, h⟩ ← cp (16 * t + i) t 64 (16 + if i = 0 then 1 else 0) s (m.drop (8 * i)); pure ⟨r, by sp; intro p; rw [ccv, h p, hs p, ev_drop]⟩
def chunkG (cp : CP Pre) (k : D Kv) (t : Nat) (m : List Kv) : G (D Kv) fun r w => Pre w → r.e w = chunk (k.e w) t (ev w m) := do
  let l := (m.length - 1) / 8; let ⟨s, hs⟩ ← ccvG cp k t m l
  let ⟨r, h⟩ ← cp (16 * t + l) t (8 * (m.length - 8 * l)) (18 + if l = 0 then 1 else 0) s (m.drop (8 * l)); pure ⟨r, by sp; intro p; rw [chunk, h p, hs p, ev_drop, ev_len]⟩
def treeG (k : D Kv) (c : Nat → D Kv) : (f : Nat) → (root : Bool) → (lo n : Nat) → G (D Kv) fun r w => ∀ v : Nat → Dg, 0 < n → (∀ t < lo + n, (c t).e w = v t) → r.e w = tree (k.e w) v f root lo n
  | 0, _, lo, _ => pure ⟨c lo, fun _ _ _ _ h => h lo (by omega)⟩
  | f+1, root, lo, n => if hn : n ≤ 1 then pure ⟨c lo, fun _ _ _ _ h => by rw [tree, if_pos hn]; exact h lo (by omega)⟩ else do
    let h := 2 ^ (n - 1).log2
    let ⟨a, ha⟩ ← treeG k c f false lo h; let ⟨b, hb⟩ ← treeG k c f false (lo + h) (n - h)
    let ⟨r, hr⟩ ← cmpG (ck 0) 64 (20 + 8 * root.toNat) k (a.l ++ b.l)
    pure ⟨r, by
      sp; intro v _ e; have l : h ≤ n - 1 := Nat.log2_self_le (by omega); have p : 0 < h := Nat.two_pow_pos _
      rw [tree, if_neg hn, hr, ev_app, ev_l, ev_l, e_ck, ha v p fun t a => e t (by omega), hb v (by omega) fun t a => e t (by omega)]⟩
def KHwG (cp : CP Pre) (k : D Kv) (m : List Kv) : G (D Kv) fun r w => Pre w → r.e w = KHw (k.e w) (ev w m) :=
  if hm : m.length ≤ 128 then do
    let len := 8 * m.length; let ⟨s, hs⟩ ← ccvG cp k 0 m (lastB len)
    let ⟨r, h⟩ ← cp (lastB len) 0 (len - 64 * lastB len) (lastF len) s (m.drop (8 * lastB len))
    pure ⟨r, by sp; intro p; rw [KHw, ev_len, if_pos hm, KH, h p, hs p, ev_drop, ccv0]; rfl⟩
  else do
    let n := (m.length + 127) / 128
    let ⟨c, hc⟩ ← each _ (fun t => chunkG cp k t ((m.drop (128 * t)).take 128)) n; let ⟨r, h⟩ ← treeG k c n true 0 n
    pure ⟨r, by
      sp; intro p; rw [KHw, ev_len, if_neg hm]
      exact h _ (by omega) fun t a => by rw [hc t (by omega) p, ← ev_drop]; unfold ev; rw [List.map_take]⟩
end ClearedLeafRows
