import EKEM.Hashing.Headers
import EKEM.Hashing.Oracle

/-! # Keys with different seeds have different identifiers

The seed lies in the first of the 64 pieces that are hashed, so equal identifiers need a collision there or at the
root. -/

noncomputable section
namespace EKEM

theorem length_tree (H : Hash) (j : ℕ) (x y : List Bool) : (tree H j x y).length = 64 * 2176 := by
  simp only [tree, List.length_flatMap, length_first, List.map_const', List.length_range, List.sum_replicate_nat]

/-- The hash input for the first piece. -/
def firstPiece (size : ℕ) (pk : PublicKey) : List Bool := header 8 (binary 8 0) ++ first size (padded pk.encode)

theorem take_tree (H : Hash) (pk : PublicKey) :
    (tree H 8 [] pk.encode).take 2176 = first 2176 (H (firstPiece ((padTo 512 pk.encode).length / 64) pk)) := by
  rw [tree, List.range_succ_eq_map, List.flatMap_cons, List.take_left' length_first]
  simp only [firstPiece, Nat.mul_zero, Nat.zero_add, List.nil_append]

theorem seed_eq_of_firstPiece {pk pk' : PublicKey} (h : pk.Valid) (h' : pk'.Valid) {size : ℕ} (large : 528 ≤ size)
    (eq : firstPiece size pk = firstPiece size pk') : pk.seed = pk'.seed := by
  have seed {pk : PublicKey} (h : pk.Valid) : pk.seed = slice 16 512 pk.encode := by
    rw [PublicKey.encode, List.append_assoc, List.append_assoc, slice_append_right (by simp [setByte]),
      slice_append_left h.length_seed]
  rw [seed h, seed h']
  exact first_eq_first.2 fun i hi => first_eq_first.1 (List.append_cancel_left eq) _ (by omega)

theorem pr_keyId_eq {pk pk' : PublicKey} (h : pk.Valid) (h' : pk'.Valid) (length : pk.encode.length = 8 * 26764026)
    (length' : pk'.encode.length = 8 * 26764026) (ne : pk.seed ≠ pk'.seed) :
    (randomOracle maxQuery).pr (fun H => keyId H pk = keyId H pk') ≤ 1 / 2 ^ 256 + 1 / 2 ^ 2176 := by
  have leaves : (randomOracle maxQuery).pr (fun H => tree H 8 [] pk.encode = tree H 8 [] pk'.encode) ≤
      1 / 2 ^ 2176 := by
    have size : (padTo 512 pk.encode).length / 64 = 3345504 := by
      rw [padTo, length_first, length, Nat.ceilDiv_eq_add_pred_div]
    have size' : (padTo 512 pk'.encode).length / 64 = (padTo 512 pk.encode).length / 64 := by
      rw [size, padTo, length_first, length', Nat.ceilDiv_eq_add_pred_div]
    refine le_trans (Law.pr_mono _ fun H eq => by rw [← take_tree, eq, take_tree, size'])
      (pr_collision (mt (seed_eq_of_firstPiece h h' (size := (padTo 512 pk.encode).length / 64) (by omega)) ne) ?_
        (by rw [maxQuery_def]; omega))
    rw [firstPiece, List.length_append, length_header, length_first, maxQuery_def]
    omega
  rw [Law.pr, ex_split (domain · = 7)]
  refine (Law.ex_le_add_pr _ (by positivity) (fun H => Law.pr_le_one ..) fun H differ => ?_).trans
    (add_le_add le_rfl leaves)
  have root (H' : Hash) (pk : PublicKey) : keyId (fun x => if domain x = 7 then H' x else H x) pk =
      first 256 (H' (header 7 [] ++ tree H 8 [] pk.encode)) := by
    rw [keyId, longId, take_first, ite_eq_left domain_header_append, tree_congr (H' := H) fun x hx => ite_eq_right (by omega)]
    rfl
  refine le_trans (Law.pr_mono _ fun H' eq => by rwa [root, root] at eq)
    (pr_collision (x := header 7 [] ++ tree H 8 [] pk.encode) (mt List.append_cancel_left differ) ?_
      (by rw [maxQuery_def]; omega))
  rw [List.length_append, length_header, length_tree, maxQuery_def]
  omega

end EKEM
