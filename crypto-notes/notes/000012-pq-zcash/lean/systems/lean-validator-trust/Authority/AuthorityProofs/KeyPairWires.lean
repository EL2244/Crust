import Authority.AuthorityProofs.TableTest
/-! The wires of a key pair meet the table. -/
set_option linter.deprecated false
namespace ByteValidator.ApprovalWords
attribute [local irreducible] tab ByteValidator.sum S8 ZE sbox inv8 gm
theorem all_id {a : Array Bool} (h : a.all id) {u} (l : u < a.size) : a[u]! := by rw [getElem!_pos a u l]; exact Array.all_eq_true.1 h u l
variable {T : ApTab} {hm : Str} (v : Array Byte)
theorem run_get (n) {u} (l : u < 2177) : (T.run v (n + 1))[u]! = if u < 2112 then sbox (evB T.forms[u]! (T.run v n)) ^^^ 0x63 else (T.run v n)[u]! := by
  rw [ApTab.run, tab_get _ l]
theorem run_fix {u} (a : 2112 ≤ u) (c : u < 2177) : ∀ n, (T.run v n)[u]! = v[u]!
  | 0 => rfl
  | n + 1 => by rw [run_get v n c, if_neg (by omega), run_fix a c n]
theorem evB_congr {v w : Array Byte} {f : List (ℕ × ℕ)} (h : ∀ y ∈ f, v[y.1]! = w[y.1]!) : evB f v = evB f w := List.foldr_ext _ _ _ fun y m s => by rw [h y m]
theorem run_st (rg : ∀ u : ℕ, ∀ z ∈ T.forms[u]!, z.1 ≤ 2176 ∧ z.2 < 256) : ∀ n, ∀ u < 2177, (T.known n)[u]! → (T.run v (n + 1))[u]! = (T.run v n)[u]!
  | 0, u, l, h => by rw [ApTab.known, tab_get _ l] at h; rw [run_fix v (of_decide_eq_true h) l, ApTab.run]
  | n + 1, u, l, h => by
    by_cases a : u < 2112
    · rw [ApTab.known, tab_get _ l, decide_eq_false (by omega), Bool.false_or, List.all_eq_true] at h
      rw [run_get v _ l, run_get v n l, if_pos a, if_pos a, evB_congr fun y m => run_st rg n _ (by have := rg u y m; omega) (h y m)]
    · rw [run_fix v (by omega) l, run_fix v (by omega) l]
theorem bytes_get (h : v[2176]! = 1) {i} (l : i ≤ 2176) : (bytesV v.toList)[i]! = s8 (v[i]!).1 := by
  rw [bytesV, tab_get _ (by omega), Array.toArray_toList]
  split
  exacts [S8_b _, by rw [show i = 2176 by omega, h, s8_one]]
theorem lift_ev (h : v[2176]! = 1) : ∀ f : List (ℕ × ℕ), (∀ y ∈ f, y.1 ≤ 2176 ∧ y.2 < 256) → lift (bytesV v.toList) f = s8 (evB f v)
  | [], _ => s8_zero.symm
  | y :: f, k => by
    have := k y (.head _)
    rw [lift_cons, lift_ev h f fun y m => k y (.tail _ m), evB, evB, List.foldr_cons, s8_xor, s8_gm, bytes_get v h this.1, ← S8_b (Fin.ofNat _ _), Fin.val_ofNat,
      Nat.mod_eq_of_lt this.2]
theorem key_eq (n) {s : Str} (l : s.length = 32) (h : ∀ i < 32, v[n + i]! = s[i]!) : keyAt (v[·]!) n = s :=
  List.ext_getElem (by simp [keyAt, l]) fun i a c => by simp only [keyAt, List.getElem_map, List.getElem_range, h i (l ▸ c), getElem!_pos s i c]
theorem run_holds (t : T.test hm) {z k : Str} (lz : z.length = 32) (lk' : k.length = 32) {n} (kn : (T.known (n + 1)).all id) (h1 : v[2176]! = 1)
    (hz : ∀ i < 32, v[2112 + i]! = z[i]!) (hk : ∀ i < 32, v[2144 + i]! = k[i]!) :
    (T.run v (n + 1)).size = 2177 ∧ Holds T (bytesV (T.run v (n + 1)).toList) (ckw (lk hm k (vk z))) := by
  have rg := (test_ok t).2.2.2.1
  have o := (run_fix (T := T) v (by decide) (by decide) (n + 1)).trans h1
  refine ⟨by rw [ApTab.run, tab_size], (holds_iff t (fun i l => bytes_get _ o l.le) (by rw [bytes_get _ o le_rfl, o, s8_one]) (fun u l => ?_) _).2 fun i _ => ?_⟩
  · rw [bytes_get _ o (by omega), lift_ev _ o _ (rg u), gate_iff, ← run_st v rg _ u (by omega) (all_id kn (by rw [ApTab.known, tab_size]; omega)),
      run_get v _ (by omega), if_pos l]
  · rw [key_eq _ 2144 lk' fun i l => (run_fix v (by omega) (by omega) _).trans (hk i l), key_eq _ 2112 lz fun i l => (run_fix v (by omega) (by omega) _).trans (hz i l)]
theorem wires_holds (t : T.test hm) {z k : Str} (lz : z.length = 32) (lk' : k.length = 32) : (T.wires z k).size = 2177 ∧
    Holds T (bytesV (T.wires z k).toList) (ckw (lk hm k (vk z))) := by
  obtain ⟨n, e⟩ : ∃ n, 16 = n + 1 := ⟨15, rfl⟩
  rw [ApTab.wires, e]
  exact run_holds _ t lz lk' (e ▸ (test_ok t).2.2.2.2.2) (by rw [tab_get _ (by decide), if_neg (by decide), if_neg (by decide)])
    (fun i l => by rw [tab_get _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]) fun i l => by
      rw [tab_get _ (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
end ByteValidator.ApprovalWords
#print axioms ByteValidator.ApprovalWords.wires_holds
