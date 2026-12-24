import Vrf.Hash.Lms.Proof.Once
/-! Keys, signatures and verdicts are those of note 000014. -/
namespace Vrf.Hash.Lms
open Common Standards.Rfc8554
open Standards (first)
variable [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] {t : Listed O P} (b : Bool) {g : Point O.p Bytes Bytes → Node} (G : Agrees t g)
include G
theorem T_eq (k id) {K} (hK : ∀ q : Fin (2 ^ P.h), K q = vec (once (t.shape b) (M := Id) g k id q) t.sizes.1) (l i) {r hr} (hl : l ≤ P.h)
    (hi : i < 2 ^ (P.h - l)) (e : r = 2 ^ (P.h - l) + i) :
    LMS.T (vec id) K r hr = vec (nodeI (par (t.shape b) (M := Id) g id) (leaf (t.shape b) (M := Id) g k id) l i) t.sizes.2.1 := by
  have := LMS.bounds
  induction l generalizing i r with
  | zero =>
    obtain rfl : r = 2 ^ P.h + i := e
    rw [LMS.T, dite_eq_left (by omega)]
    exact G.tree (.leaf id (ix (2 ^ P.h + i)) (once (t.shape b) (M := Id) g k id i))
      (by simp [Point.bytes, hK, -List.ofFn_succ, Nat.mod_eq_of_lt (show 2 ^ P.h + i < 4294967296 by omega)])
  | succ l ih =>
    have p : 2 ^ (P.h - l) = 2 * 2 ^ (P.h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    have : 2 ^ (P.h - l) ≤ 2 ^ P.h := Nat.pow_le_pow_right (by omega) (by omega)
    rw [LMS.T, dite_eq_right (by omega)]
    simp only [ih (2 * i) (r := 2 * r) (by omega) (by omega) (by omega), ih (2 * i + 1) (r := 2 * r + 1) (by omega) (by omega) (by omega)]
    exact G.tree (.inner id (ix (2 ^ (P.h - l - 1) + i)) _ _) (by
      simp [Point.bytes, -List.ofFn_succ, Nat.sub_sub, ← e, Nat.mod_eq_of_lt (show r < 4294967296 by omega)])
theorem while_eq (id path) (p : List Node) (i c x) {r hr} (hl : i + p.length = P.h) (hc : c < 2 ^ (P.h - i)) (e : r = 2 ^ (P.h - i) + c)
    (hp : ∀ j (hj : j < p.length), path[i + j] = vec p[j] t.sizes.2.1) :
    LMS.candidate.while (vec id) path r i (vec x t.sizes.2.1) hr = vec (climbI (par (t.shape b) (M := Id) g id) i c x p) t.sizes.2.1 := by
  have := LMS.bounds
  induction p generalizing i c x r with
  | nil => rw [LMS.candidate.while, dite_eq_right (by rw [show P.h - i = 0 by simp at hl; omega] at hc e; omega)]; rfl
  | cons y p ih =>
    rw [List.length_cons] at hl
    have d : 2 ^ (P.h - i) = 2 * 2 ^ (P.h - (i + 1)) := by rw [← pow_succ']; congr 1; omega
    have : 2 ^ (P.h - i) ≤ 2 ^ P.h := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.two_pow_pos (P.h - (i + 1))
    have a : path[i] = vec y t.sizes.2.1 := hp 0 (by simp)
    have n : (2 ^ (P.h - (i + 1)) + c / 2) % 4294967296 = r / 2 := by omega
    have w : r / 2 * 2 ^ (i + 1) < 2 ^ (P.h + 1) := lt_of_le_of_lt (by
      rw [pow_succ', ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)) hr
    rw [LMS.candidate.while, dite_eq_left (by omega), climbI_cons, ← ih (i + 1) (c / 2) _ (r := r / 2) (hr := w) (by omega) (by omega) (by omega)
      fun j hj => Eq.trans (by simp only [Nat.add_assoc, Nat.add_comm 1]) (hp (j + 1) (by simpa using hj))]
    dsimp only
    congr 1
    split_ifs <;> first | omega | exact G.tree (.inner id (ix (2 ^ (P.h - i - 1) + c / 2)) _ _) (by simp [Point.bytes, -List.ofFn_succ, Nat.sub_sub, n, a])
variable (g) in
abbrev treeKey (k : Private (t.shape b)) (id : Half) : LMS.PrivateKey := ⟨vec id, .ofFn fun q => onceKey b g k id q, 0⟩
theorem generate (k id) : LMS.generatePrivateKey (random t b k id) = some (treeKey b g k id) := by
  have := LMS.bounds
  have o {α : Type} {n} (f : Fin n → α) : Vector.ofFnM (fun i => some (f i)) = some (.ofFn f) := Vector.ofFnM_pure
  have x (q : Fin (2 ^ P.h)) {h} : (⟨q, h⟩ : Fin (2 ^ 32)) = ix q := Fin.ext (ix_val h).symm
  cases k with
  | inl seed =>
    have u (q i) : LMS.x (vec seed t.sizes.2.1) (vec id) q i = vec (start (t.shape b) (M := Id) g (.inl seed) id q i) t.sizes.1 := by
      unfold LMS.x
      refine G.once (.step id (ix q) (.ofNat _ i) 255 seed) ?_
      simp [Point.bytes, -List.ofFn_succ, Nat.mod_eq_of_lt (i.2.trans_le (t.shape b).hp.2), Nat.mod_eq_of_lt (show q.1 < 4294967296 by omega)]
    simp only [LMS.generatePrivateKey, LMOTS.generatePrivateKey, random, LMS.pseudorandom, Sum.elim_inl, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, o, x, u]
  | inr z =>
    simp only [LMS.generatePrivateKey, LMOTS.generatePrivateKey, random, Sum.elim_inr, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, o, x, treeKey, onceKey, start, Fin.ofNat_val_eq_self]
    rfl
omit O G in
theorem sibling_val (q : Fin (2 ^ P.h)) (i : Fin P.h) : (LMS.sibling q i).val = 2 ^ (P.h - i) + ((q.1 / 2 ^ i.1) ^^^ 1) ∧ (q.1 / 2 ^ i.1) ^^^ 1 < 2 ^ (P.h - i) := by
  have p : 2 ^ P.h = 2 ^ i.1 * 2 ^ (P.h - i) := by rw [← pow_add]; congr 1; omega
  have d : 2 ^ (P.h - i) = 2 * 2 ^ (P.h - (i + 1)) := by rw [← pow_succ']; congr 1; omega
  have : q.1 / 2 ^ i.1 < 2 ^ (P.h - i) := Nat.div_lt_of_lt_mul (p ▸ q.2)
  have e : (2 ^ P.h + q.1) / 2 ^ i.1 = 2 ^ (P.h - i) + q.1 / 2 ^ i.1 := by rw [← Nat.mul_add_div (Nat.two_pow_pos _), ← p]
  simp only [LMS.sibling, e, xor_one]
  generalize q.1 / 2 ^ i.1 = c at *
  split_ifs <;> omega
omit G in
theorem flatten_path (l : List Node) {f : Fin P.h → Vector Standards.Byte P.m} (hl : l.length = P.h) (hf : ∀ i, f i = vec l[i] t.sizes.2.1) :
    (Vector.ofFn f).flatten.toList = octets (l.map .ofFn).flatten := by
  rw [ofFn_eq _ hf, flatten_vec]
  exact congrArg (fun x => octets (List.flatten x)) (List.ext_getElem (by simp [hl]) (by simp))
omit O P G in
theorem signs : Signs := fun t b k id => by
  have G := agrees t
  dsimp only
  generalize (sha256 : Point _ Bytes Bytes → Node) = g at G ⊢
  have := LMS.bounds
  have s : (key (t.shape b) (M := Id) g k id).salt = id := Table.salt_append ..
  have K (c) (q : Fin (2 ^ LMS.h)) : LMS.OTS_PUB_HASH {treeKey b g k id with q := c} q = vec (once (t.shape b) (M := Id) g k id q) t.sizes.1 := by
    simp only [LMS.OTS_PUB_HASH, Fin.getElem_fin, Vector.getElem_ofFn, K_eq b G]
  refine ⟨_, generate b G k id, ?_, fun q => ⟨K _ q, fun msg C hm => ?_⟩⟩
  · simp only [LMS.publicKey, Vector.toList_cast, Vector.toList_append, T_eq b G k id (K 0) LMS.h 0 (r := 1) le_rfl (by simp) (by simp),
      u32_list, vec_list, keyBytes, octets_append, List.append_assoc]
    exact congrArg _ (congrArg _ ((octets_append ..).symm.trans (congrArg octets (List.ofFn_fin_append ..).symm)))
  · obtain ⟨S, e, f⟩ := sign_once b G k (key (t.shape b) (M := Id) g k id) q msg C hm
    rw [s] at e
    rw [LMS.sign, dite_eq_left (by exact q.2)]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.val_castSucc, e]
    refine ⟨_, rfl, ?_⟩
    rw [Vector.toList_cast, Vector.toList_append, flatten_path (t := t) (sign (t.shape b) (M := Id) g k (key (t.shape b) (M := Id) g k id) q msg C).2.2.2
      (siblingsI_length ..) fun i => ?_]
    · simp only [Vector.toList_append, u32_list, f, sigBytes, octets_append]
    · refine (T_eq b G k id (K _) i _ i.2.le (sibling_val ..).2 (sibling_val ..).1).trans (congrArg (vec · _) ?_)
      show _ = (siblingsI _ _ _ _)[i.1]'_
      simp only [siblingsI_eq, List.getElem_map, List.getElem_range, s]
omit G in
theorem found (t : Listed O P) : LMOTS.Table1.find? (·.type = O.type) = some O ∧ LMS.Table2.find? (·.type = P.type) = some P := by
  obtain ⟨u, v⟩ := t
  simp only [LMOTS.Table1, LMS.Table2, List.mem_cons, List.not_mem_nil, or_false] at u v
  constructor
  · rcases u with rfl | rfl | rfl | rfl <;> rfl
  · rcases v with rfl | rfl | rfl | rfl | rfl <;> rfl
omit G in
theorem sig_length (q π) : (sigBytes t b q π).length = 12 + 32 * (O.p + 1) + 32 * π.2.2.2.length := by
  simp only [sigBytes, List.length_append, be_length, once_length, nodes_length, t.sizes.1]; omega
omit O P G in
theorem bytes_list (S i j s h) : (bytes S i j (s := s) h).toList = (S.drop i).take s := rfl
theorem candidate_eq (id) (q : Fin (2 ^ P.h)) (π hm) :
    LMS.candidate LMOTS.Table1 (octets (sigBytes t b q π)) (octets π.1) (vec id) O.type hm = if π.2.2.2.length = P.h then
      some (vec (rootI (t.shape b) g id q (extractI (t.shape b) g id q π) π.2.2.2) t.sizes.2.1) else none := by
  have := LMS.bounds
  have l := sig_length b q π
  have o := once_length b π
  have n := t.sizes.1
  have m := t.sizes.2.1
  have hq : (ix q).val = q := ix_val (by omega)
  have a {h} : strTou32 (first 4 (octets (sigBytes t b q π)) h) = ix q := read_be (by
    rw [octets_take, sigBytes, List.append_assoc, List.append_assoc, List.take_left' (be_length ..), hq])
  have d : (octets (sigBytes t b q π)).drop 4 = octets (onceBytes t b π) ++ octets (be 4 P.type ++ (π.2.2.2.map .ofFn).flatten) := by
    rw [octets_drop, sigBytes, List.append_assoc, List.append_assoc, List.drop_left' (be_length ..), octets_append]
  have c {h} : strTou32 (first 4 ((octets (sigBytes t b q π)).drop 4) h) = O.type := read_be (by
    rw [d, ← octets_append, octets_take, onceBytes, List.append_assoc, List.append_assoc, List.take_left' (be_length ..)])
  have d' : (octets (sigBytes t b q π)).drop (8 + O.n * (O.p + 1)) = octets (be 4 P.type ++ (π.2.2.2.map .ofFn).flatten) := by
    rw [show 8 + O.n * (O.p + 1) = 4 + (4 + O.n * (O.p + 1)) by omega, ← List.drop_drop, d, List.drop_left' (by simp [o])]
  have e {j h} : strTou32 (bytes (octets (sigBytes t b q π)) (8 + O.n * (O.p + 1)) j h) = P.type :=
    read_be (by rw [d', octets_take, List.take_left' (be_length ..)])
  have f {j h} : (bytes (octets (sigBytes t b q π)) 4 j (s := 4 + O.n * (O.p + 1)) h).toList = octets (onceBytes t b π) := by
    rw [bytes_list, d, List.take_left' (by simp [o])]
  unfold LMS.candidate
  simp only [a, c, (found t).1, Option.bind_eq_bind, Option.bind_some, e, f, candidate_once b G, octets_length, l, hq]
  rw [dite_eq_right (by omega), ite_eq_right (by simp), dite_eq_right (by rw [n]; omega), ite_eq_right (by simp)]
  split_ifs with u v v
  · rw [n, m] at u; omega
  · rfl
  · rw [G.tree (.leaf id (ix (2 ^ P.h + q)) (extractI (t.shape b) g id q π))
      (by simp [Point.bytes, -List.ofFn_succ, Nat.mod_eq_of_lt (show 2 ^ P.h + q.1 < 4294967296 by omega)])]
    refine congrArg some (while_eq b G id _ π.2.2.2 0 q _ (by omega) q.2 rfl fun j hj => ?_)
    simp only [Nat.zero_add, Vector.getElem_ofFn]
    refine first_vec _ ?_
    rw [show 12 + O.n * (O.p + 1) + P.m * j = 8 + O.n * (O.p + 1) + (4 + 32 * j) by rw [m]; omega, ← List.drop_drop, d', octets_drop,
      ← List.drop_drop, List.drop_left' (be_length ..), octets_take, ← List.append_nil (List.flatten _), piece _ (by simp) _ j (by simpa),
      List.getElem_map]
  · rw [n, m] at u; omega
omit G in
theorem key_bytes (pk : Key) : keyBytes pk = be 4 P.type ++ (be 4 O.type ++ (.ofFn pk.salt ++ .ofFn pk.root)) := by
  rw [keyBytes, List.append_assoc, ← List.ofFn_fin_append]
  exact congrArg (fun x => _ ++ (_ ++ List.ofFn x)) (Fin.append_castAdd_natAdd (m := 16) (n := 32)).symm
omit O P G in
theorem verifies : Verifies := fun t b pk q m π hm => by
  have G := agrees t
  dsimp only
  generalize (sha256 : Point _ Bytes Bytes → Node) = g at G ⊢
  refine ⟨?_, candidate_once b G .., by rw [sig_length, size]; show _ = _ + 32 * LMOTS.p + _ + _; omega⟩
  have l : (keyBytes pk).length = 56 := by simp [keyBytes, be_length]
  have a {h} : strTou32 (first 4 (octets (keyBytes pk)) h) = LMS.type := read_be (by rw [octets_take, key_bytes, List.take_left' (be_length ..)])
  have c {h} : strTou32 (first 4 ((octets (keyBytes pk)).drop 4) h) = LMOTS.type := read_be (by
    rw [octets_drop, octets_take, key_bytes, List.drop_left' (be_length ..), List.take_left' (be_length ..)])
  have d {h} : first 16 ((octets (keyBytes pk)).drop 8) h = vec pk.salt := first_vec _ (by
    rw [octets_drop, octets_take, key_bytes, ← List.append_assoc, List.drop_left' (by simp [be_length]), List.take_left' List.length_ofFn])
  have e {h} : first LMS.m ((octets (keyBytes pk)).drop 24) h = vec pk.root t.sizes.2.1 := first_vec _ (by
    rw [octets_drop, octets_take, key_bytes, ← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [be_length]),
      List.take_of_length_le (by simp)])
  unfold LMS.verify
  simp only [a, c, (found t).2, d, e, candidate_eq b G, octets_length, l]
  rw [dite_eq_right (by omega), dite_eq_right (by simp [t.sizes.2.1]), Bool.eq_iff_iff, Option.isSome_iff_exists]
  simp only [verify_some]
  split_ifs with u <;> simp [u, vec_inj, Id.run, pure]
omit O P G in
theorem exhausts : Exhausts := fun K S msg hm h => by
  obtain ⟨msg, rfl⟩ := octets_onto msg
  unfold LMS.verify at h
  dsimp only at h
  split at h; · cases h
  split at h; swap; · cases h
  rename_i P hP
  split at h; · cases h
  split at h; swap; · cases h
  rename_i lK _ _ c
  unfold LMS.candidate at c
  dsimp only at c
  split at c; · cases c
  split at c; · cases c
  rename_i same
  obtain ⟨O, hO, c⟩ := Option.bind_eq_some_iff.1 c
  split at c; · cases c
  split at c; · cases c
  split at c; · cases c
  rename_i ty lS
  have t : Listed O P := ⟨List.mem_of_find?_eq_some hO, List.mem_of_find?_eq_some hP⟩
  obtain ⟨n, m, -⟩ := t.sizes
  replace hO := List.find?_some hO
  replace hP := List.find?_some hP
  rw [decide_eq_true_eq] at hO hP
  rw [not_or, not_not, not_le] at lS
  have l : S.length = 44 + 32 * O.p + 32 * P.h := by rw [lS.2, n, m]; omega
  obtain ⟨pk, e⟩ := is_str (n := 48) (K.drop 8) (by rw [List.length_drop]; omega)
  obtain ⟨C, eC⟩ := is_str (n := 32) ((S.drop 8).take 32) (by simp; omega)
  obtain ⟨y, ey⟩ := is_nodes (c := O.p) ((S.drop 40).take (32 * O.p)) (by simp; omega)
  obtain ⟨z, ez⟩ := is_nodes (c := P.h) (S.drop (40 + 32 * O.p + 4)) (by simp; omega)
  have eP : (S.drop (40 + 32 * O.p)).take 4 = octets (be 4 P.type) := by
    rw [← not_not.1 ty, show 40 + 32 * O.p = 8 + O.n * (O.p + 1) by rw [n]; omega]; exact be_read
  refine ⟨O, P, t, fun b => ⟨pk, ⟨_, lS.1⟩, (msg, C, y, .ofFn z), ?_, ?_, rfl⟩⟩
  · simp only [keyBytes, octets_append, List.append_assoc]
    rw [hP, hO, not_not.1 same, ← be_read, ← be_read, ← e, ← cut_off K 4 4, List.take_append_drop]
  · simp only [sigBytes, onceBytes, octets_append, List.append_assoc, List.map_ofFn, Function.comp_def]
    rw [← eP, hO, ← be_read, ← be_read, ← eC, ← ey, ← ez, ← cut_off, ← cut_off S 40, ← cut_off S 8 32, ← cut_off S 4 4, List.take_append_drop]
omit O P G in
theorem stock_eq : Stock := fun _ h => ⟨⟨by simp [LMOTS.Table1], h⟩, fun _ _ => rfl⟩
end Vrf.Hash.Lms
