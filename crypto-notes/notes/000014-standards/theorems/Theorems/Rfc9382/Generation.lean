import Theorems.Rfc9382.Curves

/-! RFC 9382, Appendix A: the algorithm gives the points that section 6 prints. The kernel runs the search, with a form
of SHA-256 that keeps sixteen words of the message schedule and is proved equal to that of FIPS 180-4. -/
namespace Standards.Rfc9382
open Fips180 SHA256

theorem formatWeierstrass_spec {n : ℕ} (s : Vector Byte (n + 1)) :
    (formatWeierstrass s)[0] = (if s[0].getLsbD 0 then 0x03 else 0x02) ∧ (formatWeierstrass s).toList.tail = s.toList.tail := by
  refine ⟨?_, by obtain ⟨⟨_ | _⟩, h⟩ := s <;> rfl⟩
  rw [formatWeierstrass, Vector.getElem_set_self]; generalize s[0] = b; revert b; decide

theorem formatEdwards448_spec (s : Vector Byte 57) :
    (formatEdwards448 s)[56] = (if s[56].msb then 0x80 else 0x00) ∧ ∀ i : Fin 56, (formatEdwards448 s)[i] = s[i] := by
  refine ⟨?_, fun i => Vector.getElem_set_ne _ _ (by omega)⟩
  rw [formatEdwards448, Vector.getElem_set_self]; generalize s[56] = b; revert b; decide

/-- Makes the kernel evaluate `x` before it goes on. -/
private def force {α : Type} (x : ℕ) (f : ℕ → α) : α := x.casesOn (f 0) fun n => f n.succ

private theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

private def add (x y : ℕ) : ℕ := (x.add y).mod 4294967296
private def rot (x n m : ℕ) : ℕ := (x.shiftRight n).lor ((x.shiftLeft m).mod 4294967296)

private def rounds : List ℕ → (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 a b c d e f g h : ℕ) → List ℕ
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a, b, c, d, e, f, g, h => [a, b, c, d, e, f, g, h]
  | k :: ks, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, a, b, c, d, e, f, g, h =>
    force (add (add (add (add h (((rot e 6 26).xor (rot e 11 21)).xor (rot e 25 7)))
      ((e.land f).xor ((Nat.sub 4294967295 e).land g))) k) w0) fun T1 =>
    force (add T1 (add (((rot a 2 30).xor (rot a 13 19)).xor (rot a 22 10))
      (((a.land b).xor (a.land c)).xor (b.land c)))) fun a' =>
    force (add d T1) fun e' =>
    force (add (add (add (((rot w14 17 15).xor (rot w14 19 13)).xor (w14.shiftRight 10)) w9)
      (((rot w1 7 25).xor (rot w1 18 14)).xor (w1.shiftRight 3))) w0) fun w16 =>
    rounds ks w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 a' a b c e' e f g

private theorem rounds_eq (W : ℕ → Word 32) (hW : ∀ t, σ1 (W (t + 14)) + W (t + 9) + σ0 (W (t + 1)) + W t = W (t + 16))
    (ks : List (Word 32)) (t) (a b c d e f g h : Word 32) :
    rounds (ks.map (·.toNat)) (W t).toNat (W (t + 1)).toNat (W (t + 2)).toNat (W (t + 3)).toNat (W (t + 4)).toNat
      (W (t + 5)).toNat (W (t + 6)).toNat (W (t + 7)).toNat (W (t + 8)).toNat (W (t + 9)).toNat (W (t + 10)).toNat
      (W (t + 11)).toNat (W (t + 12)).toNat (W (t + 13)).toNat (W (t + 14)).toNat (W (t + 15)).toNat
      a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat =
    let s := (ks.zipIdx t).foldl (fun s k => round k.1 (W k.2) s) (a, b, c, d, e, f, g, h)
    [s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2].map (·.toNat) := by
  induction ks generalizing t a b c d e f g h with
  | nil => rfl
  | cons k ks ih =>
    refine .trans ?_ (ih (t + 1) ..)
    simp only [List.map_cons, rounds, force_eq, ← hW t, Sigma0, Sigma1, σ0, σ1, Ch, Maj, ROTR, SHR, BitVec.toNat_add,
      BitVec.toNat_xor, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight]
    rfl

private theorem getElem_schedule (M : Block 32) {n t : ℕ} (h : t < n) : (schedule M n)[t] = (schedule M (t + 1))[t] := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain rfl | h := Nat.lt_succ_iff_lt_or_eq.1 h |>.symm
    · rfl
    · rw [schedule, Vector.getElem_push_lt h, ih h]

private def sha : Bytes → Bytes
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =>
    let w (a b c d : Byte) := natOfBytesLE [d, c, b, a] % 2 ^ 32
    (List.zipWith (BitVec.ofNat 32 · + ·) (rounds (K.toList.map (·.toNat))
      (w b0 b1 b2 b3) (w b4 b5 b6 b7) (w b8 b9 b10 b11) (w b12 b13 b14 b15)
      (w b16 b17 b18 b19) (w b20 b21 b22 b23) (w b24 b25 b26 b27) (w b28 b29 b30 b31) 0x80000000 0 0 0 0 0 0 256
      H0[0].toNat H0[1].toNat H0[2].toNat H0[3].toNat H0[4].toNat H0[5].toNat H0[6].toNat H0[7].toNat) H0.toList).flatMap
      fun x => [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]
  | _ => []

private theorem processBlock_rounds (H : Vector (Word 32) 8) (M : Block 32) :
    (processBlock H M).toList = List.zipWith (BitVec.ofNat 32 · + ·) (rounds (K.toList.map (·.toNat))
      M[0].toNat M[1].toNat M[2].toNat M[3].toNat M[4].toNat M[5].toNat M[6].toNat M[7].toNat
      M[8].toNat M[9].toNat M[10].toNat M[11].toNat M[12].toNat M[13].toNat M[14].toNat M[15].toNat
      H[0].toNat H[1].toNat H[2].toNat H[3].toNat H[4].toNat H[5].toNat H[6].toNat H[7].toNat) H.toList := by
  obtain ⟨W, step, init, all⟩ : ∃ W : ℕ → Word 32,
      (∀ t, σ1 (W (t + 14)) + W (t + 9) + σ0 (W (t + 1)) + W t = W (t + 16)) ∧ (∀ t (h : t < 16), M[t] = W t) ∧
      ∀ t : Fin 64, (schedule M 64)[t] = W t :=
    ⟨fun t => (schedule M (t + 1))[t], fun t => by
      beta_reduce
      conv_rhs => rw [schedule, Vector.getElem_push_eq, dif_no (by omega)]
      simp only [getElem_schedule M (n := t + 16)]; rfl,
    fun t h => by simp only; rw [schedule, Vector.getElem_push_eq, dif_yes (by omega)],
    fun t => getElem_schedule M t.isLt⟩
  have K' : K.toList.zipIdx = (List.finRange 64).map fun t => (K[t], t.val) := by
    generalize K = K; exact List.ext_getElem (by simp) (by simp)
  have := rounds_eq W step K.toList 0
  simp only [Nat.zero_add, K', List.foldl_map] at this
  simp only [processBlock_eq, init, all, this]
  generalize List.finRange 64 = ts, K = K
  rw [Fast.toList8 H]; simp

private theorem sha_eq (B : Vector Byte 32) (h) : (SHA256.bytes B h).toList = sha B := by
  have e := congrFun (congrFun (eq_of_heq (Hash.mk.inj Fast.SHA256.bytes_eq).2.2.2) B) h
  rw [show SHA256.bytes.hash B h = _ from e, Fast.digest, toList_first, List.take_of_length_le (by simp),
    ← Fast.SHA256.processBlock_eq]
  unfold Fast.preprocess512
  extract_lets P
  rw [show P.length / 64 = 1 by simp [P], show ∀ v : Vector (Block 32) 1, v.toList = [v[0]] from
    fun ⟨⟨[_]⟩, _⟩ => rfl, List.foldl_cons, List.foldl_nil, processBlock_rounds]
  simp only [Fast.getElem_blocks, show P = B.toList ++ 0x80 :: .replicate 29 0 ++ [1, 0] by simp [P]; decide +kernel]
  clear e P
  obtain ⟨⟨l⟩, hl⟩ := B
  iterate 32 (rcases l with _ | ⟨_, l⟩; · simp at hl)
  obtain rfl : l = [] := by simpa using hl
  simp only [Vector.toList_mk, sha]
  congr; funext x; simp [bytesBE, bytesLE, Vector.toList_ofFn, List.ofFn_succ]

/-- At most `i` steps of the search, with the next three blocks at hand. -/
private def steps (ok : Bytes → Bool) (form : Bytes → Bytes) : (i : ℕ) → (B₀ B₁ B₂ : Bytes) → Option Bytes
  | 0, _, _, _ => none
  | i + 1, B₀, B₁, B₂ => if ok (form (B₀ ++ (B₁ ++ B₂))) then some (form (B₀ ++ (B₁ ++ B₂))) else steps ok form i B₁ B₂ (sha B₂)

private theorem take_blocks (B : Vector Byte 32) {m n : ℕ} (hm : m ≤ 3) (hn : n ≤ 32 * m) :
    (blocks B m).toList.take n = (B.toList ++ (sha B ++ sha (sha B))).take n := by
  have l (B : Vector Byte 32) : (sha B).length = 32 := by rw [← sha_eq B (by simp)]; simp
  have step (B : Vector Byte 32) (m) : (blocks B (m + 1)).toList = B.toList ++ (blocks (SHA256.bytes B (by simp)) m).toList := by
    rw [blocks, Vector.toList_cast, Vector.toList_append]
  have zero (B) : (blocks B 0).toList = [] := rfl
  interval_cases m
  · simp_all
  · rw [step, zero, List.append_nil, List.take_append_of_le_length (by simpa)]
  · rw [step, step, zero, List.append_nil, sha_eq, ← List.append_assoc, eq_comm, List.take_append_of_le_length (by simpa [l])]
  · rw [step, step, step, zero, List.append_nil, sha_eq (SHA256.bytes.hash ..), sha_eq]

private theorem search_of_steps {G : Group} {n : ℕ} {format : Vector Byte n → Vector Byte n} (hn : n ≤ 96) {ok form}
    (hok : ∀ s, (G.decode s).any G.hasOrderP = ok s) (hform : ∀ X h, (format (first n X h)).toList = form X)
    {s : Vector Byte n} (i) (B : Vector Byte 32) (e : steps ok form i B.toList (sha B) (sha (sha B)) = some s.toList) :
    search G format B = some s := by
  induction i generalizing B with
  | zero => cases e
  | succ i ih =>
    have c : (candidate format B).toList = form (B.toList ++ (sha B ++ sha (sha B))) := by
      rw [← hform _ (by rw [← sha_eq B (by simp), ← sha_eq _ (by simp)]; simpa), candidate]
      congr 2; exact Vector.toList_inj.1 (take_blocks B (ceilDiv_le hn) (Nat.mul_comm .. ▸ le_ceilDiv_mul n 32))
    rw [steps, ← c, ← hok] at e
    rw [search]; split at e
    next h => exact (if_yes h ..).trans (congrArg some (Vector.toList_inj.1 (Option.some.inj e)))
    next h => exact (if_no h ..).trans (ih _ (by rwa [sha_eq]))

private theorem generate_of_steps {G : Group} {n : ℕ} {format : Vector Byte n → Vector Byte n} (hn : n ≤ 96) {ok form}
    (hok : ∀ s, (G.decode s).any G.hasOrderP = ok s) (hform : ∀ X h, (format (first n X h)).toList = form X)
    {s : Vector Byte n} {seed h} (i) (e : let B := (Fast.SHA256.bytes.hash seed h).toList
      steps ok form i B (sha B) (sha (sha B)) = some s.toList) : generate G format seed h = some s := by
  have e' := congrFun (congrFun (eq_of_heq (Hash.mk.inj Fast.SHA256.bytes_eq).2.2.2) seed) h
  exact search_of_steps hn hok hform i _ (by rwa [show SHA256.bytes.hash seed h = _ from e'])

private theorem nist {K : Fq} [K.Valid] (D : Domain K) [D.Valid] (one : D.h = 1) {n : ℕ} (hn : n + 1 ≤ 96)
    {s : Vector Byte (n + 1)} {seed h} (i) (e : let B := (Fast.SHA256.bytes.hash seed h).toList
      steps (fun s => ((weierstrass D true).decode s).any (· ≠ (weierstrass D true).I))
        (fun X => (X.take (n + 1)).modifyHead (· &&& 0x01 ||| 0x02)) i B (sha B) (sha (sha B)) = some s.toList) :
    generate (weierstrass D true) formatWeierstrass seed h = some s :=
  generate_of_steps hn (fun s => by
      cases e : (weierstrass D true).decode s with
      | none => rfl
      | some X =>
        obtain ⟨⟨a, rfl⟩, -⟩ := ((weierstrass.isGroup D true).decode ..).1 e
        exact Bool.eq_iff_iff.2 (((weierstrass.isGroup D true).hasOrderP_of_ne one a).to_iff.trans (@decide_eq_true_iff _ (_)).symm))
    (fun X h => by cases X <;> simp_all [formatWeierstrass, first]) i e

theorem P256.generate_M :
    generate (P256 true) formatWeierstrass (seedM P256.name) (by decide +kernel) = some P256.M :=
  nist _ rfl (by decide) 5 (by decide +kernel)
theorem P256.generate_N :
    generate (P256 true) formatWeierstrass (seedN P256.name) (by decide +kernel) = some P256.N :=
  nist _ rfl (by decide) 3 (by decide +kernel)

theorem P384.generate_M :
    generate (P384 true) formatWeierstrass (seedM P384.name) (by decide +kernel) = some P384.M :=
  nist _ rfl (by decide) 3 (by decide +kernel)
theorem P384.generate_N :
    generate (P384 true) formatWeierstrass (seedN P384.name) (by decide +kernel) = some P384.N :=
  nist _ rfl (by decide) 1 (by decide +kernel)

theorem P521.generate_M :
    generate (P521 true) formatWeierstrass (seedM P521.name) (by decide +kernel) = some P521.M :=
  nist _ rfl (by decide) 368 (by decide +kernel)
theorem P521.generate_N :
    generate (P521 true) formatWeierstrass (seedN P521.name) (by decide +kernel) = some P521.N :=
  nist _ rfl (by decide) 343 (by decide +kernel)

theorem edwards25519.generate_M :
    generate edwards25519 id (seedM edwards25519.name) (by decide +kernel) = some edwards25519.M :=
  generate_of_steps (by decide) (fun _ => rfl) (fun _ _ => rfl) 21 (by decide +kernel)
theorem edwards25519.generate_N :
    generate edwards25519 id (seedN edwards25519.name) (by decide +kernel) = some edwards25519.N :=
  generate_of_steps (by decide) (fun _ => rfl) (fun _ _ => rfl) 7 (by decide +kernel)

private theorem form448 (X h) : (formatEdwards448 (first 57 X h)).toList = (X.take 57).modify 56 (· &&& 0x80) := by
  rw [formatEdwards448, Vector.toList_set, List.modify_eq_set]; simp [show 56 < X.length by omega]

theorem edwards448.generate_M :
    generate edwards448 formatEdwards448 (seedM edwards448.name) (by decide +kernel) = some edwards448.M :=
  generate_of_steps (by decide) (fun _ => rfl) form448 2 (by decide +kernel)
theorem edwards448.generate_N :
    generate edwards448 formatEdwards448 (seedN edwards448.name) (by decide +kernel) = some edwards448.N :=
  generate_of_steps (by decide) (fun _ => rfl) form448 16 (by decide +kernel)

end Standards.Rfc9382
