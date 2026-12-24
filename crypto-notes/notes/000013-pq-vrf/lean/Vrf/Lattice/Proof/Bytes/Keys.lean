import Vrf.Lattice.Proof.Bytes.Pack
import Vrf.Lattice.Statement.Moves
/-! # Reading a public key inverts writing it -/
namespace Vrf.Lattice
open Common
variable {r n n' q : ℕ}

/-- All coefficients lie in [0, q). -/
def Blocks.Reduced (q : ℕ) (t : Blocks r n) : Prop := ∀ a i u, 0 ≤ t a i u ∧ t a i u < q
theorem Layer.make_reduced (hq : 0 < q) (A : Mat r n n') (M e : Blocks r n) (s : Vec n') : (Layer.make q A M e s).t.Reduced q :=
  fun _ _ _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
@[simp] theorem encodeT_length (t : Blocks r n) : (encodeT q t).length = 32 * (r * n) * bits q := by
  rw [encodeT, pack_length, List.length_map, Blocks.list_length, show 256 * n * r * bits q = 8 * (32 * (r * n) * bits q) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
theorem Blocks.Reduced.getD {t : Blocks r n} (h : t.Reduced q) {j : ℕ} (hj : j < 256 * (r * n)) :
    0 ≤ t.list.getD j 0 ∧ t.list.getD j 0 < q := by
  rw [List.getD_eq_getElem _ _ (by rw [Blocks.list_length]; linarith)]
  obtain ⟨a, i, u, e⟩ := Blocks.mem_list.1 (List.getElem_mem (l := t.list) (n := j) (by rw [Blocks.list_length]; linarith))
  exact e ▸ h a i u
theorem unpack_encodeT {t : Blocks r n} (h : t.Reduced q) (rest : Bytes) {j : ℕ} (hj : j < 256 * (r * n)) :
    (unpack (bits q) (encodeT q t ++ rest) j : ℤ) = t.list.getD j 0 := by
  rw [unpack_append (by rw [encodeT_length]; nlinarith), encodeT, unpack_pack
    (by rw [List.length_map, Blocks.list_length]; exact ⟨32 * n * r * bits q, by ring⟩) fun x hx => ?_,
    show (0 : ℕ) = Int.toNat 0 from rfl, List.getD_map, Int.toNat_of_nonneg (h.getD hj).1]
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, i, u, rfl⟩ := Blocks.mem_list.1 hy
  have := h a i u; have := le_two_pow_bits q; omega
theorem of_encodeT {t : Blocks r n} (h : t.Reduced q) (rest : Bytes) :
    Blocks.of r n (fun j => unpack (bits q) (encodeT q t ++ rest) j) = t :=
  (Blocks.of_congr fun j hj => unpack_encodeT h rest (by linarith)).trans t.of_list
theorem encodeT_inj {t t' : Blocks r n} (h : t.Reduced q) (h' : t'.Reduced q) (e : encodeT q t = encodeT q t') : t = t' := by
  rw [← of_encodeT h [], e, of_encodeT h']
theorem unpack_take {L j m : ℕ} (h : L * (j + 1) ≤ 8 * m) (b : Bytes) : unpack L (b.take m) j = unpack L b j := by
  rcases le_total m b.length with hm | hm
  · rw [← unpack_append (b := b.take m) (by rwa [List.length_take, min_eq_left hm]) (b.drop m), List.take_append_drop]
  · rw [List.take_of_length_le hm]
/-- Writing what was read gives the bytes back. -/
theorem encodeT_of {b : Bytes} (h : 32 * (r * n) * bits q ≤ b.length) :
    encodeT q (Blocks.of r n fun j => unpack (bits q) b j) = b.take (32 * (r * n) * bits q) := by
  have hl : (b.take (32 * (r * n) * bits q)).length = 32 * (r * n) * bits q := by rw [List.length_take, min_eq_left h]
  rw [← pack_unpack (L := bits q) (n := 256 * n * r) (b := b.take _) (by rw [hl]; ring), encodeT, Blocks.list_of]
  refine congrArg _ (List.ext_getElem (by simp) fun j h₁ _ => ?_)
  have hj : j < 256 * n * r := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, zero_add, Int.toNat_natCast]
  rw [unpack_take (by nlinarith)]

variable {P : Params}
theorem Masked.q_pos (M : Masked) : 0 < M.q := Nat.two_pow_pos _
theorem Params.Sized.q_pos (h : P.Sized) : 0 < P.q := by have := h.prime.1; omega
theorem Params.offset_zero : P.offset 0 = 0 := rfl
theorem Params.offset_succ {i : ℕ} (h : i < 7) :
    P.offset (i + 1) = P.offset i + 32 * (P.layers.getD i (0, 0)).2 * bits (P.layers.getD i (0, 0)).1 := by
  interval_cases i <;> simp [Params.offset, Params.layers, add_assoc]
theorem Params.offset_seven : P.offset 7 = P.offset 6 + 32 * P.bind * bits P.q := Params.offset_succ (by norm_num)
@[simp] theorem Head.bytes_length (K : Head P) : K.bytes.length = P.offset 6 := by
  simp [Head.bytes, Params.offset, Params.layers]
/-- The string of a key. -/
def keyBytes (K : Head P) (K7 : Binding P) : Bytes := K.bytes ++ encodeT P.q K7.t
@[simp] theorem keyBytes_length (K : Head P) (K7 : Binding P) : (keyBytes K K7).length = P.offset 7 := by
  simp [keyBytes, Params.offset_seven]
@[simp] theorem take_keyBytes (K : Head P) (K7 : Binding P) : (keyBytes K K7).take (P.offset 6) = K.bytes :=
  List.take_left' K.bytes_length
/-- The matrices of a head. -/
def Head.shared (K : Head P) : Shared P := ⟨K.K1.A, K.K2.A, K.K3.A, K.K4.A, K.K5.A, K.K6.A⟩
@[simp] theorem Head.shared_make (A : Shared P) (S : Secrets P) : (Head.make A S).shared = A := rfl
@[simp] theorem Head.shared_read (A : Shared P) (pk : Bytes) : (Head.read P A pk).shared = A := rfl
structure Head.Reduced (K : Head P) : Prop where
  (t1 : K.K1.t.Reduced P.L1.q) (t2 : K.K2.t.Reduced P.L2.q) (t3 : K.K3.t.Reduced P.q) (t4 : K.K4.t.Reduced P.q)
  (t5 : K.K5.t.Reduced P.q) (t6 : K.K6.t.Reduced P.q)
theorem Head.make_reduced (hq : 0 < P.q) (A : Shared P) (S : Secrets P) : (Head.make A S).Reduced :=
  ⟨Layer.make_reduced P.L1.q_pos _ _ _ _, Layer.make_reduced P.L2.q_pos _ _ _ _, Layer.make_reduced hq _ _ _ _, Layer.make_reduced hq _ _ _ _,
    Layer.make_reduced hq _ _ _ _, Layer.make_reduced hq _ _ _ _⟩
theorem Binding.make_reduced (hq : 0 < P.q) (A7 : Mat 1 P.bind P.n6) (S : Secrets P) : (Binding.make A7 S).t.Reduced P.q :=
  Layer.make_reduced hq _ _ _ _

/-- Each layer's encoding begins at its offset. -/
theorem Head.drop_bytes (K : Head P) (rest : Bytes) : ∃ r₁ r₂ r₃ r₄ r₅,
    (K.bytes ++ rest).drop (P.offset 0) = encodeT P.L1.q K.K1.t ++ r₁ ∧ (K.bytes ++ rest).drop (P.offset 1) = encodeT P.L2.q K.K2.t ++ r₂ ∧
    (K.bytes ++ rest).drop (P.offset 2) = encodeT P.q K.K3.t ++ r₃ ∧ (K.bytes ++ rest).drop (P.offset 3) = encodeT P.q K.K4.t ++ r₄ ∧
    (K.bytes ++ rest).drop (P.offset 4) = encodeT P.q K.K5.t ++ r₅ ∧ (K.bytes ++ rest).drop (P.offset 5) = encodeT P.q K.K6.t ++ rest := by
  have step {i : ℕ} (hi : i < 7) {l a b : Bytes} (h : l.drop (P.offset i) = a ++ b)
      (ha : a.length = 32 * (P.layers.getD i (0, 0)).2 * bits (P.layers.getD i (0, 0)).1) : l.drop (P.offset (i + 1)) = b := by
    rw [Params.offset_succ hi, ← List.drop_drop, h, List.drop_left' ha]
  have h0 : (K.bytes ++ rest).drop (P.offset 0) = encodeT P.L1.q K.K1.t ++ (encodeT P.L2.q K.K2.t ++ (encodeT P.q K.K3.t ++
      (encodeT P.q K.K4.t ++ (encodeT P.q K.K5.t ++ (encodeT P.q K.K6.t ++ rest))))) := by
    simp only [Head.bytes, List.append_assoc]; rfl
  have h1 := step (by norm_num) h0 (encodeT_length _)
  have h2 := step (by norm_num) h1 (encodeT_length _)
  have h3 := step (by norm_num) h2 (encodeT_length _)
  have h4 := step (by norm_num) h3 (encodeT_length _)
  exact ⟨_, _, _, _, _, h0, h1, h2, h3, h4, step (by norm_num) h4 (encodeT_length _)⟩
theorem Head.read_bytes {K : Head P} (h : K.Reduced) (rest : Bytes) : Head.read P K.shared (K.bytes ++ rest) = K := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ := K.drop_bytes rest
  unfold Head.read readT
  rw [h1, h2, h3, h4, h5, h6]
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := K
  congr 2
  exacts [of_encodeT h.t1 _, of_encodeT h.t2 _, of_encodeT h.t3 _, of_encodeT h.t4 _, of_encodeT h.t5 _, of_encodeT h.t6 _]
theorem Binding.read_t {K7 : Binding P} (h : K7.t.Reduced P.q) (K : Head P) (s : P.Stream) :
    Binding.read P s (keyBytes K K7) = ⟨K7.t, .draw _ _ _ P.q s⟩ := by
  unfold Binding.read readT
  rw [keyBytes, List.drop_left' K.bytes_length, ← List.append_nil (encodeT ..)]
  congr 1
  exact of_encodeT h _
theorem keyOk_keyBytes {K : Head P} {K7 : Binding P} (h : K.Reduced) (h7 : K7.t.Reduced P.q) : KeyOk P (keyBytes K K7) := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ := K.drop_bytes (encodeT P.q K7.t)
  have h0 : (K.bytes ++ encodeT P.q K7.t).drop (P.offset 6) = encodeT P.q K7.t ++ [] := by
    rw [List.drop_left' K.bytes_length, List.append_nil]
  have k {r n q : ℕ} {t : Blocks r n} (h : t.Reduced q) (rest : Bytes) {j : ℕ} (hj : j < 256 * (r * n)) :
    (unpack (bits q) (encodeT q t ++ rest) j : ℤ) < q := unpack_encodeT h rest hj ▸ (h.getD hj).2
  refine ⟨keyBytes_length .., fun i hi j hj => ?_⟩
  unfold readT keyBytes
  interval_cases i
  · exact h1 ▸ k h.t1 _ hj
  · exact h2 ▸ k h.t2 _ hj
  · exact h3 ▸ k h.t3 _ hj
  · exact h4 ▸ k h.t4 _ hj
  · exact h5 ▸ k h.t5 _ hj
  · exact h6 ▸ k h.t6 _ hj
  · exact h0 ▸ k h7 _ (by rwa [one_mul])

/-! ## An honest key -/
theorem Head.read_make (hq : 0 < P.q) (A : Shared P) (S : Secrets P) (rest : Bytes) :
    Head.read P A ((Head.make A S).bytes ++ rest) = Head.make A S := Head.read_bytes (Head.make_reduced hq A S) rest
theorem Binding.read_make (hq : 0 < P.q) (K : Head P) (s : P.Stream) (S : Secrets P) :
    Binding.read P s (keyBytes K (Binding.make (.draw _ _ _ P.q s) S)) = Binding.make (.draw _ _ _ P.q s) S :=
  Binding.read_t (Binding.make_reduced hq _ S) K s
theorem keyOk_make (hq : 0 < P.q) (A : Shared P) (A7 : Mat 1 P.bind P.n6) (S : Secrets P) :
    KeyOk P (keyBytes (Head.make A S) (Binding.make A7 S)) :=
  keyOk_keyBytes (Head.make_reduced hq A S) (Binding.make_reduced hq A7 S)

/-! ## A key that passes step 1 of Verify -/
theorem KeyOk.reduced {pk : Bytes} (h : KeyOk P pk) {i r n : ℕ} (hi : i < 7) (e : (P.layers.getD i (0, 0)).2 = r * n) :
    (Blocks.of r n (readT P pk i)).Reduced (P.layers.getD i (0, 0)).1 := fun a j u =>
  ⟨Int.natCast_nonneg _, h.2 i hi _ (by
    have : n * (a + 1) ≤ n * r := Nat.mul_le_mul_left _ a.isLt
    have := j.isLt; have := u.isLt
    rw [e]; nlinarith)⟩
theorem KeyOk.head {pk : Bytes} (h : KeyOk P pk) (A : Shared P) : (Head.read P A pk).Reduced :=
  ⟨h.reduced (i := 0) (by norm_num) rfl, h.reduced (i := 1) (by norm_num) rfl, h.reduced (i := 2) (by norm_num) rfl,
    h.reduced (i := 3) (by norm_num) rfl, h.reduced (i := 4) (by norm_num) rfl, h.reduced (i := 5) (by norm_num) rfl⟩
theorem KeyOk.binding {pk : Bytes} (h : KeyOk P pk) (s : P.Stream) : (Binding.read P s pk).t.Reduced P.q :=
  h.reduced (i := 6) (by norm_num) (one_mul _).symm
theorem Params.offset_mono {i j : ℕ} (h : i ≤ j) : P.offset i ≤ P.offset j :=
  ((List.take_sublist_take_left h).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem take_offset_succ {pk : Bytes} {i r n : ℕ} (hi : i < 7) (h : P.offset (i + 1) ≤ pk.length)
    (e : (P.layers.getD i (0, 0)).2 = r * n) : pk.take (P.offset (i + 1)) =
      pk.take (P.offset i) ++ encodeT (P.layers.getD i (0, 0)).1 (Blocks.of r n (readT P pk i)) := by
  rw [Params.offset_succ hi, e] at h ⊢
  unfold readT
  rw [encodeT_of (by rw [List.length_drop]; omega), List.take_add]
/-- Writing a key that was read gives the string back. -/
theorem Head.bytes_read {pk : Bytes} (h : P.offset 6 ≤ pk.length) (A : Shared P) :
    (Head.read P A pk).bytes = pk.take (P.offset 6) := by
  have m {i : ℕ} (hi : i ≤ 6) : P.offset i ≤ pk.length := (Params.offset_mono hi).trans h
  rw [take_offset_succ (i := 5) (by norm_num) h rfl, take_offset_succ (i := 4) (by norm_num) (m (by norm_num)) rfl,
    take_offset_succ (i := 3) (by norm_num) (m (by norm_num)) rfl, take_offset_succ (i := 2) (by norm_num) (m (by norm_num)) rfl,
    take_offset_succ (i := 1) (by norm_num) (m (by norm_num)) rfl, take_offset_succ (i := 0) (by norm_num) (m (by norm_num)) rfl]
  rfl
theorem keyBytes_read {pk : Bytes} (h : pk.length = P.offset 7) (A : Shared P) (s : P.Stream) :
    keyBytes (Head.read P A pk) (Binding.read P s pk) = pk := by
  rw [keyBytes, Head.bytes_read (h ▸ Params.offset_mono (by norm_num))]
  exact (take_offset_succ (i := 6) (by norm_num) h.ge (one_mul _).symm).symm.trans (List.take_of_length_le h.le)
theorem readT_take (pk : Bytes) {i m j : ℕ} (hi : i < 7) (h : P.offset (i + 1) ≤ m) (hj : j < 256 * (P.layers.getD i (0, 0)).2) :
    readT P (pk.take m) i j = readT P pk i j := by
  rw [Params.offset_succ hi] at h
  rw [readT, readT, List.drop_take, unpack_take]
  have : 32 * (P.layers.getD i (0, 0)).2 * bits (P.layers.getD i (0, 0)).1 ≤ m - P.offset i := by omega
  nlinarith
/-- The first six layers are read from the first six encodings alone. -/
theorem Head.read_take (A : Shared P) (pk : Bytes) : Head.read P A (pk.take (P.offset 6)) = Head.read P A pk := by
  have k {i r n : ℕ} (hi : i < 6) (e : (P.layers.getD i (0, 0)).2 = r * n) :
      Blocks.of r n (readT P (pk.take (P.offset 6)) i) = Blocks.of r n (readT P pk i) :=
    Blocks.of_congr fun j hj => readT_take pk (by omega) (Params.offset_mono hi) (by rw [e]; linarith)
  unfold Head.read
  rw [k (i := 0) (by norm_num) rfl, k (i := 1) (by norm_num) rfl, k (i := 2) (by norm_num) rfl, k (i := 3) (by norm_num) rfl,
    k (i := 4) (by norm_num) rfl, k (i := 5) (by norm_num) rfl]

/-! ## The programs of KeyGen under a fixed table -/
/-- The shared matrices under the table `g`. -/
def sharedAt (g : Bytes → P.Stream) : Shared P := Shared.draw P fun i => g (xofIn P 0 [Fin.ofNat 256 (i.val + 1)])
/-- The key from the streams XOF(1, seed) and XOF(2, ·), and the shared matrices. -/
def keyOf (seed : Seed) (s : P.Stream) (A : Shared P) (s7 : P.Stream) : SecretKey P :=
  let S := Secrets.draw P s; let K := Head.make A S; let K7 := Binding.make (.draw _ _ _ P.q s7) S
  ⟨seed, S, Secrets.repeats P s, K, K7, keyBytes K K7⟩
def keyAt (g : Bytes → P.Stream) (seed : Seed) : SecretKey P :=
  let s := g (xofIn P 1 (List.ofFn seed))
  keyOf seed s (sharedAt g) (g (xofIn P 2 (Head.make (sharedAt g) (Secrets.draw P s)).bytes))
theorem fixed_shared_bind {α : Type} (g : Bytes → P.Stream) (f : Shared P → Hashing P α) :
    fixed g (shared P >>= f) = fixed g (f (sharedAt g)) := by
  have : sharedAt g = Shared.draw P (Fin.cons (g (xofIn P 0 [1])) (Fin.cons (g (xofIn P 0 [2])) (Fin.cons (g (xofIn P 0 [3]))
      (Fin.cons (g (xofIn P 0 [4])) (Fin.cons (g (xofIn P 0 [5])) (Fin.cons (g (xofIn P 0 [6])) Fin.elim0)))))) := rfl
  rw [this]; rfl
theorem fixed_expandSeed_bind {α : Type} (g : Bytes → P.Stream) (seed : Seed) (f : SecretKey P → Hashing P α) :
    fixed g (expandSeed P seed >>= f) = fixed g (f (keyAt g seed)) := rfl
/-- Every result of KeyGen is such a key. -/
theorem leaves_expandSeed (seed : Seed) : Leaves (fun k => ∃ s A s7, k = keyOf seed s A s7) (expandSeed P seed) :=
  fun _ _ _ _ _ _ _ _ => ⟨_, _, _, rfl⟩
theorem keyOf_length (seed : Seed) (s : P.Stream) (A : Shared P) (s7 : P.Stream) : (keyOf seed s A s7).pk.length = P.offset 7 :=
  keyBytes_length ..
theorem keyOf_ok (hq : 0 < P.q) (seed : Seed) (s : P.Stream) (A : Shared P) (s7 : P.Stream) : let k := keyOf seed s A s7
    KeyOk P k.pk ∧ k.pk.take (P.offset 6) = k.K.bytes ∧ Head.read P A k.pk = k.K ∧ Binding.read P s7 k.pk = k.K7 :=
  ⟨keyOk_make hq _ _ _, take_keyBytes .., Head.read_make hq .., Binding.read_make hq ..⟩
end Vrf.Lattice
