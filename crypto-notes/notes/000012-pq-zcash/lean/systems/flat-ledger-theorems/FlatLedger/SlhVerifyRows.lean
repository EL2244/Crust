import FlatLedger.BitGadgets
import Forms.Slh128f
import Mathlib.Data.List.GetD
/-! The rows that check a signature of SLH-DSA, against slh_verify_internal of FIPS 205 (note 000014), for any parameter set
with the sizes of the 128f sets (n = 16, h = 66, d = 22, h' = 3, a = 6, k = 33, lg w = 4, len = 35). -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace FlatLedger.Gate

section
open Standards Standards.Fips205
/-- The bits of a string of bytes, the top bit of byte 0 first, and zeros after its end. -/
def ofBytes (X : Bytes) : Lane := fun i => bits (X.getD (i / 8) 0).toNat (7 - i % 8)
structure Adrs where
  (layer tree ty a b c : ℕ)
def Adrs.bytes (A : Adrs) : Address := address A.layer A.tree A.ty A.a A.b A.c
/-- A parameter set with the sizes of the 128f sets and any hash functions, on words V and messages M. -/
structure Slh (V M : Type) where
  set : ParameterSet
  row : set.toParameters = row128f
  word : V ≃ 𝔹 set.n
  bytes : M → Bytes
  fits : ∀ m, set.fits (bytes m).length

namespace Slh
variable {V M : Type} (S : Slh V M) (seed : V)
def bit (x : V) : Lane := ofBytes (S.word x)
def Fh (A : Adrs) (x : V) : V := S.word.symm (S.set.F (S.word seed) A.bytes (S.word x))
def Hh (A : Adrs) (x y : V) : V := S.word.symm (S.set.H (S.word seed) A.bytes (S.word x ++ S.word y))
/-- T takes up to 2^32 words. -/
def Th (A : Adrs) (l : List V) : V := S.word.symm (if h : (l.map S.word).length ≤ 2 ^ 32 then
  S.set.T _ (S.word seed) A.bytes (Vector.mk (l.map S.word).toArray rfl).flatten h else 0)
def Hmsg (r seed root : V) (msg : M) : Lane :=
  ofBytes (S.set.H_msg (S.word r) (S.word seed) (S.word root) (S.bytes msg) (S.fits msg))
/-- The signature is the 1,068 words σ 0 .. σ 1067. -/
def Verify (root : V) (msg : M) (σ : ℕ → V) : Prop :=
  @slh_verify_internal S.set (S.bytes msg) ((List.range 1068).flatMap fun j => S.word (σ j))
    (@PublicKey.mk S.set (S.word seed) (S.word root)) (S.fits msg) = true
/-- The toy family whose hashes of words are all v. -/
def const (ω : V ≃ 𝔹 16) (v : V) : Slh V M :=
  ⟨{ toParameters := row128f, fits _ := true, PRF_msg _ _ _ _ := ω v, H_msg _ _ _ _ _ := 0, PRF _ _ _ := ω v,
     T _ _ _ _ _ := ω v, H _ _ _ := ω v, F _ _ _ := ω v }, rfl, ω, fun _ => [], fun _ => rfl⟩
end Slh
end

/-- The big-endian integer of bits o .. o+n-1. -/
def be (D : Lane) (o : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * be D o n + (D (o + n)).val

/-! ### Verification in closed form, for the proofs (verify_iff) -/
def chain {V : Type} (φ : ℕ → V → V) : ℕ → ℕ → V → V
  | _, 0, x => x
  | i, s+1, x => chain φ (i + 1) s (φ i x)
/-- x has height z and tree index ix; h takes height and index of the parent. -/
def climb {V : Type} (h : ℕ → ℕ → V → V → V) : ℕ → ℕ → ℕ → V → (ℕ → V) → V
  | 0, _, _, x, _ => x
  | n+1, z, ix, x, au => climb h n (z + 1) (ix / 2)
      (if ix % 2 = 0 then h (z + 1) (ix / 2) x (au 0) else h (z + 1) (ix / 2) (au 0) x) fun j => au (j + 1)
namespace Slh
variable {V M : Type} (S : Slh V M) (seed : V)
def csum (m : V) : ℕ := ∑ i ∈ range 32, (15 - be (S.bit m) (4 * i) 4)
def dig (m : V) (i : ℕ) : ℕ := if i < 32 then be (S.bit m) (4 * i) 4 else S.csum m / 16 ^ (34 - i) % 16
def wots (l t kp : ℕ) (m : V) (g : ℕ → V) : V := S.Th seed ⟨l, t, 1, kp, 0, 0⟩ ((List.range 35).map fun i =>
  chain (fun j => S.Fh seed ⟨l, t, 0, kp, i, j⟩) (S.dig m i) (15 - S.dig m i) (g i))
def xmss (l t lf : ℕ) (m : V) (g : ℕ → V) : V :=
  climb (fun z i => S.Hh seed ⟨l, t, 2, 0, z, i⟩) 3 0 lf (S.wots seed l t lf m g) fun j => g (35 + j)
def ht : ℕ → ℕ → ℕ → ℕ → V → (ℕ → V) → V
  | 0, _, _, _, x, _ => x
  | n+1, l, t, lf, x, g => ht n (l + 1) (t / 8) (t % 8) (S.xmss seed l t lf x g) fun j => g (38 + j)
def fors (t lf : ℕ) (md : Lane) (g : ℕ → V) : V :=
  S.Th seed ⟨0, t, 4, lf, 0, 0⟩ ((List.range 33).map fun i =>
    climb (fun z j => S.Hh seed ⟨0, t, 3, lf, z, j⟩) 6 0 (i * 64 + be md (6 * i) 6)
      (S.Fh seed ⟨0, t, 3, lf, 0, i * 64 + be md (6 * i) 6⟩ (g (7 * i))) fun j => g (7 * i + 1 + j))
/-- The root that the signature gives. -/
def top (root : V) (msg : M) (σ : ℕ → V) : V :=
  let D := S.Hmsg (σ 0) seed root msg
  let t := be D 200 64 % 2 ^ 63
  let lf := be D 264 8 % 2 ^ 3
  S.ht seed 22 0 t lf (S.fors seed t lf D fun j => σ (1 + j)) fun j => σ (232 + j)
end Slh

/-! ### Bit slices -/
theorem be_lt (D : Lane) (o n : ℕ) : be D o n < 2 ^ n := by
  induction n with
  | zero => simp [be]
  | succ n ih => have := val_le_one (D (o + n)); rw [be, pow_succ]; omega
theorem be_add (D : Lane) (o a b : ℕ) : be D o (a + b) = be D o a * 2 ^ b + be D (o + a) b := by
  induction b with
  | zero => simp [be]
  | succ b ih => rw [← add_assoc, be, ih, be, pow_succ, add_assoc o]; ring
theorem be_mod (D : Lane) (o a b : ℕ) : be D o (a + b) % 2 ^ b = be D (o + a) b := by
  rw [be_add, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (be_lt _ _ _)]
theorem be_div (D : Lane) (o a b : ℕ) : be D o (a + b) / 2 ^ b = be D o a := by
  rw [be_add, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (be_lt _ _ _), add_zero]
theorem be_four (D : Lane) (o : ℕ) : val 4 (fun k => D (o + 3 - k)) = be D o 4 := by
  simp [val, be, sum_range_succ]; ring
theorem bits_val (m k : ℕ) : (bits m k).val = m / 2 ^ k % 2 := by
  rw [bits, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h, ZMod.val_one]
theorem be_congr {D D' : Lane} {o o' n : ℕ} (h : ∀ i < n, D (o + i) = D' (o' + i)) : be D o n = be D' o' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [be, be, ih fun i hi => h i (by omega), h n n.lt_succ_self]

section Standard
open Standards Standards.Fips205 Agree.Slh
theorem ofBytes_eq (X : Bytes) (i : ℕ) : ofBytes X i = if (bitsOfBytesMsb X).getD i false then 1 else 0 := by
  by_cases h : i < 8 * X.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), getElem_bitsOfBytesMsb, ofBytes, List.getD_eq_getElem _ _ (by omega)]; rfl
  · rw [List.getD_eq_default _ _ (by simpa using h), ofBytes, List.getD_eq_default _ _ (by omega)]; simp [bits]
theorem be_ofBytes (X : Bytes) (o b : ℕ) (h : o + b ≤ 8 * X.length) :
    be (ofBytes X) o b = natOfBytesBE X >>> (8 * X.length - o - b) % 2 ^ b := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, ← length_bitsOfBytesMsb, ← natOfBitsMsb_part _ _ _ (by simpa using h)]
  induction b with
  | zero => rfl
  | succ n ih =>
    rw [be, ih (by omega), ← List.take_append_getElem (by simp; omega), natOfBitsMsb, natOfBitsMsb, List.reverse_append,
      ofBytes_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop]
    cases (bitsOfBytesMsb X)[o + n]'(by simp; omega) <;> exact Nat.add_comm ..
namespace Slh
variable {V M : Type} (S : Slh V M) (seed : V)
def family : Family V where
  F l t Y x y z := S.Fh seed ⟨l, t, Y, x, y, z⟩
  H l t Y x y z := S.Hh seed ⟨l, t, Y, x, y, z⟩
  T l t Y x y z := S.Th seed ⟨l, t, Y, x, y, z⟩
  digit := S.dig
theorem top_eq (root : V) (msg : M) (σ : ℕ → V) :
    S.top seed root msg σ = let D := S.Hmsg (σ 0) seed root msg
      (S.family seed).root (fun i => be D (6 * i) 6) (be D 200 64 % 2 ^ 63) (be D 264 8 % 2 ^ 3) σ := by
  have ch (l t kp i s n x) : Gate.chain (fun j => S.Fh seed ⟨l, t, 0, kp, i, j⟩) s n x =
      (S.family seed).chain l t kp i x s n := by
    induction n generalizing s x with
    | zero => rfl
    | succ n ih => rw [Gate.chain, ih, Family.chain, Family.chain, List.range'_succ]; rfl
  have cl (l t Y kp i x) (au : ℕ → V) (h) : Gate.climb (fun z j => S.Hh seed ⟨l, t, Y, kp, z, j⟩) h 0 i x au =
      (S.family seed).climb l t Y kp i x au h := by
    have loop (n z x) : Gate.climb (fun z j => S.Hh seed ⟨l, t, Y, kp, z, j⟩) n z (i / 2 ^ z) x
        (fun j => au (z + j)) = (List.range' z n).foldl (fun y k => if i / 2 ^ k % 2 = 0 then
          (S.family seed).H l t Y kp (k + 1) (i / 2 ^ (k + 1)) y (au k)
          else (S.family seed).H l t Y kp (k + 1) (i / 2 ^ (k + 1)) (au k) y) x := by
      induction n generalizing z x with
      | zero => rfl
      | succ n ih =>
        rw [Gate.climb, Nat.div_div_eq_div_mul, ← pow_succ, List.range'_succ, List.foldl_cons, ← ih]
        simp only [Nat.add_right_comm z 1, Nat.add_assoc z]; rfl
    simpa only [Family.climb, List.range_eq_range', pow_zero, Nat.div_one, Nat.zero_add] using loop h 0 x
  have up (n l t lf x) : S.ht seed n l t lf x (fun j => σ (232 + 38 * l + j)) = ((List.range' l n).foldl
      (fun s l => ((S.family seed).layer l s.2.1 s.2.2 s.1 fun j => σ (232 + 38 * l + j), s.2.1 / 8, s.2.1 % 8))
        (x, t, lf)).1 := by
    induction n generalizing l t lf x with
    | zero => rfl
    | succ n ih =>
      rw [ht, List.range'_succ, List.foldl_cons, ← ih]
      simp only [show ∀ j, 232 + 38 * l + (38 + j) = 232 + 38 * (l + 1) + j by omega, xmss, wots, cl, ch]; rfl
  simp only [top, fors, cl, Nat.mul_comm _ 64]
  rw [Family.root, List.range_eq_range' (n := 22), ← up 22 0]; rfl
theorem verify_iff (root : V) (msg : M) (σ : ℕ → V) : S.Verify seed root msg σ ↔ S.top seed root msg σ = root := by
  let P := S.set
  have hn : S.set.n = 16 := by rw [S.row]; rfl
  have hm : @m S.set.toParameters = 34 := by rw [S.row]; decide
  have len (N) : ((List.range N).flatMap fun j => (S.word (σ j)).toList).length = 16 * N := by
    simp [List.length_flatMap, hn, mul_comm]
  have get (N i j) (hi : i < 16) (hj : j < N) :
      ((List.range N).flatMap fun j => (S.word (σ j)).toList)[16 * j + i]? = (S.word (σ j)).toList[i]? := by
    induction N with
    | zero => omega
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getElem?_append, len]
      split
      · exact ih (by omega)
      · rw [show j = N by omega, Nat.add_sub_cancel_left]
  have w (N j) (hj : j < N) : Agree.Slh.word ((List.range N).flatMap fun j => (S.word (σ j)).toList) j = S.word (σ j) :=
    Vector.ext fun i hi => by
      rw [Agree.Slh.word, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, show S.set.n * j = 16 * j by rw [hn],
        get _ i j (by omega) hj]
      simp [hi]
  rw [Verify, verify_eq S.row, decide_eq_true_iff, and_iff_right (len 1068), top_eq, w _ 0 (by omega), Hmsg]
  have lD : (S.set.H_msg (S.word (σ 0)) (S.word seed) (S.word root) (S.bytes msg) (S.fits msg)).toList.length = 34 := by
    rw [Vector.length_toList, hm]
  dsimp only
  generalize (ParameterSet.H_msg _ _ _ _ _).toList = D at lD ⊢
  have cut (o k b c) (h : b + c ≤ 8 * k) (h' : o + k ≤ 34) : be (ofBytes D) (8 * o + b) c =
      natOfBytesBE ((D.drop o).take k) >>> (8 * k - b - c) % 2 ^ c := by
    have l : ((D.drop o).take k).length = k := by simp; omega
    have := be_ofBytes ((D.drop o).take k) b c (by omega)
    rw [l] at this
    refine (be_congr fun i hi => ?_).trans this
    simp only [ofBytes, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show (b + i) / 8 < k by omega, if_true,
      show (8 * o + b + i) / 8 = o + (b + i) / 8 by omega, show (8 * o + b + i) % 8 = (b + i) % 8 by omega]
  have ix : ∀ i < 33, be (ofBytes D) (6 * i) 6 = index D i := fun i hi => by
    simpa [index, show 200 - 6 * i - 6 = 194 - 6 * i by omega] using cut 0 25 (6 * i) 6 (by omega) (by omega)
  have tr : be (ofBytes D) 200 64 % 2 ^ 63 = Agree.Slh.tree D := by
    rw [cut 25 8 0 64 (by omega) (by omega), Agree.Slh.tree]; simp
  have lf : be (ofBytes D) 264 8 % 2 ^ 3 = Agree.Slh.leaf D := by
    rw [cut 33 1 0 8 (by omega) (by omega), Agree.Slh.leaf, List.drop_eq_getElem_cons (by omega)]
    simp [natOfBytesBE, natOfBytesLE, lD, -List.getElem_cons_drop]
  have same (t lf) : (S.family seed).root (fun i => be (ofBytes D) (6 * i) 6) t lf σ = (S.family seed).root (index D) t lf σ := by
    simp only [Family.root, Family.fors]
    rw [List.map_congr_left fun i hi => by rw [ix i (List.mem_range.1 hi)]]
  rw [tr, lf, same, Family.root_map (S := S.family seed) (S' := Agree.Slh.family (S.word seed)) S.word
    (fun _ _ _ _ _ _ _ => (S.word.apply_symm_apply _).symm) (fun _ _ _ _ _ _ _ _ => (S.word.apply_symm_apply _).symm)
    (fun _ _ _ _ _ _ _ _ => (S.word.apply_symm_apply _).symm) (fun a i hi => ?_) _ _ _ (w _), S.word.apply_eq_iff_eq]
  have d : ∀ j < 32, natOfBytesBE (S.word a) >>> (124 - 4 * j) % 16 = be (S.bit a) (4 * j) 4 := fun j hj => by
    rw [bit, be_ofBytes _ _ _ (by simp [hn]; omega), Vector.length_toList, show 8 * S.set.n - 4 * j - 4 = 124 - 4 * j by omega]; rfl
  change digit _ i = S.dig a i
  rw [digit, dig, csum, List.map_congr_left fun j hj => by rw [d j (List.mem_range.1 hj)],
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  split_ifs with c
  exacts [d i c, rfl]
theorem const_verify (ω : V ≃ 𝔹 16) (v : V) (msg : M) (σ : ℕ → V) : (const ω v).Verify seed v msg σ := by
  have h (A x y) : (const ω v : Slh V M).Hh seed A x y = v := ω.symm_apply_apply v
  have k (n) : ∀ l t lf x g, (const ω v : Slh V M).ht seed (n + 1) l t lf x g = v := by
    induction n with
    | zero => intros; simp [ht, xmss, Gate.climb, h]
    | succ n ih => intros; rw [ht, ih]
  exact (verify_iff ..).2 (k ..)
end Slh
end Standard

section Rows
variable {V M : Type} [AddCommGroup V] [Module F V]

/-- A chain of n calls: w_0 = σ, w_(i+1) = σ + g_i (Out_i + σ), Out_i = φ i w_i; the end is w_n. -/
def ChainRows (φ : ℕ → V → V) (n : ℕ) (g : Lane) (σ e : V) : Prop :=
  ∃ w : ℕ → V, w 0 = σ ∧ (∀ i < n, w (i + 1) = σ + g i • (φ i (w i) + σ)) ∧ w n = e
theorem chain_succ (φ : ℕ → V → V) (s : ℕ) : ∀ i x, chain φ i (s + 1) x = φ (i + s) (chain φ i s x) := by
  induction s with
  | zero => intro i x; rfl
  | succ s ih => intro i x; rw [chain, ih, show i + 1 + s = i + (s + 1) by omega]; rfl
theorem chain_step (φ : ℕ → V → V) (d i : ℕ) (σ : V) :
    chain φ d (i + 1 - d) σ = σ + thr d i • (φ i (chain φ d (i - d) σ) + σ) := by
  unfold thr; split_ifs with h
  · rw [show i + 1 - d = i - d + 1 by omega, chain_succ, show d + (i - d) = i by omega, one_smul, add_comm (φ _ _),
      ← add_assoc, two_zero, zero_add]
  · rw [show i + 1 - d = 0 by omega]; simp [chain]
theorem chain_iff (φ : ℕ → V → V) {n d : ℕ} {g : Lane} (hg : ∀ i < n, g i = thr d i) (σ e : V) :
    ChainRows φ n g σ e ↔ e = chain φ d (n - d) σ := by
  constructor
  · rintro ⟨w, h0, h, rfl⟩
    have : ∀ i ≤ n, w i = chain φ d (i - d) σ := by
      intro i; induction i with
      | zero => intro _; simpa [chain] using h0
      | succ i ih => intro hi; rw [h i hi, hg i hi, ih (by omega), chain_step]
    exact this n le_rfl
  · rintro rfl
    exact ⟨fun i => chain φ d (i - d) σ, by simp [chain], fun i hi => by rw [hg i hi]; exact chain_step φ d i σ, rfl⟩

/-- n nodes: a node on (u, u') has child u + side (u + u') and path word u + u' + child; Out is the next child. -/
def ClimbRows (h : ℕ → V → V → V) (n : ℕ) (side : Lane) (x : V) (au : ℕ → V) (y : V) : Prop :=
  ∃ c u u' : ℕ → V, c 0 = x ∧ c n = y ∧
    ∀ z < n, c z = mux (side z) (u z) (u' z) ∧ au z = u z + u' z + c z ∧ c (z + 1) = h z (u z) (u' z)
def up (h : ℕ → V → V → V) (side : Lane) (x : V) (au : ℕ → V) : ℕ → V
  | 0 => x
  | z+1 => if side z = 0 then h z (up h side x au z) (au z) else h z (au z) (up h side x au z)
theorem climb_iff (h : ℕ → V → V → V) (n : ℕ) (side : Lane) (x : V) (au : ℕ → V) (y : V) :
    ClimbRows h n side x au y ↔ y = up h side x au n := by
  have e1 : ∀ a b : V, a + b + a = b := fun a b => by rw [add_comm a b, add_assoc, two_zero, add_zero]
  have e2 : ∀ a b : V, a + b + b = a := fun a b => by rw [add_assoc, two_zero, add_zero]
  constructor
  · rintro ⟨c, u, u', h0, rfl, hz⟩
    have : ∀ z ≤ n, c z = up h side x au z := by
      intro z; induction z with
      | zero => intro _; exact h0
      | succ z ih =>
        intro hh; obtain ⟨a, b, d⟩ := hz z hh
        rw [up, ← ih (by omega), d, b, a]
        rcases bit01 (side z) with s | s <;> simp [s, e1, e2]
    exact this n le_rfl
  · rintro rfl
    refine ⟨up h side x au, fun z => mux (side z) (up h side x au z) (au z), fun z => mux (side z) (au z) (up h side x au z),
      rfl, rfl, fun z _ => ?_⟩
    rcases bit01 (side z) with s | s <;> simp [s, e1, e2, up]
theorem climb_succ (h : ℕ → ℕ → V → V → V) (n : ℕ) : ∀ z ix x au, climb h (n + 1) z ix x au =
    if ix / 2 ^ n % 2 = 0 then h (z + n + 1) (ix / 2 ^ (n + 1)) (climb h n z ix x au) (au n)
    else h (z + n + 1) (ix / 2 ^ (n + 1)) (au n) (climb h n z ix x au) := by
  induction n with
  | zero => intro z ix x au; simp [climb]
  | succ n ih =>
    intro z ix x au
    rw [climb, ih, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_succ',
      show z + 1 + n + 1 = z + (n + 1) + 1 by omega]
    rfl
/-- Indices and sides as slices of digest bits: the index is (p, bits o .. o+n-1). -/
theorem slice_iff (h : ℕ → ℕ → V → V → V) (D : Lane) (p o n : ℕ) (x : V) (au : ℕ → V) (y : V) :
    ClimbRows (fun z => h (z + 1) (p * 2 ^ (n - 1 - z) + be D o (n - 1 - z))) n (fun z => D (o + (n - 1 - z))) x au y ↔
      y = climb h n 0 (p * 2 ^ n + be D o n) x au := by
  have q : ∀ z ≤ n, (p * 2 ^ n + be D o n) / 2 ^ z = p * 2 ^ (n - z) + be D o (n - z) := fun z hz => by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + z := ⟨n - z, by omega⟩
    rw [Nat.add_sub_cancel, pow_add, ← mul_assoc, mul_comm _ (2 ^ z), Nat.mul_add_div (by positivity), be_div]
  rw [climb_iff]
  refine Eq.congr_right (?_ : _ = _)
  have : ∀ k ≤ n, up (fun z => h (z + 1) (p * 2 ^ (n - 1 - z) + be D o (n - 1 - z))) (fun z => D (o + (n - 1 - z))) x au k =
      climb h k 0 (p * 2 ^ n + be D o n) x au := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [climb_succ, up, ih (by omega), q k (by omega), q (k + 1) hk, show n - k = n - 1 - k + 1 by omega,
        show n - (k + 1) = n - 1 - k by omega, be, pow_succ, zero_add, ← mul_assoc]
      rcases bit01 (D (o + (n - 1 - k))) with s | s
      · rw [if_pos s, if_pos (by rw [s, ZMod.val_zero]; omega)]
      · rw [if_neg (by rw [s]; decide), if_neg (by rw [s, ZMod.val_one]; omega)]
  exact this n le_rfl

/-! ### Digits and checksum -/
/-- 15 xor d, zero-filled. -/
def comp4 (d : Lane) : Lane := fun k => if k < 4 then d k + 1 else 0
/-- dg i: the bits of digit i. 9-bit adds from 0; the sum, as 12 bits, is digits 32, 33, 34. -/
def SumRows (dg : ℕ → Lane) : Prop :=
  ∃ acc : ℕ → Lane, (∀ k < 9, acc 0 k = 0) ∧ (∀ i < 32, Adder 9 (acc i) (comp4 (dg i)) (acc (i + 1))) ∧
    ∀ k < 12, dg (34 - k / 4) (k % 4) = if k < 9 then acc 32 k else 0
theorem val_comp4 (d : Lane) : val 9 (comp4 d) = 15 - val 4 d := by
  have : ∀ a b c e : F, (a + 1).val + (b + 1).val * 2 + (c + 1).val * 4 + (e + 1).val * 8 =
      15 - (a.val + b.val * 2 + c.val * 4 + e.val * 8) := by decide
  simpa [val, comp4, sum_range_succ] using this (d 0) (d 1) (d 2) (d 3)
theorem val_twelve (dg : ℕ → Lane) : val 12 (fun k => dg (34 - k / 4) (k % 4)) =
    256 * val 4 (dg 32) + 16 * val 4 (dg 33) + val 4 (dg 34) := by
  simp [val, sum_range_succ]; ring
theorem checksum_iff (dg : ℕ → Lane) : SumRows dg ↔
    256 * val 4 (dg 32) + 16 * val 4 (dg 33) + val 4 (dg 34) = ∑ i ∈ range 32, (15 - val 4 (dg i)) := by
  have bd : ∀ i, ∑ j ∈ range i, (15 - val 4 (dg j)) ≤ 15 * i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ]; omega
  have pad : ∀ a : Lane, val 12 (fun k => if k < 9 then a k else 0) = val 9 a := fun a => by
    rw [val_fill (k := 9) (by norm_num) fun i h _ => if_neg (by omega)]
    exact val_congr fun i h => if_pos h
  rw [← val_twelve]
  constructor
  · rintro ⟨acc, h0, h, t⟩
    have : ∀ i ≤ 32, val 9 (acc i) = ∑ j ∈ range i, (15 - val 4 (dg j)) := by
      intro i; induction i with
      | zero => intro _; rw [val_congr h0]; simp [val]
      | succ i ih =>
        intro hi
        have a := ih (by omega); have b := bd i
        rw [(add_iff _ (by rw [val_comp4]; omega)).mp (h i hi), val_comp4, a, sum_range_succ]
    rw [val_congr t, pad, this 32 le_rfl]
  · intro e
    have v : ∀ i ≤ 32, val 9 (bits (∑ j ∈ range i, (15 - val 4 (dg j)))) = ∑ j ∈ range i, (15 - val 4 (dg j)) :=
      fun i hi => val_bits_lt (by have := bd i; omega)
    refine ⟨fun i => bits (∑ j ∈ range i, (15 - val 4 (dg j))), fun k _ => by simp [bits], fun i hi => ?_,
      val_inj (by rw [e, pad, v 32 le_rfl])⟩
    have := bd i
    rw [add_iff _ (by rw [val_comp4, v i hi.le]; omega), val_comp4, v i hi.le, v _ hi, sum_range_succ]

namespace Slh
variable (S : Slh V M) (seed : V)
theorem dig_lt (m : V) (i : ℕ) : S.dig m i < 2 ^ 4 := by
  unfold dig; split_ifs
  · exact be_lt _ _ _
  · omega
theorem csum_le (m : V) : S.csum m ≤ 480 := by
  have := sum_le_card_nsmul (range 32) (fun i => 15 - be (S.bit m) (4 * i) 4) 15 fun _ _ => Nat.sub_le _ _
  rwa [card_range, smul_eq_mul] at this
/-- Gates, digits and checksum of one layer. -/
def DigitRows (m : V) (g : ℕ → Lane) : Prop :=
  (∀ i < 35, Mono 15 (g i)) ∧ (∀ i < 32, ∀ k < 4, stepVal 15 (g i) bits k = S.bit m (4 * i + 3 - k)) ∧
    SumRows fun i => stepVal 15 (g i) bits
theorem digit_iff (m : V) (g : ℕ → Lane) : S.DigitRows m g ↔ ∀ i < 35, ∀ j < 15, g i j = thr (S.dig m i) j := by
  have le := S.csum_le m
  unfold DigitRows
  rw [checksum_iff]
  constructor
  · rintro ⟨mo, t, c⟩
    have a : ∀ i < 32, val 4 (stepVal 15 (g i) bits) = be (S.bit m) (4 * i) 4 := fun i hi => by
      rw [val_congr (t i hi), be_four]
    rw [sum_congr rfl fun i hi => by rw [a i (mem_range.mp hi)]] at c
    change _ = S.csum m at c
    intro i hi
    have s := ((step_iff (n := 15) (w := 4) (by norm_num) (g i) _).mp ⟨mo i hi, fun _ _ => rfl⟩).2
    have b2 := val_lt 4 (stepVal 15 (g 32) bits); have b3 := val_lt 4 (stepVal 15 (g 33) bits)
    have b4 := val_lt 4 (stepVal 15 (g 34) bits)
    have : val 4 (stepVal 15 (g i) bits) = S.dig m i := by
      unfold dig; split_ifs with h
      · exact a i h
      · obtain rfl | rfl | rfl : i = 32 ∨ i = 33 ∨ i = 34 := by omega
        all_goals (norm_num; omega)
    rwa [this] at s
  · intro h
    have d : ∀ i, S.dig m i ≤ 15 := fun i => by have := S.dig_lt m i; omega
    have a : ∀ i < 35, val 4 (stepVal 15 (g i) bits) = S.dig m i := fun i hi => by
      rw [stepVal_thr (d i) (h i hi), val_bits_lt (S.dig_lt m i)]
    refine ⟨fun i hi => (mono_iff _ _).mpr ⟨_, d i, h i hi⟩, fun i hi => val_inj ?_, ?_⟩
    · rw [a i (by omega), be_four, dig, if_pos hi]
    · rw [a 32 (by norm_num), a 33 (by norm_num), a 34 (by norm_num),
        sum_congr rfl fun i hi => by rw [a i (by have := mem_range.mp hi; omega), dig, if_pos (mem_range.mp hi)]]
      change _ = S.csum m
      simp only [dig]; norm_num; omega

/-- 35 chains of 15 calls and T on their ends. -/
def WotsRows (l t kp : ℕ) (m : V) (σ : ℕ → V) (y : V) : Prop :=
  ∃ (g : ℕ → Lane) (e : ℕ → V), S.DigitRows m g ∧
    (∀ i < 35, ChainRows (fun j => S.Fh seed ⟨l, t, 0, kp, i, j⟩) 15 (g i) (σ i) (e i)) ∧
    y = S.Th seed ⟨l, t, 1, kp, 0, 0⟩ ((List.range 35).map e)
theorem wots_iff (l t kp : ℕ) (m : V) (σ : ℕ → V) (y : V) : S.WotsRows seed l t kp m σ y ↔ y = S.wots seed l t kp m σ := by
  unfold WotsRows wots
  simp only [digit_iff]
  constructor
  · rintro ⟨g, e, hg, he, rfl⟩
    exact congrArg _ (List.map_congr_left fun i hi =>
      (chain_iff _ (hg i (List.mem_range.mp hi)) _ _).mp (he i (List.mem_range.mp hi)))
  · rintro rfl
    exact ⟨fun i => thr (S.dig m i), _, fun _ _ _ _ => rfl, fun i _ => (chain_iff _ (fun _ _ => rfl) _ _).mpr rfl, rfl⟩

/-- Tree and leaf of layer l as slices of the digest. -/
def tree (D : Lane) (l : ℕ) : ℕ := be D 201 (63 - 3 * l)
def off (l : ℕ) : ℕ := if l = 0 then 269 else 264 - 3 * l
def LayerRows (D : Lane) (l : ℕ) (m : V) (σ : ℕ → V) (y : V) : Prop :=
  ∃ x, S.WotsRows seed l (tree D l) (be D (off l) 3) m σ x ∧
    ClimbRows (fun z => S.Hh seed ⟨l, tree D l, 2, 0, z + 1, be D (off l) (2 - z)⟩) 3 (fun z => D (off l + (2 - z))) x
      (fun j => σ (35 + j)) y
theorem layer_iff (D : Lane) (l : ℕ) (m : V) (σ : ℕ → V) (y : V) :
    S.LayerRows seed D l m σ y ↔ y = S.xmss seed l (tree D l) (be D (off l) 3) m σ := by
  have := slice_iff (fun z i => S.Hh seed ⟨l, tree D l, 2, 0, z, i⟩) D 0 (off l) 3
  simp only [zero_mul, zero_add, Nat.reduceSub] at this
  simp only [LayerRows, wots_iff, this, xmss, exists_eq_left]
def ForsRows (D : Lane) (σ : ℕ → V) (y : V) : Prop :=
  ∃ r : ℕ → V, (∀ i < 33, ClimbRows
      (fun z => S.Hh seed ⟨0, tree D 0, 3, be D 269 3, z + 1, i * 2 ^ (5 - z) + be D (6 * i) (5 - z)⟩) 6
      (fun z => D (6 * i + (5 - z))) (S.Fh seed ⟨0, tree D 0, 3, be D 269 3, 0, i * 64 + be D (6 * i) 6⟩ (σ (7 * i)))
      (fun j => σ (7 * i + 1 + j)) (r i)) ∧
    y = S.Th seed ⟨0, tree D 0, 4, be D 269 3, 0, 0⟩ ((List.range 33).map r)
theorem fors_iff (D : Lane) (σ : ℕ → V) (y : V) :
    S.ForsRows seed D σ y ↔ y = S.fors seed (tree D 0) (be D 269 3) D σ := by
  have := fun i => slice_iff (fun z j => S.Hh seed ⟨0, tree D 0, 3, be D 269 3, z, j⟩) D i (6 * i) 6
  simp only [Nat.reduceSub, Nat.reducePow] at this
  simp only [ForsRows, this, fors]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact congrArg _ (List.map_congr_left fun i hi => hr i (List.mem_range.mp hi))
  · rintro rfl
    exact ⟨_, fun _ _ => rfl, rfl⟩

/-- All rows of the signature. -/
def SigRows (root : V) (msg : M) (σ : ℕ → V) : Prop :=
  ∃ (D : Lane) (node : ℕ → V), D = S.Hmsg (σ 0) seed root msg ∧ S.ForsRows seed D (fun j => σ (1 + j)) (node 0) ∧
    (∀ l < 22, S.LayerRows seed D l (node l) (fun j => σ (232 + 38 * l + j)) (node (l + 1))) ∧ node 22 = root
theorem ht_layers (D : Lane) (σ node : ℕ → V)
    (h : ∀ l < 22, node (l + 1) = S.xmss seed l (tree D l) (be D (off l) 3) (node l) fun j => σ (232 + 38 * l + j)) :
    ∀ k l, l + k = 22 → S.ht seed k l (tree D l) (be D (off l) 3) (node l) (fun j => σ (232 + 38 * l + j)) = node 22 := by
  intro k; induction k with
  | zero => rintro l rfl; rfl
  | succ k ih =>
    intro l e
    rw [ht, ← h l (by omega), ← ih (l + 1) (by omega)]
    rcases k with _ | k
    · rfl
    · have a : 63 - 3 * l = 63 - 3 * (l + 1) + 3 := by omega
      have t1 : tree D l / 8 = tree D (l + 1) := by unfold tree; rw [a]; exact be_div D _ _ 3
      have t2 : tree D l % 8 = be D (off (l + 1)) 3 := by
        unfold tree off; rw [a, if_neg (by omega), show 264 - 3 * (l + 1) = 201 + (63 - 3 * (l + 1)) by omega]
        exact be_mod D _ _ 3
      rw [t1, t2]
      congr 1; funext j; congr 1; omega
/-- The rows are met iff the signature verifies. -/
theorem sig_iff (root : V) (msg : M) (σ : ℕ → V) : S.SigRows seed root msg σ ↔ S.Verify seed root msg σ := by
  have t : ∀ D, be D 200 64 % 2 ^ 63 = tree D 0 := fun D => be_mod D 200 1 63
  have f : ∀ D, be D 264 8 % 2 ^ 3 = be D 269 3 := fun D => be_mod D 264 5 3
  simp only [SigRows, verify_iff, top, t, f, fors_iff, layer_iff]
  constructor
  · rintro ⟨D, node, rfl, h0, h, e⟩
    rw [← h0]; exact (S.ht_layers seed _ σ node h 22 0 rfl).trans e
  · intro e
    let D := S.Hmsg (σ 0) seed root msg
    let node : ℕ → V := fun l => Nat.rec (S.fors seed (tree D 0) (be D 269 3) D fun j => σ (1 + j))
      (fun l x => S.xmss seed l (tree D l) (be D (off l) 3) x fun j => σ (232 + 38 * l + j)) l
    exact ⟨D, node, rfl, rfl, fun _ _ => rfl, (S.ht_layers seed D σ node (fun _ _ => rfl) 22 0 rfl).symm.trans e⟩
/-- With the port ct: each word plus its stream word is a word of ct. -/
theorem ct_iff (root : V) (msg : M) (st ct : ℕ → V) :
    (∃ σ, (∀ j, σ j + st j = ct j) ∧ S.SigRows seed root msg σ) ↔ S.Verify seed root msg (ct + st) := by
  have : ∀ σ : ℕ → V, (∀ j, σ j + st j = ct j) ↔ σ = ct + st := fun σ =>
    ⟨fun h => funext fun j => by rw [Pi.add_apply, ← h, add_assoc, two_zero, add_zero],
     fun h j => by rw [h, Pi.add_apply, add_assoc, two_zero, add_zero]⟩
  simp only [this, sig_iff, exists_eq_left]
end Slh
end Rows
end FlatLedger.Gate
