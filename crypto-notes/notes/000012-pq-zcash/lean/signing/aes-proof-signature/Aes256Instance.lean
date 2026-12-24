import ProofForm
import Aes256Circuit
/-! The abstract protocol on the concrete fields and on the AES-256 instance. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes

noncomputable def pack (b : Fin 8 → B) : K := ∑ j, emb (b j) * θ ^ j.1
def duN : Fin 8 → ℕ := ![0xffd05360cda3868e, 0x556a8188d5f5cef4, 0xaa99cb8255591ff6, 0x72d9870d045d4,
  0x55564122d34aaa09, 0x1a15654e160b88, 0x3600e7a8d415, 0x5552e0580d53e13a]
noncomputable def tr3 (y : K) : K := ∑ k ∈ range 8, y ^ 2 ^ (8 * k)
def t3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a ^^^ t3 n (sw 8 a)
lemma io_t3 (n a) : wd (t3 n a) = ∑ k ∈ range n, wd a ^ 2 ^ (8 * k) := by
  unfold wd
  induction n generalizing a with
  | zero => simp [t3, io_zero]
  | succ n ih =>
    rw [t3, io_xor, ih, sum_range_succ', io_sw θ hθ, add_comm]
    simp only [← pow_mul, ← pow_add, Nat.mul_succ, add_comm 8, mul_zero, pow_zero, pow_one]
lemma dual (i j : Fin 8) : tr3 (wd (duN j) * θ ^ i.1) = if i = j then 1 else 0 := by
  have h : ∀ i j : Fin 8, t3 8 (mw 64 (duN j) (2 ^ i.1)) = if i = j then 1 else 0 := by decide +kernel
  have e : θ ^ i.1 = io θ 64 (2 ^ i.1) := by
    rw [← io_pow θ i.1 (63 - i.1)]; congr 1; omega
  rw [tr3, e, wd, ← io_mw θ hθ, ← wd, ← io_t3, h]
  split_ifs
  · exact io_one θ 63
  · exact io_zero θ 64
lemma pow8 (b : B) (k : ℕ) : b ^ 2 ^ (8 * k) = b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih]; exact pow256 b
lemma tr3_pack (b : Fin 8 → B) (j) : tr3 (wd (duN j) * pack b) = emb (b j) := by
  have : tr3 (wd (duN j) * pack b) = ∑ i, emb (b i) * tr3 (wd (duN j) * θ ^ i.1) := by
    simp only [tr3, pack, mul_sum, sum_pow_char_pow]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, mul_pow, ← map_pow, pow8]
  simp [this, dual]
/-- pack is a bijection: every word is a packing of bytes. -/
theorem pack_bij : Function.Bijective pack :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => funext fun j =>
    emb.injective (by rw [← tr3_pack, h, tr3_pack]), by rw [card_K, Fintype.card_fun, card_B]; simp⟩
noncomputable def unpack : K → Fin 8 → B := (Equiv.ofBijective _ pack_bij).symm
theorem unpack_tr (t j) : emb (unpack t j) = tr3 (wd (duN j) * t) := by
  rw [← tr3_pack]; congr 2; exact (Equiv.ofBijective _ pack_bij).apply_symm_apply t
noncomputable def eL : B →+* LL := (algebraMap K LL).comp emb
noncomputable def wL : LL := algebraMap K LL (wd 0x4087b8cbb37a32ec)
noncomputable def pack16 (f : ℕ → B) : LL :=
  algebraMap K LL (pack fun j => f j) + algebraMap K LL (pack fun j => f (8 + j)) * AdjoinRoot.root fL
theorem pack16_zero (f : ℕ → B) : pack16 f = 0 ↔ ∀ i < 16, f i = 0 := by
  have p0 : pack 0 = 0 := by simp [pack]
  constructor
  · intro h
    have h2 : (pack fun j => f (8 + j)) = 0 := by
      by_contra z
      have r : AdjoinRoot.root fL = algebraMap K LL (-(pack fun j => f j) / pack fun j => f (8 + j)) := by
        rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).2 z), map_neg]; unfold pack16 at h; linear_combination h
      have a : aeval (AdjoinRoot.root fL) fL = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [r, aeval_algebraMap_apply, _root_.map_eq_zero] at a
      have := degree_eq_one_of_irreducible_of_root fL_irr (x := _) (by simpa using a)
      have d := fL_deg
      rw [natDegree_eq_of_degree_eq_some (n := 1) this] at d; omega
    rw [pack16, h2, map_zero, zero_mul, add_zero, _root_.map_eq_zero] at h
    intro i hi
    by_cases c : i < 8
    · exact congrFun (pack_bij.1 (h.trans p0.symm)) ⟨i, c⟩
    · have := congrFun (pack_bij.1 (h2.trans p0.symm)) ⟨i - 8, by omega⟩
      rwa [show 8 + (⟨i - 8, _⟩ : Fin 8).1 = i by simp only []; omega] at this
  · intro h
    rw [pack16, show (fun j : Fin 8 => f j) = 0 from funext fun j => h _ (by omega),
      show (fun j : Fin 8 => f (8 + j)) = 0 from funext fun j => h _ (by omega), p0]; simp

lemma pack16_eq (f : ℕ → B) : pack16 f = ∑ j : Fin 8, algebraMap K LL (θ ^ j.1) * eL (f j) +
    AdjoinRoot.root fL * ∑ j : Fin 8, algebraMap K LL (θ ^ j.1) * eL (f (8 + j)) := by
  simp only [pack16, pack, map_sum, map_mul, eL, RingHom.comp_apply, mul_comm]
noncomputable def frob : LL ≃+* LL := frobeniusEquiv LL 2
lemma frob_pow (i : ℕ) (x : LL) : (frob ^ i) x = x ^ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, pow_succ, pow_mul]; rfl

/-- Byte-affine functions of the wires. -/
inductive Aff : ((ℕ → B) → B) → Prop
  | const (c) : Aff fun _ => c
  | wire (u) : Aff fun v => v u
  | add {f g} : Aff f → Aff g → Aff fun v => f v + g v
  | mul (c) {f} : Aff f → Aff fun v => c * f v
lemma Aff.ite (p : Prop) [Decidable p] {f g} (hf : Aff f) (hg : Aff g) : Aff fun v => if p then f v else g v := by
  split_ifs <;> assumption
lemma aff_so (u) : Aff fun v => so v u := (Aff.wire u).add (.const _)
lemma aff_Tk (r j) : Aff fun v => Tk v r j := (aff_so _).add (.const _)
lemma aff_rkO : ∀ k i, Aff fun v => rkO v k i
  | 0, _ => .wire _
  | k + 1, _ => ((((aff_Tk _ _).add (aff_rkO k _)).add (.ite _ (aff_rkO k _) (.const _))).add
      (.ite _ (aff_rkO k _) (.const _))).add (.ite _ (aff_rkO k _) (.const _))
lemma aff_rkE (q) : ∀ k i, Aff fun v => rkE q v k i
  | 0, _ => (Aff.const _).add (aff_so _)
  | k + 1, _ => (aff_rkE q k _).add (.ite _ (aff_Tk _ _) (aff_rkE q k _))
lemma aff_rk (q r i) : Aff fun v => rk q v r i := by
  unfold rk; split_ifs; exacts [aff_rkE _ _ _, aff_rkO _ _]
lemma aff_xs (q b r i) : Aff fun v => xs q v b r i :=
  .ite _ ((Aff.const _).add (aff_rk _ _ _)) ((((((aff_so _).mul _).add ((aff_so _).mul _)).add (aff_so _)).add
    (aff_so _)).add (aff_rk _ _ _))
theorem aff_xin (q u) : Aff fun v => xin q v u :=
  .ite _ (aff_xs _ _ _ _) (.ite _ (aff_xs _ _ _ _) (.ite _ (aff_rk _ _ _) (.ite _ (aff_xs _ _ _ _)
    (.ite _ (aff_xs _ _ _ _) (.const _)))))
lemma aff_fcl (q i) : Aff fun v => fcl q v i := (((Aff.wire _).add (.wire _)).add (.const _)).add (.const _)

/-- The statement q enters f only through a constant. -/
def Sep (f : (ℕ → B) → (ℕ → B) → B) : Prop := ∀ q v, f q v = f 0 v + (f q 0 + f 0 0)
lemma Sep.wires (g : (ℕ → B) → B) : Sep fun _ v => g v := fun _ _ => by rw [two, add_zero]
lemma Sep.stmt (g : (ℕ → B) → B) : Sep fun q _ => g q := fun q _ => by linear_combination -two (g 0)
lemma Sep.add {f g} (hf : Sep f) (hg : Sep g) : Sep fun q v => f q v + g q v := fun q v => by
  linear_combination hf q v + hg q v
lemma Sep.ite (p : Prop) [Decidable p] {f g} (hf : Sep f) (hg : Sep g) : Sep fun q v => if p then f q v else g q v := by
  split_ifs <;> assumption
lemma sep_rkE : ∀ k i, Sep fun q v => rkE q v k i
  | 0, i => (Sep.stmt (· i)).add (.wires fun v => so v _)
  | k + 1, _ => (sep_rkE k _).add (.ite _ (.wires fun v => Tk v _ _) (sep_rkE k _))
lemma sep_rk (r i) : Sep fun q v => rk q v r i := by
  unfold rk; split_ifs; exacts [sep_rkE _ _, .wires fun v => rkO v _ _]
lemma sep_xs (b r i) : Sep fun q v => xs q v b r i :=
  .ite _ ((Sep.wires fun _ => cb b i).add (sep_rk _ _)) ((Sep.wires fun v => mix (fun j => so v _) i).add (sep_rk _ _))
lemma sep_xin (u) : Sep fun q v => xin q v u :=
  .ite _ (sep_xs _ _ _) (.ite _ (sep_xs _ _ _) (.ite _ (sep_rk _ _) (.ite _ (sep_xs _ _ _)
    (.ite _ (sep_xs _ _ _) (.wires fun _ => 0)))))
lemma pack16_fcl (q v) : pack16 (fcl q v) = pack16 (fcl 0 v) + pack16 (fcl q 0) := by
  have : ∀ i, fcl q v i = fcl 0 v i + fcl q 0 i := fun i => by simp only [fcl, Pi.zero_apply]; ring
  simp only [pack16_eq, this, map_add, mul_add, sum_add_distrib]; ring

variable {P ι Y : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype Y] {n κ a m η : ℕ}
/-- Where the bytes sit: cfK reads a word off a row, word W is in cell W, gate (t, b, h) has number ix. -/
structure Layout (ι : Type) (n κ a m : ℕ) where
  cfK : Cube κ → ℕ → K
  cell : ℕ → Fin n × Cube κ
  ix : Cube a → Cube m → ι → ℕ
  onto : ∀ u < 480, ∃ t b h, ix t b h = u
noncomputable def Layout.wire (ly : Layout ι n κ a m) (d : ℕ) (F : Fin n → K[X]) (u : ℕ) : B :=
  unpack (∑ i ∈ range (d + 1), ly.cfK (ly.cell (u / 8)).2 i * (F (ly.cell (u / 8)).1).coeff i) ⟨u % 8, by omega⟩

/-- The public forms evaluate to the gate sides and the claim of the AES-256 instance with statement q. -/
structure Compiles (pb : Pub K LL P ι Unit Y n κ a m 3) (ly : Layout ι n κ a m) (q : ℕ → B) : Prop where
  A : ∀ t b h F, pb.ew F (pb.A t b h) = if ly.ix t b h < 480 then eL (xin q (ly.wire pb.d F) (ly.ix t b h)) else 0
  B : ∀ t b h F, pb.ev F (pb.B t b h) = if ly.ix t b h < 480 then
    eL (linInv (ly.wire pb.d F (ly.ix t b h)) ^ 128) + wL * eL (linInv (ly.wire pb.d F (ly.ix t b h)) ^ 2) else 0
  C : ∀ t b h F, pb.ev F (pb.C t b h) = if ly.ix t b h < 480 then
    eL (xin q (ly.wire pb.d F) (ly.ix t b h) ^ 128) + wL * eL (linInv (ly.wire pb.d F (ly.ix t b h))) else 0
  Lin : ∀ F, pb.ew F (pb.Lin ()) = pack16 (fcl q (ly.wire pb.d F))

theorem rel_iff {pb : Pub K LL P ι Unit Y n κ a m 3} {ly q} (h : Compiles pb ly q) (F) :
    pb.Rel F ↔ Sat q (ly.wire pb.d F) := by
  unfold Pub.Rel Sat
  refine and_congr ⟨fun g u hu => ?_, fun g t b i => ?_⟩ ⟨fun g => ?_, fun g _ => ?_⟩
  · obtain ⟨t, b, i, rfl⟩ := ly.onto u hu
    have := g t b i
    rw [h.A, h.B, h.C, if_pos hu, if_pos hu, if_pos hu] at this
    exact (gate_L _ _).1 this
  · rw [h.A, h.B, h.C]
    split_ifs with hu
    · exact (gate_L _ _).2 (g _ hu)
    · simp
  · exact (pack16_zero _).1 ((h.Lin F).symm.trans (g ()))
  · exact (h.Lin F).trans ((pack16_zero _).2 g)

/-- The verifier of the byte format, on 16 + 2 rows and 5 masks: l indices of hb bits that must be distinct, be positions
and pass the test extra, and g1, 3, 3, 1, .., g grinding bits. The prover wins if it accepts and E holds. -/
noncomputable def lsGame {N hb : ℕ} (l g1 g : ℕ) (e : Fin N ↪ Fin (2 ^ hb)) (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3)
    (extra : (Fin l → Fin (2 ^ hb)) → Prop) (D : Finset (Fin N)) (col : Fin N → Fin 18 → K) (mask : Fin N → Fin 5 → K)
    (E : (Fin (5 + 18 - 1) → K) → (Fin 5 → K[X]) → Prop) : Proto :=
  (pb.proto (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, e p = c i)
    (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) D col mask E).gr
    [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, g]

/-- Concrete fields, the AES-256 instance, 16 + 2 rows, eta = 5, kappa = 3, tau in L^7, the grinding of
the byte format. Game: the verifier accepts and the key read off the interpolated passing columns is
NOT a preimage of q. The start state is doomed, with error at most 2^-128 for each of the 19 challenges.
The lists have 20 entries because the padded factors (eps) are sent in a round of their own, with no challenge. -/
theorem ls_aes (N l hb g1 g : ℕ) (e : Fin N ↪ Fin (2 ^ hb))
    (set : (N, l, hb, g1, g) = (3328, 15, 12, 10, 6) ∨ (N, l, hb, g1, g) = (1024, 20, 10, 0, 9))
    (pb : Pub K LL (Fin N) (Fin 4) Unit Y 18 3 2 5 3) (ly q) (hc : Compiles pb ly q)
    (h1 : pb.n1 = 2) (h2 : pb.n2 = 3) (hd : pb.d = 8 + l - 1)
    (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (extra : (Fin l → Fin (2 ^ hb)) → Prop)
    (D : Finset (Fin N)) (col : Fin N → Fin 18 → K) (mask : Fin N → Fin 5 → K) :
    Doomed (lsGame l g1 g e pb extra D col mask fun G R =>
      ¬ ∀ i < 32, pk (key q (ly.wire pb.d (extr pb.x D col mask G R))) i = q i) (List.replicate 20 (1 / 2 ^ 128)) := by
  refine Doomed.mono _ _ _ ?_ (Doomed.gr _ _ _ ?_ (pb.rbr_tuple e l extra hx hh (by simp) D col mask _
    fun G R hE rel => hE fun i hi => ?_))
  · simp only [Pub.errs, Pub.backErrs, h1, h2, hd, card_K, card_L, Fintype.card_fin]
    rcases set with s | s <;> simp only [Prod.mk.injEq] at s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := s <;>
      rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  · simp [Pub.errs, Pub.backErrs, h1, h2]
  · have := sat_key q _ ((rel_iff hc _).1 rel)
    unfold pk
    split_ifs with c
    · exact (this i c).1
    · rw [(this (i - 16) (by omega)).2, show 16 + (i - 16) = i by omega]
end AesProofSig
#print axioms AesProofSig.pack_bij
#print axioms AesProofSig.rel_iff
#print axioms AesProofSig.ls_aes
