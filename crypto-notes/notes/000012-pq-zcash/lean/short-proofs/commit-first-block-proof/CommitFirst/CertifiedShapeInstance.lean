import CommitFirst.WholeTreeKnowledgeSoundness
import CommitFirst.DenseVerifierTests
import FlatWalletOracleProof

/-! The tree protocol at a checker shape (ByteVerifier.Sh): raw pins with refusal, packed rows, uniform positions, labels = ground bits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold SampledLists.BuiltInstances
open ByteVerifier (Sh clog)
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F K U X S0 R : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra (ZMod 2) F]
  [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K] [Fintype U] [DecidableEq U] [Fintype R]

def pk4 (ka : Fin 4 → K) (a : K) (i : ℕ) : K := a ^ (i / 4) * ka ⟨i % 4, by omega⟩
/-- (ξ_j, a_j) uniform in K², ξ_j refused in GF(2^64); row i has index ix i -/
def raw (p : ℕ) (ka : Fin 4 → K) (ix : R → ℕ) : Pins (Fin p → K × K) (Fin p) R K :=
  ⟨fun ω => ∀ j, (ω j).1 ∈ Aset K, fun ω j => (ω j).1, fun ω j i => pk4 ka (ω j).2 (ix i)⟩
/-- points om(x), x < n; fields of c bits -/
def upos (om : ℕ → F) {n : ℕ} (c : ℕ) (h : 0 < n) (hi : Set.InjOn om (Set.Iio n)) : Pos F (Fin n) (Fin (2 ^ c)) :=
  ⟨fun i => om i, fun u => u.1 < n, fun u => ⟨u % n, Nat.mod_lt _ h⟩, fun u a u' a' e => Fin.ext (hi a a' (by
    simpa only [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt a'] using e))⟩
/-- symbol number t of rows f 0, f 1, ..; 0 past the end -/
def nth (F : Type) [Field F] [Algebra F K] {r b n : ℕ} (f : Fin r → R) (t : ℕ) : (Pl R b n → K) →ₗ[F] K :=
  if h : t / (b * n) < r ∧ t % b < b ∧ t % (b * n) / b < n then
    LinearMap.proj (f ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩) else 0

namespace ByteVerifier.Sh
variable (s : Sh)
def n1 := s.mt * 2 ^ s.d
def n2 := s.mt2 * 2 ^ s.d2
def lam := 125 + s.gg
/-- the label of a round that grinds g bits -/
def lab (g : ℕ) : ℚ := 2 ^ g / 2 ^ s.lam
def eps : Eps where
  e0 := s.lab 0
  eE := s.lab 0
  eL := s.lab 0
  e1 := s.lab (s.gb 1)
  ez := s.lab (s.gb ((8 * s.J + 4 * s.mu + 5) * 5 / 3))
  eQ := s.lab s.gq
  em := s.lab (s.gb s.q)
  e6 := s.lab (s.gb 6)
  ez2 := s.lab (s.gb (8 * s.J2 + 1))
  eg2 := s.lab s.gg
  eQ2 := s.lab s.g2
def laN (n κ a σ t : ℕ) : ℕ := ∑ i ∈ range (σ + 1),
  (n.descFactorial (κ + (2 * i + 1)) / (a - (t - i)).descFactorial (κ + (2 * i + 1)) + 1)
def w0 (n η t : ℕ) : ℚ := (∑ u ∈ range (t + 2), (n : ℚ) ^ u / u.factorial) / ((2 ^ 32) ^ η) ^ (t + 1)
def kl (δ w p : ℕ) : ℚ := (((δ + (w - 1) : ℕ) : ℚ) / 2 ^ 128) ^ p
/-- the sums, given the pin certificates (l0, l1) at level 1 and (lam, l2) at level 2; t = unfitted points -/
def ok (l0 l1 l2 t : ℕ) : Prop :=
  (1 ≤ s.J ∧ 1 ≤ s.J2 ∧ 3 ≤ t ∧ s.Kmid + 3 + t < s.a ∧ 4 * s.G2 + 4 ≤ s.a2) ∧
  (2 ^ 128 * (1 / 2 ^ l0) + (2 ^ 128 * (laN s.n1 s.Kmid s.a 3 t : ℚ)) ^ 2 / 2 *
    kl (s.Kmid + 4 * s.mu + 6) ((s.RD + 3) / 4) s.p ≤ s.eps.e0 ∧
  (laN s.n2 (4 * s.G2 - 1) s.a2 2 2 : ℚ) ^ 2 / 2 * kl (4 * s.G2 - 1 + 4) s.gE s.pE ≤ s.eps.eE ∧
  (8 * s.J + 6) / 2 ^ 128 + (1 / 2 ^ l1 + w0 s.n1 1 t) ≤ s.eps.ez ∧ 1 / 2 ^ l2 + w0 s.n2 2 2 ≤ s.eps.eg2) ∧
  (1 / 2 ^ 128 ≤ s.eps.e1 ∧ 6 / 2 ^ 128 ≤ s.eps.e6 ∧ s.q / 2 ^ 128 ≤ s.eps.em ∧ (8 * s.J2) / 2 ^ 128 ≤ s.eps.ez2) ∧
  (((s.a - 1 : ℕ) : ℚ) / 2 ^ (s.d + clog s.mt)) ^ s.q ≤ s.eps.eQ ∧
  (((s.a2 - 1 : ℕ) : ℚ) / 2 ^ (s.d2 + clog s.mt2)) ^ s.q2 ≤ s.eps.eQ2
instance (a b c d) : Decidable (s.ok a b c d) := by unfold ok; infer_instance
/-- a certified shape -/
def Cert : Prop := ∃ l0 l1 l2 t, s.ok l0 l1 l2 t ∧
  CertI s.n1 (s.Kmid + 1) s.a 32 4 1 ((s.RD + 3) / 4) l0 l1 4 3 s.p (2 ^ 128 - 2 ^ 64) ∧
  CertI s.n2 (4 * s.G2) s.a2 32 4 2 s.gT s.lam l2 4 2 s.pL (2 ^ 128 - 2 ^ 64)
end ByteVerifier.Sh

/-- fields, bases, points -/
structure Env (F K U : Type) [Field F] [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    [DecidableEq U] (s : Sh) where
  hF : finrank (ZMod 2) F = 32
  hK : finrank F K = 4
  L1 : Lv (ZMod 2) F K U s.mu s.J 7
  L2 : Lv F F K (Fin 4) s.M2 s.J2 2
  h1 : L1.et ∈ Aset K ∧ L1.db = 3 ∧ L1.dh = 8 * s.J - 1
  h2 : L2.et ∈ Aset K ∧ L2.db = 3 ∧ L2.dh = 8 * s.J2 - 2
  om : ℕ → F
  o1 : 0 < s.n1 ∧ Set.InjOn om (Set.Iio s.n1)
  o2 : 0 < s.n2 ∧ Set.InjOn om (Set.Iio s.n2)
  hr : s.RD ≤ s.nr ∧ s.nr ≤ 4 ^ s.nh

variable {s : Sh} (E : Env F K U s)
def Env.r4 : Rows4 s.RD s.nh := ⟨s.nr, E.hr.1, E.hr.2⟩
noncomputable def Env.t3 (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → K)
    (W : S0 → Pl (Fin s.RD) s.mu s.J → U → K) :
    T3 (ZMod 2) F K U (Fin 4) (Fin s.RD) (Fin s.rE) (Fin s.rL) (Fin s.p) (Fin s.pE) (Fin s.pL) (Fin s.p → K × K)
      (Fin s.pE → K × K) (Fin s.pL → K × K) (Fin s.n1) (Fin s.n2) (Fin (2 ^ (s.d + clog s.mt)))
      (Fin (2 ^ (s.d2 + clog s.mt2))) X S0 s.mu s.J 7 s.M2 s.J2 2 s.nh where
  L1 := E.L1
  L2 := E.L2
  P1 := raw s.p E.L2.B.e (·.1)
  PE := raw s.pE E.L2.B.e (·.1)
  PL := raw s.pL E.L2.B.e (Sum.elim (·.1) (·.1 + 4 * s.gE))
  p1 := upos E.om _ E.o1.1 E.o1.2
  p2 := upos E.om _ E.o2.1 E.o2.2
  front := front
  ck := ck
  val := val
  W := W
  Zs := (· ∈ Aset K)
  u0 := E.L2.B.es 0
  dy := LinearMap.pi fun j => nth F id j
  dG := ∑ e ∈ range s.Kmid, (E.L2.B.e.coord ⟨e % 4, by omega⟩ ∘ₗ nth F .inr (e / 4)).smulRight (XX F e)
  r4 := E.r4.dig
  φx ω j u := if num4 u < s.nr then pk4 E.L2.B.e (ω j).2 (num4 u) else 0
  κ := 4 * s.mu * s.J
  a := s.a
  q := s.q
  κ2 := 4 * s.G2 - 1
  a2 := s.a2
  q2 := s.q2
  η := 2

lemma kill0 {e : R → ℕ} {be : R → K} {w p δ : ℕ} (hw : ∀ i, e i < w)
    (hb : ∀ t, LinearIndependent F fun l : {l // e l = t} => be l.1) {b : R → F[X]} (b0 : b ≠ 0)
    (hd : ∀ i, (b i).natDegree ≤ δ) :
    Pr (fun ω : Fin p → K × K => ∀ j, ∑ i, (ω j).2 ^ e i * be i * aeval (ω j).1 (b i) = 0) ≤
      (δ / Fintype.card K + ((w - 1 : ℕ) : ℚ) / Fintype.card K) ^ p := by
  obtain ⟨t, ht⟩ := pk_ne' hw hb b0
  rw [Pr_all (O := fun _ : Fin p => K × K) fun _ o => ∑ i, o.2 ^ e i * be i * aeval o.1 (b i) = 0, prod_const,
    card_univ, Fintype.card_fin]
  have h := fun ξ a => pk_eval (fun i => ((⟨e i, hw i⟩ : Fin w), i)) be b ξ a
  have d := pk_deg (fun i => ((⟨e i, hw i⟩ : Fin w), i)) be hd t
  simp only [h]
  generalize pk (fun i => ((⟨e i, hw i⟩ : Fin w), i)) be b = f at *
  have := Pr_step (fun ξ : K => (f t).eval ξ = 0) (fun o : K × K => ∑ u : Fin w, o.2 ^ (u : ℕ) * (f u).eval o.1 = 0)
    (c := ((w - 1 : ℕ) : ℚ) / Fintype.card K) (by positivity) fun ξ h => Pr_pow (c := fun u => (f u).eval ξ)
      fun z => h (congrFun z t)
  exact pow_le_pow_left₀ (Pr_nonneg _) (this.trans (add_le_add (Pr_poly ht d) le_rfl)) _
section
variable (ka : Basis (Fin 4) F K) {ix : R → ℕ} (hi : Function.Injective ix) {w p : ℕ} (hw : ∀ i, ix i / 4 < w)
include hi
lemma ind4 (t : ℕ) : LinearIndependent F fun i : {i // ix i / 4 = t} => ka ⟨ix i.1 % 4, by omega⟩ :=
  ka.linearIndependent.comp (fun i : {i // ix i / 4 = t} => (⟨ix i.1 % 4, by omega⟩ : Fin 4))
    fun a b e => Subtype.ext (hi (by
      have := congrArg Fin.val e; have := a.2; have := b.2; simp only at *; omega))
include hw
attribute [local irreducible] UniformProbability.Pr in
lemma kill_raw (hK : Fintype.card K = 2 ^ 128) (δ : ℕ) :
    Kill F (raw p ka ix).ξ (raw p ka ix).φ δ (Sh.kl δ w p) := by
  have k : Sh.kl δ w p = (δ / Fintype.card K + ((w - 1 : ℕ) : ℚ) / Fintype.card K) ^ p := by
    rw [← add_div, ← Nat.cast_add, hK, Nat.cast_pow, Nat.cast_ofNat, Sh.kl]
  rw [k]
  refine ⟨by positivity, fun b b0 hd => ?_⟩
  exact kill0 (e := fun i => ix i / 4) (be := fun i => ka ⟨ix i % 4, by omega⟩) hw (ind4 ka hi) b0 hd
end
section
variable (ka : Basis (Fin 4) F K) {ix : R → ℕ} (hi : Function.Injective ix) {w p : ℕ} (hw : ∀ i, ix i / 4 < w)
include hi hw
lemma pin_raw (hF : finrank (ZMod 2) F = 32) (hK : finrank F K = 4) {n k a η l0 l1 σ t : ℕ} {e : ℚ}
    (H : CertI n k a 32 4 η w l0 l1 4 σ p (2 ^ 128 - 2 ^ 64)) (ha : k - 1 < a) (ht : σ ≤ t)
    (he : 1 / 2 ^ l1 + Sh.w0 n η t ≤ e) (x : Fin n → F) (v) :
    PinP (Fin η → F) (raw p ka ix).ok (raw p ka ix).ξ (raw p ka ix).φ x v (k - 1) a (finrank F K) σ t (1 / 2 ^ l0) e := by
  obtain ⟨bad, b1, b2⟩ := pinP_of (ξ := (raw p ka ix).ξ) (φ := (raw p ka ix).φ) (εw := Sh.w0 n η t)
    (g := fun (ω : Fin p → Aset K × K) j => ((ω j).1.1, (ω j).2))
    (fun a b z => funext fun j => Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun z j)))
      (congrArg Prod.snd (congrFun z j) :))
    (H F _ R K _ _ _ (cardF hF) hK (Fintype.card_fin n) hw (ind4 ka hi) (fun _ => A_deg hF hK) (A_card hF hK) x v)
    ha ht (by norm_num) fun u hu => by
      rw [Sh.w0, Fintype.card_fun, cardF hF, Fintype.card_fin, Fintype.card_fin]
      push_cast
      refine div_le_div_of_nonneg_right ((Nat.choose_le_pow_div u n).trans (single_le_sum
        (f := fun u => (n : ℚ) ^ u / u.factorial) (fun _ _ => by positivity) (mem_range.2 (by omega)))) (by positivity)
  refine ⟨bad, b1, fun ω ok nb y => ?_⟩
  obtain ⟨π, a1, a2, a3⟩ := b2 ω ⟨fun j => (⟨_, ok j⟩, (ω j).2), rfl⟩ nb y
  rw [hK]
  exact ⟨π, a1, a2, fun A _ _ _ Θ Φ Y f h g => (a3 A Θ Φ Y f h g).trans he⟩
end
lemma cntN {n κ a σ t : ℕ} (ha : κ + σ + t + 1 ≤ a) (ht : σ ≤ t) (x : Fin n → F) (v : Fin n → R → F) :
    Cnt x v κ a σ t (Sh.laN n κ a σ t) := by
  obtain ⟨C, c1, c2⟩ := cnt (x := x) (v := v) ha ht
  refine ⟨C, c1.trans ?_, c2⟩
  rw [LaS, Sh.laN, Nat.cast_sum, Fintype.card_fin]
  refine sum_le_sum fun i hi => ?_
  have p := Nat.choose_pos (show κ + (2 * i + 1) ≤ a - (t - i) by have := mem_range.1 hi; omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_mul_left _ _ (Nat.factorial_pos _), div_le_iff₀ (by exact_mod_cast p)]
  exact_mod_cast (Nat.lt_mul_div_succ _ p).le.trans_eq (mul_comm _ _)

variable (H : s.Cert) {front : X → Pt S0} {ck : S0 → Prop} {val : S0 → K} {W : S0 → Pl (Fin s.RD) s.mu s.J → U → K}
include H in
theorem Env.oks : ∃ t εp εg La kl La2 k2, (E.t3 front ck val W).OK1 3 t εp εg La kl ∧
    (E.t3 front ck val W).OKLabels s.eps 2 2 La2 k2 ∧
    Fintype.card K * εp + (Fintype.card K * La) ^ 2 / 2 * kl ≤ s.eps.e0 ∧
    (finrank F K + E.L1.dz (4 * s.mu * s.J) 3) / Fintype.card K + εg ≤ s.eps.ez := by
  obtain ⟨l0, l1, l2, t, ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, d1, d2⟩, C1, C2⟩ := H
  have cK := cardK E.hF E.hK
  have cq : (Fintype.card K : ℚ) = 2 ^ 128 := by rw [cK]; norm_num
  have g : ∀ ζ, ζ ∈ Aset K → Gen F ζ (finrank F K) := fun ζ h => by rw [E.hK]; exact A_gen E.hF E.hK h
  have kp : (E.t3 front ck val W).κp = s.Kmid := by rw [T3.κp, E.hK]; rfl
  have u0 : E.L2.B.es 0 ≠ 0 := fun e => by simpa [e] using E.L2.B.dual 0 0
  have hk := E.hK
  have m1 : 0 < s.mu := Nat.two_pow_pos _
  have m2 : 0 < s.M2 := Nat.two_pow_pos _
  have m3 : 0 < s.G2 := Nat.mul_pos m2 a2
  refine ⟨t, 1 / 2 ^ l0, 1 / 2 ^ l1 + Sh.w0 s.n1 1 t, Sh.laN s.n1 s.Kmid s.a 3 t,
    Sh.kl (s.Kmid + 4 * s.mu + 6) ((s.RD + 3) / 4) s.p, Sh.laN s.n2 (4 * s.G2 - 1) s.a2 2 2,
    Sh.kl (4 * s.G2 - 1 + 4) s.gE s.pE, ⟨by omega, g, fun ω h j => g _ (h j), by omega, u0, fun v => ?p, fun v => ?c,
      ?_, by rw [kp]; exact a4, by unfold Sh.w0; positivity⟩,
    ⟨by omega, g, fun ω h j => g _ (h j), fun ω h j => g _ (h j), g _ E.h2.1, by omega, u0, fun v => ?_,
      fun v => ?d, ?e, fun om => ?_, E.r4.inj, fun ω j i => ?_, b2, by rw [cq]; exact c1, by rw [cq]; exact c2,
      by rw [cq]; exact c3, ?_, ?_, ?_⟩, by rw [cq]; exact b1, ?_⟩
  case p => rw [kp]; exact pin_raw E.L2.B.e Fin.val_injective (fun i => by omega) E.hF hk C1 (by omega) a3 le_rfl _ v
  case c => rw [kp]; exact cntN a4 a3 _ v
  case d => exact cntN (κ := 4 * s.G2 - 1) (a := s.a2) (by omega) le_rfl _ v
  case e => exact kill_raw E.L2.B.e Fin.val_injective (w := s.gE) (fun i => by unfold Sh.gE; omega) cK (4 * s.G2 - 1 + 4)
  · rw [kp, hk]; exact kill_raw E.L2.B.e Fin.val_injective (fun i => by omega) cK _
  · have : s.eps.eL = 1 / 2 ^ s.lam := by simp [Sh.eps, Sh.lab]
    rw [this]
    refine pin_raw E.L2.B.e ?_ ?_ E.hF hk C2 (by omega) le_rfl b4 _ v
    · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Sh.gE] at e
      · exact congrArg _ (Fin.ext e)
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sh.gT, Sh.gE] <;> omega
  · rw [kp, show (E.t3 front ck val W).dG om = _ from LinearMap.sum_apply _ _ _]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun e he =>
      (degree_smul_le _ _).trans_lt ?_)
    rw [XX_degree]; exact_mod_cast mem_range.1 he
  · simp only [Env.t3, E.r4.num, i.2.trans_le E.hr.1, ite_true, raw]
  · rw [Fintype.card_fin]; push_cast; exact d1
  · rw [cq]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) c4
    have : (4 * s.G2 - 1) / s.M2 < 4 * s.J2 := Nat.div_lt_of_lt_mul (by
      have := Nat.mul_pos m2 a2; rw [Sh.G2, mul_left_comm]; rw [mul_left_comm s.M2]; omega)
    have : E.L2.dz (4 * s.G2 - 1) 2 ≤ 8 * s.J2 := by rw [Lv.dz, E.h2.2.1, E.h2.2.2]; omega
    exact_mod_cast this
  · rw [Fintype.card_fin]; push_cast; exact d2
  · rw [cq, hk, Lv.dz, E.h1.2.1, E.h1.2.2, mul_right_comm, Nat.mul_div_cancel _ m1,
      show max (8 * s.J - 1) ((3 + 1) * s.J - 1 + 4 * s.J) + 3 = 8 * s.J + 2 by omega]
    refine le_trans (le_of_eq ?_) b3
    push_cast; ring

/-- ground bits of a label -/
def gbits (lam : ℕ) (ε : ℚ) : ℕ := Nat.clog 2 ⌈ε * 2 ^ lam⌉₊
lemma gbits_lab (g : ℕ) : gbits s.lam (s.lab g) = g := by
  rw [gbits, Sh.lab, div_mul_cancel₀ _ (by positivity), show (2 : ℚ) ^ g = (2 ^ g : ℕ) by simp, Nat.ceil_natCast,
    Nat.clog_pow _ _ one_lt_two]
lemma gbits_le (lam : ℕ) (ε : ℚ) : ε / 2 ^ gbits lam ε ≤ 1 / 2 ^ lam := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (Nat.le_ceil _).trans (by
    have := Nat.le_pow_clog one_lt_two ⌈ε * 2 ^ lam⌉₊
    rw [gbits]; generalize ⌈ε * 2 ^ lam⌉₊ = c at *; exact_mod_cast this)
lemma lab_grind {α : Type} (N : Type) (rej : α) (lam : ℕ) (t : Pt α) : Lab (1 / 2 ^ lam) (grindL N rej (gbits lam) t) := by
  induction t with
  | ret => exact .ret
  | round ε M C fin k ih =>
    refine .round (gbits_le _ _) fun m c => ?_
    split_ifs
    exacts [ih _ _, .ret]

variable (Wit : X → (Pl (Fin s.RD) s.mu s.J → K) → Prop)
  (hf : ∀ st om, Holds (fun o => ¬ Wit st om → ck o → val o ≠ E.L1.tv (W o) om) (front st))
include H hf
/-- **The tree protocol at a certified shape**, after any sound front -/
theorem Env.sound : Holds id ((E.t3 front ck val W).tree s.eps fun st g a got => g → a → got (Wit st)) := by
  obtain ⟨t, εp, εg, La, kl, La2, k2, O1, O2, e0, ez⟩ := E.oks H (front := front) (ck := ck) (val := val) (W := W)
  exact T3.tree_rbr_knowledge O2 O1 (by rw [E.hK]; exact A_gen E.hF E.hK E.h1.1) e0 ez Wit hf
theorem Env.sr (N : Type) {t v} (hv : SRVal id [grindL N True (gbits s.lam)
    ((E.t3 front ck val W).tree s.eps fun st g a got => g → a → got (Wit st))] t v) : v ≤ t * (1 / 2 ^ s.lam) :=
  sr_sound (by positivity) hv fun _ ht => List.mem_singleton.1 ht ▸
    ⟨(E.sound H Wit hf).grindL N trivial _, lab_grind N _ _ _⟩
end CommitFirst
#print axioms CommitFirst.Env.sound
#print axioms CommitFirst.Env.sr
