import WrittenTop.FrontLaw
import MaskedHiding.TraceForms
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
def Onto {C : Type} (π : Cell → Option C) : Prop := ∀ v, ∃ y, π y = some v
theorem eqT_bits : ∀ n (r : Fin n → K) (b : Fin n → Bool), eqT (List.ofFn r) (Nat.ofBits b) = MaskedHiding.eqv r b
  | 0, _, _ => by simp [eqT, MaskedHiding.eqv]
  | n + 1, r, b => by
    have := eqT_bits n (fun i => r i.succ) (b ∘ Fin.succ)
    rw [List.ofFn_succ, Nat.ofBits_succ, eqT, MaskedHiding.eqv, Fin.prod_univ_succ, show (2 * Nat.ofBits (b ∘ Fin.succ) + (b 0).toNat) / 2 = Nat.ofBits (b ∘ Fin.succ) by cases b 0 <;> simp <;> omega, this]
    cases b 0 <;> simp [MaskedHiding.eqv, Nat.add_mod]
theorem bits_inv {n} (b : Fin n → Bool) : (fun i : Fin n => (Nat.ofBits b).testBit i) = b := funext fun i => Nat.testBit_ofBits_lt b i i.2
theorem sum_bits (n) (g : ℕ → K) : ∑ i ∈ range (2 ^ n), g i = ∑ b : Fin n → Bool, g (Nat.ofBits b) :=
  (sum_nbij' Nat.ofBits (fun x i => x.testBit i) (fun b _ => mem_range.mpr (Nat.ofBits_lt_two_pow b)) (fun _ _ => mem_univ _) (fun b _ => bits_inv b)
    (fun x m => by rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt (mem_range.mp m)]) fun _ _ => rfl).symm
theorem t23_of [Algebra (ZMod 2) K] {Fq : Subfield K} {B : ℕ} {o : O2 K} {r sg zr} (ez : o.2.2 = List.ofFn zr) (eA : ∀ i, o.2.1.1 i = ∑ j : Fin 32, sg j * o.2.1.2 i ^ 2 ^ (j : ℕ))
    (eX : ∀ ρ c, o.2.1.2 (Nat.ofBits ρ + 128 * (B + Nat.ofBits c)) = MaskedHiding.ringX r ρ c) (t2 : MaskedHiding.T2 r sg zr) (t3 : MaskedHiding.T3 Fq zr) : TTests Fq (Ico (128 * B) (128 * (B + 64))) o := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp (show (a, b) ∈ _ by rw [t2]; trivial)
    let ix := fun q : (Fin 7 → Bool) × (Fin 6 → Bool) => Nat.ofBits q.1 + 128 * (B + Nat.ofBits q.2)
    have lt := fun q : (Fin 7 → Bool) × (Fin 6 → Bool) => And.intro (Nat.ofBits_lt_two_pow q.1) (Nat.ofBits_lt_two_pow q.2)
    have inj : Function.Injective ix := fun q q' y => by
      have := lt q; have := lt q'; simp only [ix] at y
      exact Prod.ext (by rw [← bits_inv q.1, show Nat.ofBits q.1 = Nat.ofBits q'.1 by omega, bits_inv]) (by rw [← bits_inv q.2, show Nat.ofBits q.2 = Nat.ofBits q'.2 by omega, bits_inv])
    have sm : ∀ g : ℕ → K, ∑ i ∈ (univ.filter (e · = 1)).image ix, g i = ∑ q, e q • g (ix q) := fun g => by
      rw [sum_image fun _ _ _ _ y => inj y, sum_filter]
      exact sum_congr rfl fun q _ => by rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e q) with y | y <;> simp [y]
    refine ⟨(univ.filter (e · = 1)).image ix, fun i m => ?_, (sm _).trans ?_, (sm _).trans ?_⟩
    · rw [mem_image] at m; obtain ⟨q, -, y⟩ := m; have := lt q; simp only [ix] at y; rw [mem_Ico]; omega
    · simpa only [Prod.fst_sum, Prod.smul_fst, ix, eX] using congrArg Prod.fst he
    · refine Eq.trans (sum_congr rfl fun q _ => ?_) (by simpa only [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd he)
      have := lt q
      rw [show ix q / 128 = B + Nat.ofBits q.2 by simp only [ix]; omega, show ix q % 128 = Nat.ofBits q.1 by simp only [ix]; omega, ez, folds7 (by simp), eqT_bits, show range 128 = range (2 ^ 7) from rfl, sum_bits 7]
      simp only [eqT_bits, eA, eX, MaskedHiding.ringA]
  · obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun Fq).mp (show a ∈ MaskedHiding.eqSpan Fq zr by rw [t3]; trivial)
    refine ⟨fun ρ => e fun i => ρ.testBit i, ?_⟩
    rw [show range 128 = range (2 ^ 7) from rfl, sum_bits 7, ez, ← he]
    exact sum_congr rfl fun b _ => by beta_reduce; rw [eqT_bits, bits_inv, mul_comm]; rfl
def lowIx (l : MaskedHiding.Low) : ℕ := Nat.ofBits l.2 + 2 ^ 8 * Nat.ofBits l.1
def lowOf (c : ℕ) : MaskedHiding.Low := (fun i => (c / 2 ^ 8).testBit i, fun i => (c % 2 ^ 8).testBit i)
theorem low_inv (l : MaskedHiding.Low) : lowOf (lowIx l) = l ∧ lowIx l < 1024 := by
  have := Nat.ofBits_lt_two_pow l.1; have := Nat.ofBits_lt_two_pow l.2
  refine ⟨?_, by unfold lowIx; omega⟩
  rw [lowOf, show lowIx l / 2 ^ 8 = Nat.ofBits l.1 by unfold lowIx; omega, show lowIx l % 2 ^ 8 = Nat.ofBits l.2 by unfold lowIx; omega, bits_inv, bits_inv]
theorem sum_low {n} (l : 1024 ≤ n) (g : ℕ → K) (z : ∀ c, ¬ c < 1024 → g c = 0) : ∑ c ∈ range n, g c = ∑ l : MaskedHiding.Low, g (lowIx l) := by
  rw [← sum_subset (range_mono l) fun c _ m => z c (mt mem_range.mpr m), show 1024 = 2 ^ 8 * 2 ^ 2 from rfl, sum_split, sum_bits, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_bits 8 _
theorem t4_of {N : Core K Msg Cell S} {Fq : Subfield K} {η w t m} (pt : Fin t → Fin N.L0.c.n) (hw : ∀ y ∈ w, ∃ i, pt i = y) (val : Fin t → MaskedHiding.Low → Fq) (hv : ∀ i l, (val i l : K) = N.L0.c.gen (pt i) (lowIx l))
    (con : Fin 14 → Fin 2 → Fq) (η' : Fin 14 → MaskedHiding.Pin K m) (np : N.L0.np = 14) (k : 1024 ≤ N.L0.c.k)
    (e : ∀ q : Fin 14, (N.L0.eta η q).drop 8 = List.ofFn (η' q).1 ++ (List.ofFn (fun i => (con q i : K)) ++ List.ofFn (η' q).2.1) ∧ (N.L0.eta η q).getD 7 0 = (η' q).2.2)
    (t4 : MaskedHiding.T4 val con η') : MkG.T4L N Fq (· < 1024) η w := by
  refine ⟨fun a b => ?_, fun q l => (e ⟨q, np ▸ l⟩).2 ▸ t4.2 _⟩
  obtain ⟨g, e1, e2⟩ := t4.1 (fun i => a (pt i)) fun j => b j
  refine ⟨fun c => if c < 1024 then g (lowOf c) else 0, fun c n => by by_contra y; exact n (if_neg y), fun y l => ?_, fun q l => ?_⟩
  · obtain ⟨i, rfl⟩ := hw y l
    rw [Code.enc, sum_low k _ fun c n => by simp [n], ← e1 i]
    simp [low_inv, hv]
  · rw [prw, (e ⟨q, np ▸ l⟩).1, mle_eq, ip, sum_low (Nat.pow_le_pow_right two_pos (show 10 ≤ _ by simp)) _ fun c n => by simp [n], ← e2 ⟨q, np ▸ l⟩]
    refine sum_congr rfl fun c _ => ?_
    have z : ∀ n, Nat.ofBits (fun _ : Fin n => false) = 0 := fun n => by simpa using Nat.ofBits_testBit 0 n
    have := eqT_add (List.ofFn fun i => (con ⟨q, np ▸ l⟩ i : K)) (List.ofFn (η' ⟨q, np ▸ l⟩).2.1) (n := 2) (by simp) (Nat.ofBits_lt_two_pow c.1) (Nat.ofBits fun _ : Fin m => false)
    rw [eqT_bits, eqT_bits, z, mul_zero, add_zero] at this
    simp only [low_inv, if_true]
    rw [lowIx, eqT_add _ _ (by simp) (Nat.ofBits_lt_two_pow _), eqT_bits, this, MaskedHiding.pinW, ← mul_assoc, mul_comm]; rfl
theorem card32 {Fq : Subfield K} {TF : ℕ → K} {cd : K → ℕ → K} (i : Indep TF) (b : ∀ a c, Bit (cd a c)) (s : ∀ a ∈ Fq, a = ∑ c ∈ range 32, TF c * cd a c) (m : ∀ c < 32, TF c ∈ Fq) : Nat.card Fq = 2 ^ 32 := by
  rw [← Nat.card_eq_of_bijective (fun T : Finset (Fin 32) => (⟨∑ i ∈ T, TF i, sum_mem fun c _ => m c c.2⟩ : Fq)) ⟨fun a b e => i (congrArg Subtype.val e), fun a => ⟨univ.filter fun i : Fin 32 => cd a i.1 = 1, Subtype.ext ?_⟩⟩]; · simp
  refine Eq.trans ?_ (s a a.2).symm
  rw [← Fin.sum_univ_eq_sum_range fun c => TF c * cd a c]
  simp only [sum_filter]
  exact sum_congr rfl fun i _ => by rcases b a i with y | y <;> simp [y]
theorem interp_rs {Fq : Subfield K} {cb} (hC : Cantor (K := K) cb) {n k nv t} (hn : n ≤ 2 ^ 32) (ht : t ≤ 2 ^ nv) (t1 : t ≤ 1024) (pt : Fin t → Fin n) (inj : Function.Injective pt)
    (val : Fin t → ℕ → Fq) (hv : ∀ i c, (val i c : K) = (rs cb n k nv).gen (pt i) c) (a : Fin t → Fq) : ∃ h : MaskedHiding.Low → Fq, ∀ i, ∑ c, h c * val i (lowIx c) = a i := by
  let L : (Fin t → Fq) →+ (Fin t → Fq) := ⟨⟨fun g i => ∑ I, g I * val i I, by funext i; simp⟩, fun a b => by funext i; simp [add_mul, sum_add_distrib]⟩
  have : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun g e => by
    by_contra n0
    obtain ⟨I, y⟩ := Function.ne_iff.mp n0
    have d := rs_dist hC (k := t) hn ht (fun c => (ex0 g c : Fq)) ⟨I, I.2, by simpa [ex0] using y⟩
    refine absurd d (not_lt.mpr ((Fintype.card_fin t).symm.le.trans (card_le_card_of_injOn pt (fun i _ => ?_) inj.injOn)))
    have := congrArg Subtype.val (congrFun e i)
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul, hv] at this
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (sum_range (n := t) _).trans ?_⟩)
    simpa [ex0, rs] using this
  obtain ⟨g, rfl⟩ := Finite.surjective_of_injective this a
  refine ⟨fun c => ex0 g (lowIx c), fun i => Subtype.ext ?_⟩
  simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul]
  rw [← sum_low le_rfl (fun c => ((ex0 g c : Fq) : K) * val i c) fun c n => by simp [ex0, show ¬ c < t by omega], ← sum_subset (range_mono t1) fun c _ n => by simp [ex0, mt mem_range.mpr n], sum_range]
  simp [ex0]
end TowerProofs
