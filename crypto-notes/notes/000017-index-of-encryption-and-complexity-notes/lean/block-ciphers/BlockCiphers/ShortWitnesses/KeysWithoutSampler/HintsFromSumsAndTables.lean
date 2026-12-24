import BlockCiphers.SchemeSecurity.PseudorandomTables.TablesWithShortKeys
import BlockCiphers.SchemeSecurity.HintProblem.QuasipolynomialHintHardness
import BlockCiphers.ShortWitnesses.Summation.HardnessOfSummingPolynomials

/-! Proves `hintsHard_of_codes`: given the statements in `PartsH` and pseudorandom tables with short keys (`CodesAt
2`), hardness of sums with exponent σ makes the hint problem hard with exponent γ whenever 1 < γ < 2σ. The entries
of the table serve as the pseudorandom pads. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.Kdm

section
variable {l n s t : ℕ} {ε : ℝ} {Ω : Type} [_root_.Finite Ω] [Nonempty Ω] {dk : Ω → V l} {ev : V l → V n → F2}

theorem secH_of (sec : Pseudorandom s ε fun ω => ev (dk ω)) (circ : HasCirc (fun p : V l × V n => ev p.1 p.2) t) {M : ℕ}
    (hM : M ≤ 2 ^ n) (small : (l : ℝ) / 2 ^ l ≤ ε) (h2 : 2 ≤ l) (h1 : 1 ≤ t) : SecH l s ε M t := by
  refine ⟨fun A hA => ?_, small, h2, h1⟩
  obtain ⟨ad, inj⟩ := exists_code (Idx A) (hA.trans hM)
  refine ⟨Ω, inferInstance, inferInstance, dk, fun k => ofBits A id fun j => ev k (ad j), ?_,
    (isProj_ofBits id).comp_local (.pi fun j => ?_)⟩
  · exact (sec.restrict inj).map_proj (isProj_ofBits id) (law_ofBits Function.injective_id)
  · exact (circ.comp_proj (f := fun k : V l => (k, ad j)) (by fun_prop)).localCirc

theorem helped_of (sec : Pseudorandom s ε fun ω => ev (dk ω)) :
    Helped (V n) (fun (k : V l) (x : V (l + n)) => ev (k + left x) (right x)) s ε := by
  have app : IsProj fun (h : V l) (a : V n) => (Fin.append h a : V (l + n)) := .pi fun a => by fun_prop
  refine ⟨Ω, inferInstance, inferInstance, fun ω k a => Fin.append (k + dk ω) a,
    fun ω => app.isShift.comp (by fun_prop), ?_⟩
  have := Indist.map_proj (headed (pad := ev) sec) (f := fun y : V l × (V n → F2) => (fun a => (Fin.append y.1 a : V (l + n)), y.2))
    (.prodMk (app.comp (by fun_prop)) (by fun_prop))
  rw [law_map, unif_map] at this
  convert this using 1
  · rw [← law_equiv (Equiv.prodComm (V l) Ω)]
    refine law_congr fun p => Prod.ext rfl (funext fun a => ?_)
    simp [← add_assoc, LinearBits.add_self]
  · have e : (law fun p : (Ω × V l) × (V n → F2) => (p.1.2 + dk p.1.1, p.2)) = unif _ :=
      law_pair_unif (X := fun p : Ω × V l => p.2 + dk p.1) (Y := fun _ (u : V n → F2) => u)
        (law_prod_const fun ω => law_add_right (dk ω)) fun _ => law_id
    exact law_comp e fun y => (fun a => (Fin.append y.1 a : V (l + n)), y.2)
end

def Code (l n S : ℕ) : Prop := ∃ (Ω : Type) (_ : _root_.Finite Ω) (_ : Nonempty Ω) (dk : Ω → V l)
  (ev : V l → V n → F2), HasProg (fun p : V l × V n => ev p.1 p.2) l ∧
    HasCirc (fun p : V l × V n => ev p.1 p.2) l ∧ Pseudorandom S (1 / S) fun ω => ev (dk ω)

theorem hintsHard_of_codes (P : PartsH) {γ σ : ℝ} (codes : CodesAt 2) (sums : SumsHard σ) (one : 1 < γ) (hσ : 0 < σ)
    (lt : γ < 2 * σ) : HintsHard γ := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨C, sum⟩ := theoremSumH P 3
  obtain ⟨c, c2, codes⟩ := codes
  obtain ⟨ds, ⟨k, hk⟩, hard⟩ := sums
  obtain ⟨b, b₁, b₂⟩ := exists_between (show γ / σ < 2 by rwa [div_lt_iff₀ hσ])
  have bpos : 0 < b := (div_pos (by linarith) hσ).trans b₁
  let v (L : ℕ) : ℕ := ⌊(L : ℝ) ^ b⌋₊
  have vup : UpExp v b := upExp_floor_rpow bpos.le
  have vlow : LowExp v b := lowExp_floor_rpow bpos.le
  have zup := upExp_floor_rpow (show 0 ≤ γ by linarith)
  have zlow := lowExp_floor_rpow (show 0 ≤ γ by linarith)
  have hd := vup.polylog_log2.pow k
  have sqlow : LowExp (fun L : ℕ => L ^ 2) 2 := by simpa using LowExp.id.pow 2
  obtain ⟨m, m2, two⟩ : ∃ m : ℕ, 2 ≤ m ∧ γ < m := let ⟨m, hm⟩ := exists_nat_gt γ; ⟨m + 2, by omega, by push_cast; linarith⟩
  have mlow : LowExp (fun L : ℕ => L ^ m) m := by simpa using LowExp.id.pow m
  have ta := mlow.tendsto (by linarith)
  have lin : UpExp (fun L : ℕ => 3 * L + 5) 1 := (UpExp.id.const_mul 3).add_const zero_le_one 5
  have lg := UpExp.id.polylog_log2
  have e₁ : ∀ᶠ L : ℕ in atTop, (C + 1) * ⌊(L : ℝ) ^ γ⌋₊ ≤ L ^ m := (zup.const_mul _).eventually_le mlow two
  have e₂ : ∀ᶠ L : ℕ in atTop, (L.log2 + 1) * (m * c * 4) ≤ L :=
    ((lg.add (.const 1)).mul (.const _)).upExp.eventually_le LowExp.id one_pos
  have e₃ : ∀ᶠ L : ℕ in atTop, (C + 3) * ⌊(L : ℝ) ^ γ⌋₊ ≤ ⌊(v L : ℝ) ^ σ⌋₊ :=
    (zup.const_mul _).eventually_le ((lowExp_floor_rpow hσ.le).comp vlow hσ bpos) (by rwa [← div_lt_iff₀' hσ])
  have e₄ : ∀ᶠ L : ℕ in atTop, C * v L * ((L.log2 + 1) * (m * c) * ((L.log2 + 1) * (m * c * 11)) * (3 * L + 5).log2 +
      ((v L).log2 ^ k) ^ 2) ≤ L ^ 2 :=
    ((vup.const_mul C).mul ((((((lg.add (.const 1)).mul (.const _)).mul ((lg.add (.const 1)).mul (.const _))).mul
      lin.polylog_log2).add (hd.pow 2)).upExp)).eventually_le sqlow (by linarith)
  have e₅ : ∀ᶠ L : ℕ in atTop, (v L).log2 ^ k * C ≤ L := (hd.mul (.const C)).upExp.eventually_le LowExp.id one_pos
  have e₆ : ∀ᶠ L : ℕ in atTop, 3 * L + 5 ≤ ⌊(L : ℝ) ^ γ⌋₊ := lin.eventually_le zlow one
  filter_upwards [sum, eventually_ge_atTop 2, tendsto_log2.eventually (e₁.and (e₂.and (e₃.and (e₄.and (e₅.and (e₆.and
    ((ta.eventually codes).and ((eventually_ge_atTop 5).and ((vlow.tendsto bpos).eventually (hk.and hard))))))))))]
    with n sum hn ⟨e₁, e₂, e₃, e₄, e₅, e₆, cds, five, hk, hard⟩ solved
  have up : (n ^ 3).log2 ≤ 3 * n.log2 + 3 := by
    have := log2_le_of_le_pow (le_refl (n ^ 3))
    omega
  have low : n.log2 ≤ (n ^ 3).log2 := log2_mono (Nat.le_self_pow three_ne_zero n)
  have self : 2 ^ n.log2 ≤ n ^ 3 := (Nat.log2_self_le (by omega)).trans (Nat.le_self_pow three_ne_zero n)
  replace cds : Code ((n.log2 ^ m) ^ c) (n.log2 ^ m) (level 2 (n.log2 ^ m)) := cds
  unfold level at solved cds
  generalize n.log2 = L at *
  generalize ⌊(L : ℝ) ^ γ⌋₊ = z at *
  have LA (i : ℕ) : L ^ i ≤ 2 ^ ((L.log2 + 1) * i) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_log2_self (n := L)).le _
  have A25 : 25 ≤ L ^ m := (Nat.pow_le_pow_left five 2).trans (Nat.pow_le_pow_right (by omega) m2)
  have AL : L ≤ L ^ m := Nat.le_self_pow (by omega) L
  have lsz : (L ^ m) ^ c ≤ 2 ^ ((L.log2 + 1) * (m * c)) := pow_mul L m c ▸ LA _
  have l4 : ((L ^ m) ^ c) ^ 4 ≤ 2 ^ L ^ m := by
    refine (Nat.pow_le_pow_left lsz 4).trans ?_
    rw [← pow_mul, mul_assoc]
    exact pow (e₂.trans AL)
  have lE : (L ^ m) ^ c * ((L ^ m) ^ c) ^ 10 ≤ 2 ^ ((L.log2 + 1) * (m * c * 11)) := by
    rw [← pow_succ', ← mul_assoc, pow_mul]; exact Nat.pow_le_pow_left lsz 11
  have e₄' := e₄.trans (Nat.pow_le_pow_left low 2)
  clear e₄
  generalize L ^ m = A at *
  have Al : A ^ 2 ≤ A ^ c := Nat.pow_le_pow_right (by omega) c2
  have Al' : 2 * A ≤ A ^ c := le_trans (by nlinarith only [A25]) Al
  generalize A ^ c = l at *
  obtain ⟨Ω, _, _, dk, ev, prog, circ, sec⟩ := cds
  have fl : A ≤ ⌊(A : ℝ) ^ (2 : ℝ)⌋₊ := by
    rw [Real.rpow_two, ← Nat.cast_pow, Nat.floor_natCast]; exact Nat.le_self_pow two_ne_zero A
  have sZ : n ^ 3 ≤ 2 ^ z := le_two_pow_of_log2_lt (by omega)
  have ZA : (2 ^ z) ^ C ≤ 2 ^ A := by rw [← pow_mul]; exact pow (by nlinarith only [e₁])
  have lev : (2 ^ z) ^ C ≤ 2 ^ ⌊(A : ℝ) ^ (2 : ℝ)⌋₊ := ZA.trans (pow fl)
  have err : (1 : ℝ) / ((2 ^ ⌊(A : ℝ) ^ (2 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 1 / (((2 ^ z) ^ C : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 (by positivity)) (Nat.cast_le.2 lev)
  have sec' := sec.mono lev err
  have lA : l ≤ 2 ^ A := (Nat.le_self_pow four_ne_zero l).trans l4
  have keys : l * (2 ^ z) ^ C ≤ 2 ^ l := (Nat.mul_le_mul lA ZA).trans (by rw [← pow_add]; exact pow (by omega))
  have small : (l : ℝ) / 2 ^ l ≤ 1 / (((2 ^ z) ^ C : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (by positivity)), one_mul]
    exact_mod_cast keys
  have l10 : l ≤ l ^ 10 := Nat.le_self_pow (by omega) l
  have prog' : HasProg (fun p : (F2 × V (l + A)) × Key l => p.1.1 + ev (p.2 + left p.1.2) (right p.1.2)) _ :=
    (IsAffine.hasProg (by fun_prop)).add (prog.comp_affine (f := fun p : (F2 × V (l + A)) × Key l =>
      (p.2 + left p.1.2, right p.1.2)) (by unfold left right; fun_prop))
  have enc := prog'.hasEnc.mono (E' := l ^ 10) (by
    refine le_trans (Nat.pow_le_pow_left (show _ ≤ l ^ 2 by nlinarith only [A25, Al']) 5) ?_
    rw [← pow_mul])
  have easy := sum (n ^ 3) (2 ^ z) l (l ^ 10) (v L) (2 ^ ds (v L)) (l + A) le_rfl le_rfl sZ (by omega) _
    (secH_of sec' (circ.mono l10) ZA small (by omega) (by omega))
    ((helped_of sec').of_card_le (A' := Fin (l ^ 4)) (by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun, ZMod.card] using l4)) (by omega) enc
    ((Nat.le_mul_of_pos_left _ (by omega)).trans keys)
    (by
      rw [Nat.log2_two_pow]
      refine le_trans ?_ e₄'
      · have h₁ : (2 + (n ^ 3).log2 / l.log2 ^ 2).log2 ≤ (3 * L + 5).log2 :=
          log2_mono (by have := Nat.div_le_self (n ^ 3).log2 (l.log2 ^ 2); omega)
        have h₂ := log2_mono lsz
        have h₃ := log2_mono lE
        rw [Nat.log2_two_pow] at h₂ h₃
        gcongr) solved
  refine hard (sumsEasy_mono easy le_rfl (fun T hT => ?_) ?_)
  · refine (Nat.pow_le_pow_left (hT.trans (pow hk)) C).trans (le_trans ?_ self)
    rw [← pow_mul]
    exact pow e₅
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sZ C)).trans ?_
    rw [← pow_add, ← pow_mul]
    exact pow (by linarith only [e₃])

end Pke.WeakPrfs
