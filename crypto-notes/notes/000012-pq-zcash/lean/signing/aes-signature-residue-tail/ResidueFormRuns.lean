import ResidueFormHiding
import ShownKeyTail
import ShownKeyForms
/-! Second form: the run exists for causal coins, and the places are good. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
section causal
variable {S L P ι X Y Rw Ks α G Λ Q : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Rw] [DecidableEq Rw] [Fintype Ks] [DecidableEq Ks]
  [Fintype α] [Fintype Λ] [AddCommGroup Λ] [Fintype Q] [AddCommGroup Q] {a m q l : ℕ} {pb : PubR S L P ι X Y Rw Ks α a m q}
structure AgR (t : ℕ) (v v' : pb.SentR l Q Λ) : Prop where
  R : 0 < t → v.2.2.2 = v'.2.2.2
  mq : 1 < t → v.1.1.1.1 = v'.1.1.1.1
  mz : ∀ i : Fin m, 2 + i < t → v.1.1.1.2 i = v'.1.1.1.2 i
  c : 2 + m < t → v.2.2.1.1 = v'.2.2.1.1
  ε : 3 + m < t → v.1.1.2 = v'.1.1.2
  o1 : ∀ i : Fin (pb.n1 + 1), 3 + m + i < t → v.1.2.1 i = v'.1.2.1 i
  o2 : ∀ i : Fin pb.n2, 4 + m + pb.n1 + i < t → v.1.2.2 i = v'.1.2.2 i
  W : 4 + m + pb.n1 + pb.n2 < t → v.2.2.1.2 = v'.2.2.1.2
  op : 5 + m + pb.n1 + pb.n2 < t → v.2.1 = v'.2.1
structure CgR {n1 n2 : ℕ} (t : ℕ) (k k' : CoinsR L P X G a m n1 n2 l) : Prop where
  g : k.g = k'.g
  τ : 1 ≤ t → k.τ = k'.τ
  r : 2 ≤ t → k.r = k'.r
  c : ∀ i : Fin m, 3 + i ≤ t → k.c i = k'.c i
  χ : 3 + m ≤ t → k.χ = k'.χ
  δ1 : ∀ i : Fin (n1 + 1), 4 + m + i ≤ t → k.δ1 i = k'.δ1 i
  θ : 4 + m + n1 ≤ t → k.θ = k'.θ
  δ2 : ∀ i : Fin n2, 5 + m + n1 + i ≤ t → k.δ2 i = k'.δ2 i
  J : 5 + m + n1 + n2 ≤ t → k.J = k'.J
open PubR in
theorem PubR.LayR.run_unique (z : pb.LayR l Q) (hR : G → (Rw ⊕ Ks → S[X]) → Λ)
    (coins : pb.SentR l Q Λ → CoinsR L P X G a m pb.n1 pb.n2 l) (hc : ∀ t v v', AgR t v v' → CgR t (coins v) (coins v')) (T) :
    ∃! v, z.sent (coins v) hR T = v := by
  have causal : ∀ t k k', CgR t k k' → AgR (t + 1) (z.sent k hR T) (z.sent k' hR T) := by
    rintro t k k' ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩
    have hc : 2 + m ≤ t → k.c = k'.c := fun _ => funext fun j => h3 j (by omega)
    have hfd : 2 + m ≤ t → pb.fd k = pb.fd k' := fun a => by funext A; rw [fd, fd, hc a, h2 (by omega)]
    have hG : 3 + m ≤ t → pb.Gf k = pb.Gf k' := fun a => by funext A; rw [Gf, Gf, hfd (by omega), h4 a, h1 (by omega)]
    have hε : 3 + m ≤ t → pb.eps k = pb.eps k' := fun a => by funext v A; rw [eps, eps, hG a]
    have hf0 : 3 + m ≤ t → pb.f0 k = pb.f0 k' := fun a => by
      funext ε; rw [f0, f0, pw, pw, hfd (by omega), h4 a, h1 (by omega), hc (by omega), h2 (by omega)]
    have hf1 : 4 + m + pb.n1 ≤ t → pb.f1 k = pb.f1 k' := fun a => by
      funext ε; rw [f1, f1, hf0 (by omega), hG (by omega), h6 a, show k.δ1 = k'.δ1 from funext fun j => h5 j (by omega)]
    refine ⟨fun _ => ?_, fun _ => ?_, fun i _ => ?_, fun _ => ?_, fun _ => ?_, fun i _ => ?_, fun i _ => ?_,
      fun _ => ?_, fun _ => ?_⟩ <;> simp only [LayR.sent, msgs]
    · rw [h0]
    · simp only [q0, h1 (by omega)]
    · rw [z0, z0, h1 (by omega), h2 (by omega),
        zcM_pre _ _ _ k.c k'.c _ _ _ i fun j hj => h3 j (by have := Fin.lt_def.1 hj; omega)]
    · rw [c0, c0, hfd (by omega)]
    · rw [hε (by omega)]
    · rw [hε (by omega), hf0 (by omega)]
      exact dM_pre _ _ _ _ _ _ _ i fun j hj => h5 j (by have := Fin.lt_def.1 hj; omega)
    · rw [hε (by omega), hf1 (by omega)]
      exact dM_pre _ _ _ _ _ _ _ i fun j hj => h7 j (by have := Fin.lt_def.1 hj; omega)
    · simp only [LayR.W, wt, hε (by omega), hf1 (by omega), show k.δ2 = k'.δ2 from funext fun j => h7 j (by omega)]
    · rw [h9 (by omega)]
  have eq : ∀ {v v' : pb.SentR l Q Λ}, AgR (6 + m + pb.n1 + pb.n2) v v' → v = v' := fun h =>
    Prod.ext (Prod.ext (Prod.ext (Prod.ext (h.mq (by omega)) (funext fun i => h.mz i (by omega))) (h.ε (by omega)))
      (Prod.ext (funext fun i => h.o1 i (by omega)) (funext fun i => h.o2 i (by omega))))
      (Prod.ext (h.op (by omega)) (Prod.ext (Prod.ext (h.c (by omega)) (h.W (by omega))) (h.R (by omega))))
  let F := fun v => z.sent (coins v) hR T
  have A : ∀ t v v', AgR t (F^[t] v) (F^[t] v') := fun t => by
    induction t with
    | zero => intro v v'; constructor <;> intros <;> omega
    | succ t ih =>
      intro v v'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact causal t _ _ (hc t _ _ (ih v v'))
  refine ⟨F^[6 + m + pb.n1 + pb.n2] (T.1.1.1.2, 0, 0, 0), ?_, fun v hv => ?_⟩
  · show F _ = _
    rw [← Function.iterate_succ_apply' F, Function.iterate_succ_apply]
    exact eq (A _ _ _)
  · rw [← Function.iterate_fixed (f := F) hv (6 + m + pb.n1 + pb.n2)]
    exact eq (A _ _ _)
end causal

theorem sigma_ex : ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : Algebra S LL), Fintype.card S = 2 ^ 16 := by
  let _ : Algebra (ZMod 2) LL := ZMod.algebra LL 2
  have r : Module.finrank (ZMod 2) LL = 128 := Nat.pow_right_injective (le_refl 2) (by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := LL); rw [card_L, ZMod.card] at this; exact this.symm)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 16) (L := LL)
    (by rw [GaloisField.finrank 2 (by norm_num), r]; norm_num)
  let i : Fintype (GaloisField 2 16) := Fintype.ofFinite _
  exact ⟨GaloisField 2 16, inferInstance, i, f.toRingHom.toAlgebra, by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 16 (by norm_num)]⟩

noncomputable def xi (a : ℕ) : LL := AdjoinRoot.root fL + algebraMap K LL (om be 12 (2 * a))
lemma om16 (p) : ∀ k ≤ 12, om be k p ^ 2 ^ 16 = om be k p
  | 0, _ => by simp [om]
  | k + 1, h => by
    rw [om, add_pow_char_pow, om16 p k (by omega)]
    split_ifs
    · have e : ∀ i < 12, sw 16 (beN i) = beN i := by decide +kernel
      have := io_sw θ hθ 16 (beN k)
      rw [e k (by omega)] at this; exact congrArg _ this.symm
    · simp
/-- The places of the byte format have degree 8 over the symbols and are not conjugate. -/
theorem xi_ok {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) (a) (ha : a < 2048) :
    (minpoly S (xi a)).natDegree = 8 ∧ ∀ b < 2048, minpoly S (xi a) = minpoly S (xi b) → a = b := by
  refine ⟨(places hS _).1, fun b hb h => ?_⟩
  have inj := om_inj be 11 be_chain.1 be_chain.2 12 le_rfl
  rcases (places hS _).2 _ (by rw [add_pow_char_pow, om16 _ _ le_rfl, om16 _ _ le_rfl]) h with e | e
  · have := inj _ (by omega) _ (by omega) e; omega
  · have o := om_low be (2 * a + 1) (2 * a) (by omega) 11
    simp only [Nat.testBit_zero, be_chain.1, show (2 * a + 1) % 2 = 1 by omega, show ¬ (2 * a) % 2 = 1 by omega, decide_true,
      decide_false, if_true, Bool.false_eq_true, if_false, sub_zero] at o
    have := inj (2 * b) (by omega) (2 * a + 1) (by omega) (by rw [e]; linear_combination -o); omega

def padR (f : FrontR LL 2 5 3 2 4) : Fin 24 → LL :=
  ![f.1.2 ![false, false], f.1.2 ![true, false], f.1.2 ![false, true], f.1.2 ![true, true], f.2.1 0, f.2.1 1, f.2.1 2, f.2.2 0,
    f.2.2 1, f.2.2 2, f.2.2 3, f.1.1.1 0, f.1.1.1 1, f.1.1.1 2, (f.1.1.2 0).1, (f.1.1.2 0).2, (f.1.1.2 1).1, (f.1.1.2 1).2,
    (f.1.1.2 2).1, (f.1.1.2 2).2, (f.1.1.2 3).1, (f.1.1.2 3).2, (f.1.1.2 4).1, (f.1.1.2 4).2]
lemma sec_ex {S V W : Type} [Field S] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] (Φ : V →ₗ[S] W)
    (h : Function.Surjective Φ) : ∃ pj : V →+ LinearMap.ker Φ, Function.Bijective fun v => (Φ v, pj v) := by
  obtain ⟨s, hs⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h)
  have hs : ∀ w, Φ (s w) = w := LinearMap.congr_fun hs
  refine ⟨((LinearMap.id - s.comp Φ).codRestrict _ fun v => by simp [hs]).toAddMonoidHom, fun v v' e => ?_, fun ⟨w, k⟩ =>
    ⟨k + s w, Prod.ext (by simp [hs]) (Subtype.ext (by simp [hs]))⟩⟩
  have a : Φ v = Φ v' := congrArg Prod.fst e
  simpa [a] using congrArg (·.2.1) e

/-- The cut exists for any fixed polynomials of degrees 0, e + 1, 2(e + 1), .. (the second map of the byte format). -/
lemma splitX {S : Type} [Field S] (e : ℕ) (xs : ℕ → S[X]) (hx : ∀ i, (xs i).degree = ((e + 1) * i : ℕ)) : ∀ (j : ℕ) (g : S[X]),
    g.degree < (j * (e + 1) : ℕ) → ∃ a : ℕ → S[X], (∀ i, (a i).natDegree ≤ e) ∧ g = ∑ i ∈ range j, xs i * a i
  | 0, g, h => ⟨0, by simp, by simpa using h⟩
  | j + 1, g, h => by
    have n : xs j ≠ 0 := fun z => WithBot.bot_ne_coe ((z ▸ degree_zero.symm : ⊥ = (xs j).degree).trans (hx j))
    obtain ⟨a, h1, h2⟩ := splitX e xs hx j (g % xs j) ((degree_mod_lt g n).trans_eq (by rw [hx, mul_comm]))
    refine ⟨Function.update a j (g / xs j), fun i => ?_, ?_⟩
    · by_cases c : i = j
      · subst c
        rw [Function.update_self]
        by_cases z : g / xs i = 0
        · simp [z]
        have d := degree_add_div n (not_lt.1 fun q => z ((Polynomial.div_eq_zero_iff n).2 q))
        rw [← d, hx, degree_eq_natDegree z] at h
        have : (e + 1) * i + (g / xs i).natDegree < (i + 1) * (e + 1) := by exact_mod_cast h
        nlinarith
      · rw [Function.update_of_ne c]; exact h1 i
    · rw [sum_range_succ, Function.update_self, sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_range.1 hi).ne], ← h2,
        add_comm, EuclideanDomain.div_add_mod]

end AesProofSig
#print axioms AesProofSig.PubR.LayR.run_unique
#print axioms AesProofSig.sigma_ex
#print axioms AesProofSig.xi_ok
