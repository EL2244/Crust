import Verifier
import ConcreteFields
/-! Knowledge soundness of V and V' in the random-oracle model, and extraction of a preimage. -/
open Finset BigOperators Sum
namespace AesLineSignature
open Line Line.Par OracleChains
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
variable {E Wd : Type} [Field E] [Field Wd] [Algebra B E] [CharP E 2] [CharP Wd 2] [Fintype E] [Fintype Wd]
  [DecidableEq Wd]
abbrev Log (Wd : Type) := List (Point Wd × Out Wd)
def read (D : Log Wd) : List (Pt Wd × Out Wd) := D.map (Prod.map dec id)
lemma lw_eta (b : Lbl Wd) : ((lw b 0, lw b 1), lw b 2) = b := rfl

namespace Env
variable (η : Env E Wd) (kap : Out Wd → Fin 10 → E) (D0 D : Log Wd) (h : Point Wd → Out Wd)
  (ak : Out Wd) (m : Fin 4 → Wd) (σ : Sig Wd)

lemma root_l1 (e : Fin 15) (a) (q : a.2.1 = e) : (η.wire kap).root (Wire.ds (l1 h ak m σ)) a =
    rootOf h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e) := by
  have w : ∀ i < 3, wd (Wire.ds (l1 h ak m σ)) (4 + i + 3 * e) =
      lw (rootOf h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e)) i := fun i hi => by
    have a : (4 + i + 3 * e - 4) / 3 = e := by omega
    have b : (4 + i + 3 * e - 4) % 3 = i := by omega
    refine (wd_chain h 1 _ _ _ (n := 7) (by omega)).trans ?_
    rw [w1, if_neg (by omega), dif_pos (by omega)]
    simp only [a, b]
  subst q
  exact Prod.ext (Prod.ext (w 0 (by omega)) (w 1 (by omega))) (w 2 (by omega))
lemma run_logged (z) (hp : ∀ p ∈ paths h σ, (p, h p) ∈ D ++ D0) (hc : ∀ p ∈ η.chains h ak m σ z, (p, h p) ∈ D)
    (r : η.Run h ak m σ z) :
    let ω := η.wire kap
    let l1 := l1 h ak m σ; let l2 := l2 h ak m σ; let l3 := η.l3 h ak m σ z
    Ch (read D) ak (l3 ++ (l2 ++ l1)) ∧ ω.z2 (top ak l2) ∧ ω.z3 (top ak l3) ∧ ω.x (top ak l3) = σ.x ∧
    (∀ e, (tree192 Wd).Op (sel (ω.salt (Wire.ds l1)) (read D ++ read D0)) ∅ (e, σ.x e) 10 (ω.root (Wire.ds l1))
      (blocks h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e) 10)) ∧
    (∀ e, η.S.G' (ω.γ (ω.c2 (top ak l2))) (η.S.G (ω.g (top ak l1)) (η.conts σ e) + σ.x e • ω.R (Wire.ds l2)) =
      ω.P (Wire.ds l3) e) ∧
    z = ∑ j ∈ η.S.J, ω.A (Wire.ds l3) j * η.Δ σ ^ (16 - j) := by
  intro ω l1 l2 l3
  simp only [chains, List.mem_append, or_imp, forall_and] at hc
  have c1 : Ch (read D) ak (l1 ++ []) := Ch_chain h 1 σ.f _ .nil 7 (by rw [List.length_nil]; decide) hc.1.1
  rw [List.append_nil] at c1
  have c2 : Ch (read D) ak (l2 ++ l1) := Ch_chain h 2 0 _ c1 1 (by rw [show l1.length = 7 from rfl]; decide) hc.1.2
  have c3 : Ch (read D) ak (l3 ++ (l2 ++ l1)) :=
    Ch_chain h 3 0 _ c2 7 (by rw [show (l2 ++ l1).length = 8 from rfl]; decide) hc.2
  have x : η.raw (top ak l3).1 = (σ.x, 0) := r.2.1
  have w3 : ∀ k < 56, wd (Wire.ds l3) k = η.w3 h ak m σ z k := fun k hk => wd_chain h 3 0 _ _ (n := 7) hk
  refine ⟨c3, r.1, ⟨⟨congrArg Prod.snd x, r.2.2.1⟩, (congrArg Prod.fst x).trans_ne r.2.2.2⟩, congrArg Prod.fst x,
    fun e => ?_, fun e => ?_, ?_⟩
  · rw [show ω.salt (Wire.ds l1) = σ.f from rfl, read, read, ← List.map_append]
    exact Op_path h _ _ _ _ _ _ (fun p q => hp p (List.mem_flatMap.2 ⟨e, List.mem_finRange e, q⟩)) 9 (by omega) _
      (η.root_l1 kap h ak m σ e _ rfl).symm
  · have p : ∀ i < 3, wd (Wire.ds l3) (3 * e + i) = lw (η.P h ak m σ e) i := fun i hi => by
      have a : (3 * e + i) / 3 = e := by omega
      have b : (3 * e + i) % 3 = i := by omega
      rw [w3 _ (by omega), Env.w3, dif_pos (by omega)]
      simp only [a, b]
    have : ω.R (Wire.ds l2) = (η.pair (pad σ.R) 0, η.pair (pad σ.R) 2) := rfl
    rw [this]
    refine (congrArg (fun t => η.G' _ (t + _)) (η.Gw_eq _ _).symm).trans ?_
    exact (lw_eta (η.P h ak m σ e)).symm.trans (by rw [← p 0, ← p 1, ← p 2] <;> first | rfl | omega)
  · have a : ∀ i < 4, η.el (Wire.ds l3) (45 + 2 * i) = η.pair (pad σ.A) (2 * i) := fun i hi => by
      rw [el, w3 _ (by omega), w3 _ (by omega), Env.w3, Env.w3, dif_neg (by omega), dif_neg (by omega),
        if_pos (by omega), if_pos (by omega), pair]
      congr 3 <;> omega
    have b : η.el (Wire.ds l3) (45 + 2 * 4) = η.A4 σ z := by
      rw [el, w3 _ (by omega), w3 _ (by omega)]; simp [Env.w3]
    show z = ∑ j ∈ ({1, 2, 4, 8, 16} : Finset ℕ), η.el (Wire.ds l3) (45 + 2 * j.log2) * _
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      show Nat.log2 1 = 0 from rfl, show Nat.log2 2 = 1 from rfl, show Nat.log2 4 = 2 from rfl,
      show Nat.log2 8 = 3 from rfl, show Nat.log2 16 = 4 from rfl, a 0, a 1, a 2, a 3, b, A4, Fin.sum_univ_four]
    any_goals omega
    have two : (2 : E) = 0 := CharTwo.two_eq_zero
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl]
    linear_combination (exp := 1) -(η.pair (pad σ.A) 0 * η.Δ σ ^ 15 + η.pair (pad σ.A) 2 * η.Δ σ ^ 14 +
      η.pair (pad σ.A) 4 * η.Δ σ ^ 12 + η.pair (pad σ.A) 6 * η.Δ σ ^ 8) * two

/-- the verifier, answered by h, accepts (ak, m, σ); its chain calls are in D and its tree calls in D or D0 -/
def Logged : Prop := (∀ p ∈ paths h σ, (p, h p) ∈ D ++ D0) ∧
  ((η.V h (kap ak) ak m σ ∧ ∀ p ∈ η.chains h ak m σ (η.Zv h (kap ak) ak m σ), (p, h p) ∈ D) ∨
    ∃ a, η.V' h (kap ak) ak m σ a ∧ ∀ p ∈ η.chains' h (kap ak) ak m σ a, (p, h p) ∈ D)

theorem logged_accept (q : η.Logged kap D0 D h ak m σ) :
    (η.wire kap).Accept (read D0) (read D) ak (l1 h ak m σ) := by
  have e := fun e => η.asm_blocks h σ.f e (σ.x e) (σ.v e) (σ.salt e) (σ.sib e)
  obtain ⟨hp, ⟨v, hc⟩ | ⟨a, v, hc⟩⟩ := q
  · obtain ⟨c, z2, z3, x, o, p, z⟩ := η.run_logged kap D0 D h ak m σ _ hp hc v
    refine ⟨_, _, [], rfl, rfl, rfl, c, z2, z3, σ.x, _, fun e => ⟨(congrFun x e).symm, o e⟩, .inl ?_⟩
    rw [x, show (fun e => (η.wire kap).asm _) = η.conts σ from funext e]
    exact ⟨p, z⟩
  · simp only [chains', List.mem_append (s := _ ++ _), List.mem_append (s := η.chains ..), or_imp, forall_and] at hc
    obtain ⟨c, z2, z3, x, o, p, z⟩ := η.run_logged kap D0 D h ak m σ _ hp hc.1.1 v.1
    have c4 := Ch_chain h 4 a.n4 _ c 1 (by simp only [List.length_append, l1, l2, l3, chain_len]; decide) hc.1.2
    have c5 := Ch_chain h 5 0 _ c4 5 (by simp only [List.length_append, l1, l2, l3, chain_len]; decide) hc.2
    refine ⟨_, _, η.l5 h (kap ak) ak m σ a ++ η.l4 h (kap ak) ak m σ a, rfl, rfl, rfl,
      by rw [List.append_assoc]; exact c5, z2, z3, σ.x, _, fun e => ⟨(congrFun x e).symm, o e⟩, .inr ⟨by
        simp [l4, chain], ?_⟩⟩
    rw [show (fun e => (η.wire kap).asm _) = η.conts σ from funext e]
    refine ⟨fun e' => by rw [x, show (η.wire kap).asm _ = η.conts σ e' from e e']; exact p e',
      _, _, rfl, v.2.1, .inr ⟨rfl, v.2.2.1, a.o', ?_⟩⟩
    have x' : (η.raw (top ak (η.l3 h ak m σ (η.Zh h (kap ak) ak m σ a))).1).1 = σ.x := x
    have o : (fun i : Fin 4 => η.el ((η.l4 h (kap ak) ak m σ a).map (·.1)) (2 * i)) =
        fun i : Fin 4 => η.pair (pad a.o) (2 * i) := funext fun i => by
      rw [el, l4, wd_chain _ _ _ _ _ (by omega), wd_chain _ _ _ _ _ (by omega), pair]
    have y : ∀ ψ χ o' o, Hc ψ χ o' o (fun k => η.el ((η.l5 h (kap ak) ak m σ a).map (·.1)) (2 * (k - 1))) =
        Hc ψ χ o' o fun k => η.pair (pad a.y) (2 * (k - 1)) := fun ψ χ o' o => by
      have : ∀ k < 19, η.el ((η.l5 h (kap ak) ak m σ a).map (·.1)) (2 * (k - 1)) = η.pair (pad a.y) (2 * (k - 1)) :=
        fun k hk => by rw [el, l5, wd_chain _ _ _ _ _ (by omega), wd_chain _ _ _ _ _ (by omega), pair]
      refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun k hk => ?_
      beta_reduce
      rw [this k (mem_range.1 hk), sum_congr rfl fun (r : Fin 9) _ => by rw [this _ (by omega)]]
    rw [x', y]
    exact ⟨(congrArg _ o).trans z, (congrArg (fun o => (Hc _ _ _ o _).eval _) o).trans v.2.2.2⟩

/-- an accepted run whose commitment gives no preimage -/
def Forged : Prop := ∃ h ak m σ, η.Logged kap D0 D h ak m σ ∧ ¬ (η.wire kap).Ext (read D0) (read D) ak (l1 h ak m σ)

/-- **Knowledge soundness over a set D0 of earlier tree entries**, the form that Theorem 13 uses -/
theorem sound_log (A : Log Wd → Point Wd) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    𝔼 H : Point Wd → Out Wd, χ ((tree192 Wd).Spread (read (run A H Q [] ++ D0)) ∧ η.Forged kap D0 (run A H Q [])) ≤
      Q / 2 ^ 128 + Q.choose 2 / 2 ^ 256 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 :=
  (expect_le_expect fun H _ => χ_mono fun ⟨s, h, ak, m, σ, q, n⟩ =>
    ⟨by rwa [read, List.map_append] at s, ak, _, η.logged_accept kap D0 _ h ak m σ q, n⟩).trans
    (η.sound_over kap (read D0) dec dec_inj A Q hQ)

/-- the key data of (rk, y) -/
def keyData (rk : ℕ → St) (y : St) (r : Fin 10) : E := pk η.be fun p => lin Nc (kOf rk y r p)
section extract
variable (D0 D : List (Pt Wd × Out Wd)) (l : List (Dat Wd × Out Wd)) (rk : ℕ → St)
/-- what the extractor tries: for each slope of the list under the commitment l, the plaintext that its s^1 gives -/
def cands : Set St := {ξ | ∃ U, Slope ((η.wire kap).pts ((tree192 Wd).Lam (sel ((η.wire kap).salt (Wire.ds l)) (D ++ D0)) ∅
  ((η.wire kap).root (Wire.ds l)))) U ∧ ξ = unround rk fun p => U.1.1 (false, 1, p)}
variable {D0 D}
/-- without Triple there are at most 2^39 candidates -/
theorem cands_card (s : (tree192 Wd).Spread (D ++ D0)) : (η.cands kap D0 D l rk).ncard ≤ 2 ^ 39 := by
  classical
  obtain ⟨Λ, e, c⟩ := (η.wire kap).small (c := (0, 0)) fun P n => Tr.Lam_le (s ((η.wire kap).salt (Wire.ds l)))
    Proto.empty_cls ((η.wire kap).root (Wire.ds l))
  have p : Wire.PP (tree192 Wd) (0, 0) ≤ 2 ^ 39 := by
    have kk : ∀ i j, (tree192 Wd).kk i j = 2 ^ (j - i) := fun i j => by simp [Tr.kk, tree192, tr]
    simp only [Wire.PP, kk, Nat.choose_two_right, Fintype.card_fin, show (tree192 Wd).h - 0 = 10 from rfl]
    norm_num
  have := half (pairs Λ) (fun a => unround rk fun p =>
    ((a.1.2.1 + a.2.2.1)⁻¹ • (a.1.2.2 + a.2.2.2)).1.1 (false, 1, p)) fun a ha => by
      rw [mem_pairs] at ha
      exact ⟨mem_pairs.2 ⟨ha.1.symm, ha.2.1.symm, ha.2.2.symm⟩, ha.2.2, by
        simp only [Prod.fst_swap, Prod.snd_swap, add_comm]⟩
  refine (Set.ncard_le_ncard ?_ (Finset.finite_toSet _)).trans
    ((Set.ncard_coe_finset _).trans_le (Nat.le_of_mul_le_mul_left (this.trans (c.trans (by omega))) two_pos))
  rintro _ ⟨_, ⟨t, x, v, x', v', a, b, n, rfl⟩, rfl⟩
  rw [e] at a b
  exact mem_image.2 ⟨((t, x, v), (t, x', v')), mem_pairs.2 ⟨⟨a, b⟩, rfl, by simp [n]⟩, rfl⟩
/-- **Extraction**: under the key data of (rk, y), Ext puts a preimage of y among the candidates -/
theorem ext_preimage {ak} (y) (hk : kap ak = η.keyData rk y) (x : (η.wire kap).Ext D0 D ak l) :
    ∃ ξ ∈ η.cands kap D0 D l rk, aes rk ξ + ξ = y := by
  obtain ⟨U, s, U', v, e⟩ := x
  rw [show (η.wire kap).rel ak _ = rel _ _ _ _ (kap ak) from rfl, hk] at v
  obtain ⟨ξ, a, b⟩ := (valid_aes _ _ _ _ rk y _).1 v
  refine ⟨ξ, ⟨U, s, (unround_sin rk ξ).symm.trans (congrArg _ (funext fun p => ?_))⟩, a⟩
  exact (b 1 p).1.symm.trans (congrFun e (false, 1, p))
end extract

variable (key : Out Wd → St × St)
/-- the key data of a table that gives each ak its AES key pid and its image -/
def table (ak : Out Wd) : Fin 10 → E := η.keyData (ks (key ak).1) (key ak).2
/-- an accepted run after which the extractor has more than 2^39 candidates, or no preimage among them -/
def Missed : Prop := ∃ h ak m σ, η.Logged (η.table key) [] D h ak m σ ∧
  let C := η.cands (η.table key) [] (read D) (l1 h ak m σ) (ks (key ak).1)
  ¬ (C.ncard ≤ 2 ^ 39 ∧ ∃ ξ ∈ C, aes (ks (key ak).1) ξ + ξ = (key ak).2)
theorem knowledge (A : Log Wd → Point Wd) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    𝔼 H : Point Wd → Out Wd, χ (η.Missed (run A H Q []) key) ≤
      Q / 2 ^ 128 + Q.choose 2 / 2 ^ 256 + Q.choose 3 / 2 ^ 384 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 := by
  have := add_le_add (η.sound_log (η.table key) [] A Q hQ) (η.triple192 dec dec_inj A Q)
  rw [prob, ← expect_add_distrib] at this
  refine ((expect_le_expect fun H _ => χ_or fun ⟨h, ak, m, σ, q, n⟩ => ?_).trans this).trans_eq (by ring)
  rw [List.append_nil]
  refine or_iff_not_imp_right.2 fun s => ⟨not_not.1 s, h, ak, m, σ, q, fun x => n
    ⟨η.cands_card _ _ _ (by rw [List.append_nil]; exact not_not.1 s), η.ext_preimage _ _ _ _ rfl x⟩⟩
end Env

/-- **Knowledge soundness at the parameters of the page** -/
theorem line_sound (key : Out K → St × St) (A : Log K → Point K) (Q : ℕ) (hQ : Q ≤ 2 ^ 128) :
    𝔼 H : Point K → Out K, χ (env.Missed (run A H Q []) key) ≤
      Q / 2 ^ 128 + Q.choose 2 / 2 ^ 256 + Q.choose 3 / 2 ^ 384 + Q.choose 4 / 2 ^ 549 + 90 / 2 ^ 200 :=
  env.knowledge key A Q hQ
#print axioms Env.sound_log
#print axioms Env.cands_card
#print axioms Env.ext_preimage
#print axioms line_sound
end AesLineSignature
