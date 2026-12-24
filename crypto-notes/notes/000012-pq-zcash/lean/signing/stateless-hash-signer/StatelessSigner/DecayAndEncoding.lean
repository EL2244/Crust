import StatelessSigner.ByteWordMatch
import StatelessSigner.StepWidthLeaves
import StatelessSigner.FreshDraws
/-! Decay past the limit, counts, injectivity of the encoding on the ledger's words. -/
open Finset BigOperators Classical
set_option exponentiation.threshold 600
set_option linter.unusedSectionVars false
namespace HashSigs
namespace Cover
def s2m (m : ℚ) (G : ℕ) : ℚ := ∑ g ∈ range G, m ^ g / g.factorial * ((1 - (1 - 1 / 256) ^ g) / 256 +
  (1 - 1 / 256) * (1 - 2 * (1 - 1 / 256) ^ g + (1 - 2 / 256) ^ g)) ^ 23
theorem X2m_le (m G : ℕ) (hm : 1 ≤ m) (hG : G ≤ 1000) (hG2 : 2 * m ≤ G) (r : ℚ)
    (h : (1 + 2 / 10 ^ 9) * (36788 / 100000) ^ m * s2m m G + 2 * m ^ G / G.factorial ≤ r) :
    X2 (m * 2 ^ 64) (1 / 2 ^ 64) 256 23 ≤ r := by
  have m0 : ∀ g, 0 ≤ e1 256 g / 256 + (1 - 1 / 256) * e2 256 g := fun g => by
    linarith [(e1_mem g).1, (e2_mem g).1]
  have hG' : (G : ℝ) ≤ 1000 := by exact_mod_cast hG
  have hG3 : 2 * (m : ℝ) ≤ G := by exact_mod_cast hG2
  refine (bin_le _ G _ m _ _ (by positivity) (by norm_num) (by push_cast; ring) (by omega)
    (by linarith) (exp_le m _ (by positivity) (by linarith)) (fun g => pow_nonneg (m0 g) _)
    (fun g => pow_le_one₀ (m0 g) (by linarith [(e1_mem g).2, (e2_mem g).2]))).trans ?_
  have := (Rat.cast_le (K := ℝ)).2 h
  simp only [s2m] at this
  push_cast at this
  simpa only [e1, e2] using this
end Cover
namespace ConcreteParams
open Cover
theorem eps2_at (U : Type) [Fintype U] (hU : crd U ≤ 2 ^ 30) (m G : ℕ) {Q} (hQ : Q = m * 2 ^ 64) (x y θ : ℚ)
    (a b : ℕ) (h : 1 ≤ m ∧ G ≤ 1000 ∧ 2 * m ≤ G ∧
      (1 + 2 / 10 ^ 9) * (36788 / 100000) ^ m * s1 m 23 G + 2 * m ^ G / G.factorial ≤ x ∧
      (1 + 2 / 10 ^ 9) * (36788 / 100000) ^ m * s2m m G + 2 * m ^ G / G.factorial ≤ y ∧
      x < θ ∧ 0 ≤ y ∧ 1 / 2 ^ 127 ≤ θ ∧ b ≠ 0 ∧ (θ + y / 2 ^ 36 / (θ - x)) ^ b * 2 ^ a ≤ 1) :
    par.eps2 U Q ≤ (2 : ℝ) ^ (-((a : ℝ) / b)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have p := X1_le m 23 G h1 h2 h3 x h4
  have q := X2m_le m G h1 h2 h3 y h5
  have c6 : (x : ℝ) < θ := by exact_mod_cast h6
  have c7 : (0 : ℝ) ≤ y := by exact_mod_cast h7
  have c8 : (1 : ℝ) / 2 ^ 127 ≤ θ := by have := (Rat.cast_le (K := ℝ)).2 h8; push_cast at this; exact this
  have hI : crd (By 8) = 2 ^ 64 := by rw [crd_by]; norm_num
  have hJ : crd (Fin 256) = 256 := by simp [crd]
  rw [← hQ] at p q
  have l := cover_lemma_bal (Q := Q) parts parts_bal U θ (by rw [hI, hJ]; exact p.trans_lt c6)
  rw [hI, hJ] at l
  refine le_trans ?_ (l.trans (le_trans ?_ (rat_rpow _ a b h9 h10)))
  · have : crd U / 256 ^ 32 ≤ 1 / 2 ^ 127 := by
      rw [div_le_iff₀ (by positivity)]; refine hU.trans (by norm_num)
    simp only [Par.eps2, crd_by, share_eq]
    refine ex_le' fun L => max_le_max (max_le ?_ (max_le ?_ (this.trans c8))) le_rfl <;>
      exact le_trans (by norm_num) c8
  · push_cast
    refine add_le_add_right ?_ _
    have u0 : 0 ≤ crd U := Nat.cast_nonneg _
    clear hQ h4 h5 h10 l
    calc _ ≤ 2 ^ 30 * (1 / 2 ^ 64) * (y : ℝ) / (4 * (θ - x)) := by
          refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
          exact (mul_le_mul_of_nonneg_left q (mul_nonneg u0 (by norm_num))).trans (by gcongr)
      _ = _ := by have : (θ : ℝ) - x ≠ 0 := by linarith
                  field_simp; ring
/-- ε_2 past the limit, for 2^30 keys: Q = 2^65, 2^66, 2^68, 2^70. -/
theorem decay (U : Type) [Fintype U] (hU : crd U ≤ 2 ^ 30) {Q} :
    (Q = 2 * 2 ^ 64 → par.eps2 U Q ≤ (2 : ℝ) ^ (-(((119503 : ℕ) : ℝ) / (1000 : ℕ)))) ∧
    (Q = 4 * 2 ^ 64 → par.eps2 U Q ≤ (2 : ℝ) ^ (-(((10827 : ℕ) : ℝ) / (100 : ℕ)))) ∧
    (Q = 16 * 2 ^ 64 → par.eps2 U Q ≤ (2 : ℝ) ^ (-(((803001 : ℕ) : ℝ) / (10000 : ℕ)))) ∧
    (Q = 64 * 2 ^ 64 → par.eps2 U Q ≤ (2 : ℝ) ^ (-(((4641 : ℕ) : ℝ) / (100 : ℕ)))) :=
  ⟨fun h => eps2_at U hU 2 90 h (13186 / 10000 / 2 ^ 120) (1073 / 1000 / 2 ^ 213) (13643 / 10000 / 2 ^ 120) _ _
      (by decide +kernel),
   fun h => eps2_at U hU 4 100 h (16171 / 10000 / 2 ^ 109) (104 / 100 / 2 ^ 194) (1633 / 1000 / 2 ^ 109) _ _
      (by decide +kernel),
   fun h => eps2_at U hU 16 140 h (162276 / 100000 / 2 ^ 81) (1306 / 1000 / 2 ^ 147) (162355 / 100000 / 2 ^ 81) _ _
      (by decide +kernel),
   fun h => eps2_at U hU 64 260 h (1496 / 1000 / 2 ^ 47) (168 / 100 / 2 ^ 88) (1497 / 1000 / 2 ^ 47) _ _
      (by decide +kernel)⟩
end ConcreteParams
namespace WordVerifier
open TowerField Leaf ChainSigSet ConcreteParams
/-- Injectivity of the encoding on the ledger's words. -/
theorem enc_inj {T T' : Addr Word} {x x'} (h : ConcreteParams.par.ok T) (h' : ConcreteParams.par.ok T') (l : List.length x ≤ 59)
    (l' : List.length x' ≤ 59) (e : WordVerifier.enc (adW' T) (flat (x.map v2)) = WordVerifier.enc (adW' T') (flat (x'.map v2))) :
    T = T' ∧ x = x' := by
  have sm : ∀ {T x}, ConcreteParams.par.ok T → List.length x ≤ 59 →
      ((ConcreteParams.enc T (wm x)).map n64).map BitVec.toNat = ConcreteParams.enc T (wm x) := fun {T x} a b => by
    rw [List.map_map]
    exact (List.map_congr_left fun y hy => Nat.mod_eq_of_lt
      ((enc_sm a ⟨(wm_sm x).1, (wm_sm x).2.trans (by omega)⟩).1 y hy)).trans (List.map_id _)
  rw [m_enc, m_enc] at e
  have := ConcreteParams.enc_inj h h' ((sm h l).symm.trans ((congrArg _ e).trans (sm h' l')))
  exact ⟨this.1, wm_inj this.2⟩
end WordVerifier
namespace MarkingChances
theorem udW_fresh {C P Tw Msg Val St X : Type} [Fintype C] [Fintype P] [Fintype Tw] [Fintype X] [Nonempty X]
    [Inhabited Val] (Th : P → Tw → Msg → Val) (emb : X → Msg) (rnd : X → Val)
    (B : Two C P Tw Unit Msg Val St Prop) {ν} (h : B.Valid ν) :
    let st := fun (ω : P × C) (f : Tw → X → Val) => fresh SQ.ctw (fun q x => orc (fun τ _ => f τ x) (Th ω.1) q)
      (orc (fun _ _ => default) (Th ω.1)) (B.b1 ω.2) fun _ => B.b2 ω.2 ω.1
    udW Th emb rnd B = |(𝔼 ω, st ω fun τ x => Th ω.1 τ (emb x)) - 𝔼 ω, st ω fun _ => rnd| := by
  intro st
  have o : ∀ (f : Tw → X → Val) (co : Tw → Msg → Val) x, orx SQ.ctw (fun q x => orc (fun τ (_ : Unit) => f τ x) co q)
      (orc (fun _ _ => default) co) x = orc (fun τ _ => f τ (x τ)) co := fun f co x => by
    funext q; cases q <;> rfl
  rw [udW, pr_prod, pr_prod]; congr 3 <;> funext ω <;> simp only [st] <;>
    rw [fresh_eq _ _ _ _ _ fun x => (h _ _).1]
  · simp only [o (fun τ x => Th ω.1 τ (emb x))]
  · simp only [o (fun _ => rnd)]
namespace Setup
variable {t : RandomFunctionGame.Ty} {Tw Γ Sig C Raw X : Type} (Z : Setup t Tw Γ Sig C) (wd : ℕ → Raw → t.Val)
  [Fintype t.P] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Inhabited t.Val]
  [Fintype Raw] [Nonempty Raw] (Y : Skip Z.X)
/-- The first stages of win_bound ask at most once for each address that the searches do not skip. -/
theorem askE_count (q) (mk : List t.Val × Γ → X) (cC cL r o) : ((Z.askE wd Y q mk cC cL r).qs o).length ≤
    (univ.filter fun T => ¬ Y.skip (Z.V ((Z.askE wd Y q mk cC cL r).eval o)) T).card := by
  rw [(Z.askE_spec wd Y q mk cC cL r o).2, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((ord_nodup _).filter _)]
  refine card_le_card fun T h => mem_filter.2 ⟨mem_univ _, fun g => ?_⟩
  cases hc : Z.X.ch T with
  | none => simp [stE, hc, g] at h
  | some y => exact Z.X.ch_not4 _ _ hc (Y.skip_4 _ _ g)
end Setup
end MarkingChances
end HashSigs
