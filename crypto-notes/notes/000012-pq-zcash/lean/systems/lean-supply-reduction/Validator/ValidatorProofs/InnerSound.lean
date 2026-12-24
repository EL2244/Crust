import Validator.ValidatorProofs.Hand
/-! The whole inner level. -/
open Finset Module Polynomial BlockRowFolds
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
variable {v M : Lv} {h : Fine v} {X : Type} [Fintype X] {R : ℕ}
variable (κ : X ≃ Fin (2 ^ R) × Fin M.k)
def innκ (v : Lv) : Cube 4 × Fin v.k ≃ Fin (2 ^ 4) × Fin v.k := .prodCongr (cubeE 4) (.refl _)
theorem runs_inner {εs εf εχ ε₈ εq : ℝ≥0} (hs : εs ≤ 2 ^ v.gf / 2 ^ 133) (hf : εf + εχ + 2 / Fintype.card F ≤ 2 ^ v.gf / 2 ^ 133)
    (h8 : ε₈ ≤ 2 ^ v.gz / 2 ^ 133) (hq : εq + 1 / Fintype.card F ≤ 2 ^ v.gq / 2 ^ 133) (w : v.w ≤ 16) (fit : nw v ≤ M.k * 2 ^ R)
    (near : 257 * v.n * v.k < 256 * v.a ^ 2) {x up} (hup : Runs κ M x up) :
    Runs (innκ v) v (fun j cl => (toX v).inner (toX M) j cl (x (j + 1))) ((lvl v h).stage v.a 2 (id : (lvl v h).c.Pts 7 (3 + 1) → _) εs εf εχ ε₈ εq
      (fun (q : Fin v.t → Hf) i => draw v.n (q i)) (fun j : Fin 4 => THS[j.1]!) (bas v κ) up) := by
  intro Us cl π hcl
  have n32 : v.n ≤ 2 ^ 32 := h.n.2.trans (by norm_num)
  refine .root fun U => .msg (⟨Dom v.n, Subset.rfl, (code v h).lt⟩, orc v U) (.sel (A := Empty) (B := Fin 7 × (Fin 4 ⊕ Fin (v.lm + lg v.H)))
    (Sum.elim 0 fun z => z.1 * (toX v).sc + z.2.elim (0 + ·.1) (4 + ·.1)) ((Equiv.uniqueProd _ _).trans ((Equiv.curry _ _ _).trans
      (.piCongrRight fun _ => .sumArrowEquivProdArrow _ _ _))) ?_ ?_ nofun hs fun co _ => .send fun vl _ => .send fun sl _ =>
    .msg (fun p => vl[p.1]!, fun p => sl[p.1]!) ((hcl U).bind ?_))
  · have : ∀ z : Fin 4 ⊕ Fin (v.lm + lg v.H), z.elim (0 + ·.1) (4 + ·.1) < (toX v).sc := by rintro (a | a) <;> simp [XL.sc, toX]; omega
    rintro (⟨⟨⟩⟩ | ⟨a, y⟩) (⟨⟨⟩⟩ | ⟨b, z⟩) e
    simp only [Sum.elim_inr, mul_comm _ (toX v).sc] at e
    have e1 := (div_of (this y)).symm.trans ((congrArg (· / (toX v).sc) e).trans (div_of (this z)))
    have e2 := (mod_of (this y)).symm.trans ((congrArg (· % (toX v).sc) e).trans (mod_of (this z)))
    rcases y with y | y <;> rcases z with z | z <;> simp [Fin.ext_iff] at e2 ⊢ <;> omega
  · rintro (⟨⟨⟩⟩ | ⟨a, y⟩)
    have : y.elim (0 + ·.1) (4 + ·.1) < (toX v).sc := by rcases y with a | a <;> simp [XL.sc, toX]; omega
    have := Nat.mul_le_mul_right (toX v).sc (show a.1 ≤ 6 by omega)
    simp only [Sum.elim_inr]; omega
  rintro a _ c ⟨rfl, c1, c2, c3⟩
  refine .send fun m _ => ?_
  rw [c2]
  refine sim_folds (h := h) hf 3 0 m vl sl _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) fun Y z vl' c' χ a' ω h1 h2 h3 => ?_
  dsimp only
  rw [List.toArray_ofFn]
  have hω : ∀ y g, ω (rowT v y g) = a.ev (eqt ((Array.ofFn Y)[·]!) 1 4) y g := fun y g => by
    rw [h3, ← c3]
    refine congrArg c.2.1 (funext fun z => ?_)
    show PolyMultLevels.eqw Y z.1 * rowT v y g z.2 = cellT v.lm _ y g (Nat.ofBits z.1) z.2
    rw [cellT, eqt_N _ (Nat.ofBits_lt_two_pow z.1), eqw_A, rowT]
  refine (sim_tail h8 h1 (fun p b => congrArg (co[·]!) (Nat.add_assoc _ _ _).symm) h2 hω).bindAt fun t o tr => ?_
  have := hup (Us ++ [U]) _ _ fun U' => sim_hand κ hq w fit (U' := U') tr Y
  rw [List.length_append] at this
  refine this.bind ?_
  rintro _ Us' e ⟨U', pre, e1, -⟩
  refine .pure ⟨U, (List.prefix_append _ _).trans pre, ⟨c1, tr.test, e1⟩, ?_⟩
  rintro _ ⟨φ, m, rfl⟩
  have fit : v.a ≤ #((code v h).fit φ fun x => orc v U x.1) := (m.ge rfl).1
  refine .inl (near.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fit.trans (card_le_card_of_injOn (fun x => pos x.1) ?_ ?_)) _)))
  · rintro ⟨_, y⟩ u
    obtain ⟨q, l, rfl⟩ := mem_image.1 y
    have e := pos_om ((mem_range.1 l).trans_le n32)
    rw [mem_coe, mem_filter]
    dsimp only
    rw [e]
    refine ⟨l, fun r lt => ?_⟩
    have := congrFun ((FoldTowerTests.Code.mem_fit _).1 (mem_coe.1 u)) ((cubeE 4).symm ⟨r, lt.trans_le w⟩)
    rw [orc, show Nat.ofBits ((cubeE 4).symm ⟨r, lt.trans_le w⟩) = r from
      congrArg Fin.val ((cubeE 4).apply_symm_apply ⟨r, lt.trans_le w⟩), if_pos lt, e] at this
    rw [← this, ← code_poly v h fun I => dif_pos ⟨lt.trans_le w, I.2⟩]
    rfl
  · rintro ⟨_, y⟩ - ⟨_, y'⟩ - (e : pos _ = pos _)
    obtain ⟨q, l, rfl⟩ := mem_image.1 y
    obtain ⟨q', l', rfl⟩ := mem_image.1 y'
    rw [pos_om ((mem_range.1 l).trans_le n32), pos_om ((mem_range.1 l').trans_le n32)] at e
    cases e; rfl
end ByteValidator.SealLevels
