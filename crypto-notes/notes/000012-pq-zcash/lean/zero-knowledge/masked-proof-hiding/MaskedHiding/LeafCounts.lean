import MaskedHiding.LeafStatements
/-! The leaf: counts, the witness, Q on the zero table, and non-vacuity at both shapes. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds

theorem words464 : Fintype.card Wi = 464 := by
  have e : ∀ d : ℕ × ℕ, Fintype.card {e : Mo d // e ≠ 0} = (d.1 + 1) * (d.2 + 1) - 1 := fun d => by simp
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [e]; decide +kernel

theorem rows_card : Fintype.card (Rw 39) = 16 * 39 + 4 ∧ Fintype.card (Rw 36) = 16 * 36 + 4 := by
  have e : ∀ a, Fintype.card (Rw a) = #{r : Fin 2 × Fin 5 × Fin 4 × Fin 4 × Fin 4 |
      64 * r.2.1.val + 16 * r.2.2.1 + 4 * r.2.2.2.1 + r.2.2.2.2 < 8 * a ∨
      (r.1 = 0 ∧ 64 * r.2.1.val + 16 * r.2.2.1 + 4 * r.2.2.2.1 + r.2.2.2.2 < 8 * a + 4)} := fun a => by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv
      ⟨fun r => (r.1, r.2 0, r.2 1, r.2 2, r.2 3), fun r => (r.1, Prog.mkY r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2),
        fun r => Prod.ext rfl (funext fun t => by fin_cases t <;> rfl), fun r => rfl⟩ fun r => Iff.rfl)
  rw [e, e]; decide +kernel

/-- `cof` returns the coefficients of a polynomial of degrees at most 9, if K has ten elements -/
theorem cof_is {K : Type} [Field K] (p : Fin 10 ↪ K) {d : ℕ × ℕ} (hd : d.1 ≤ 9 ∧ d.2 ≤ 9) (c : Mo d → K) :
    cof d (∑ e, c e • mono e) = c := by
  have ex : ∃ c' : Mo d → K, ∑ e, c' e • mono (K := K) e = ∑ e, c e • mono e := ⟨c, rfl⟩
  rw [cof, dif_pos ex]
  have h := ex.choose_spec
  generalize ex.choose = c' at h
  have inj : ∀ m (l : m + 1 ≤ 10), Function.Injective fun i : Fin (m + 1) => p (i.castLE l) :=
    fun m l => p.injective.comp (Fin.castLE_injective l)
  funext e
  refine sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (v := fun j => c' (e.1, j) - c (e.1, j)) (inj d.2 (by omega)) fun b => ?_) e.2)
  refine congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (v := fun i => ∑ j, (c' (i, j) - c (i, j)) * p (b.castLE (by omega)) ^ j.val) (inj d.1 (by omega)) fun a => ?_) e.1
  have := sub_eq_zero.mpr (congrFun h (p (a.castLE (by omega)), p (b.castLE (by omega))))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mono, ← sum_sub_distrib, Fintype.sum_prod_type] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

theorem callOf_inj {u u' : Fin 2} {p p' : ℕ} (h : 32 ≤ p ∧ p < 2080) (h' : 32 ≤ p' ∧ p' < 2080)
    (e : callOf u p = callOf u' p') : u = u' ∧ p = p' := by
  have : 2 * (p - 32) + u = 2 * (p' - 32) + u' := Nat.eq_of_testBit_eq fun i => by
    by_cases k : i < 12
    · have := Prod.ext_iff.mp (congrFun e ⟨i / 2, by omega⟩)
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · simpa [callOf] using this.1
      · simpa [callOf, show (2 * j + 1) / 2 = j by omega] using this.2
    · have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  omega

section
variable {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K)
/-- W(2c + u, y, j) is bit j of the symbol of row (u, y) at place 32 + c; all other bits are 0 -/
theorem wit_is (hk : P.k ≤ 2080) (u : P.Tb) (j) :
    (∀ (r : Rw P.na) (p : Fin P.k), 32 ≤ p.val → yv r.1.2 < 8 * P.na →
      P.wit u (callOf r.1.1 p) r.1.2 j = algebraMap (ZMod 2) K (P.b.repr (u r p) j)) ∧
    ∀ I y, (8 * P.na ≤ yv y ∨ ∀ v (p : Fin P.k), 32 ≤ p.val → callOf v p ≠ I) → P.wit u I y j = 0 := by
  unfold Prog.wit Prog.bits
  refine ⟨fun r p a b => ?_, fun I y h => sum_eq_zero fun r _ => sum_eq_zero fun p _ => ?_⟩
  · rw [← Fintype.sum_prod_type', sum_eq_single (r, p)]
    · simp [a, b, not_lt.mpr a, not_le.mpr b]
    · intro q _ n
      by_cases k : q.2.val < 32
      · simp [k]
      · refine if_neg fun e => n ?_
        have := callOf_inj (by omega) (by omega) e.2
        exact Prod.ext (Subtype.ext (Prod.ext this.1 e.1)) (Fin.ext this.2)
    · simp
  · by_cases e : r.1.2 = y ∧ callOf r.1.1 p = I
    · have : p.val < 32 ∨ 8 * P.na ≤ yv r.1.2 := h.symm.imp (fun a => by
        by_contra k; exact a _ p (by omega) e.2) (e.1 ▸ id)
      simp [this]
    · exact if_neg e

/-- P* runs on W = 0 with Q₀ = Q₁ = 0 -/
theorem star_Q (r U) : P.wit 0 = 0 ∧ P.Qs r U 0 = 0 := by
  refine ⟨by funext I y j; simp [Prog.wit, Prog.bits], ?_⟩
  have l : ∀ η l, P.low η 0 l = 0 := fun η l => by
    induction l with
    | zero => rfl
    | succ l ih => funext I i; simp [Prog.low, Prog.form, ipW, ih]
  unfold Prog.Qs
  split_ifs with e
  · have a := e.choose_spec 0
    have b := e.choose_spec 1
    generalize e.choose = q at a b
    have m : Prog.Mv (1 : K) = 1 := by unfold Prog.Mv; linear_combination Top.two0 (K := K)
    simp only [l, m] at a b
    simp [Prog.Mv] at a b
    rw [← a, zero_add] at b
    funext i; fin_cases i; exacts [a.symm, b.symm]
  · rfl
end

/-- two tables with different witnesses are valid for x, a third has the public words and fails a gate, and the zero table is not valid -/
def TwoWitnesses {F K : Type} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra (ZMod 2) K] (P : Prog F K) (x : Fin 8 → K) : Prop :=
  (∃ u u', P.Valid x (P.wit u) ∧ P.Valid x (P.wit u') ∧ P.wit u ≠ P.wit u') ∧
  (∃ u, (∀ w, ipW (P.pw w) (P.wit u call0) = x w) ∧ ¬ P.Valid x (P.wit u)) ∧ ¬ P.Valid x (P.wit 0)

/-- Both shapes exist with all hypotheses of the leaf's statements, t = 25 and n = 51,200.  Each call has one gate, b₀(b₁ + b₂) = b₀
on three of its bits, and b₀ of call 0 is public. -/
theorem leaf_built (s : ℕ × ℕ × ℕ) (hs : s = (39, 1296, 177) ∨ s = (36, 1392, 187)) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K)
      (Z : Sched P L (Fin 25 × Fin 2048) (Ans K) Unit (Fin 25) Unit (Fin 78) Unit (Fin 5 → K))
      (H : Hsh Z.Msg (Ans K) Unit Unit (K × K × K) _ _ _ (Fin 256 → Bool) Unit) (x : Fin 8 → K),
      Nat.card F = 2 ^ 16 ∧ Nat.card L = 2 ^ 64 ∧ Nat.card K = 2 ^ 128 ∧ (P.na, P.k, P.ϱ) = s ∧ Z.Built ∧
      Z.AbsorbsE H ∧ TwoWitnesses P x := by
  let F := GaloisField 2 16; let L := GaloisField 2 64; let K := GaloisField 2 128
  have cF : Nat.card F = _ := GaloisField.card 2 16 (by norm_num)
  have cL : Nat.card L = _ := GaloisField.card 2 64 (by norm_num)
  have cK : Nat.card K = _ := GaloisField.card 2 128 (by norm_num)
  have rF : finrank (ZMod 2) F = 16 := GaloisField.finrank 2 (by norm_num)
  have rL : finrank (ZMod 2) L = 64 := GaloisField.finrank 2 (by norm_num)
  have rK : finrank (ZMod 2) K = 128 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := F) (L := K) (by rw [rF, rK]; norm_num)
  obtain ⟨f'⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := F) (L := L) (by rw [rF, rL]; norm_num)
  let _ := f.toRingHom.toAlgebra
  let _ := f'.toRingHom.toAlgebra
  have tw : IsScalarTower (ZMod 2) F K := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have r8 : finrank F K = 8 := by have := finrank_mul_finrank (ZMod 2) F K; rw [rF, rK] at this; omega
  have := Fintype.ofFinite F
  obtain ⟨ω⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 5) (β := F)
    (by rw [← Nat.card_eq_fintype_card (α := F), cF]; simp)
  obtain ⟨pF⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 25 × Fin 2048) (β := F)
    (by rw [← Nat.card_eq_fintype_card (α := F), cF]; simp)
  obtain ⟨nb⟩ := Function.Embedding.nonempty_of_card_le (α := Wi ⊕ Fin 4) (β := Fin 468)
    (by rw [Fintype.card_sum, words464]; simp)
  obtain ⟨g, g0, g1⟩ : ∃ g : K, g ≠ 0 ∧ g ≠ 1 := by
    by_contra n; push Not at n
    have := Nat.card_le_card_of_surjective (fun b : Bool => if b then (1 : K) else 0) fun g => by
      by_cases e : g = 0
      · exact ⟨false, e.symm⟩
      · exact ⟨true, (n g e).symm⟩
    rw [cK] at this; norm_num at this
  have t2 := Top.two0 (K := K)
  have hs' : 2 ≤ s.1 ∧ 8 * s.1 + 4 ≤ 320 ∧ 501 ≤ s.2.1 ∧ s.2.1 ≤ 2080 ∧ 0 < s.2.2 ∧
      Fintype.card (Rw s.1) = 16 * s.1 + 4 := by
    rcases hs with rfl | rfl
    · exact ⟨by simp, by simp, by simp, by simp, by simp, rows_card.1⟩
    · exact ⟨by simp, by simp, by simp, by simp, by simp, rows_card.2⟩
  have a4 : ∑ d : Fin 4, (if d.val = 0 then g else if d.val = 1 then 1 + g else 1) = 1 := by
    simp [Fin.sum_univ_four]; linear_combination (g + 1) * t2
  have a5 : ∑ _d : Fin 5, (1 : K) = 1 := by simp; linear_combination 2 * t2
  let y0 : Y := fun _ => 0
  let bt : Fin 16 → Lin K := fun b y j => if y = y0 ∧ j = b then 1 else 0
  let p0 : Pos := fun _ => 0
  let P : Prog F K :=
    { ω := fun i => if h : i < 5 then ω ⟨i, h⟩ else 0, inj := fun i hi j hj h => by simpa [hi, hj] using h
      a := fun j d => if j = 13 ∨ j = 18 then 1 else if d = 0 then g else if d = 1 then 1 + g else 1
      a0 := fun j d => by split_ifs; exacts [one_ne_zero, g0, Top.one_add_ne g1, one_ne_zero]
      q := 44, κ := fun _ => 7, κ7 := rfl, na := s.1, k := s.2.1, ϱ := s.2.2, q0 := 4
      ha := ⟨hs'.1, hs'.2.1⟩, hk := by omega, hϱ := by omega, hq := rfl
      a1 := ⟨fun t => by fin_cases t <;> exact a4, fun t => by fin_cases t; exacts [a5, a4, a4, a4],
        fun t => by fin_cases t; exacts [a5, a4, a4, a4],
        fun t => by fin_cases t; simp [Fin.sum_univ_two]; linear_combination g * t2⟩
      b := finBasisOfFinrankEq _ _ rF, bK := finBasisOfFinrankEq _ _ r8
      X := fun c => Polynomial.X ^ c, hX := fun c => ⟨Polynomial.monic_X_pow c, by simp⟩
      num := fun i => Fintype.equivFin _ i
      pd := ⟨fun i => if i = .inl (.inl 0) then ⟨31, by omega⟩ else ⟨33 + nb i, by omega⟩, fun i j e => by
        simp only at e
        split_ifs at e with a b b <;> simp only [Fin.mk.injEq] at e
        · rw [a, b]
        · omega
        · omega
        · exact nb.injective (Fin.ext (by omega))⟩
      pdEq := congrArg Fin.val (if_pos rfl)
      pd1 := fun i n => by
        show 33 ≤ Fin.val (ite _ _ _)
        rw [if_neg n]; exact Nat.le_add_right _ _
      fw := fun l c i => if l = 3 ∧ i = p0 then ![bt 0, bt 1 + bt 2, bt 0] c else 0
      ft := 0, gl := 0, grp := fun _ => none, chk := fun _ _ => False, pw := fun _ => bt 0
      data := fun y l => by
        have z : ∀ b, bt b y = 0 := fun b => funext fun j => if_neg fun e => by rw [e.1] at l; have : yv y0 = 0 := rfl; omega
        refine ⟨fun _ c _ => ?_, fun _ _ _ _ _ => rfl, fun _ => z 0⟩
        split_ifs
        · fin_cases c <;> simp [z]
        · rfl
      r0 := fun c t => (c 1 (t.castLE (by omega)), c 2 (t.castLE (by omega))), U0 := fun c i => if i = istar then 0 else c 0 0
      U0g := fun _ _ _ _ a => (by cases a), idle := ⟨fun _ => if_pos rfl, fun _ _ _ => rfl, fun _ => id⟩ }
  obtain ⟨h, -, hp⟩ := P.extend cF cK (i := 0) (h := 0) (fun i l => by omega) 1
  obtain ⟨pack⟩ : Nonempty ((Fin (2 * P.na + 3) → K) ≃ₗ[ZMod 2] LeafRounds.Col P.shape F L K) := by
    refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
    simp only [finrank_prod, finrank_pi_fintype, rF, rL, rK, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show Fintype.card P.shape.Rw = 16 * s.1 + 4 from by convert hs'.2.2.2.2.2]
    show (2 * s.1 + 3) * 128 = _
    omega
  have ib : ∀ b (W : Lin K), ipW (bt b) W = W y0 b := fun b W => by simp [ipW, bt, ite_and]
  have lw : ∀ η W l I i, l ≤ 3 → P.low η W l I i = 0 := fun η W l I i a => by
    rcases l with _ | l
    · rfl
    · simp [Prog.low, Prog.form, ipW, P, show l ≠ 3 by omega]
  have l4 : ∀ η W I i, P.low η W 4 I i = if i = p0 then W I y0 0 * (W I y0 1 + W I y0 2) + W I y0 0 else 0 := fun η W I i => by
    have a : ∀ W : Lin K, ipW (bt 1 + bt 2) W = W y0 1 + W y0 2 := fun W => by
      rw [← ib 1 W, ← ib 2 W]; simp only [ipW, Pi.add_apply, add_mul, sum_add_distrib]
    have z : ∀ W : Lin K, ipW 0 W = 0 := fun W => by simp [ipW]
    split_ifs with e <;> simp [Prog.low.eq_2 P η W 3, Prog.form, P, e, ib, a, z]
  let tb : F → P.Tb := fun a r p => if r.1 = (0, y0) ∧ p.val = 32 then a else 0
  have wt : ∀ a I j, P.wit (tb a) I y0 j = if I = call0 then algebraMap (ZMod 2) K (P.b.repr a j) else 0 := fun a I j => by
    have c0 : call0 = callOf 0 32 := by decide
    have w := wit_is P hs'.2.2.2.1 (tb a) j
    by_cases e : ∃ (v : Fin 2) (p : Fin P.k), 32 ≤ p.val ∧ callOf v p = I
    · obtain ⟨v, p, l, rfl⟩ := e
      have k : p.val < s.2.1 := p.2
      refine (w.1 ⟨(v, y0), .inl (by show 0 < 8 * s.1; omega)⟩ p l (by show 0 < 8 * s.1; omega)).trans ?_
      by_cases q : callOf v p = call0
      · have := callOf_inj (by omega) (by omega) (q.trans c0)
        simp [tb, q, this, ← c0]
      · rw [if_neg q, show tb a _ p = 0 from if_neg fun e => q (by rw [c0, ← e.2, ← (Prod.mk.inj e.1).1]), map_zero]; simp
    · rw [w.2 I y0 (.inr fun v p l q => e ⟨v, p, l, q⟩), if_neg fun q => e ⟨0, ⟨32, by show 32 < s.2.1; omega⟩, le_rfl, (q.trans c0).symm⟩]
  have vd : ∀ W, P.Valid 1 W ↔ (∀ I, W I y0 0 * (W I y0 1 + W I y0 2) + W I y0 0 = 0) ∧ W call0 y0 0 = 1 := fun W =>
    ⟨fun v => ⟨fun I => by simpa [l4] using v.off 0 I p0 rfl, (ib _ _).symm.trans (v.pub 0)⟩, fun v =>
      ⟨fun _ I _ _ => by rw [l4, v.1, ite_self], fun _ _ _ _ a _ => lw _ _ _ _ _ a, fun _ _ => ⟨0, fun η => by simp [P]⟩, fun _ => (ib _ _).trans v.2⟩⟩
  refine ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, tw, P,
    { pF := pF, co := id, xi := 0, grd := fun _ _ => True, xt := fun _ _ => True, tp := 72, n := 78
      htp := ⟨by simp [P], by simp⟩, pts := fun _ => ⟨fun t => (t, 0), fun _ _ e => congrArg Prod.fst e⟩
      up := fun _ _ => (), up2 := fun _ _ _ _ => (), cap := fun _ _ => True, num := Fin.ofNat 78, nxt := fun _ => ()
      key := _, salt := _, y0 := ⟨h 0, trivial, (hp 0 one_pos).1⟩ },
    ⟨fun _ _ _ => true, (), fun _ _ ms _ => ms.head?.elim 0 fun m => m.elim Prod.snd 0, fun _ => ()⟩, 1,
    cF, cL, cK, rfl, ⟨⟨pack.toAddEquiv, rfl⟩, rfl, fun i (a : i < 78) j (b : j < 78) e => by
      have : i % 78 = j % 78 := congrArg Fin.val e
      omega⟩,
    ⟨Function.Embedding.refl _, fun _ _ _ _ _ _ => rfl⟩,
    ⟨tb (P.b 0 + P.b 1), tb (P.b 0 + P.b 2), (vd _).mpr ⟨fun I => ?_, ?_⟩, (vd _).mpr ⟨fun I => ?_, ?_⟩, fun e => ?_⟩,
    ⟨tb (P.b 0), fun w => (ib _ _).trans ?_, fun v => ?_⟩, fun v => ?_⟩
  · simp only [wt]; split_ifs <;> simp [CharTwo.add_self_eq_zero, ← two_mul, t2]
  · simp [wt]
  · simp only [wt]; split_ifs <;> simp [CharTwo.add_self_eq_zero, ← two_mul, t2]
  · simp [wt]
  · simpa [wt] using congrFun (congrFun (congrFun e call0) y0) 1
  · simp [wt]
  · simpa [wt] using ((vd _).mp v).1 call0
  · simpa [(star_Q P 0 0).1] using ((vd _).mp v).2
end MaskedHiding.HidingStatements
#print axioms MaskedHiding.HidingStatements.leaf_built
