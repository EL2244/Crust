import MaskedHiding.LeafInverseQueries
import MaskedHiding.LeafChainInstance
/-! Non-vacuity: the hypotheses of `inverse_leaf_chain` hold together, at both shapes. -/
open Finset Classical
set_option exponentiation.threshold 2000
set_option maxRecDepth 8000
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds

/-- a uniform element of a set of 2^N elements can be cut into one of a set of 2^n elements, for n ≤ N -/
theorem cut_le {D G : Type} [Finite D] [Nonempty D] [Finite G] [Nonempty G] {n N : ℕ} (hD : Nat.card D = 2 ^ N) (hG : Nat.card G = 2 ^ n) (l : n ≤ N) :
    ∃ e : D → G, (unif _).map e = unif G := by
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card D = Nat.card (G × (Fin (N - n) → Bool)) by simp [hD, hG, ← pow_add, l])
  refine ⟨fun d => (e d).1, ext_E fun f => ?_⟩
  rw [E_map, E_unif_equiv e fun y => f y.1, E_unif_prod]; exact E_congr _ fun y => E_const _ (f y)

/-- A state is eight coins, 7 ground bits, the next chaining value and 313 further bits.  Masks are cut from 2^16 values of 1024 bits.
Message i takes b i calls, at most 2^16 in all, and there are up to 2^1335 points under other tags.  As in `leaf_chain_instance`, all that the
hypotheses leave free is arbitrary, and the whole record is shown. -/
theorem inverse_leaf_instance (s : ℕ × ℕ × ℕ) (hs : s = (39, 1296, 177) ∨ s = (36, 1392, 187)) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K), (P.na, P.k, P.ϱ) = s ∧
      (∃ x, TwoWitnesses P x) ∧
      ∀ b : ℕ → ℕ, (∀ i, 0 < b i) → b (P.q + 24) = 1 → ∑ i ∈ range 78, b i ≤ 2 ^ 16 →
      let Co := (Fin 7 → Bool) × Ans K
      let St := Fin 256 → Bool
      let Un := (Fin 7 → Bool) × St × (Fin 313 → Bool)
      let Wd := (Fin 8 → K) ⊕ K × K × K
      let J := Fin 25 × Fin 2048
      let A := LeafRounds.Col P.shape F L K
      ∀ {P0 M : Type}, Nat.card P0 ≤ 2 ^ 1335 → Finite P0 → ∀ (xi) (pick : List Co → Fin 25 → Fin 2048) (up up2)
        (col : (P0 → Ans K × Un) → (Fin 8 → K) → J → A × (Fin 5 → K) → St)
        (oth : (P0 → Ans K × Un) → (Fin 8 → K) → _ → (J → St) → List (LMsg P L M J × K) → _ → Wd),
      ∃ (Z : Sched P L J Co M (Fin 25) (Fin (2 ^ 32)) (Fin (2 ^ 16)) St (Fin 5 → K))
        (c : Chunk (Ans K × Un) Co (Fin (2 ^ 32)) (Fin (2 ^ 16)) St K)
        (Hs : (P0 → Ans K × Un) → (Fin 8 → K) → Hsh _ (Ans K × Un) (Fin (2 ^ 32)) St Wd _ _ _ St _)
        (cut : _ → (Fin (2 ^ 16) → Ans K) × Unit → _), c.n = ∑ i ∈ range Z.n, b i ∧ Reads Z c ∧
        (Z.xi = xi ∧ (∀ cs t, Z.pts cs t = (t, pick cs t)) ∧ Z.up = up ∧ Z.up2 = up2) ∧
        (∀ H0 x, (Hs H0 x).h = col H0 x ∧ (Hs H0 x).out = id ∧
          ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ c.s + 1 → (Hs H0 x).ab T d ms o = oth H0 x T d ms o) ∧
        LeafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) Hs 51200 ∧
        SpongeSizes P0 (Ans K) Un (Fin (2 ^ 32)) (Fin (2 ^ 16)) St Wd St St (Fin (2 ^ 16)) ∧
        (∀ H0 x, c.Alone (Hs H0 x) c.s fun m => .inr (m.elim Prod.snd 0)) ∧
        ∃ ps, 2 ^ 1592 ≤ Nat.card {y // ps y} ∧ ∀ H0 : P0 → Ans K × Un,
          let I := leafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) H0
          (∀ x, (I x).ps = ps) ∧ Cut I cut := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P₀, Z, -, x, cF, cL, cK, e₀, ⟨⟨pack₀, -⟩, -, num⟩, -, v⟩ :=
    leaf_built s hs
  let P : Prog F K := {P₀ with κ := fun _ => 7, κ7 := rfl}
  have e : (P.na, P.k, P.ϱ) = s := e₀
  have pack : (Fin (2 * P.na + 3) → K) ≃+ LeafRounds.Col P.shape F L K := pack₀
  have lw : ∀ η W l, P.low η W l = P₀.low η W l := fun η W l => by
    induction l with
    | zero => rfl
    | succ l ih => simp only [Prog.low, ih]; rfl
  have vv : ∀ W, P.Valid x W ↔ P₀.Valid x W := fun W =>
    ⟨fun a => ⟨by simpa only [lw] using a.off, by simpa only [lw] using a.chk, by simpa only [lw] using a.glue, a.pub⟩,
      fun a => ⟨by simpa only [lw] using a.off, by simpa only [lw] using a.chk, by simpa only [lw] using a.glue, a.pub⟩⟩
  have cp : ∀ i, 0 < P.cap i ∧ P.cap i ≤ 2 ^ 32 := fun i => by
    unfold Leaf.cap; split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨by positivity, Nat.pow_le_pow_right two_pos (show 7 + 8 ≤ 32 by omega)⟩
  refine ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance, P, e,
    ⟨x, by simp only [TwoWitnesses, vv]; exact v⟩, fun b hb b1 bs => ?_⟩
  intro Co St Un Wd J A P0 M c0 _ xi pick up up2 col oth
  have n78 : Z.n ≤ 78 := by
    simpa using Fintype.card_le_of_injective (fun i : Fin Z.n => Z.num i) fun i j e => Fin.ext (num _ i.2 _ j.2 e)
  let a := fun i => ∑ k ∈ range i, b k
  have ge : ∀ i, i ≤ a i := fun i => by simpa using card_nsmul_le_sum (range i) b 1 fun k _ => hb k
  have an : a Z.n ≤ 2 ^ 16 := (sum_le_sum_of_subset (range_mono n78)).trans bs
  have inj : ∀ i < a Z.n, ∀ j < a Z.n, Fin.ofNat (2 ^ 16) i = Fin.ofNat _ j → i = j := fun i l j l' e => by
    have : i % _ = j % _ := congrArg Fin.val e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  let Z' : Sched P L (Fin 25 × Fin 2048) Co M (Fin 25) (Fin (2 ^ 32)) (Fin (2 ^ 16)) St (Fin 5 → K) :=
    { pF := Z.pF, co := Prod.snd, xi := xi, grd := fun i y => i ≠ 0 → y.1 = fun _ => false, xt := fun _ _ => True
      tp := Z.tp, n := Z.n, htp := Z.htp, up := up, up2 := up2
      pts := fun cs => ⟨fun t => (t, pick cs t), fun _ _ e => congrArg Prod.fst e⟩
      cap := fun i ν => ν.val < P.cap (i - 1), num := Fin.ofNat _, nxt := fun _ _ => false
      key := (unif (Fin (2 * P.na + 3 + 5 - 1) → K)).map fun θ => pack.toAddMonoidHom.comp (hankel θ)
      salt := unif _, y0 := ⟨(fun _ => false, Z.co Z.y0.1), fun _ => rfl, Z.y0.2.2⟩ }
  let c : Chunk (Ans K × Un) Co (Fin (2 ^ 32)) (Fin (2 ^ 16)) St K :=
    ⟨fun j => ∃ i, j + 1 = a (i + 1), a Z.n, a (P.q + 24), Fin.ofNat _, fun _ _ => True, unif K, fun y => (y.2.1, y.1), fun y => y.2.2.1,
      (Z.co Z.y0.1, fun _ => false, fun _ => false, fun _ => false)⟩
  have cb := chain_blocks c b hb fun _ => Iff.rfl
  have : Nonempty K := ⟨0⟩
  have : Nonempty (Mask P.shape F L K) := ⟨0⟩
  have cA : Nat.card (Ans K) = 2 ^ 1024 := by rw [Nat.card_fun, cK, Nat.card_fin, ← pow_mul]
  have cS : Nat.card St = 2 ^ 256 := by rw [Nat.card_fun, Nat.card_fin]; simp
  have cU : Nat.card Un = 2 ^ 576 := by
    rw [Nat.card_prod, Nat.card_prod, cS, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]; norm_num
  have rw' : Nat.card P.shape.Rw = 16 * P.na + 4 := by
    have := Nat.card_congr pack.toEquiv
    simp only [Nat.card_prod, Nat.card_fun, cF, cL, cK, Nat.card_fin, ← pow_mul, ← pow_add] at this
    have : 128 * (2 * P.na + 3) = 16 * Nat.card P.shape.Rw + (128 + (128 + 64)) := Nat.pow_right_injective le_rfl this
    omega
  obtain ⟨g, hg⟩ := cut_le (D := (Fin (2 ^ 16) → Ans K) × Unit) (G := (Fin (2 * P.na + 3 + 5 - 1) → K) × K × Mask P.shape F L K × (Fin 25 × Fin 2048 → Fin 5 → K))
    (N := 1024 * 2 ^ 16)
    (n := 128 * (2 * P.na + 3 + 5 - 1) + (128 + (16 * P.k * (16 * P.na + 4) + (128 * P.k + (128 * P.k + 64 * (P.k + P.ϱ - 1))) + 128 * 5 * (25 * 2048))))
    (by rw [Nat.card_prod, Nat.card_fun, cA, Nat.card_fin, Nat.card_unique, mul_one, ← pow_mul])
    (by simp only [Nat.card_prod, Nat.card_fun, cF, cL, cK, rw', Nat.card_fin, ← pow_mul, ← pow_add])
    (by rcases hs with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨a, b, d⟩ := e <;> simp only [a, b, d] <;> omega)
  let Hs : (P0 → Ans K × Un) → (Fin 8 → K) → Hsh (LMsg P L M J × K) (Ans K × Un) (Fin (2 ^ 32)) St Wd J A (Fin 5 → K) St _ := fun H0 x =>
    ⟨col H0 x, fun _ => false, fun T d ms o => if ms.length = 1 then .inl x else if ms.length = c.s + 1 then
      .inr (ms.head?.elim 0 fun m => m.1.elim Prod.snd 0) else oth H0 x T d ms o, id⟩
  have al : ∀ H0 x, c.Alone (Hs H0 x) c.s fun m => .inr (m.elim Prod.snd 0) := fun _ _ => ⟨(cb _).1, fun _ _ m ms _ (l : _ = a _) =>
    (if_neg (by have := ge (P.q + 24); simp only [List.length_cons]; omega)).trans (if_pos (congrArg (· + 1) l))⟩
  have rd : Reads Z' c := by
    refine ⟨fun i => ⟨Prod.fst, ext_E fun f => ?_, fun y => imp_iff_right (Nat.succ_ne_zero i)⟩, fun i => ?_,
      ⟨fun _ h => (h rfl).elim, ⟨0, by positivity⟩, (cp _).1⟩, fun _ => ⟨⟨0, by positivity⟩, trivial⟩, fun _ _ => trivial, n78.trans (by omega)⟩
    · let ε : Ans K × Un ≃ Co × St × (Fin 313 → Bool) :=
        ⟨fun y => ((y.2.1, y.1), y.2.2), fun y => (y.1.2, y.1.1, y.2), fun _ => rfl, fun _ => rfl⟩
      rw [E_map]
      refine (E_unif_equiv ε fun y => f y.1).trans ?_
      rw [E_unif_prod]; exact E_congr _ fun y => E_const _ (f y)
    · have := Fin.card_filter_val_lt (n := 2 ^ 32) (m := P.cap i)
      rw [min_eq_right (cp i).2] at this
      exact (congrArg card (filter_congr_decidable _ _ _)).trans this
  refine ⟨Z', c, Hs, fun _ d => (pack.toAddMonoidHom.comp (hankel (g d).1), ((g d).2.1, (g d).2.2.1), (g d).2.2.2), rfl, rd,
    ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, fun _ _ _ _ a b => (if_neg a).trans (if_neg b)⟩,
    ⟨cF, cK, by simp, cS, by simp [J], fun _ _ => ⟨⟨pack, rfl⟩, rfl, fun i l j l' => inj i (l.trans_le (ge _)) j (l'.trans_le (ge _))⟩,
      fun _ _ => ⟨(cb _).2.2 0 (hb _), (cb _).2.2 0 (hb _), ⟨P.q + 24, ((sum_range_succ b _).trans (congrArg _ b1)).symm⟩, Z'.y0.2, inj⟩,
      fun H0 x => ⟨Function.Embedding.inr, al H0 x⟩⟩,
    ⟨cA, cU, cS, cS.le, by simp, cS.le, by simp, by simp, ?_⟩, al, (c.iop (Z'.iop x)).ps, ?_, fun H0 => ⟨fun _ => rfl, fun x w _ => ext_E fun f => ?_⟩⟩
  · simp only [Pts, Wd, Nat.card_sum, Nat.card_prod, cS, cK, Nat.card_fun (α := Fin 8), Nat.card_fin]
    refine (Nat.add_le_add_right (Nat.add_le_add_left c0 _) _).trans (by norm_num)
  · have p := Pr_out cK
    have q : (1 / 2 ^ 8 : ℝ) ≤ (unif (Ans K × Un)).Pr fun y => (∀ l, ¬ InL (y.1 l)) ∧ y.2.1 = fun _ => false := by
      have a : (1 / 2 : ℝ) ≤ (unif (Ans K)).Pr fun y => ∀ l, ¬ InL (y l) := by
        have := Pr_or (unif (Ans K)) (fun y => ∀ l, ¬ InL (y l)) fun y => ∃ l, InL (y l)
        have t : ((unif (Ans K)).Pr fun y => (∀ l, ¬ InL (y l)) ∨ ∃ l, InL (y l)) = 1 :=
          (E_congr _ fun y => if_pos (by by_cases h : ∃ l, InL (y l); exacts [.inr h, .inl (not_exists.mp h)])).trans (E_const _ 1)
        norm_num at p ⊢; linarith
      have b : ((unif Un).Pr fun y => y.1 = fun _ => false) = 1 / 2 ^ 7 := by rw [Pr_fst (p := (· = fun _ => false)), Pr_eq]; simp; norm_num
      rw [Pr_prod, show (1 / 2 ^ 8 : ℝ) = 1 / 2 ^ 7 * (1 / 2) by norm_num]
      refine (mul_le_mul_of_nonneg_left a (by positivity)).trans (le_of_eq ?_)
      rw [Pr, ← E_mul]
      exact E_congr _ fun y => by split_ifs with h <;> simp [h, b, Pr_false]
    replace q := q.trans (Pr_le (q := fun y => (c.iop (Z'.iop x)).ps y) _ fun y h => .inl ⟨fun _ => h.2, h.1⟩)
    rw [Pr_card, Nat.card_prod, cA, cU, le_div_iff₀ (by positivity)] at q
    have : ((2 ^ 1592 : ℕ) : ℝ) ≤ _ := le_trans (by norm_num) q
    exact_mod_cast this
  · have := congrArg (fun l => Law.E l fun q => f (pack.toAddMonoidHom.comp (hankel q.1), (q.2.1, q.2.2.1), q.2.2.2)) hg
    simp only [E_map] at this
    rw [E_map, this, E_unif_prod]
    simp only [E_unif_prod (α := K), E_unif_prod (α := Mask P.shape F L K), leafC, Chunk.iop, Chunk.prover,
      Sched.iop, Sched.prover, Z', c, E_bind, E_map, pi_unif]
    rfl
end MaskedHiding.HidingStatements
