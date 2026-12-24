import MaskedHiding.ChainGoodCoins
import MaskedHiding.LeafCounts
/-! Non-vacuity: all hypotheses on the leaf's chain hold together. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds

/-- uniform answers with one fair bit can be cut into a uniform element of any set of 2^n elements -/
theorem cut_pow {G Val : Type} [Finite G] [Nonempty G] [Finite Val] [Nonempty Val] {n : ℕ} (h : Nat.card G = 2 ^ n)
    (bit : Val → Bool) (hb : (unif Val).map bit = unif _) :
    ∃ e : (Fin n → Val) → G, (unif _).map e = unif G := by
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin n → Bool) = Nat.card G by simp [h])
  refine ⟨fun d => e fun t => bit (d t), Top.unif_equiv e ?_⟩
  rw [← pi_unif, ← pi_map (fun _ => unif Val) fun _ => bit]; simp only [hb]; exact pi_unif

/-- For both shapes and any block counts b with one call at the step: x ranges over all statements, answers
hold 7 ground bits, eight coins and a 256-bit state, and one further key word is sent.  The first call absorbs the statement and the
step absorbs (e₂, e₁, e₃).  The reading of ξ, ζ and of the points, step 8, the column hash and the words of the other calls are arbitrary.
The adversary is shown the whole record.  Any verifier whose first call absorbs the statement fits. -/
theorem leaf_chain_instance (s : ℕ × ℕ × ℕ) (hs : s = (39, 1296, 177) ∨ s = (36, 1392, 187)) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K), (P.na, P.k, P.ϱ) = s ∧
      (∃ x, TwoWitnesses P x) ∧
      ∀ b : ℕ → ℕ, (∀ i, 0 < b i) → b (P.q + 24) = 1 →
      let Co := (Fin 7 → Bool) × Ans K
      let St := Fin 256 → Bool
      let J := Fin 25 × Fin 2048
      let A := LeafRounds.Col P.shape F L K
      let Wd := (Fin 8 → K) ⊕ K × K × K
      ∀ {P0 M Pf : Type} (xi) (pick : List Co → Fin 25 → Fin 2048) (up up2) (col : (P0 → Co × St) → (Fin 8 → K) → J → A × (Fin 5 → K) → St)
        (oth : (P0 → Co × St) → (Fin 8 → K) → _ → (J → St) → List (LMsg P L M J × K) → _ → Wd),
      ∃ (m t : ℕ) (Z : Sched P L J Co M (Fin 25) (Fin (2 ^ 32)) (Fin m) St (Fin 5 → K))
        (c : Chunk (Co × St) Co (Fin (2 ^ 32)) (Fin m) St K)
        (Hs : (P0 → Co × St) → (Fin 8 → K) → Hsh _ (Co × St) (Fin (2 ^ 32)) St Wd _ _ _ St _) (cut : _ → (Fin t → Co × St) → _) (fst : _),
        c.n = ∑ i ∈ range Z.n, b i ∧
        (c.sp = unif K ∧ (∀ i, P.κ i ≤ 15) ∧ #{ν | Z.cap 0 ν} ≤ 2 ^ 23 ∧ (∀ j, #{ν | c.cap j ν} ≤ 2 ^ 23) ∧
          ∀ H0 H0' x, (Hs H0 x).init = (Hs H0' x).init ∧ (oth H0 x = oth H0' x → (Hs H0 x).ab = (Hs H0' x).ab)) ∧ Reads Z c ∧
        (Z.xi = xi ∧ (∀ cs t, Z.pts cs t = (t, pick cs t)) ∧ Z.up = up ∧ Z.up2 = up2) ∧
        (∀ H0 x, (Hs H0 x).h = col H0 x ∧ (Hs H0 x).out = id ∧
          ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ c.s + 1 → (Hs H0 x).ab T d ms o = oth H0 x T d ms o) ∧
        LeafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) Hs 51200 ∧
        ∀ H0 : P0 → Co × St, let I := leafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) H0
          Cut I cut ∧ ∀ Vf : _ → _ → Pf → _, (∀ H0 x π, (Vf H0 x π).words [] = .inl x) → Chains I Hs Vf Prod.snd (fun _ x => x) fst := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, Z, -, x, cF, cL, cK, e, ⟨⟨pack, -⟩, -, num⟩, -, v⟩ :=
    leaf_built s hs
  let P' : Prog F K := {P with κ := fun _ => 7, κ7 := rfl}
  have lw : ∀ η W l, P'.low η W l = P.low η W l := fun η W l => by
    induction l with
    | zero => rfl
    | succ l ih => simp only [Prog.low, ih]; rfl
  have vv : ∀ W, P'.Valid x W ↔ P.Valid x W := fun W =>
    ⟨fun a => ⟨by simpa only [lw] using a.off, by simpa only [lw] using a.chk, by simpa only [lw] using a.glue, a.pub⟩,
      fun a => ⟨by simpa only [lw] using a.off, by simpa only [lw] using a.chk, by simpa only [lw] using a.glue, a.pub⟩⟩
  refine ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance, P', e,
    ⟨x, by simp only [TwoWitnesses, vv]; exact v⟩, fun b hb b1 => ?_⟩
  intro Co St J A Wd P0 M Pf xi pick up up2 col oth
  have n78 : Z.n ≤ 78 := by
    simpa using Fintype.card_le_of_injective (fun i : Fin Z.n => Z.num i) fun i j e => Fin.ext (num _ i.2 _ j.2 e)
  let a := fun i => ∑ k ∈ range i, b k
  have ge : ∀ i, i ≤ a i := fun i => by simpa using card_nsmul_le_sum (range i) b 1 fun k _ => hb k
  have inj : ∀ i < a Z.n, ∀ j < a Z.n, Fin.ofNat (a Z.n + 1) i = Fin.ofNat _ j → i = j := fun i l j l' e => by
    have : i % _ = j % _ := congrArg Fin.val e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  let Z' : Sched P' L (Fin 25 × Fin 2048) Co M (Fin 25) (Fin (2 ^ 32)) (Fin (a Z.n + 1)) St (Fin 5 → K) :=
    { pF := Z.pF, co := Prod.snd, xi := xi, grd := fun i y => i ≠ 0 → y.1 = fun _ => false, xt := fun _ _ => True
      tp := Z.tp, n := Z.n, htp := Z.htp, up := up, up2 := up2
      pts := fun cs => ⟨fun t => (t, pick cs t), fun _ _ e => congrArg Prod.fst e⟩
      cap := fun i ν => ν.val < P'.cap (i - 1), num := Fin.ofNat _, nxt := fun _ _ => false
      key := (unif (Fin (2 * P.na + 3 + 5 - 1) → K)).map fun θ => pack.toAddMonoidHom.comp (hankel θ)
      salt := unif _, y0 := ⟨(fun _ => false, Z.co Z.y0.1), fun _ => rfl, Z.y0.2.2⟩ }
  let c : Chunk (Co × St) Co (Fin (2 ^ 32)) (Fin (a Z.n + 1)) St K :=
    ⟨fun j => ∃ i, j + 1 = a (i + 1), a Z.n, a (P.q + 24), Fin.ofNat _, fun _ ν => ν.val = 0, unif K, Prod.fst,
      Prod.snd, (Z'.y0.1, fun _ => false)⟩
  have cb := chain_blocks c b hb fun _ => Iff.rfl
  have p2 : ∀ {α β : Type}, (∃ n, Nat.card α = 2 ^ n) → (∃ n, Nat.card β = 2 ^ n) → ∃ n, Nat.card (α × β) = 2 ^ n :=
    fun ⟨n, a⟩ ⟨m, b⟩ => ⟨n + m, by rw [Nat.card_prod, a, b, pow_add]⟩
  have pf : ∀ {α β : Type} [Finite α], (∃ n, Nat.card β = 2 ^ n) → ∃ n, Nat.card (α → β) = 2 ^ n :=
    fun ⟨n, a⟩ => ⟨_, by rw [Nat.card_fun, a, ← pow_mul]⟩
  have k2 : ∃ n, Nat.card K = 2 ^ n := ⟨_, cK⟩
  obtain ⟨t, ht⟩ : ∃ n, Nat.card ((Fin (2 * P.na + 3 + 5 - 1) → K) × K × Mask P'.shape F L K ×
      (Fin 25 × Fin 2048 → Fin 5 → K)) = 2 ^ n :=
    p2 (pf k2) (p2 k2 (p2 (p2 (pf (pf ⟨_, cF⟩)) (p2 (pf k2) (p2 (pf k2) (pf ⟨_, cL⟩)))) (pf (pf k2))))
  have : Nonempty K := ⟨0⟩
  have : Nonempty (Mask P'.shape F L K) := ⟨0⟩
  obtain ⟨g, hg⟩ := cut_pow ht (fun y : Co × St => y.2 0) (ext_E fun f => by
    have := E_pi_coord (fun _ : Fin 256 => unif Bool) 0 f
    rw [pi_unif] at this
    rw [E_map, E_unif_prod]; exact (E_congr _ fun _ => this).trans (E_const _ _))
  have cp : ∀ i, 0 < P'.cap i ∧ P'.cap i ≤ 2 ^ 32 := fun i => by
    unfold Leaf.cap; split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨by positivity, Nat.pow_le_pow_right two_pos (show 7 + 8 ≤ 32 by omega)⟩
  refine ⟨_, t, Z', c, fun H0 x => ⟨col H0 x, fun _ => false, fun T d ms o => if ms.length = 1 then .inl x else if ms.length = c.s + 1 then
      .inr (ms.head?.elim 0 fun m => m.1.elim Prod.snd 0) else oth H0 x T d ms o, id⟩,
    fun _ d => (pack.toAddMonoidHom.comp (hankel (g d).1), ((g d).2.1, (g d).2.2.1), (g d).2.2.2),
    fun _ x w => w = .inl x, rfl, ⟨rfl, fun _ => show 7 ≤ 15 by omega,
      ((congrArg card (filter_congr_decidable _ _ _)).trans (Fin.card_filter_val_lt (n := 2 ^ 32) (m := P'.cap 0))).le.trans
        ((min_le_right _ _).trans (by unfold Leaf.cap; rw [if_neg (by omega)]; exact (by norm_num : 2 ^ (7 + 8) ≤ 2 ^ 23))),
      fun _ => (card_le_one.mpr fun _ a _ b => by
        simp only [mem_filter, mem_univ, true_and] at a b; exact Fin.ext (Eq.trans a (Eq.symm b))).trans
        (by norm_num), fun _ _ _ => ⟨rfl, fun e => by simp only [e]⟩⟩,
    ⟨fun i => ⟨Prod.fst, ext_E fun f => by rw [E_map, E_unif_prod]; exact E_congr _ fun y => E_const _ (f y),
      fun y => imp_iff_right (Nat.succ_ne_zero i)⟩, fun i => ?_, ⟨fun _ h => (h rfl).elim, ⟨0, by positivity⟩, (cp _).1⟩,
      fun _ => ⟨⟨0, by positivity⟩, rfl⟩, fun _ _ => trivial, n78.trans (by omega)⟩,
    ⟨rfl, fun _ _ => rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, fun _ _ _ _ a b => (if_neg a).trans (if_neg b)⟩,
    ⟨cF, cK, by simp, by simp [St], by simp [J], fun _ _ => ⟨⟨pack, rfl⟩, rfl, fun i l j l' =>
      inj i (l.trans_le (ge _)) j (l'.trans_le (ge _))⟩, fun _ _ => ⟨(cb _).2.2 0 (hb _), (cb _).2.2 0 (hb _),
        ⟨P.q + 24, ((sum_range_succ b _).trans (congrArg _ b1)).symm⟩, Z'.y0.2, inj⟩,
      fun _ _ => ⟨Function.Embedding.inr, (cb _).1, fun _ _ m ms _ (l : _ = a _) => (if_neg (by
        have := ge (P.q + 24); simp only [List.length_cons]; omega)).trans (if_pos (congrArg (· + 1) l))⟩⟩,
    fun H0 => ⟨fun x w _ => ext_E fun f => ?_, fun _ hV => ⟨fun _ => rfl, fun _ _ => inj, fun _ _ _ _ _ _ => rfl,
      hV, fun _ _ _ _ _ a b => Sum.inl.inj (a.symm.trans b)⟩⟩⟩
  · have := Fin.card_filter_val_lt (n := 2 ^ 32) (m := P'.cap i)
    rw [min_eq_right (cp i).2] at this
    exact (congrArg card (filter_congr_decidable _ _ _)).trans this
  · have := congrArg (fun l => Law.E l fun q => f (pack.toAddMonoidHom.comp (hankel q.1), (q.2.1, q.2.2.1), q.2.2.2)) hg
    simp only [E_map] at this
    rw [E_map, this, E_unif_prod]
    simp only [E_unif_prod (α := K), E_unif_prod (α := Mask P'.shape F L K), leafC, Chunk.iop, Chunk.prover,
      Sched.iop, Sched.prover, Z', c, E_bind, E_map, pi_unif]
    rfl
end MaskedHiding.HidingStatements
