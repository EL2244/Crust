import MaskedHiding.CallCountStatements
import MaskedHiding.LeafChainInstance
/-! The simulator's calls for the wallet proof on the chain, with seeds squeezed from the first coin. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law LeafRounds

/-- Chains speaks of the calls only, so it does not depend on the protocol under them. -/
theorem Chains.under {X P0 Pf Id Val Co Nn Sn St Wd Rc Sp W Ω Msg J A V Z : Type} [LinearOrder Nn] [AddCommGroup A]
    [AddCommGroup V] [Fintype J] {c : Chunk Val Co Nn Sn St Sp} {I : X → Iop W Ω Msg Co Nn Sn St J A V}
    {Hs : (P0 → Val) → X → Hsh (Msg × Sp) Val Nn St Wd J A V Z Rc} {Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd} {nxt ι fst}
    (k : Chains (Id := Id) (fun x => c.iop (I x)) Hs Vf nxt ι fst) (I' : X → Iop W Ω Msg Co Nn Sn St J A V) :
    Chains (fun x => c.iop (I' x)) Hs Vf nxt ι fst :=
  ⟨fun x => show c.nxt = nxt from k.nxt x,
    fun x x' => show ∀ i < c.n, ∀ j < c.n, c.num i = c.num j → i = j from k.num x x', k.prv, k.ver, k.start⟩

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] {X P0 Val Co M T Nn Sn St Wd Dg Rc J Sp Sd V : Type}

/-- how ξ, ζ and the words of step 8 read the seeds -/
structure Seeds (P : Prog F K) (L Co M T Sd : Type) where
  xi : Sd → Fin P.ϱ → L × L
  up : Option Sd → List Co → (P.shape.Pl → K) → M
  up2 : Option Sd → List Co → (P.shape.Pl → K) → (P.shape.P0 → L) → (T → LeafRounds.Col P.shape F L K) → M

/-- Z with seeds σ y, for the first answer y -/
def LeafRounds.Sched.seeded {P : Prog F K} [AddCommGroup V] (Z : Sched P L J Co M T Nn Sn St V)
    (S : Seeds P L Co M T Sd) (σ : Co → Sd) : Sched P L J Co M T Nn Sn St V :=
  {Z with
    xi := fun y => S.xi (σ y)
    up := fun cs => S.up ((cs.reverse[0]?).map σ) cs
    up2 := fun cs => S.up2 ((cs.reverse[0]?).map σ) cs}

variable [Finite F] [Finite L] [Finite K]

theorem seeded_msg {P : Prog F K} [AddCommGroup V] (Z : Sched P L J Co M T Nn Sn St V) (S : Seeds P L Co M T Sd)
    {σ σ' : Co → Sd} (x md u m) {cs : List Co} (h : (cs.reverse[0]?).map σ = (cs.reverse[0]?).map σ') :
    ((Z.seeded S σ).prover x md u).msg m cs = ((Z.seeded S σ').prover x md u).msg m cs := by
  have e1 : (Z.seeded S σ).xiOf cs = (Z.seeded S σ').xiOf cs := by
    unfold Sched.xiOf
    revert h
    cases cs.reverse[0]? with
    | none => exact fun _ => rfl
    | some y => exact fun h => congrArg S.xi (Option.some.inj h)
  have e2 : (Z.seeded S σ).up cs = (Z.seeded S σ').up cs := congrArg (S.up · cs) h
  have e3 : (Z.seeded S σ).up2 cs = (Z.seeded S σ').up2 cs := congrArg (S.up2 · cs) h
  simp only [Sched.prover, Sched.out, e1, e2, e3]
  rfl

omit [Finite F] [Finite L] [Finite K] in
theorem fed_first {α : Type} (c : Chunk Val Co Nn Sn St Sp) {σ σ' : Co → Sd} {f g : List Val → α}
    (h : ∀ cs, ((c.coins cs).reverse[0]?).map σ = ((c.coins cs).reverse[0]?).map σ' → f cs = g cs) :
    ∀ cs, ((c.coins cs).reverse[0]?).map σ = ((c.coins cs).reverse[0]?).map σ' → f cs :: fed f cs = g cs :: fed g cs
  | [], e => by rw [h [] e]; rfl
  | y :: l, e => by
    rw [h _ e]
    refine congrArg _ (fed_first c h l ?_)
    rw [c.coins_cons] at e
    split_ifs at e
    · rcases k : c.coins l with _ | ⟨a, t⟩
      · rfl
      · rwa [k, List.reverse_cons, List.getElem?_append_left (by simp)] at e
    · exact e

namespace HidingStatements
variable [IsScalarTower (ZMod 2) F K] [Fintype T] [LinearOrder Nn] [Fintype Nn] [Fintype J] [Finite Val] [Nonempty Val]

/-- Sim makes fewer than 2^33 calls for a wallet proof.  Caps are those of the nonce rule, with at most 15 ground
bits; the chain has at most 300 calls and the table 51,200 columns; a column's hash takes 16 calls, the seeds 64,
and the first state, the words of a call and the shown record 2^16 each. -/
theorem leaf_sim_calls (P : X → Prog F K) (st : X → Fin 8 → K)
    (Z : ∀ x, Sched (P x) L J Co M T Nn Sn St (Fin 5 → K)) (c : X → Chunk Val Co Nn Sn St Sp)
    (S : ∀ x, Seeds (P x) L Co M T Sd) (sq : (P0 → Val) → X → Co → Sd)
    (Hs : (P0 → Val) → ∀ x, Hsh (LMsg (P x) L M J × Sp) Val Nn St Wd J (LeafRounds.Col (P x).shape F L K) (Fin 5 → K) Dg Rc)
    (x : X) (r : ∀ i, #{ν | (Z x).cap (i + 1) ν} = (P x).cap i) (hκ : ∀ i, (P x).κ i ≤ 15) (h0 : #{ν | (Z x).cap 0 ν} ≤ 2 ^ 23)
    (hc : ∀ j, #{ν | (c x).cap j ν} ≤ 2 ^ 23) (hn : (c x).n ≤ 300) (hJ : Fintype.card J ≤ 51200) :
    let H0 := fun (H : Pts P0 St Wd Sn Nn → Val) p => H (.inl p)
    let I := leafC P st (fun H0 x => (Z x).seeded (S x) (sq H0 x)) fun _ => c
    (∀ j a, ∃ G, Computes 16 G fun H => ret ((Hs (H0 H) x).h j a)) →
    (∀ y, ∃ G, Computes 64 G fun H => ret (sq (H0 H) x y)) →
    (∃ G, Computes (2 ^ 16) G fun H => ret (Hs (H0 H) x).init) →
    (∀ T d ms o, ∃ G, Computes (2 ^ 16) G fun H => ret ((Hs (H0 H) x).ab T d ms o)) →
    (∀ a, ∃ G, Computes (2 ^ 16) G fun H => ret ((Hs (H0 H) x).out a)) →
    ∀ s, ∃ G, Computes (7 * 2 ^ 30) G fun H => simL (I (H0 H)) Hs H s x := by
  intro H0 I hh hq hi ha ho s
  let I₀ := (c x).iop ((Z x).iop (st x))
  let w := fun j => #{ν | I₀.cap j ν}
  have hw : ∀ j, w j ≤ 2 ^ 23 + if (c x).last j ∧ (c x).cnt j = (P x).q + 17 then 2 ^ 32 else 0 := fun j => by
    by_cases l : (c x).last j
    · have e : w j = #{ν | (Z x).cap ((c x).cnt j) ν} := by simp only [w, I₀, Chunk.iop, Sched.iop, if_pos l]
      rw [e]
      rcases k : (c x).cnt j with _ | i
      · exact h0.trans (Nat.le_add_right _ _)
      · rw [r i, Leaf.cap]
        split_ifs with a b b
        · omega
        · exact (b ⟨l, by omega⟩).elim
        · exact (Nat.pow_le_pow_right two_pos (by have := hκ i; omega)).trans (Nat.le_add_right _ _)
        · exact Nat.pow_le_pow_right two_pos (by have := hκ i; omega)
    · have e : w j = #{ν | (c x).cap j ν} := by simp only [w, I₀, Chunk.iop, if_neg l]
      exact e ▸ (hc j).trans (Nat.le_add_right _ _)
  have one : #{j ∈ range (c x).n | (c x).last j ∧ (c x).cnt j = (P x).q + 17} ≤ 1 :=
    card_le_one.mpr fun i a j b => (c x).cnt_inj (mem_filter.mp a).2.1 (mem_filter.mp b).2.1
      ((mem_filter.mp a).2.2.trans (mem_filter.mp b).2.2.symm)
  have tot : ∑ j ∈ range (c x).n, (w j + 2 ^ 16 + 2 * 64) ≤ 300 * (2 ^ 23 + 2 ^ 16 + 2 * 64) + 2 ^ 32 := by
    refine (sum_le_sum fun j _ => show _ ≤ (2 ^ 23 + 2 ^ 16 + 2 * 64) +
      if (c x).last j ∧ (c x).cnt j = (P x).q + 17 then 2 ^ 32 else 0 by have := hw j; omega).trans ?_
    rw [sum_add_distrib, sum_const, card_range, ← sum_filter, sum_const, smul_eq_mul, smul_eq_mul]
    exact add_le_add (Nat.mul_le_mul_right _ hn) ((Nat.mul_le_mul_right _ one).trans (one_mul _).le)
  refine Comp.mono (extraction_sim_calls I Hs x I₀ (w := w) (cd := 64) (fun _ => rfl) hh hi ha ho (fun y ω cs => ?_)
    (fun i => ⟨(univ.filter (I₀.cap i)).toList, (length_toList _).le, fun ν a => by simpa using a⟩) s) ?_
  · let v : (Co → Sd) → List (LMsg (P x) L M J × Sp) := fun σ => (((c x).iop (((Z x).seeded (S x) σ).iop (st x))).Ps y).view ω cs
    have e : ∀ σ σ' : Co → Sd, (((c x).coins cs).reverse[0]?).map σ = (((c x).coins cs).reverse[0]?).map σ' →
        v σ = v σ' := fun σ σ' => fed_first (c x) (σ := σ) (σ' := σ') (fun cs h => congrArg (·, ω.1)
      (seeded_msg (Z x) (S x) (σ := σ) (σ' := σ') (st x) (some ((Z x).co ((c x).dec y) 0)) 0 ω.2 h)) cs
    show Comp 64 fun H => ret ((I₀.Ps y).col ω, v (sq (H0 H) x), I₀.pass cs, I₀.go cs)
    rcases k : ((c x).coins cs).reverse[0]? with _ | z
    · obtain ⟨G⟩ : Nonempty (P0 → Val) := inferInstance
      convert Comp.pure 64 ((I₀.Ps y).col ω, v (sq G x), I₀.pass cs, I₀.go cs) using 5 with H
      exact e _ _ (by rw [k]; rfl)
    · convert Comp.seq (hq z) fun a => Comp.pure 0 ((I₀.Ps y).col ω, v (fun _ => a), I₀.pass cs, I₀.go cs)
        using 5 with H
      exact e _ _ (by rw [k]; rfl)
  · have := Nat.mul_le_mul_right 16 hJ
    have : I₀.n = (c x).n := rfl
    rw [this]; omega

/-- At both shapes the hypotheses of leaf_sim_calls hold together with those on the chain.  Each message but the step's
takes three calls.  Each column's digest and the seeds are read from H, the seeds as one answer, and the words of calls read nothing
from it.  Any verifier whose first call absorbs the statement fits. -/
theorem leaf_sim_closed (s : ℕ × ℕ × ℕ) (hs : s = (39, 1296, 177) ∨ s = (36, 1392, 187)) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K), (P.na, P.k, P.ϱ) = s ∧ (∃ x, TwoWitnesses P x) ∧
      let Co := (Fin 7 → Bool) × Ans K
      let St := Fin 256 → Bool
      let J := Fin 25 × Fin 2048
      ∀ {P0 M Pf : Type} (pc : J → LeafRounds.Col P.shape F L K × (Fin 5 → K) → P0) (ps : Co → P0)
        (S : Seeds P L Co M (Fin 25) (Co × St)),
      ∃ (m : ℕ) (Z : Sched P L J Co M (Fin 25) (Fin (2 ^ 32)) (Fin m) St (Fin 5 → K))
        (c : Chunk (Co × St) Co (Fin (2 ^ 32)) (Fin m) St K)
        (Hs : (P0 → Co × St) → (Fin 8 → K) → Hsh _ (Co × St) (Fin (2 ^ 32)) St ((Fin 8 → K) ⊕ K × K × K) _ _ _ St _),
        let Zs := fun (H0 : P0 → Co × St) (_ : Fin 8 → K) => Z.seeded S fun y => H0 (ps y)
        c.n = ∑ i ∈ range Z.n, (if i = P.q + 24 then 1 else 3) ∧ Reads Z c ∧
        (∀ H0 x, (Hs H0 x).h = (fun j a => (H0 (pc j a)).2) ∧ (Hs H0 x).out = id) ∧
        LeafC (fun _ => P) id Zs (fun _ _ => c) Hs 51200 ∧
        (∃ fst, ∀ H0, ∀ Vf : _ → _ → Pf → _, (∀ H0 x π, (Vf H0 x π).words [] = .inl x) →
          Chains (leafC (fun _ => P) id Zs (fun _ _ => c) H0) Hs Vf Prod.snd (fun _ x => x) fst) ∧
        ∀ x s, ∃ G, Computes (7 * 2 ^ 30) G fun H =>
          simL (leafC (fun _ => P) id Zs (fun _ _ => c) fun p => H (.inl p)) Hs H s x := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, e, v, k⟩ := leaf_chain_instance s hs
  refine ⟨F, L, K, _, _, _, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance, P, e, v, ?_⟩
  intro Co St J P0 M Pf pc ps S
  let y : Co × St := (⟨fun _ => false, 0⟩, fun _ => false)
  have : Nonempty (Co × St) := ⟨y⟩
  obtain ⟨m, t, Z, c, Hs, cut, fst, n, ⟨_, hκ, h0, hc, fx⟩, r, _, o, h, ch⟩ :=
    k (fun i => if i = P.q + 24 then 1 else 3) (fun i => by split_ifs <;> omega) (if_pos rfl) (P0 := P0) (M := M)
      (Pf := Pf) (fun _ => S.xi y) (fun _ _ => 0) (S.up none) (S.up2 none) (fun H0 _ j a => (H0 (pc j a)).2)
      fun _ x _ _ _ _ => .inl x
  refine ⟨m, Z, c, Hs, n, r, fun H0 x => ⟨(o H0 x).1, (o H0 x).2.1⟩,
    ⟨h.hF, h.hK, h.hT, h.hD, h.hn, fun a x => ⟨(h.built a x).key, (h.built a x).salt, (h.built a x).num⟩,
      fun a x => ⟨(h.fits a x).n, (h.fits a x).s, (h.fits a x).last, (h.fits a x).y0, (h.fits a x).num⟩, h.step⟩,
    ⟨fst, fun H0 Vf a => Chains.under (c := c) (I := Z.iop) ((ch H0).2 Vf a)
      (Z.seeded S fun y => H0 (ps y)).iop⟩,
    fun x => leaf_sim_calls (fun _ => P) id (fun _ => Z) (fun _ => c) (fun _ => S) (fun H0 _ y => H0 (ps y)) Hs x r.cap hκ h0 hc
      ?_ h.hn (fun j a => ?_) (fun z => ?_) ?_ (fun T d ms u => ?_)
      fun a => ?_⟩
  · rw [n]
    refine (sum_le_card_nsmul _ _ 3 fun i _ => by split_ifs <;> omega).trans ?_
    have := r.n
    rw [card_range, smul_eq_mul]; omega
  · simp only [(o _ x).1]
    exact Comp.call (c := 15) (Sum.inl (pc j a)) (f := fun b _ => ret b.2) fun b : Co × St => Comp.pure 15 b.2
  · exact Comp.call (c := 63) (Sum.inl (ps z)) (f := fun b _ => ret b) fun b : Co × St => Comp.pure 63 b
  · simp only [fun H0 => (fx H0 (fun _ => y) x).1]
    exact Comp.pure _ _
  · simp only [fun H0 => (fx H0 (fun _ => y) x).2 rfl]
    exact Comp.pure _ _
  · simp only [(o _ x).2.1]
    exact Comp.pure _ _
end HidingStatements
end MaskedHiding
#print axioms MaskedHiding.HidingStatements.leaf_sim_closed
