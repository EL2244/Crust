import Aes256Permutation
import ShownKeyFormat
import Simulator
import AnyTableHonesty
import CompletenessAllOracles
import DeadGateWitnesses
open Finset Polynomial
namespace AesProofSig
open AesBytes
open WideWeights
attribute [local irreducible] eL linInv pack16 wL frob unpack wd evF tblS pack om xin fcl AesProofSig.fL' AesProofSig.fB AesProofSig.fC xi un16 NN
/-- The event of ls_P is inhabited (a statement with no preimage, lucky outputs). -/
theorem eventP {Y : Type} [Fintype Y] (long) (Nb : ℕ → K[X]) (hN : ∀ i, (Nb i).degree = i) (pb : Pub K LL (Fin 1024) (Fin 4) Unit Y 18 3 2 5 3)
    (hrd : ∀ j, pb.rd ((Nb (8 + 20 - 1)).map (algebraMap K LL)) j = if j = fun _ => true then 1 else 0) (w0) :
    ∃ lg H, ∃ σ : Rec 20, σ.ws 0 = w0 ∧ Logged long H σ 6 10 lg ∧ Ver long H σ 6 10 0 9 Nb pb ∧ ∀ z, ¬ ∀ i < 32, pk z i = (0 : ℕ → B) i := by
  let J : Fin 20 ↪ Fin 1024 := Fin.castLEEmb (by omega)
  obtain ⟨o, t, ρ, j⟩ := good_ex (l := 20) (hb := 10) (g1 := 0) (g := 9) (by omega) (by omega) (.inr rfl) J
  obtain ⟨H, σ, lg, a, -, -, -, b, c⟩ := any_table_P long 6 10 0 9 Nb hN pb hrd 0 0 (by simp) (by simp) w0 o t ρ J fun i => by rw [j]
  exact ⟨lg, H, σ, a, b, c, no_pre⟩
example (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) (key : ℕ → B) (ws : List K) (H : PP → OUT) (x : ℕ → ℕ)
    (hk : ∀ i < 32, pk key i = unpack (ws.getD (4 + i / 8 % 4) 0) ⟨i % 8, by omega⟩) : True := by
  obtain ⟨xc, fc, sx, sf, hx, hf⟩ := coef_ex
  obtain ⟨cf, ly, sA, sB, sC, sL, h⟩ := inst_P (N := 3328) (l := 15) (by omega) e xc fc sx sf hx hf
  obtain ⟨F, dF, rel⟩ := (h ws 0).2.2 key hk
  have _c := honest_all (fun e => 116 < lenP 22 e) 7 12 10 6 (fun i => Nc i 0 i) cantor_deg _ (h ws 0).2.1.2.2.2.1 (h ws 0).2.1.2.2.2.2
    F 0 dF (by simp) rel ws (by decide) H x
  trivial
/-- Coefficients of the polynomials of degree at most n, as joinM takes them. -/
theorem coefs (n : ℕ) : ∃ (mkL : (Fin (n + 1) → LL) →+ LL[X]) (coL : LL[X] → Fin (n + 1) → LL),
    (∀ c, (mkL c).natDegree ≤ n) ∧ ∀ R : LL[X], R.natDegree ≤ n → mkL (coL R) = R := by
  classical
  exact ⟨(ofFn (n + 1)).toAddMonoidHom, toFn (n + 1), fun c => Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) c),
    fun R h => ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le h)⟩
/-- On fmtShown at format 85: soundness, weights, simulation and join on one object. -/
example {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) (pv : Fin 3 → LL) (h2 : pv 2 = 1) (t0 : Fin 28 × Fin 2 → LL) : True := by
  have nd : ∀ i, (NN S i).natDegree = i := fun i => natDegree_eq_of_degree_eq_some (NN_deg i)
  obtain ⟨p, cl, h⟩ := fmtShown hS 1024 26 2 4 3 2 28 (by omega) (by decide) (by omega)
  extract_lets cell kp at h
  obtain ⟨-, a1, a2, a3, -, -, -, a4, a5, b1, b2, b3, b4, -, h⟩ := h
  choose xc hx using WideWeights.l_xin (cell := cell)
  choose fc hf using WideWeights.l_fcl (cell := cell)
  obtain ⟨c, h⟩ := h xc fc hx hf pv h2
  obtain ⟨z, -, -, -, -, r⟩ := h t0
  have _s := tail_list_test (Vn := Fin 1024) 1024 10 16 4 3 4 0 26 6 1 (.refl _) (by decide) _ _ _ _ c rfl rfl a1 a2 a3 a4 (fun b => (a5 b).2.2.symm ▸ (by omega : 3 < 8)) (fun _ => True)
    (fun t => NN S t) (fun _ => by unfold NN; exact NS_mon _ _ _) (fun _ => nd _) (exS 4) (exS_ok (by omega)).1 (exS_ok (by omega)).2
  classical
  obtain ⟨mkL, coL, md, mc⟩ := coefs (p.d + 3)
  have _z := z.sim (fun f F => coL (PubR.LayR.hM 3 (fun t => NN S t) (exS 4) f F)) a3
  have _j := fun k => z.joinM 3 (fun t => NN S t) (fun t => (nd t).le.trans (by omega)) (exS 4) mkL coL md mc k a4 rfl
  have _w := fun (k : CoinsR LL (Fin 1024) Unit Unit 2 5 2 4 26) kp' h => weightsShown {p with pubv := pv} lvS (fun u => wbShown cell (ixS u)) (fun u => xc (ixS u))
    (fun _ β => pack16 fun i => fc i β) k kp' _ _ _ h (fun i => (congrArg Prod.fst (b1 i)).symm) (congrArg Prod.fst b4)
  trivial
/-- The same at format 90, with masks one degree lower. -/
example {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) (pv : Fin 3 → LL) (h2 : pv 2 = 1) (t0 : Fin 28 × Fin 2 → LL) : True := by
  have nd : ∀ i, (NN S i).natDegree = i := fun i => natDegree_eq_of_degree_eq_some (NN_deg i)
  have mo : ∀ i, (NN S i).Monic := fun _ => by unfold NN; exact NS_mon _ _ _
  obtain ⟨p, cl, h⟩ := fmtShown hS 4096 18 2 4 3 2 28 (by omega) (by decide) (by omega)
  extract_lets cell kp at h
  obtain ⟨-, a1, a2, a3, -, -, -, a4, a5, -, -, -, -, -, h⟩ := h
  choose xc hx using WideWeights.l_xin (cell := cell)
  choose fc hf using WideWeights.l_fcl (cell := cell)
  obtain ⟨c, h⟩ := h xc fc hx hf pv h2
  obtain ⟨z, b1, b2, ⟨f1, f2, f3⟩, -, r⟩ := h t0
  have a2' : p.d = 37 := a2
  have hm : ∀ c, (z.mk' c).coeff p.d = c (Fin.last _) := fun c => by
    rw [b1, finsetSum_coeff, Fin.sum_univ_castSucc, sum_eq_zero fun t _ => by
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (by rw [nd]; exact t.2), smul_zero], zero_add, coeff_smul]
    exact (congrArg _ ((congrArg _ (nd _).symm).trans (mo _).coeff_natDegree)).trans (mul_one _)
  have _s := tail_list_test (Vn := Fin 4096) 4096 12 16 4 3 4 0 18 4 0 (.refl _) (by decide)
    {fm {p with pubv := pv} lvS (fun u => wbShown cell (ixS u)) (fun u => xc (ixS u)) fun _ β => pack16 fun i => fc i β with d := p.d - 1}
    _ _ _ ⟨c.1, c.2, c.3, c.4, c.5⟩ rfl rfl a1 (congrArg (· - 1) a2) a3 a4 (fun b => (a5 b).2.2.symm ▸ (by omega : 3 < 8)) (fun _ => True)
    (fun t => NN S t) (fun _ => mo _) (fun _ => nd _) (exS 4) (exS_ok (by omega)).1 (exS_ok (by omega)).2
  classical
  have _z := fun coL : LL[X] → Fin 40 → LL => z.sim_low (fun f F => coL (PubR.LayR.hM 3 (fun t => NN S t) (exS 4) f F))
    (fun w i => w i ⟨Fin.last _, show 2 ≤ p.d by omega⟩) (fun _ _ => b2 _ _ _) hm f1 (show _ + 18 + p.e = p.d by omega)
    (fun t s => by have := f3 t s; omega) a3
  have _j := fun (k : CoinsR LL (Fin 4096) Unit Unit 2 5 2 4 18) (hR : Unit → _ → Fin 40 → LL) => z.join_low k hR hm (show 1 ≤ p.e by omega) a4 rfl
  trivial
/-- The hypotheses of tail_hidden_key hold for the points of format 89, with empty constraints. -/
example {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) : True := by
  have nd : ∀ i, (NN S i).natDegree = i := fun i => natDegree_eq_of_degree_eq_some (NN_deg i)
  obtain ⟨p, cl, -, a1, a2, a3, -, -, -, a4, a5, -⟩ := fmtShown hS 4096 19 3 4 5 2 43 (by omega) (by decide) (by omega)
  have _s := tail_hidden_key (Vn := Fin 4096) (X := Unit) 4096 12 4 0 19 6 1 (.refl _) rfl
    ⟨p.x, p.hp, p.φ, 2, 4, p.d, p.e, p.z, p.ka, p.xs, p.cut, p.cut_deg, p.cut_val, p.pubv, 0, 0, 0, 0, 0, 0, 0, 0⟩ rfl rfl a1 a2 a3 a4
    (fun b => (a5 b).2.2.symm ▸ (by omega : 4 < 8)) (fun _ => True) (fun t => NN S t) (fun _ => by unfold NN; exact NS_mon _ _ _)
    (fun _ => nd _) (exS 8) (exS_ok (by omega)).1 (exS_ok (by omega)).2
  trivial
/-- For any key, the public data of fmtShown with the image of that key have a layout on which the relation holds. -/
lemma shown_honest {S : Type} [Field S] [Fintype S] [Algebra S LL] (hS : Fintype.card S = 2 ^ 16) (N l m' j e c0 rows : ℕ) (hN : N ≤ 4096)
    (set : (m', j, e, c0) ∈ [(1, 4, 1, 2), (1, 8, 0, 1), (2, 4, 3, 2), (3, 4, 5, 2)]) (hr : 55 ≤ rows * m') (key : ℕ → B) :
    ∃ (pb : PubR S LL (Fin N) (Fin 4) Unit (Fin 3) (Fin rows) (Fin j) (Fin m') 2 5 3), ∃ cell ix q, CompR pb cell ix q ∧
      (∀ i < 32, pk key i = q i) ∧ pb.n1 = 2 ∧ pb.n2 = 4 ∧ pb.e = e ∧ pb.d = m' * 8 + l + e ∧ Function.Injective pb.x ∧
      Function.Injective pb.hp ∧ (∀ b, (minpoly S (pb.z b)).natDegree = 8) ∧
      ∃ z : pb.LayR l (Fin j → {c : Fin (pb.d + 1) // c0 ≤ c} → S), ∀ f, pb.Rel (z.tbl f) := by
  obtain ⟨p, cl, h⟩ := fmtShown hS N l m' j e c0 rows hN set hr
  extract_lets cell kp at h
  obtain ⟨a0, a1, a2, a3, -, -, -, a4, a5, -, -, -, -, sat, h⟩ := h
  choose xc hx using WideWeights.l_xin (cell := cell)
  choose fc hf using WideWeights.l_fcl (cell := cell)
  let pv : Fin 3 → LL := fun c => if c = 2 then 1 else pk16 fun i => pk key (16 * c + i)
  have un : ∀ b, un16 (pk16 b) = b := by unfold un16; exact (LinearEquiv.ofBijective _ pk16_bij).symm_apply_apply
  have hq : ∀ i < 32, pk key i = q2 pv i := fun i hi => by
    simp only [q2, pv]
    rw [if_neg (fun x => by have := congrArg Fin.val x; simp only at this; omega), un]
    exact congrArg (pk key) (by simp only []; omega)
  obtain ⟨c, h⟩ := h xc fc hx hf pv rfl
  obtain ⟨z, -, -, -, -, r⟩ := h fun u => pk16 fun i => wires key (16 * (m' * u.1 + u.2) + i)
  refine ⟨_, _, _, _, c, hq, rfl, rfl, a1, a2, a3, a4, fun b => (a5 b).2.2, z, fun f => (r f).2 (sat key _ _ hq fun W hW => ?_)⟩
  simp only [cell, (a0 _).1, (a0 _).2, Nat.div_add_mod, Nat.mod_eq_of_lt hW]
/-- The hypotheses of tail_list_test hold together at format 85, with one column at each position, and the relation holds on a layout. -/
theorem format85 (key : ℕ → B) : ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : Algebra S LL)
    (pb : PubR S LL (Fin 1024) (Fin 4) Unit (Fin 3) (Fin 28) (Fin 4) (Fin 2) 2 5 3) (Bm : Fin 4 → S[X]) (ex : (Fin 28 ⊕ Fin 4) × Fin 4 → ℕ),
    ∃ cell ix q, Fintype.card S = 2 ^ 16 ∧ CompR pb cell ix q ∧ (∀ i < 32, pk key i = q i) ∧ pb.n1 = 2 ∧ pb.n2 = 4 ∧ pb.e = 3 ∧ pb.d = 45 ∧
      Function.Injective pb.x ∧ Function.Injective pb.hp ∧ (∀ b, 3 < (minpoly S (pb.z b)).natDegree) ∧
      (∀ t, (Bm t).Monic ∧ (Bm t).natDegree = t) ∧ Function.Injective ex ∧ (∀ i, ex i < 4 * 32) ∧
      (∀ p : Fin 1024, (univ.filter (id · = p)).card ≤ 1) ∧
      ∃ z : pb.LayR 26 (Fin 4 → {c : Fin (pb.d + 1) // 2 ≤ c.1} → S), ∀ f, pb.Rel (z.tbl f) := by
  obtain ⟨S, i1, i2, i3, hS⟩ := sigma_ex
  obtain ⟨pb, cell, ix, q, c, hq, a1, a2, a3, a4, a5, a6, a7, z⟩ := shown_honest hS 1024 26 2 4 3 2 28 (by omega) (by decide) (by omega) key
  exact ⟨S, i1, i2, i3, pb, fun t => NN S t, exS 4, cell, ix, q, hS, c, hq, a1, a2, a3, a4, a5, a6, fun b => by rw [a7]; omega,
    fun t => ⟨by unfold NN; exact NS_mon _ _ _, natDegree_eq_of_degree_eq_some (NN_deg _)⟩, (exS_ok (by omega)).1, (exS_ok (by omega)).2,
    fun p => card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm, z⟩
/-- The same for tail_unique_fit at format 87. -/
theorem format87 (key : ℕ → B) : ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : Algebra S LL)
    (pb : PubR S LL (Fin 1024) (Fin 4) Unit (Fin 3) (Fin 55) (Fin 8) (Fin 1) 2 5 3),
    ∃ cell ix q, Fintype.card S = 2 ^ 16 ∧ CompR pb cell ix q ∧ (∀ i < 32, pk key i = q i) ∧ pb.n1 = 2 ∧ pb.n2 = 4 ∧ pb.e = 0 ∧ pb.d = 29 ∧
      Function.Injective pb.x ∧ Function.Injective pb.hp ∧
      ∃ z : pb.LayR 21 (Fin 8 → {c : Fin (pb.d + 1) // 1 ≤ c.1} → S), ∀ f, pb.Rel (z.tbl f) := by
  obtain ⟨S, i1, i2, i3, hS⟩ := sigma_ex
  obtain ⟨pb, cell, ix, q, c, hq, a1, a2, a3, a4, a5, a6, -, z⟩ := shown_honest hS 1024 21 1 8 0 1 55 (by omega) (by decide) (by omega) key
  exact ⟨S, i1, i2, i3, pb, cell, ix, q, hS, c, hq, a1, a2, a3, a4, a5, a6, z⟩
/-- At format 85 the event that tail_list_test bounds can occur: some run is accepted, and nothing is extracted. -/
theorem event85 (k : ℕ → B) (e : Fin 1024 ↪ Fin (2 ^ 10)) : ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : Algebra S LL)
    (pb : PubR S LL (Fin 1024) (Fin 4) Unit (Fin 3) (Fin 28) (Fin 4) (Fin 2) 2 5 3) (Bm : Fin 4 → S[X]),
    ∃ ex cell ix q Dom col cb tl, CompR pb cell ix q ∧ (∀ i < 32, pk k i = q i) ∧
      let G := (pb.protoM (fun c : Fin 26 → Fin (2 ^ 10) => univ.filter fun p => ∃ i, e p = c i)
        (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ True) id col 3 Bm ex Dom cb fun f R =>
          ¬ pb.Ext id col 3 (fun t => ∀ i < 32, pk (key q (wire16 cell t)) i = q i) (pb.passM id col 3 Bm ex Dom cb f R)).gr
        [0, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6]
      Doomed G (List.replicate 18 (1 / 2 ^ 128)) ∧ Acc G tl := by
  obtain ⟨S, i1, i2, i3, pb, Bm, ex, cell, ix, q, -, c, hq, a1, a2, a3, a4, a5, a6, a7, b, he, hn, -, z, r⟩ := format85 k
  let J : Fin 26 ↪ Fin 1024 := Fin.castLEEmb (by omega)
  obtain ⟨Dom, col, cb, tl, h⟩ := eventM pb z 0 (r 0) a6 J 3 Bm (fun t => (b t).2.le.trans (by omega)) ex
    (fun c : Fin 26 → Fin (2 ^ 10) => univ.filter fun p => ∃ i, e p = c i)
    (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ True) (fun i => e (J i))
    ⟨e.injective.comp J.injective, fun i => ⟨_, rfl⟩, trivial⟩
    ((card_le_card (t := univ.map J) fun p hp => let ⟨i, hi⟩ := (mem_filter.1 hp).2
      mem_map.2 ⟨i, mem_univ _, (e.injective hi).symm⟩).trans (by simp))
    (fun t => ∀ i < 32, pk (key q (wire16 cell t)) i = q i) [0, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6]
  exact ⟨S, i1, i2, i3, pb, Bm, ex, cell, ix, q, Dom, col, cb, tl, c, hq,
    tail_list_test 1024 10 16 4 3 4 0 26 6 1 e (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 a7 (fun _ => True) Bm
      (fun t => (b t).1) (fun t => (b t).2) ex he hn Dom id col cb
      fun p => card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm, h⟩
/-- At format 87 tail_unique_fit applies, and its verifier accepts an honest run. -/
theorem accept87 (k : ℕ → B) (e : Fin 1024 ↪ Fin (2 ^ 10)) : ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : Algebra S LL)
    (pb : PubR S LL (Fin 1024) (Fin 4) Unit (Fin 3) (Fin 55) (Fin 8) (Fin 1) 2 5 3),
    ∃ cell ix q col, ∃ mask : Fin 1024 → Fin 20 → S, ∃ tl, CompR pb cell ix q ∧ (∀ i < 32, pk k i = q i) ∧
      let G := fun E => (pb.protoP (fun c : Fin 21 → Fin (2 ^ 10) => univ.filter fun p => ∃ i, e p = c i)
        (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ True) finSumFinEquiv univ col mask E).gr
        [5, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6]
      Doomed (G fun g R => ¬ ∀ i < 32, pk (key q (wire16 cell (pb.el 1 fun w => extr pb.x univ col mask g R (finSumFinEquiv w)))) i = q i)
        (List.replicate 18 (1 / 2 ^ 128)) ∧ Acc (G fun _ _ => True) tl := by
  obtain ⟨S, i1, i2, i3, pb, cell, ix, q, hS, c, hq, a1, a2, a3, a4, a5, a6, z, r⟩ := format87 k
  let J : Fin 21 ↪ Fin 1024 := Fin.castLEEmb (by omega)
  exact ⟨S, i1, i2, i3, pb, cell, ix, q, _, _, _, c, hq,
    tail_unique_fit hS 1024 10 8 8 20 21 5 6 1 _ e (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 (fun _ => True) _ _ _ _,
    (z.joinP finSumFinEquiv ⟨0, 0, 0, 0, 0, 0, 0, 0, J⟩ a6 (by simp) ((((0, 0), 0), 0), 0) (r 0) _ _ (fun i => e (J i)) univ _
      ⟨e.injective.comp J.injective, fun i => ⟨_, rfl⟩, trivial⟩ (subset_univ _) _ rfl trivial).gr _⟩
end AesProofSig
#print axioms AesProofSig.event85
#print axioms AesProofSig.accept87
#print axioms AesProofSig.eventP
#print axioms AesProofSig.format85
#print axioms AesProofSig.format87
