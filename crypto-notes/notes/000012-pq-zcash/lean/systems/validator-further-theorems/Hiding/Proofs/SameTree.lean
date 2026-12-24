import Hiding.Proofs.JoinInterface
import Hiding.Proofs.ReleaseReads
import Hiding.Proofs.LinkMatrix
import Hiding.Proofs.ShownRows
import Hiding.Proofs.PlainLaw
import Hiding.Proofs.LoadBlind
import Hiding.Code.ProverSimulator
import Authority.AuthorityProofs.DeviceHop
import Hiding.Proofs.FillWitness
import Acceptance.WalletRows.Payer
/-! Modes 2 and 3 are one tree. -/
open Classical Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000
namespace ByteValidator.Mk
open SealProver Tables
attribute [local irreducible] tbOf fill2 Tables.full Tables.blind Tables.ok
/-- The prover's part of B is this code. -/
structure Is (B : Prover theZ.Files) : Prop where
  core : B.core = coreB
  sim : B.sim = simB
  ok : ∀ f l, B.ok f l → okB f l
  plain : B.plain = plainB
  places : B.places = placesS
theorem places_nd (a) : ((places a).map (· / 4)).Nodup := by
  refine List.Nodup.of_map (· / 256) ?_
  rw [places_eq, List.map_map, List.map_map, List.map_congr_left (g := Prod.fst) fun z _ => by have := (w32n a z.2).2; simp only [Function.comp]; omega, List.zipIdx_map_fst]
  exact opnL_nodup _
theorem coS_take {T : Tables} {cs : List Str} (l : cs.length = 7) (h : ∀ i < 7, T.plain (cs.take (i + 1))) : ∀ i < 7,
    T.coS (cs.take i) <+: T.coS cs ∧ (T.coS (cs.take i)).length = upto T i := fun i u => by
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [← List.take_append_drop i cs, coS, List.zipIdx_append, List.flatMap_append]
    exact List.prefix_append ..
  induction i with
  | zero => rfl
  | succ i ih =>
    have := h i (by omega)
    rw [List.take_succ_eq_append_getElem (by omega)] at this ⊢
    have e : (cs.take i).length = i := by rw [List.length_take]; omega
    simp only [plain, Bool.and_eq_true, List.length_append, e, List.length_singleton, Nat.add_sub_cancel, Option.isSome_iff_exists] at this
    obtain ⟨w, c⟩ := this.1.1
    rw [getElem!_pos _ i (by simp; omega), List.getElem_append_right e.le] at c
    rw [coS, List.zipIdx_append, List.flatMap_append, List.length_append, ← coS, ih (by omega)]
    simp only [e, Nat.sub_self, List.getElem_cons_zero] at c
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, zero_add, e, c, Option.getD_some, coin_len (by omega : i < 6) c]
    have : i < 6 := by omega
    interval_cases i <;> simp [upto] <;> omega
theorem body_eq {T : Tables} {cs : List Str} (l : cs.length = 7) (h : ∀ i < 7, T.plain (cs.take (i + 1))) (x b i) :
    (body T x b).2 (cs.take i) = if i < 7 then (shown T x b).2 (T.coS cs) i else [] := by
  simp only [body, shown, List.length_take, l]
  refine if_ctx_congr (by omega) (fun u => ?_) fun _ => rfl
  obtain ⟨⟨t, p⟩, q⟩ := coS_take l h i u
  rw [Nat.min_eq_left u.le, ← p, List.take_left' q, List.take_of_length_le q.le]
theorem rows_eq {T : Tables} (X) : T.rowsOf (cellOf X) 0 = SealProver.wR T (T.bits X) := funext₂ fun j b => by
  unfold Tables.rowsOf Tables.cel SealProver.wR Tables.bits nvP
  split_ifs with o
  · simp only [o, decide_true, Bool.true_and, Option.elim_some]; exact sum_congr rfl fun i _ => congrArg (Polynomial.C · * _) (b2_dec _).symm
  · simp [← Bool.decide_and, o, b2]
theorem fits0 {x : Stmt} (h : x.Fits) : Stmt.Fits {x with stub := zero 420} :=
  ⟨h.1, by have := h.2.1; simp only [List.map, List.cons.injEq, zero_len] at this ⊢; simp [this], h.2.2⟩
theorem ok_spec {f br s n} (h : okB f [br, s, n]) : let T := tbOf f br s; ((((T.ok ∧ T.nO ≤ 160) ∧ T.NPW = 113) ∧ T.K = n) ∧ T.full (theZ.hm f)) ∧ T.blind := by
  have a := @Bool.and_eq_true_iff
  have h1 := a.1 h; have h2 := a.1 h1.1; have h3 := a.1 h2.1; have h4 := a.1 h3.1; have h5 := a.1 h4.1
  exact ⟨⟨⟨⟨⟨h5.1, of_decide_eq_true h5.2⟩, of_decide_eq_true h4.2⟩, of_decide_eq_true h3.2⟩, h2.2⟩, h1.2⟩
/-- What Formed gives of a group. -/
theorem formed {B} (b : Is B) {c fl J} (f : Formed B c fl J) : ∀ z ∈ J.zipIdx, let x := (J.map (·.x)).headD default; let T := tbOf fl z.1.x.br z.1.x.step
    (z.2 < 8 ∧ tbOf fl x.br x.step = T) ∧ (T.nO ≤ 160 ∧ T.NPW = 113 ∧ z.1.po < 2 ^ 14464) ∧ ∃ k : T.Ok, Blind (T := T) ∧ (RelFull c (theZ.hm fl) z.1.x z.1.po z.1.w z.1.s z.1.z →
      (Tables.inner z.1.x z.1.po k).Wit (SealProver.wR T (T.bits (fill2 T.K c z.1.x z.1.po z.1.w z.1.s z.1.z)))) := by
  refine f.elim fun y ⟨e, l, f⟩ z m => ?_
  have g := f z m
  have o := b.ok _ _ g.2.2.2.2.1
  have t := Prod.mk.inj (congrArg (·.2.2.2.2.2.2) g.1)
  replace o := ok_spec o
  have k := ok_of _ o.1.1.1.1.1
  have hx : (J.map (·.x)).headD default = y.x := by simp only [List.headD_eq_head?_getD, List.head?_map, show _ = some y from e]; rfl
  exact ⟨⟨(List.snd_lt_of_mem_zipIdx m).trans_le (l.trans_le (min_le_left ..)), hx ▸ (congrArg₂ (tbOf fl) t.1 t.2).symm⟩, ⟨o.1.1.1.1.2, o.1.1.1.2, g.2.2.2.2.2.1⟩, k, blind_ok k o.2,
    fun r => (congrArg _ (rows_eq _)).mp (rowsK _ k c _ _ _ _ _ _ 0 o.1.2 (fits0 g.2.2.1) g.2.2.2.1 o.1.1.2.symm r)⟩
theorem bits_off (T : Tables) (X j c i) (h : cell T j = false) : T.bits X j c i = false := Bool.and_eq_false_imp.2 fun u => nomatch h.symm.trans u
theorem lot_co {W : Warden} {B : Prover W.Files} {fl x} {L : Lot} (h : L.Plain B fl x) : let co := Lot.co B fl x L.ans; co.length = 7 ∧ ∀ i < 7, B.plain fl x (co.take (i + 1)) :=
  ⟨(snoc_pre _ _ []).2, fun i l => by
    have := h i l
    rwa [snoc_take _ (List.take_prefix ..), List.length_take, List.length_finRange, Nat.min_eq_left l] at this⟩
theorem same_rel {B} (b : Is B) (c fl J) (g : Guard B 2 c fl J) : ∃ e : Lot ≃ Lot, ∀ L : Lot, L.Plain B fl ((J.map (·.x)).headD default) →
    release B 2 c fl L J .done = release B 3 c fl (e L) J .done := by
  have : ∀ (co : List Str) (j : Fin 8), ∃ e : (Fin 2 → Tp) ≃ (Fin 2 → Tp), (co.length = 7 ∧ ∀ i < 7, B.plain fl ((J.map (·.x)).headD default) (co.take (i + 1))) →
      ∀ y, (y, j.1) ∈ J.zipIdx → ∀ τ, let u := coreB c fl y τ; let v := simB fl y.x y.po co (e τ)
      (∀ p ∈ placesS co[6]!, u.1 p = v.1 p) ∧ ∀ i, u.2 (co.take (i + 1)) = v.2 (co.take (i + 1)) := fun co j => by
    by_cases h : (co.length = 7 ∧ ∀ i < 7, B.plain fl ((J.map (·.x)).headD default) (co.take (i + 1))) ∧ ∃ y, (y, j.1) ∈ J.zipIdx; swap
    · exact ⟨.refl _, fun u y v => absurd ⟨u, y, v⟩ h⟩
    obtain ⟨⟨l, p⟩, y, m⟩ := h
    obtain ⟨⟨-, t⟩, ⟨o, N, lt⟩, k, bl, w⟩ := formed b g.1 _ m
    simp only [b.plain, plainB, t] at p
    obtain ⟨e, he⟩ := z1 k y.x y.po _ _ (placesS co[6]!) bl N lt (plain_ok (by omega) fun i u => p i (by omega)) (bits_off _ _)
      (w (g.2 (by omega) y (List.fst_mem_of_mem_zipIdx m))) ((places_len _).trans_le (by omega)) (places_nd _) (places_lt _)
    refine ⟨(finTwoArrowEquiv _).trans (e.trans (finTwoArrowEquiv _).symm), fun _ y' m' τ => ?_⟩
    obtain rfl : y = y' := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.1 m).symm.trans (List.mk_mem_zipIdx_iff_getElem?.1 m'))
    exact ⟨(he (τ 0, τ 1)).2, fun i => (body_eq l p ..).trans ((if_ctx_congr .rfl (fun u => (he (τ 0, τ 1)).1 i (by omega)) fun _ => rfl).trans (body_eq l p ..).symm)⟩
  choose e he using this
  let E := fun A => Equiv.piCongrRight (e (Lot.co B fl ((J.map (·.x)).headD default) A))
  refine ⟨⟨fun L => {L with sy := E L.ans L.sy}, fun L => {L with sy := (E L.ans).symm L.sy}, fun L => congrArg (fun s => {L with sy := s}) (Equiv.symm_apply_apply _ _),
    fun L => congrArg (fun s => {L with sy := s}) (Equiv.apply_symm_apply _ _)⟩, fun L p => release23 L _ _ fun z m => ?_⟩
  rw [b.core, b.sim, b.places]
  exact he _ _ (lot_co p) z.1 (by rwa [Fin.val_ofNat, Nat.mod_eq_of_lt (formed b g.1 z m).1.1]) _
theorem same23 {B} (b : Is B) : Same23 B := ⟨same_rel b, fun fl q z pc _ h => by
  choose e he using devOf_Z (theZ.hm fl) z q.k
  let co := fun (L : Luck) (i : Fin 3) => (L.ans i).out [416, 816, 222][i] 1
  refine ⟨⟨fun L => {L with sy := e (co L 0) (co L 1) (co L 2) L.sy}, fun L => {L with sy := (e (co L 0) (co L 1) (co L 2)).symm L.sy},
    fun L => congrArg (fun s => {L with sy := s}) (Equiv.symm_apply_apply _ _), fun L => congrArg (fun s => {L with sy := s}) (Equiv.apply_symm_apply _ _)⟩, fun L => ?_⟩
  refine (press45 (tn := []) L q _ (he _ _ _ _) _).symm.trans ?_
  simp only [approval, press, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false, false_or, Nat.lt_irrefl, lk_pc pc.2, ← h]
  rfl⟩
end ByteValidator.Mk
#print axioms ByteValidator.Mk.same23
