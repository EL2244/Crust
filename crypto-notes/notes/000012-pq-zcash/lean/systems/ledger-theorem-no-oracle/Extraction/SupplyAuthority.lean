import Extraction.Hit
import Extraction.Ledger
/-! Supply and authority: the example ledger wired into the ledger theorem. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
open Ledger
variable {S : Sys}

/-- The ledger's tagged calls are encoded injectively as inputs of the one function h. -/
structure Enc (S : Sys) (L : Ledger S.Hash) where
  enc : L.Cl → S.Str
  inj : Function.Injective enc
  h_eq : ∀ c, L.h c = S.h (enc c)
/-- z holds a collision of h. -/
def Found (S : Sys) (z : Option (S.Str × S.Str)) : Prop := ∃ x, z = some x ∧ Coll S.h x
theorem Enc.found {L : Ledger S.Hash} (e : Enc S L) {C : List L.Cl} (h : ¬ NoColl L.h C) :
    Found S (search S.h (C.map e.enc)) :=
  search_spec _ _ fun hn => h fun a ha b hb x => e.inj (hn _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    (by rw [← e.h_eq, ← e.h_eq, x]))

/-- The supply side of a run: ledger, claims, and the spend proofs that the reader returns. -/
structure Supply {t : Tree S.Query S.Ans} (G : Game S t) (L : Ledger S.Hash) extends Enc S L where
  tx : S.Stmt → L.Tx
  wit : S.Wit → L.SpendWit
  txs : t.Run → List L.Tx
  snaps : t.Run → List (List S.Hash)
  claims : t.Run → List L.Note
  spends : t.Run → List S.Proof
  /-- every transaction has its spend proof -/
  cover : ∀ H, G.Acc H → G.Reader H → (spends H).map (fun π => tx π.x) = txs H
  /-- the relation of a spend proof -/
  rel : ∀ H, ∀ π ∈ spends H, ∀ w, π.Witness w → Spend (tx π.x) (wit w)

namespace Supply
variable {t : Tree S.Query S.Ans} {G : Game S t} {L : Ledger S.Hash} (P : Supply G L)
def Sup (H : t.Run) : Prop := G.Acc H ∧ Ledger.Sup (P.txs H) (P.snaps H) (P.claims H)
/-- Brk: list the calls of the validator, the claims and the witnesses, and look for equal outputs. -/
noncomputable def brk (H : t.Run) (w : S.Proof → Option S.Wit) : Option (S.Str × S.Str) :=
  search S.h ((calls (P.snaps H) (P.claims H) ((P.spends H).filterMap fun π => (w π).map P.wit)).map P.enc)
/-- C* = C and no hits. -/
noncomputable def toBreak : Break S t.Run := ⟨_, Found S, some, fun x h => ⟨x, rfl, h⟩, P.brk, fun _ _ => False⟩

theorem brk_found {H : t.Run} (rd : G.Reader H) (hs : P.Sup H) (w : S.Proof → Option S.Wit)
    (hw : ∀ π ∈ P.spends H, ∃ z, w π = some z ∧ π.Witness z) : Found S (P.brk H w) := by
  have : ∀ l : List S.Proof, l ⊆ P.spends H → ∃ es : List L.Entry, es.map (·.tx) = l.map (fun π => P.tx π.x) ∧
      es.map (·.w) = l.filterMap (fun π => (w π).map P.wit) ∧ ∀ e ∈ es, Spend e.tx e.w := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, rfl, by simp⟩
    | cons π l ih =>
      intro sub
      obtain ⟨hπ, sub⟩ := List.cons_subset.mp sub
      obtain ⟨es, e1, e2, e3⟩ := ih sub
      obtain ⟨z, hz, wz⟩ := hw π hπ
      exact ⟨⟨P.tx π.x, P.wit z⟩ :: es, by simp [e1], by simp [e2, hz],
        List.forall_mem_cons.mpr ⟨P.rel H π hπ z wz, e3⟩⟩
  obtain ⟨es, e1, e2, e3⟩ := this _ (List.Subset.refl _)
  obtain ⟨acc, s1, s2, s3⟩ := hs
  rw [← P.cover H acc rd, ← e1] at s1 s2 s3
  exact P.found fun hC => absurd s3 (not_lt.mpr (ledger_lemma es _ _ e3 s1 s2 (e2 ▸ hC)).2.2.2.2)
end Supply

/-! ### Authority -/
section auth
variable (L : Ledger S.Hash) [Fintype L.Key] [Nonempty L.Key] (U : ℕ)
abbrev Keys := Fin U → L.Key
variable {L U}
noncomputable abbrev keyAt (i : Fin (Fintype.card (Keys L U))) : Keys L U := (Fintype.equivFin _).symm i
/-- The challenger first draws uniform keys; nx k is the rest of the simulated game. -/
noncomputable abbrev keyTree (nx : Keys L U → Tree S.Query S.Ans) : Tree S.Query S.Ans :=
  .coin (Fintype.card (Keys L U)) (Law.uniform _) fun i => nx (keyAt i)
def Tau.port {Port Hash Nonce Msg : Type} : Tau Port Hash Nonce Msg → Port
  | .first y _ _ => y
  | .next τ _ _ => τ.port

/-- The authority side of a run of the simulated game. -/
structure AuthData {nx : Keys L U → Tree S.Query S.Ans} (G : Game S (keyTree nx)) extends Enc S L where
  stmt : S.Stmt → L.Tx × ℕ
  port : S.Port → S.Hash
  wit : S.Wit → L.Key × S.Hash
  txs : (keyTree nx).Run → List L.Tx
  /-- the adversary names j, o, tx, i -/
  (j : (keyTree nx).Run → Fin U) (o : (keyTree nx).Run → L.Note) (item : (keyTree nx).Run → L.Tx × ℕ)
  Rev : (keyTree nx).Run → Fin U → Prop
  logged : (keyTree nx).Run → List ((L.Tx × ℕ) × L.Note)
  /-- the first-round tries of Sim: statement, note of the request, τ_1 -/
  tries : (keyTree nx).Run → List (S.Stmt × L.Note × Tau S.Port S.Hash S.Nonce S.Msg)
  /-- approval i of tx as the reader returns it, with the label (ak_j, α(o)) -/
  appr : (keyTree nx).Run → S.Proof

namespace AuthData
variable {nx : Keys L U → Tree S.Query S.Ans} {G : Game S (keyTree nx)} (A : AuthData G) (H : (keyTree nx).Run)
noncomputable def sk (H : (keyTree nx).Run) : Keys L U := keyAt H.1
noncomputable def ak (H : (keyTree nx).Run) (j : Fin U) : S.Hash := L.h (.c1 (sk H j))
def Thf : Prop := G.Acc H ∧ (A.item H).1 ∈ A.txs H ∧ (A.o H).ak = ak H (A.j H) ∧
  (A.item H).1.nfs[(A.item H).2]? = some (A.o H).nf ∧ ¬ A.Rev H (A.j H) ∧ (A.item H, A.o H) ∉ A.logged H
def Touched : Prop := ∃ e ∈ A.tries H, e.1 = (A.appr H).x ∧ S.D (A.appr H).id 0 e.2.2 = (A.appr H).d 0
/-- None of the three cases that the main run settles. -/
def Plain : Prop := Function.Injective (ak H) ∧ A.port (A.appr H).y = (A.o H).y ∧ ¬ A.Touched H
def CutColl : Prop := Coll (fun c => L.cut (L.h c)) (.c6 (A.port (A.appr H).y), .c6 (A.o H).y)
def DigColl : Prop := ∃ e ∈ A.tries H, Coll (S.D (A.appr H).id 0) ((A.appr H).τ 0, e.2.2)
def Short : Prop := ¬ Function.Injective (sk H) ∨ A.CutColl H ∨ A.DigColl H
/-- The calls that Brk lists on Thf. -/
noncomputable def calls (w : Option (L.Key × S.Hash)) : List L.Cl :=
  List.ofFn (fun j => .c1 (sk H j)) ++ (A.o H).calls ++ (A.tries H).flatMap (·.2.1.calls) ++
    w.elim [] fun w => [.c5 (L.h (.c1 w.1)) w.2, .c1 w.1]
/-- C* = C. On Thf, Brk searches the calls and also outputs the witness's key; otherwise it runs brk'. -/
noncomputable def toBreak (brk' : (keyTree nx).Run → (S.Proof → Option S.Wit) → Option (S.Str × S.Str)) :
    Break S (keyTree nx).Run where
  Sol := Option (S.Str × S.Str) × Option L.Key
  Solved z := Found S z.1
  emb x := (some x, none)
  emb_ok x h := ⟨x, rfl, h⟩
  brk H w := if A.Thf H then (search S.h ((A.calls H ((w (A.appr H)).map A.wit)).map A.enc),
    (w (A.appr H)).map fun z => (A.wit z).1) else (brk' H w, none)
  Hit H z := z.2 = some (sk H (A.j H))

/-- The rules of the simulated game. -/
structure Rules : Prop where
  tries : ∀ H, ∀ e ∈ A.tries H, (A.stmt e.1, e.2.1) ∈ A.logged H ∧ A.port e.2.2.port = e.2.1.y
  read : ∀ H, A.Thf H → G.Reader H → A.stmt (A.appr H).x = A.item H ∧ (A.appr H).Check ∧
    Tie (A.item H).1 (A.item H).2 (A.port (A.appr H).y)
  rel : ∀ H w, (A.appr H).Witness w → Approval (A.port (A.appr H).y) (A.wit w)
  label : ∀ H, (A.appr H).β = some (A.enc (.c5 (A.o H).ak (A.o H).α))
  /-- the selection: the approval on Thf outside the three cases, and no other labelled proof -/
  select : ∀ H, A.Thf H → A.Plain H → A.appr H ∈ G.Sel H
  only : ∀ H, ∀ π ∈ G.Sel H, π.β ≠ none → π = A.appr H ∧ A.Thf H ∧ A.Plain H
  /-- M reads sk_j only for ak_j and Reveal(j) -/
  blind : ∀ j i i', (∀ j' ≠ j, keyAt i j' = keyAt i' j') → L.h (.c1 (keyAt i j)) = L.h (.c1 (keyAt i' j)) →
    Tree.Same (nx (keyAt i)) (fun H => if A.Rev ⟨i, H⟩ j then none else some (G.line.Out ⟨i, H⟩))
      (nx (keyAt i')) fun H => if A.Rev ⟨i', H⟩ j then none else some (G.line.Out ⟨i', H⟩)

omit H
variable {A}
theorem witnessed (R : A.Rules) (Win' : (keyTree nx).Run → Prop) (brk') (acc' : ∀ H, Win' H → G.Acc H)
    (hw' : ∀ H, G.Open H → Win' H → ¬ A.Thf H → ∀ w, (∀ π ∈ G.Sel H, ∃ z, w π = some z ∧ π.Witness z) →
      Found S (brk' H w)) : G.Witnessed (A.toBreak brk') (fun H => A.Thf H ∨ Win' H) A.Short := by
  refine ⟨fun H h => h.elim (·.1) (acc' H), fun H rd win nc w hw => ?_⟩
  by_cases th : A.Thf H
  swap
  · left; simp only [toBreak, if_neg th]; exact hw' H rd (win.resolve_left th) th w hw
  simp only [toBreak, if_pos th]
  by_cases hC : NoColl L.h (A.calls H ((w (A.appr H)).map A.wit))
  swap
  · exact Or.inl (A.found hC)
  right
  simp only [Short, not_or, not_not] at nc
  obtain ⟨r1, r2, r3⟩ := R.read H th rd.1
  have hk : ∀ j, Call.c1 (sk H j) ∈ A.calls H ((w (A.appr H)).map A.wit) := fun j => by simp [calls]
  have ho : (A.o H).calls ⊆ A.calls H ((w (A.appr H)).map A.wit) := fun c hc => by simp [calls, hc]
  have p2 : A.port (A.appr H).y = (A.o H).y := by
    by_contra ne; exact nc.2.1 (clear_port _ _ _ _ r3 th.2.2.2.1 ne)
  have pl : A.Plain H := by
    refine ⟨fun a b e => nc.1 (Call.c1.inj (hC _ (hk a) _ (hk b) e)), p2, ?_⟩
    rintro ⟨e, he, e1, e2⟩
    obtain ⟨t1, t2⟩ := R.tries H e he
    have eτ : (A.appr H).τ 0 = e.2.2 := by
      by_contra ne; exact nc.2.2 ⟨e, he, ne, (r2.1 0 (Nat.zero_le _)).symm.trans e2.symm⟩
    have : e.2.1 = A.o H := y_inj hC ho (fun c hc => by
      simp only [calls, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨e, he, hc⟩))
      (by rw [← t2, ← eτ]; exact p2)
    rw [e1, r1, this] at t1
    exact th.2.2.2.2.2 t1
  obtain ⟨z, hz, wz⟩ := hw _ (R.select H th pl)
  rw [hz] at hC ho hk ⊢
  refine congrArg some (key_eq hC ?_ th.2.2.1 (p2 ▸ R.rel H z wz))
  simp only [List.cons_subset, List.nil_subset, and_true]
  exact ⟨ho (by simp [Note.calls]), by simp [calls], by simp [calls], hk _⟩

theorem mean_keys (F : Keys L U → ℝ) (j : Fin U) (c : ℝ) (h : ∀ k, ∑ z, F (Function.update k j z) ≤ c) :
    ∑ i, (Law.uniform (Fin (Fintype.card (Keys L U)))).w i * F (keyAt i) ≤ c / Fintype.card L.Key := by
  have k0 : (0 : ℝ) < Fintype.card L.Key := by exact_mod_cast Fintype.card_pos
  have k1 : (0 : ℝ) < Fintype.card (Keys L U) := by exact_mod_cast Fintype.card_pos
  have e := sum_update j F
  have e2 := sum_le_sum (s := univ) fun k _ => h k
  simp only [Law.uniform, ← mul_sum, Fintype.card_fin]
  rw [(Fintype.equivFin (Keys L U)).symm.sum_comp F, le_div_iff₀ k0, one_div, mul_assoc, inv_mul_le_iff₀ k1, mul_comm, e]
  simpa using e2

/-- Two equal keys. -/
theorem equal_keys : G.line.law.P (fun H => ¬ Function.Injective (sk H)) ≤ U ^ 2 / Fintype.card L.Key := by
  refine (Law.P_mono _ (B := fun H => ∃ x ∈ (univ : Finset (Fin U × Fin U)), x.1 ≠ x.2 ∧ sk H x.1 = sk H x.2)
    fun H h => ?_).trans ((Law.P_exists _ _ _).trans ((sum_le_sum (g := fun _ => 1 / (Fintype.card L.Key : ℝ))
    fun x _ => ?_).trans (le_of_eq (by simp; ring))))
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, e, ne⟩ := h
    exact ⟨(a, b), mem_univ _, ne, e⟩
  · refine (Tree.E_coin S.oracle _).trans_le (le_trans (le_of_eq ?_)
      (mean_keys (fun k => ind (x.1 ≠ x.2 ∧ k x.1 = k x.2)) x.1 1 fun k => ?_))
    · exact sum_congr rfl fun i _ => congrArg _ (Law.E_const _ (ind (x.1 ≠ x.2 ∧ keyAt i x.1 = keyAt i x.2)))
    · by_cases h : x.1 = x.2
      · simp [h, ind]
      · simp [ind, h, Function.update_of_ne (Ne.symm h)]

/-- The hit bound ξ ≤ U 2^(σ - |sk|). -/
theorem hit_bound [Fintype S.Hash] (R : A.Rules) (brk') (n : ℕ) :
    G.line.Pr n (fun H tp => (A.toBreak brk').Hit H (G.line.ExtBrk (A.toBreak brk') H tp)) ≤
    U * (Fintype.card S.Hash / Fintype.card L.Key) := by
  let Lab : S.Hash → Option S.Str → Prop := fun a β => ∃ α, β = some (A.enc (.c5 a α))
  have out : ∀ H, ∀ π ∈ G.line.Out H, π ∈ G.Sel H := fun H π h => by
    simp only [Game.line] at h; split_ifs at h; exacts [h, absurd h (notMem_empty _)]
  have lab : ∀ H j, ∀ π ∈ G.line.Out H, Lab (ak H j) π.β → π = A.appr H ∧ ¬ A.Rev H j := by
    rintro H j π hπ ⟨α, hα⟩
    obtain ⟨rfl, th, pl⟩ := R.only H π (out H π hπ) (by simp [hα])
    have := (Call.c5.inj (A.inj (Option.some.inj ((R.label H).symm.trans hα)))).1
    exact ⟨rfl, pl.1 (th.2.2.1.symm.trans this) ▸ th.2.2.2.2.1⟩
  have coin : ∀ (s : G.line.Fork) (H : G.line.Run), G.line.On s H → s.1 = H.1 := by
    rintro s ⟨i, H⟩ ⟨a, ha⟩
    obtain ⟨e, -, h⟩ := List.mem_map.mp ha
    exact (congrArg (fun x => x.1.1) h).symm
  let Ev := fun j H tp => ∃ π ∈ G.line.Out H, ∃ s w, G.line.node H π 0 = some s ∧
    Lab (L.h (.c1 (keyAt s.1 j))) π.β ∧ G.line.Ext H tp π = .wit w ∧ (A.wit w).1 = keyAt s.1 j
  refine (G.line.Mean_mono n (g := fun H tp => ∑ j, ind (Ev j H tp)) fun H tp _ =>
    (ind_mono fun hit => ?_).trans (ind_exists univ _)).trans ?_
  · simp only [MainLine.ExtBrk, toBreak] at hit
    split_ifs at hit with c th
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp hit
    unfold MainLine.wits at hw
    split_ifs at hw with hπ
    obtain ⟨s, hs, -⟩ := G.line.node_spec hπ 0 (Nat.zero_le _)
    have es := coin s H (G.line.node_eq.mp hs).1
    refine ⟨A.j H, mem_univ _, _, hπ, s, w, hs, ⟨_, by rw [R.label H, th.2.2.1, es]; rfl⟩, ?_, by rw [e, es]; rfl⟩
    cases hE : G.line.Ext H tp (A.appr H) <;> simp_all
  refine (Law.E_sum _ _ _).trans_le ((sum_le_sum (g := fun _ => (Fintype.card S.Hash / Fintype.card L.Key : ℝ))
    fun j _ => ?_).trans (by simp))
  let o : (keyTree nx).Run → Option (Finset S.Proof) := fun H => if A.Rev H j then none else some (G.line.Out H)
  let Φ := fun (i : Fin (Fintype.card (Keys L U))) (z : L.Key) => (nx (keyAt i)).forkSum S.oracle
    (Ψ n (Lab (L.h (.c1 (keyAt i j)))) fun w => (A.wit w).1 = z) fun H => o ⟨i, H⟩
  have tot : ∀ i, (∀ z, 0 ≤ Φ i z) ∧ ∑ z, Φ i z ≤ (1 : ℕ) := fun i => by
    refine forkSum_total n _ (fun w => (A.wit w).1) _ (fun H => ?_) _ fun H => ?_
    · have := G.fresh ⟨i, H⟩
      simp only [Tree.qlog, Tree.log, List.map_map] at this ⊢
      exact this
    · rw [sum_ind]
      refine Nat.cast_le.mpr (card_le_one.mpr fun π h π' h' => ?_)
      obtain ⟨h, l⟩ := mem_filter.mp h
      obtain ⟨h', l'⟩ := mem_filter.mp h'
      simp only [o] at h h'
      split_ifs at h h'
      · exact absurd h (notMem_empty _)
      · exact (lab ⟨i, H⟩ j π h l).1.trans (lab ⟨i, H⟩ j π' h' l').1.symm
  refine (G.line.hit_forks n (fun s => Lab (L.h (.c1 (keyAt s.1 j)))) (fun s w => (A.wit w).1 = keyAt s.1 j) o
    fun s H on => ?_).trans ?_
  · simp only [o]; split_ifs with rev
    · unfold pick
      rw [dif_neg, dif_neg (by simp)]
      rintro ⟨π, hπ, l, -⟩
      rw [coin s H on] at l
      exact (lab H j π hπ l).2 rev
    · rfl
  refine (Tree.fsum_coin _).trans_le (le_trans (le_of_eq ?_)
    (mean_keys (fun k => Φ (Fintype.equivFin _ k) (k j)) j _ fun k => ?_))
  · refine sum_congr rfl fun i _ => ?_
    simp only [keyAt, Equiv.apply_symm_apply, Φ, Tree.forkSum, mul_sum, ← mul_assoc]
    rfl
  · simp only [Function.update_self]
    refine (fibre (fun z => L.h (.c1 z)) (fun z => Φ (Fintype.equivFin _ (Function.update k j z)))
      (fun _ => (tot _).1) (fun _ => (tot _).2) fun z z' e => funext fun y => ?_).trans_eq (by simp)
    have e' : L.h (.c1 (keyAt (Fintype.equivFin _ (Function.update k j z)) j)) =
        L.h (.c1 (keyAt (Fintype.equivFin _ (Function.update k j z')) j)) := by simpa [keyAt] using e
    simp only [Φ, e']
    exact (R.blind j _ _ (fun j' hj => by simp [keyAt, Function.update_of_ne hj]) e').forks S.oracle _ (Ψ_none n _ _)
end AuthData
end auth
end TapeTheorems
