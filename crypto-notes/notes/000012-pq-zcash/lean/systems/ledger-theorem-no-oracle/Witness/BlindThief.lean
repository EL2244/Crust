import MainLines.Joined
/-! A verifier that reads nothing of the proof, on TurboSHAKE256 at row 112 A. A thief with four queries and no key
meets every hypothesis of authority_112 but the work factors, and wins with probability at least 2^-31. The same four queries
after Reveal meet all the hypotheses. -/
open Finset BigOperators Classical
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
namespace TapeTheorems.Witness
open Ledger TurboShake Concrete Approver MainResultsModel
attribute [local irreducible] TurboShake.hash

noncomputable def blindA {Inst Wit : Type} [Inhabited Wit] (R : Inst → Wit → Prop) : IOP Inst Unit Unit Unit Wit where
  last := 3
  ℓ := 6400
  law _ := Law.uniform _
  pos _ := {0}
  pos_ne _ := singleton_nonempty _
  pos_sub _ := by simp
  V X _ _ _ := ∃ w, R X w
  V_local _ _ _ _ _ _ := id
  R := R
  ε _ := 0
  ε0 _ := le_rfl
  B _ _ _ _ := False
  B_small _ _ _ _ := (Law.P_false _).le
  Dec X _ _ := if h : ∃ w, R X w then h.choose else default
  CK X f c _ _ A _ h := by
    have ex : ∃ w, R X w := by
      by_contra hn
      exact absurd h (not_lt.mpr ((Law.P_mono _ (B := fun _ => False) fun _ hρ => hn hρ.2).trans (Law.P_false _).le))
    simp only [dif_pos ex]; exact ex.choose_spec
def tc : Tau Word Word (Fin (2 ^ 256)) Unit → ℕ
  | .first y rt ν => 2 * Nat.pair y (Nat.pair rt ν)
  | .next τ _ ν => 2 * Nat.pair (tc τ) ν + 1
noncomputable abbrev SB : Sys where
  Ty := Unit
  Stmt := L.Tx × ℕ
  Port := Word
  Msg := Unit
  Sym := Unit
  Chal := Unit
  Wit := (Word × Word) × Word
  Nonce := Fin (2 ^ 256)
  Salt := Fin (2 ^ 256)
  Str := List (Fin 256)
  Hash := Word
  Dig := ℕ
  Link := Fin (2 ^ 256)
  iop _ := blindA fun X w => Approval (L := L) X.2 w
  h := TurboShake.hash
  leaf z := ofNat (16 * z.1 + 9)
  leaf_inj a b e := Prod.ext (Fin.ext (by have := ofNat_inj e; omega)) rfl
  node z := ofNat (16 * Nat.pair z.1 z.2 + 10)
  node_inj a b e := by
    have := Nat.pair_eq_pair.mp (show Nat.pair a.1 a.2 = Nat.pair b.1 b.2 by have := ofNat_inj e; omega)
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  depth _ := 13
  D _ i τ := (TurboShake.hash (ofNat (16 * tc τ + 11))).val % 2 ^ (8 * if i = 3 then 54 else 55)
  b _ i := if i = 3 then 10 else if i = 2 then 9 else 6
  K _ _ := 1
  lab _ := some id
theorem rowB (id : SB.Ty) : RowA SB id :=
  ⟨rfl, le_rfl, fun _ => rfl, fun i => by simp only [blindA]; split_ifs <;> positivity, fun _ => rfl⟩
noncomputable def AB : Approver SB L where
  enc c := ofNat (code c)
  inj := ofNat_inj.comp code_inj
  h_eq _ := rfl
  id := ()
  Gb := Unit
  Rc := Unit
  Zc := Unit
  gl q := ⟨fun o => o.elim (SB.oracle.γ q) fun _ => 1 - SB.oracle.γ q,
    fun o => by cases o; exacts [SB.oracle.γ0 q, sub_nonneg.mpr (SB.oracle.γ1 q)], by simp [Fintype.sum_option]⟩
  fl q := (Law.uniform _).prod (SB.oracle.law q)
  split q g := by
    rw [Law.E_prod, Law.E_prod]
    generalize SB.oracle.law q = μ
    simp only [Law.E, Law.uniform, Fintype.sum_option, Option.elim, Fintype.sum_unique]
    simp; ring
  nl _ _ := Law.uniform _
  sl := Law.uniform _
  cap := 2 ^ 17
  root _ := 0
  stmt := id
  port := id
  wit := id
  lab := rfl
  rel _ _ h := h
  y o := o.y
  port_y _ := rfl
  coins _ _ _ := Law.uniform _
  f _ _ := ()
  msg _ _ _ := ()
  no _ _ := False
  answers _ := by rw [Law.P_not, Law.P_false]; norm_num
  zl _ _ := Law.uniform _
  zv _ _ _ := (fun _ => (), fun p => if p.val ∈ ({0} : Finset ℕ) then some () else none)
def oB (ak : Word) : L.Note := ⟨ak, 0, 1000, 0, 0⟩
def txB (ak : Word) : L.Tx := ⟨0, [(oB ak).nf], [], 1000, ()⟩
noncomputable def rtB : Word := climb SB.h SB.node (SB.h (SB.leaf (0, ()))) 0 (List.replicate 13 0)
noncomputable def τB (ak : Word) : ℕ → Tau Word Word (Fin (2 ^ 256)) Unit
  | 0 => .first (oB ak).y rtB 0
  | i + 1 => .next (τB ak i) () 0
noncomputable def πB (ak : Word) (l0 l1 l2 l3 : Fin (2 ^ 256)) : SB.Proof where
  id := ()
  x := (txB ak, 0)
  d i := SB.D () i (τB ak i)
  ρ _ := ()
  lk i := match i with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
  y := (oB ak).y
  rt := rtB
  ν _ := 0
  m _ := ()
  opn _ := ⟨(), 0, List.replicate 13 0⟩
  β := none
noncomputable def cB (ak : Word) (l0 l1 l2 l3 : Fin (2 ^ 256)) : Claim SB L 1 := ⟨[txB ak], True, 0, oB ak, πB ak l0 l1 l2 l3⟩
noncomputable instance : Inhabited (Claim SB L 1) := ⟨cB 0 0 0 0 0⟩
theorem readB (sk : Word × Word) (l0 l1 l2 l3) : AB.Read (cB (L.h (.c1 sk)) l0 l1 l2 l3) := by
  have t : ∀ i, (AB.appr (cB (L.h (.c1 sk)) l0 l1 l2 l3)).τ i = τB (L.h (.c1 sk)) i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (Tau.next · () 0) ih
  refine ⟨⟨fun i _ => congrArg (SB.D () i) (t i).symm, fun p hp => ?_, ⟨(sk, (oB (L.h (.c1 sk))).α), rfl⟩⟩, rfl⟩
  obtain rfl : p = 0 := mem_singleton.mp hp
  exact ⟨List.length_replicate, rfl⟩

section general
variable {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {P : Prover S}
theorem qle {impl q nx tb} {c : ℝ} (h : ∀ a tb, P.val 1 impl (nx a) tb ≤ c) : P.val 1 impl (.query q nx) tb ≤ c := by
  simp only [Prover.val]
  cases tb q
  exacts [Law.E_le _ fun a => h _ _, h _ _]
theorem q0 {impl q nx tb} (h : ∀ a tb, 0 ≤ P.val 1 impl (nx a) tb) : 0 ≤ P.val 1 impl (.query q nx) tb := by
  simp only [Prover.val]
  cases tb q
  exacts [Law.E_nonneg _ fun a => h _ _, h _ _]
theorem d0 {impl ev tb} : 0 ≤ P.val 1 impl (.done ev) tb := mul_nonneg zero_le_one (ind_nonneg _)
theorem ne_q {π π' : S.Proof} {i j : ℕ} (h : i ≠ j) : π.q i ≠ π'.q j := fun e => h (by simpa using congrArg Sys.Query.i e)
variable {L : Ledger S.Hash} (A : Approver S L) [Fintype L.Key] [Nonempty L.Key]
theorem qge {impl q nx tb} {c : ℝ} (e : tb q = none) (h0 : ∀ a tb, 0 ≤ A.prover.val 1 impl (nx a) tb)
    (h : ∀ a, c ≤ A.prover.val 1 impl (nx (none, a)) (Function.update tb q (some (none, a)))) :
    S.oracle.γ q * c ≤ A.prover.val 1 impl (.query q nx) tb := by
  simp only [Prover.val, e, Option.elim_none]
  refine le_trans ?_ (A.split q _).ge
  exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr (S.oracle.γ1 q)) (Law.E_nonneg _ fun _ => h0 _ _))
    (mul_le_mul_of_nonneg_left ((Law.E_const _ c).symm.trans_le (Law.E_mono _ h)) (S.oracle.γ0 q))
/-- Four queries in order, then the claim. -/
def four (p : S.Ans → S.Ans → S.Ans → S.Ans → S.Proof) (z : S.Ans) (c : S.Proof → Claim S L 1) : A.Foe 1 :=
  .query ((p z z z z).q 0) fun a => .query ((p a.2 z z z).q 1) fun b => .query ((p a.2 b.2 z z).q 2) fun d =>
    .query ((p a.2 b.2 d.2 z).q 3) fun e => .done (c (p a.2 b.2 d.2 e.2))
/-- The same, after Reveal if r is true. -/
def after (r : Bool) (F : A.Foe 1) : A.Foe 1 := match r with
  | true => .reveal 0 fun _ => F
  | false => F
variable (r : Bool) (p : (Fin 1 → S.Hash) → S.Ans → S.Ans → S.Ans → S.Ans → S.Proof) (z : S.Ans)
  (c : (Fin 1 → S.Hash) → S.Proof → Claim S L 1)
theorem four_ge
    (tr : ∀ ak a b d e, (A.appr (c ak (p ak a b d e))).trace =
      [((p ak z z z z).q 0, a), ((p ak a z z z).q 1, b), ((p ak a b z z).q 2, d), ((p ak a b d z).q 3, e)])
    (ok : ∀ ak a b d e, (c ak (p ak a b d e)).ok ∧ A.Stolen ak [] [] (c ak (p ak a b d e)))
    (g : ℕ → ℝ) (hg : ∀ q, S.oracle.γ q = g q.i) :
    g 0 * (g 1 * (g 2 * (g 3 * 1))) ≤ A.real (fun _ => True) fun ak => four A (p ak) z (c ak) := by
  have hq : ∀ (π : S.Proof) i, g i = S.oracle.γ (π.q i) := fun π i => by rw [hg, Sys.Proof.q_i]
  unfold real whole Prover.val
  refine (Law.E_const _ _).symm.trans_le (Law.E_mono _ fun i => ?_)
  generalize keyAt i = k
  simp only [four, play]
  rw [hq _ 0]
  refine qge A rfl (fun _ _ => q0 fun _ _ => q0 fun _ _ => q0 fun _ _ => d0) fun a => ?_
  rw [hq _ 1]
  refine qge A (Function.update_of_ne (ne_q (by decide)) _ _) (fun _ _ => q0 fun _ _ => q0 fun _ _ => d0) fun b => ?_
  rw [hq _ 2]
  refine qge A ((Function.update_of_ne (ne_q (by decide)) _ _).trans (Function.update_of_ne (ne_q (by decide)) _ _))
      (fun _ _ => q0 fun _ _ => d0) fun d => ?_
  rw [hq _ 3]
  refine qge A ((Function.update_of_ne (ne_q (by decide)) _ _).trans ((Function.update_of_ne (ne_q (by decide)) _ _).trans
      (Function.update_of_ne (ne_q (by decide)) _ _))) (fun _ _ => d0) fun e => ?_
  refine ((one_mul _).trans (ind_pos ⟨⟨(ok _ a b d e).1, ?_⟩, (ok _ a b d e).2, trivial⟩)).ge
  rw [tr]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have u : ∀ {π π' : S.Proof} {i j : ℕ} {tb : A.prover.Table} {x y}, i ≠ j → tb (π.q i) = y →
      Function.update tb (π'.q j) x (π.q i) = y := fun h e => (Function.update_of_ne (ne_q h) _ _).trans e
  exact ⟨u (by decide) (u (by decide) (u (by decide) (Function.update_self _ _ _))),
    u (by decide) (u (by decide) (Function.update_self _ _ _)), u (by decide) (Function.update_self _ _ _), Function.update_self _ _ _⟩
theorem four_read (rd : ∀ (k : Fin 1 → L.Key) a b d e, A.Read (c (aks k) (p (aks k) a b d e))) :
    A.real (fun c => ¬ A.Read c) (fun ak => after A r (four A (p ak) z (c ak))) ≤ 0 := by
  unfold real whole Prover.val
  refine Law.E_le _ fun i => ?_
  cases r <;> simp only [after, four, play] <;> exact qle fun _ _ => qle fun _ _ => qle fun _ _ => qle fun _ _ =>
    ((one_mul _).trans (ind_neg fun h => h.2.2 (rd _ _ _ _ _))).le
theorem four_same (E impl impl') : A.prover.val 1 impl (A.whole E fun ak => after A r (four A (p ak) z (c ak))) (fun _ => none) =
    A.prover.val 1 impl' (A.whole E fun ak => after A r (four A (p ak) z (c ak))) fun _ => none := by
  cases r <;> simp only [whole, after, four, play, Prover.val]
theorem four_within (E) : A.prover.Within (A.whole E fun ak => after A r (four A (p ak) z (c ak))) 4 0 := by
  cases r <;> simp [whole, after, four, play, Prover.Within]
/-- If the named key is always revealed, nothing is selected and no finder succeeds. -/
theorem work_of_revealed {U : ℕ} [Inhabited (Claim S L U)] (F : (Fin U → S.Hash) → A.Foe U)
    (rev : ∀ H, ((A.out F H).1.getD default).j ∈ (A.out F H).2.rev) {T Wc : ℝ} {W : S.Ty → ℕ → ℝ} (T0 : 0 ≤ T)
    (c0 : 0 ≤ Wc) (W0 : ∀ id i, 0 ≤ W id i) : (A.game F).Work ((A.data F).toBreak fun _ _ => none) T Wc W := by
  have out : ∀ H π, π ∉ (A.game F).line.Out H := fun H π h => by
    simp only [Game.line] at h
    split_ifs at h
    · simp only [Approver.game] at h
      split_ifs at h
      exacts [(A.mem_sel h).2.1.2.2.2.1 (rev H), notMem_empty _ h]
    · exact notMem_empty _ h
  refine ⟨fun id i _ => (Toy.never _ fun H _ ⟨π, h, _⟩ => out H π h).trans (div_nonneg (by positivity) (W0 id i)),
    (Toy.never _ fun H tp s => ?_).trans (by positivity)⟩
  have nt : ¬ (A.data F).Thf H := fun th => th.2.2.2.2.1 (rev H)
  unfold MainLine.ExtBrk at s
  rw [dif_neg fun ⟨_, _, π, h, _⟩ => out H π h] at s
  simp only [AuthData.toBreak, if_neg nt] at s
  obtain ⟨_, e, -⟩ := s
  cases e
end general

section asks
variable {Qry Ans Gb Out : Type} [Fintype Ans] [Fintype Gb]
def Asks : Prog Qry Ans Gb Out → ℕ → Prop
  | .done _, _ => True
  | .ask _ nx, n => 1 ≤ n ∧ ∀ a, Asks (nx a) (n - 1)
  | _, _ => False
def NQ (n : ℕ) (c : Prog.Ends Qry Ans Gb Out) : Prop := ∀ H, c.1.nq H ≤ n
theorem asks (fl) (p : Prog Qry Ans Gb Out) : ∀ n tb, Asks p n → NQ n (p.tree fl tb) := by
  induction p with
  | done o => exact fun _ _ _ _ => Nat.zero_le _
  | ask q nx ih =>
    intro n tb h
    show NQ n (Option.elim (tb q) _ _)
    cases tb q with
    | some a => exact fun H => (ih a _ _ (h.2 a) H).trans (Nat.sub_le _ _)
    | none =>
      have := h.1
      rintro (⟨i, H⟩ | ⟨a, H⟩)
      · exact (Nat.succ_le_succ (ih _ _ _ (h.2 _) H)).trans (by omega)
      · exact (Nat.succ_le_succ (ih _ _ _ (h.2 _) H)).trans (by omega)
  | _ => exact fun _ _ h => h.elim
end asks
theorem sim_nq {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {L : Ledger S.Hash}
    (A : Approver S L) [Fintype L.Key] [Nonempty L.Key] (F : (Fin 1 → S.Hash) → A.Foe 1) (n : ℕ)
    (h : ∀ k, Asks (A.prog k (F (aks k)) ⟨[], [], []⟩) n) (H : (A.simTree F).Run) : (A.simTree F).nq H ≤ n := by
  obtain ⟨i, H⟩ := H
  exact asks A.fl _ n _ (h _) H
theorem four_asks {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {L : Ledger S.Hash}
    (A : Approver S L) (r p z c k σ) : Asks (A.prog k (after A r (four A p z c)) σ) 4 := by
  cases r <;> simp only [after, four, prog, Asks] <;> simp
theorem c1 : 2 ^ 256 ≤ Fintype.card SB.Link := (Fintype.card_fin _).ge
theorem c2 : Fintype.card SB.Hash ≤ 2 ^ 512 := (Fintype.card_fin _).le
theorem c3 : 2 ^ 1024 ≤ Fintype.card L.Key := by
  have : ∀ n, n * n ≤ Fintype.card (Fin n × Fin n) := fun n => by simp
  exact (pow_add 2 512 512).le.trans (this (2 ^ 512))

noncomputable def pB (ak : Fin 1 → Word) (a b d e : SB.Ans) : SB.Proof := πB (ak 0) a.1 b.1 d.1 e.1
noncomputable def clB (ak : Fin 1 → Word) (π : SB.Proof) : Claim SB L 1 := ⟨[txB (ak 0)], True, 0, oB (ak 0), π⟩
/-- Four queries and no call of Approve. The thief, foe false, has no key; foe true first asks for it. -/
noncomputable def foe (r : Bool) (ak : Fin 1 → Word) : AB.Foe 1 := after AB r (four AB (pB ak) (0, ()) (clB ak))
theorem steals : 1 / 2 ^ 31 ≤ AB.real (fun _ => True) (foe false) := by
  refine le_trans ?_ (four_ge AB pB (0, ()) clB (fun _ _ _ _ _ => rfl) (fun k a b d e =>
    ⟨trivial, List.mem_cons_self, rfl, rfl, List.not_mem_nil, List.not_mem_nil⟩)
    (fun i => (1 / 2) ^ if i = 3 then 10 else if i = 2 then 9 else 6) fun _ => rfl)
  norm_num
variable (r : Bool)
theorem zkB : ZeroKnowledge AB (foe r) 4 0 0 1 64 where
  Z1 e ρ g _ := (Toy.cst (Law.uniform Unit) fun _ => rfl).trans (Toy.cst (Law.uniform Unit) fun _ => rfl).symm
  within := four_within AB r pB _ clB _
  Z2 := by
    rw [show foe r = fun ak => after AB r (four AB (pB ak) (0, ()) (clB ak)) from rfl, four_same AB r pB _ clB _ _ _, sub_self,
      abs_zero]
  δ0 := zero_le_one
  Z3 _ _ _ _ := Law.P_le_one _ _
  m0 := by norm_num
  passes := passes_112 AB (rowB _) fun _ => id
theorem outB (H : (AB.simTree (foe r)).Run) : (AB.out (foe r) H).2.tries = [] ∧
    AB.port ((AB.out (foe r) H).1.getD default).π.y = ((AB.out (foe r) H).1.getD default).o.y := by
  cases r <;> exact Prog.leaves (R := fun o => o.2.tries = [] ∧ AB.port (o.1.getD default).π.y = (o.1.getD default).o.y)
    AB.fl _ (fun _ _ _ _ => ⟨rfl, rfl⟩) _ H.2
theorem cutB : (AB.game (foe r)).line.law.P (AB.data (foe r)).CutColl ≤ 0 :=
  (Law.P_mono _ fun H h => h.1 (congrArg Call.c6 (outB r H).2)).trans (Law.P_false _).le
theorem digB : (AB.game (foe r)).line.law.P (AB.data (foe r)).DigColl ≤ 0 :=
  (Law.P_mono _ fun H ⟨e, he, _⟩ => List.not_mem_nil
    ((outB r H).1 ▸ (show e ∈ (AB.out (foe r) H).2.tries from he))).trans (Law.P_false _).le
theorem readsB : AB.real (fun c => ¬ AB.Read c) (foe r) ≤ 0 := four_read AB r pB _ clB fun k a b d e => readB _ _ _ _ _
theorem nqB (H) : (AB.simTree (foe r)).nq H ≤ 4 := sim_nq AB (foe r) 4 (fun _ => four_asks AB _ _ _ _ _ _) H
/-- With the work factors of the level set at T = 2^34, authority_112 bounds theft by 2^-80. -/
theorem boundB (work : (AB.game (foe r)).Work ((AB.data (foe r)).toBreak fun _ _ => none) (2 ^ 34) (2 ^ 255) fun _ => levelA) :
    AB.real (fun _ => True) (foe r) ≤ 1 / 2 ^ 80 := by
  refine (authority_112 AB (foe r) (Q := 4) (T := 2 ^ 34) (zkB r) rowB (by simp) c1 c2 c3 (by norm_num) (nqB r)
    (by norm_num) ((readsB r).trans (by positivity)) work ((cutB r).trans (by positivity))
    ((digB r).trans (by positivity))).trans ?_
  norm_num
/-- The sizes that authority_112 asks for, with one key and T = 2^34. -/
theorem sizesB : Fintype.card SB.Ty ≤ 2 ^ 32 ∧ 2 ^ 256 ≤ Fintype.card SB.Link ∧ Fintype.card SB.Hash ≤ 2 ^ 512 ∧
    2 ^ 1024 ≤ Fintype.card L.Key ∧ 1 ≤ 2 ^ 127 ∧ ((4 : ℕ) : ℝ) ≤ 2 ^ 34 :=
  ⟨by simp, c1, c2, c3, by norm_num, by norm_num⟩
/-- The thief meets every hypothesis of authority_112 other than the work factors, at Q = 4 and T = 2^34. -/
theorem thief_rest : ZeroKnowledge AB (foe false) 4 0 0 1 64 ∧ (∀ id, RowA SB id) ∧
    (Fintype.card SB.Ty ≤ 2 ^ 32 ∧ 2 ^ 256 ≤ Fintype.card SB.Link ∧ Fintype.card SB.Hash ≤ 2 ^ 512 ∧
      2 ^ 1024 ≤ Fintype.card L.Key ∧ 1 ≤ 2 ^ 127 ∧ ((4 : ℕ) : ℝ) ≤ 2 ^ 34) ∧
    (∀ H, (AB.simTree (foe false)).nq H ≤ 4) ∧ AB.real (fun c => ¬ AB.Read c) (foe false) ≤ 0 ∧
    (AB.game (foe false)).line.law.P (AB.data (foe false)).CutColl ≤ 0 ∧
    (AB.game (foe false)).line.law.P (AB.data (foe false)).DigColl ≤ 0 :=
  ⟨zkB _, rowB, sizesB, nqB _, readsB _, cutB _, digB _⟩
/-- The work factors are false for the thief. -/
theorem work_false :
    ¬ (AB.game (foe false)).Work ((AB.data (foe false)).toBreak fun _ _ => none) (2 ^ 34) (2 ^ 255) fun _ => levelA :=
  fun work => absurd (steals.trans (boundB false work)) (by norm_num)
theorem revB (H : (AB.simTree (foe true)).Run) :
    ((AB.out (foe true) H).1.getD default).j ∈ (AB.out (foe true) H).2.rev := by
  exact Prog.leaves (R := fun o => (o.1.getD default).j ∈ o.2.rev) AB.fl
    (AB.prog (keyAt H.1) (foe true (aks (keyAt H.1))) ⟨[], [], []⟩) (fun _ _ _ _ => List.mem_cons_self) _ H.2
/-- After Reveal they hold. -/
theorem work_true :
    (AB.game (foe true)).Work ((AB.data (foe true)).toBreak fun _ _ => none) (2 ^ 34) (2 ^ 255) fun _ => levelA :=
  work_of_revealed AB _ revB (by positivity) (by positivity) fun _ i => (levelA_pos i).le
/-- All hypotheses of authority_112 hold together, with a bound below 1. -/
theorem authority_met : ZeroKnowledge AB (foe true) 4 0 0 1 64 ∧ (∀ id, RowA SB id) ∧
    (Fintype.card SB.Ty ≤ 2 ^ 32 ∧ 2 ^ 256 ≤ Fintype.card SB.Link ∧ Fintype.card SB.Hash ≤ 2 ^ 512 ∧
      2 ^ 1024 ≤ Fintype.card L.Key ∧ 1 ≤ 2 ^ 127 ∧ ((4 : ℕ) : ℝ) ≤ 2 ^ 34) ∧
    (∀ H, (AB.simTree (foe true)).nq H ≤ 4) ∧ AB.real (fun c => ¬ AB.Read c) (foe true) ≤ 0 ∧
    (AB.game (foe true)).Work ((AB.data (foe true)).toBreak fun _ _ => none) (2 ^ 34) (2 ^ 255) (fun _ => levelA) ∧
    (AB.game (foe true)).line.law.P (AB.data (foe true)).CutColl ≤ 0 ∧
    (AB.game (foe true)).line.law.P (AB.data (foe true)).DigColl ≤ 0 ∧ AB.real (fun _ => True) (foe true) ≤ 1 / 2 ^ 80 :=
  ⟨zkB _, rowB, sizesB, nqB _, readsB _, work_true, cutB _, digB _, boundB _ work_true⟩
end TapeTheorems.Witness
