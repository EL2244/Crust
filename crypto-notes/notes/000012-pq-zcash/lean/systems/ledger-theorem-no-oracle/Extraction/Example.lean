import Extraction.Uncut
import Extraction.Signers
/-! Non-vacuity. Toy 1: a two-round IOP, a tree and a game that meet all hypotheses Hyp of the bound, with
a cheating prover that wins with probability 5/16 against a bound just above 3/4. Toys 2 and 3: games that
meet the hypotheses on Sup and Thf, each of positive probability, with a Reveal branch. Toy 4: a spend and an
approval with no label. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.Toy

theorem uniform_fin4_prob (A : Fin 4 → Prop) : (Law.uniform (Fin 4)).P A = (ind (A 0) + ind (A 1) + ind (A 2) + ind (A 3)) / 4 := by
  simp [Law.P, Law.E, Law.uniform, Fin.sum_univ_four]; ring

/-- Two columns. A first challenge 0 lets anything pass. Otherwise the opened column must be true, and
column 1 passes only if x is true. The witness is the pair of columns. -/
noncomputable def iop : IOP (Bool × Unit) Unit Bool (Fin 4) (Bool × Bool) where
  last := 1
  ℓ := 2
  law _ := Law.uniform _
  pos ρ := {ρ.val % 2}
  pos_ne _ := singleton_nonempty _
  pos_sub ρ := by simp; omega
  V X c ρ f := c = [(0, ())] ∨ (f (ρ.val % 2) = true ∧ (ρ.val % 2 = 1 → X.1 = true))
  V_local X c ρ f f' h := by rw [h _ (mem_singleton_self _)]; exact id
  R X w := X.1 = true ∧ w = (true, true)
  ε i := if i = 0 then 1 / 4 else 1 / 2
  ε0 i := by split_ifs <;> norm_num
  B _ _ _ ρ := ρ = 0
  B_small X f c h := by rw [uniform_fin4_prob, show c.length = 0 by omega]; simp [ind]
  Dec _ _ g := ((g 0).getD false, (g 1).getD false)
  CK X f c hl hg A _ h := by
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hl
    have ne : ¬ [e] = [(0, ())] := fun h => hg.1 (by rw [List.cons.inj h |>.1])
    rw [uniform_fin4_prob] at h
    by_cases h0 : 0 ∈ A ∧ f 0 = true <;> by_cases h1 : 1 ∈ A ∧ f 1 = true ∧ X.1 = true <;>
      simp [ind, ne, h0, h1] at h ⊢ <;> norm_num at h

/-- h and the digests are injective here, so every number is a work factor. -/
noncomputable def sys : Sys where
  Ty := Unit
  Stmt := Bool
  Port := Unit
  Msg := Unit
  Sym := Bool
  Chal := Fin 4
  Wit := Bool × Bool
  Nonce := Unit
  Salt := Unit
  Str := (Unit × Bool) ⊕ (ℕ × ℕ)
  Hash := ℕ
  Dig := Tau Unit ℕ Unit Unit
  Link := Fin 8
  iop _ := iop
  h := Encodable.encode
  leaf := .inl
  leaf_inj := Sum.inl_injective
  node := .inr
  node_inj := Sum.inr_injective
  depth _ := 1
  D _ _ τ := τ
  b _ i := i
  K _ _ := 1
  lab _ := none

noncomputable def lf : ℕ := sys.h (sys.leaf ((), true))
noncomputable def rt : ℕ := sys.h (sys.node (lf, lf))
/-- The prover commits to two true columns, whatever x is. -/
noncomputable def prf (x : Bool) (a a' : sys.Ans) : sys.Proof where
  id := ()
  x := x
  d i := if i = 0 then .first () rt () else .next (.first () rt ()) () ()
  ρ i := if i = 0 then a.2 else a'.2
  lk i := if i = 0 then a.1 else a'.1
  y := ()
  rt := rt
  ν _ := ()
  m _ := ()
  opn _ := ⟨true, (), [lf]⟩
  β := none
noncomputable def a0 : sys.Ans := ((0 : Fin 8), (0 : Fin 4))
noncomputable def tree (x : Bool) : Tree sys.Query sys.Ans :=
  .sample ((prf x a0 a0).q 0) .leaf fun a => .sample ((prf x a a0).q 1) .leaf fun _ => .leaf
noncomputable def made (x : Bool) : (tree x).Run → Finset sys.Proof
  | .inr ⟨a, .inr ⟨a', _⟩⟩ => {prf x a a'}
  | _ => ∅
theorem check_iff (x : Bool) (a a' : Fin 8 × Fin 4) :
    (prf x a a').Check ↔ a.2 = 0 ∨ (a'.2.val % 2 = 1 → x = true) := by
  have h1 : ∀ i ≤ (prf x a a').last, (prf x a a').d i = sys.D () i ((prf x a a').τ i) := by
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by change i ≤ 1 at hi; omega
    all_goals rfl
  have h2 : ∀ p, climb sys.h sys.node lf p [lf] = rt := fun p => by simp [climb, kids, rt]
  refine ⟨fun h => h.2.2.imp (fun e => (Prod.mk.inj (List.cons.inj e).1).1) (·.2), fun h =>
    ⟨h1, fun p _ => ⟨rfl, h2 p⟩, h.imp (fun e => ?_) fun e => ⟨rfl, e⟩⟩⟩
  change [(a.2, ())] = _
  rw [e]

noncomputable def game (x : Bool) : Game sys (tree x) where
  fresh := by
    rintro (_ | ⟨a, _ | ⟨a', _⟩⟩)
    · exact List.nodup_nil
    · exact List.nodup_singleton _
    · exact List.nodup_cons.mpr ⟨fun h => (by cases List.mem_singleton.mp h), List.nodup_singleton _⟩
  Acc H := ∃ π ∈ made x H, π.Check
  Reader _ := True
  Sel := made x
  check := by
    rintro (_ | ⟨a, _ | ⟨a', _⟩⟩) ⟨π, h1, h2⟩ _ π' h3 <;> simp only [made, notMem_empty, mem_singleton] at h1 h3
    rw [h3, ← h1]; exact h2
  derive := by
    rintro (_ | ⟨a, _ | ⟨a', _⟩⟩) _ _ π h <;> simp only [made, notMem_empty, mem_singleton] at h
    subst h; exact List.Subset.refl _
  firsts := by
    rintro (_ | ⟨a, _ | ⟨a', _⟩⟩) _ _ π h π' h' _ <;> simp only [made, notMem_empty, mem_singleton] at h h'
    rw [h, h']
  label := by
    rintro (_ | ⟨a, _ | ⟨a', _⟩⟩) _ _ π h <;> simp only [made, notMem_empty, mem_singleton] at h
    subst h; rfl
noncomputable def brk (x : Bool) : Break sys (tree x).Run :=
  ⟨_, Found sys, some, fun z h => ⟨z, rfl, h⟩, fun _ _ => none, fun _ _ => False⟩

theorem no_coll (z : sys.Str × sys.Str) : ¬ Coll sys.h z := fun h => h.1 (Encodable.encode_injective (α := (Unit × Bool) ⊕ (ℕ × ℕ)) h.2)
theorem never {S : Sys} (M : MainLine S) {A : M.Run → M.Tapes → Prop} (hA : ∀ H tp, ¬ A H tp) :
    M.PP.real (M.Ev A) ≤ 0 := M.Ev_le fun n => by simp only [MainLine.Pr, ind_neg (hA _ _), MainLine.Mean_const, le_refl]

/-- All hypotheses Hyp of the bound hold, with Q = 2, T = 1 and any work factor W. -/
theorem hyp (x : Bool) (W : ℝ) (hW : 0 < W) :
    (game x).Hyp (brk x) 2 0 1 W (1 / 4 + 4 / W) fun _ _ => W where
  hQ := by rintro (_ | ⟨a, _ | ⟨a', _⟩⟩) <;> simp [tree, Tree.nq]
  hκ := (Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le
  T0 := zero_le_one
  K1 _ := le_rfl
  W0 _ _ := hW
  Wc0 := hW
  hW id i hi := (never _ (by
    rintro H tp ⟨π, hπ, -, U, hU⟩
    rcases (game x).line.fail_solves hπ hi hU with ⟨h1, d, h2⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
    · obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp h1
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      exact ne ((h2 u hu).trans (h2 v hv).symm)
    · exact no_coll _ h)).trans (by positivity)
  hWc := (never _ fun _ _ ⟨z, _, h⟩ => no_coll z h).trans (by positivity)
  m0 := by positivity
  hm id i hi := by
    have := one_div_pos.mpr hW
    obtain rfl | rfl : i = 0 ∨ i = 1 := by change i ≤ 1 at hi; omega
    all_goals simp only [sys, iop]; norm_num; simp only [div_eq_mul_inv, one_mul] at this ⊢; linarith

/-- Acceptance of the false statement is witnessed: no witness exists. -/
theorem witnessed : (game false).Witnessed (brk false) (game false).Acc fun _ => False := by
  refine ⟨fun _ h => h, ?_⟩
  rintro (_ | ⟨a, _ | ⟨a', _⟩⟩) _ ⟨π, h, _⟩ _ w hw <;> obtain ⟨z, -, hz⟩ := hw π h <;>
    simp only [made, notMem_empty, mem_singleton] at h
  subst h; cases hz.1

theorem acc_prob (x : Bool) : (game x).line.law.P (game x).Acc = if x then 1 / 2 else 5 / 16 := by
  have e : ∀ (q : sys.Query) (f : Fin 4 → ℝ), ∑ a : sys.Ans, (sys.oracle.law q).w a * f a.2 =
      (f 0 + f 1 + f 2 + f 3) / 4 := fun q f => by
    refine (Law.E_prod (Law.uniform (Fin 8)) (Law.uniform (Fin 4)) fun a => f a.2).trans ?_
    simp [Law.E, Law.uniform, Fin.sum_univ_four]; ring
  refine (Tree.E_sample sys.oracle _).trans ?_
  simp only [Tree.E_sample, game, made, notMem_empty, false_and, exists_false, mem_singleton, exists_eq_left,
    check_iff, Law.E_const, ind_neg not_false]
  have g0 : sys.oracle.γ ((prf x a0 a0).q 0) = 1 := pow_zero _
  have g1 : ∀ a, sys.oracle.γ ((prf x a a0).q 1) = 1 / 2 := fun _ => pow_one _
  let F : Fin 4 → Fin 4 → ℝ := fun ρ ρ' => ind (ρ = 0 ∨ (ρ'.val % 2 = 1 → x = true))
  have c : ∀ a a' : sys.Ans, ind (prf x a a').Check = F a.2 a'.2 := fun a a' => congrArg ind (propext (check_iff x a a'))
  simp only [g0, g1, c, e]
  refine (congrArg _ (congrArg _ (e _ fun ρ => (1 - 1 / 2) * 0 + 1 / 2 * ((F ρ 0 + F ρ 1 + F ρ 2 + F ρ 3) / 4)))).trans ?_
  cases x <;> simp [F, ind] <;> norm_num

/-- The bound on the toy: 5/16 ≤ 3/4 + 12/W. -/
theorem toy_bound (W : ℝ) (hW : 0 < W) : (game false).line.law.P (game false).Acc ≤ 3 / 4 + 12 / W := by
  have z : (game false).line.law.P (fun _ : (tree false).Run => False) = 0 := Law.P_false _
  have x := never (game false).line (A := fun H tp => (brk false).Hit H ((game false).line.ExtBrk (brk false) H tp))
    fun _ _ h => h
  refine ((game false).ledger_uncut _ _ _ witnessed (hyp false W hW)).trans ?_
  have k : sys.sumKinds (fun _ _ => 1 / W) = ∑ _ : Unit, ∑ _ ∈ range 2, 1 / W := rfl
  have l : Fintype.card sys.Link = 8 := Fintype.card_fin 8
  rw [z, k, l]
  simp only [div_eq_mul_inv] at *
  simp; linarith
/-- For the true statement Out is nonempty with probability at least 1/4. -/
theorem toy_out : 1 / 4 ≤ (game true).line.law.P fun H => ((game true).line.Out H).Nonempty := by
  have h1 := acc_prob true
  have h2 : (game true).line.law.P (fun H => ¬ Ordered (tree true) H) ≤ _ :=
    order_lemma (tree true) (game true).fresh 2 (hyp true 1 one_pos).hQ
  have h3 : (game true).line.law.P (game true).Acc ≤ _ := (Law.P_mono _ fun H a => ?_).trans
    (Law.P_or _ (fun H => ((game true).line.Out H).Nonempty) fun H => ¬ Ordered (tree true) H)
  · rw [show Fintype.card sys.Link = 8 from Fintype.card_fin 8] at h2
    norm_num at h1 h2; linarith
  · refine or_not.imp (fun o => ?_) id
    have : (game true).line.Out H = made true H := if_pos ⟨a, trivial, o⟩
    exact ⟨_, this.ge a.choose_spec.1⟩

/-- Work factors always exist: W = T. -/
theorem hyp_trivial {S : Sys} {t : Tree S.Query S.Ans} (G : Game S t) (b : Break S t.Run) {Q κ m}
    (h : G.Params Q κ 1 1 m fun _ _ => 1) : G.Hyp b Q κ 1 1 m fun _ _ => 1 := by
  have key : ∀ {f : G.line.Run → G.line.Tapes → ℝ} {c : ℝ} (E : Set G.line.Point), (∀ H tp, 1 ≤ f H tp) →
      (∀ n, G.line.Mean n f ≤ c) → G.line.PP.real E ≤ 1 * (G.line.MeanU f).toReal / 1 := by
    intro f c E f1 hc
    rw [one_mul, div_one]
    refine MeasureTheory.measureReal_le_one.trans (ENNReal.toReal_one.symm.trans_le (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (G.line.MeanU_le (fun H tp => zero_le_one.trans (f1 H tp)) hc)) ?_))
    refine le_trans (by simp) (MeasureTheory.lintegral_mono (f := fun _ => 1) fun ω =>
      Filter.le_liminf_of_le (h := .of_forall fun n => ENNReal.one_le_ofReal.mpr (f1 _ _)))
  refine ⟨h, fun _ _ => one_pos, one_pos, fun id i hi => key _ (fun H tp => ?_) fun n => G.line.cost_F n id i hi,
    key _ (fun H tp => ?_) (G.cost_ExtBrk h.K1)⟩
  · exact_mod_cast Nat.le_add_right _ _
  · unfold MainLine.ExtBrkTime; have := Nat.cast_nonneg (α := ℝ); linarith [this (G.line.ExtRuns H tp), this #(G.line.Out H)]

/-! ### Toys 2 to 4 -/
open Ledger
/-- For any relation: the one column is the witness, and challenge true lets anything pass. -/
noncomputable def triv {Inst Wit : Type} [Inhabited Wit] (R : Inst → Wit → Prop) : IOP Inst Unit Wit Bool Wit where
  last := 0
  ℓ := 1
  law _ := Law.uniform _
  pos _ := {0}
  pos_ne _ := singleton_nonempty _
  pos_sub _ := by simp
  V X _ ρ f := ρ = true ∨ R X (f 0)
  V_local X c ρ f f' h := by rw [h _ (mem_singleton_self _)]; exact id
  R := R
  ε _ := 1 / 2
  ε0 _ := by norm_num
  B _ _ _ _ := False
  B_small _ _ _ h := absurd h (Nat.not_lt_zero _)
  Dec _ _ g := (g 0).getD default
  CK X f c _ _ A _ h := by
    by_cases h0 : 0 ∈ A <;> by_cases h1 : R X (f 0) <;> simp [Law.P, Law.E, Law.uniform, ind, h0, h1] at h ⊢
    all_goals norm_num at h
def hc : Call Bool (Bool × Bool) Unit Unit → Bool
  | .c1 sk => sk.1
  | .c5 ak _ => ak
  | _ => false
abbrev L : Ledger Bool := ⟨Bool × Bool, Unit, Unit, Bool, Unit, hc, id, 1⟩
noncomputable abbrev sys1 (Wit : Type) [Inhabited Wit] (R : (L.Tx × ℕ) × Bool → Wit → Prop)
    (lab : Option (Bool → Bool)) : Sys where
  Ty := Unit
  Stmt := L.Tx × ℕ
  Port := Bool
  Msg := Unit
  Sym := Wit
  Chal := Bool
  Wit := Wit
  Nonce := Unit
  Salt := Unit
  Str := L.Cl ⊕ (Unit × Wit) ⊕ (Bool × Bool)
  Hash := Bool
  Dig := Unit
  Link := Unit
  iop _ := triv R
  h := Sum.elim hc fun _ => false
  leaf := .inr ∘ .inl
  leaf_inj := Sum.inr_injective.comp Sum.inl_injective
  node := .inr ∘ .inr
  node_inj := Sum.inr_injective.comp Sum.inr_injective
  depth _ := 0
  D _ _ _ := ()
  b _ _ := 1
  K _ _ := 1
  lab _ := lab
section
variable {Wit : Type} [Inhabited Wit] {R : (L.Tx × ℕ) × Bool → Wit → Prop} {lab : Option (Bool → Bool)}
def prf1 (x : L.Tx × ℕ) (y : Bool) (w : Wit) (β : Option (sys1 Wit R lab).Str) (ρ : Bool) : (sys1 Wit R lab).Proof :=
  ⟨(), x, fun _ => (), fun _ => ρ, fun _ => (), y, false, fun _ => (), fun _ => (), fun _ => ⟨w, (), []⟩, β⟩
theorem check1 {x y w β ρ} (h : ρ = true ∨ R (x, y) w) : (prf1 (R := R) (lab := lab) x y w β ρ).Check :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, h⟩
theorem ordered1 (t : Tree (sys1 Wit R lab).Query (sys1 Wit R lab).Ans) (H : t.Run) : Ordered t H :=
  fun _ h => List.singleton_sublist.mpr (h List.mem_cons_self)
theorem half (q : (sys1 Wit R lab).Query) : (sys1 Wit R lab).oracle.γ q = 1 / 2 := pow_one _
theorem params1 {t} (G : Game (sys1 Wit R lab) t) (hQ : ∀ H, t.nq H ≤ 1) (rd : ∀ H, G.Reader H) :
    G.Params 1 0 1 1 2 fun _ _ => 1 :=
  ⟨hQ, (Law.P_mono _ fun H h => h.2 (rd H)).trans (Law.P_false _).le, zero_le_one, fun _ => le_rfl, zero_le_two,
    fun _ i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; simp only [triv]; norm_num⟩
end

/-! Toy 2: one transaction takes 1 from the empty pool and passes by luck. -/
instance : Inhabited L.SpendWit := ⟨⟨[], []⟩⟩
noncomputable abbrev S2 := sys1 L.SpendWit (fun X w => Spend X.1.1 w) none
def txPlain : L.Tx := ⟨false, [], [], 1, ()⟩
def π2 : S2.Proof := prf1 (txPlain, 0) false default none true
noncomputable def t2 : Tree S2.Query S2.Ans := .sample (π2.q 0) .leaf fun _ => .leaf
noncomputable def G2 : Game S2 t2 where
  fresh := by rintro (_ | _); exacts [List.nodup_nil, List.nodup_singleton _]
  Acc H := H = .inr ⟨((), true), ()⟩
  Reader _ := True
  Sel _ := {π2}
  check _ _ _ π h := mem_singleton.mp h ▸ check1 (Or.inl rfl)
  derive := by rintro _ rfl _ π h; rw [mem_singleton.mp h]; exact List.Subset.refl _
  firsts _ _ _ _ h _ h' _ := (mem_singleton.mp h).trans (mem_singleton.mp h').symm
  label _ _ _ π h := mem_singleton.mp h ▸ rfl
noncomputable def P2 : Supply G2 L where
  enc := .inl
  inj := Sum.inl_injective
  h_eq _ := rfl
  tx := Prod.fst
  wit := id
  txs _ := [txPlain]
  snaps _ := [[]]
  claims _ := []
  spends _ := [π2]
  cover _ _ _ := rfl
  rel _ _ _ _ h := h
theorem toy_supply : (∀ H, ∀ π ∈ P2.spends H, π ∈ G2.Sel H) ∧ G2.Hyp P2.toBreak 1 0 1 1 2 (fun _ _ => 1) ∧
    P2.Sup (.inr ⟨((), true), ()⟩) ∧ G2.line.law.w (.inr ⟨((), true), ()⟩) = 1 / 4 := by
  refine ⟨fun _ _ h => mem_singleton.mpr (List.mem_singleton.mp h), hyp_trivial _ _ (params1 _ (by
    rintro (_ | _) <;> exact le_rfl) fun _ => trivial), ⟨rfl, Accepted.tx txPlain .init ⟨_, List.mem_cons_self, rfl⟩
      List.not_mem_nil List.nodup_nil (Nat.zero_le _), ⟨List.nodup_nil, fun _ h => by cases h⟩, by decide⟩, ?_⟩
  change S2.oracle.γ _ * (_ * _ * 1) = _
  rw [half]; simp [Law.uniform, triv]; norm_num

/-! Toy 3: the adversary forges with a second preimage of ak. If grinding fails it calls Reveal and goes on
in a way that depends on the key. -/
noncomputable abbrev S3 := sys1 (L.Key × Bool) (fun X w => Approval (L := L) X.2 w) (some id)
def o3 (ak : Bool) : L.Note := ⟨ak, (), 0, (), 0⟩
def txKeyed : L.Tx := ⟨false, [false], [], 0, ()⟩
def π3 (ak ρ : Bool) : S3.Proof := prf1 (txKeyed, 0) ak ((ak, false), false) (some (.inl (.c5 ak false))) ρ
noncomputable def after : Bool → Tree S3.Query S3.Ans
  | true => .leaf
  | false => .coin 2 (Law.uniform _) fun _ => .leaf
noncomputable def nxKeyed (k : Keys (S := S3) L 1) : Tree S3.Query S3.Ans :=
  .sample ((π3 false false).q 0) (after (k 0).2) fun _ => .leaf
noncomputable def apprKeyed : (keyTree nxKeyed).Run → S3.Proof
  | ⟨i, .inl _⟩ => π3 (keyAt i 0).1 false
  | ⟨i, .inr ⟨a, _⟩⟩ => π3 (keyAt i 0).1 a.2
theorem quiet (z : Bool) (H : (after z).Run) : (after z).log H = [] ∧ (after z).nq H = 0 := by
  cases z; exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
noncomputable def GKeyed : Game S3 (keyTree nxKeyed) where
  fresh := by
    rintro ⟨i, H | _⟩
    · simp only [Tree.qlog, Tree.log, nxKeyed, (quiet _ H).1]; exact List.nodup_nil
    · exact List.nodup_singleton _
  Acc H := H.2.isRight
  Reader _ := True
  Sel H := if H.2.isRight then {apprKeyed H} else ∅
  check := by rintro ⟨i, _ | _⟩ ⟨⟩ _ π h; exact mem_singleton.mp h ▸ check1 (Or.inr rfl)
  derive := by rintro ⟨i, _ | _⟩ ⟨⟩ _ π h; rw [mem_singleton.mp h]; exact List.Subset.refl _
  firsts := by rintro ⟨i, _ | _⟩ ⟨⟩ _ π h π' h' _; exact (mem_singleton.mp h).trans (mem_singleton.mp h').symm
  label := by rintro ⟨i, _ | _⟩ ⟨⟩ _ π h; rw [mem_singleton.mp h]; exact ⟨_, rfl, rfl⟩
noncomputable def AKeyed : AuthData GKeyed where
  enc := .inl
  inj := Sum.inl_injective
  h_eq _ := rfl
  stmt := id
  port := id
  wit := id
  txs _ := [txKeyed]
  j _ := 0
  o H := o3 (keyAt H.1 0).1
  item _ := (txKeyed, 0)
  Rev H _ := H.2.isLeft
  logged _ := []
  tries _ := []
  appr := apprKeyed
theorem thfKeyed (i a) : AKeyed.Thf ⟨i, .inr a⟩ ∧ AKeyed.Plain ⟨i, .inr a⟩ :=
  ⟨⟨rfl, List.mem_cons_self, rfl, rfl, Bool.false_ne_true, List.not_mem_nil⟩,
    fun _ _ _ => Subsingleton.elim _ _, rfl, fun ⟨_, h, _⟩ => by cases h⟩
theorem rulesKeyed : AKeyed.Rules where
  tries _ _ h := by cases h
  read := by rintro ⟨i, _ | _⟩ ⟨⟨⟩, -⟩ _; exact ⟨rfl, check1 (Or.inr rfl), rfl⟩
  rel := by rintro ⟨i, _ | _⟩ _ h <;> exact h
  label := by rintro ⟨i, _ | _⟩ <;> rfl
  select := by rintro ⟨i, _ | _⟩ ⟨⟨⟩, -⟩ _; exact mem_singleton_self _
  only := by
    rintro ⟨i, _ | _⟩ π h _
    exacts [absurd h (notMem_empty _), ⟨mem_singleton.mp h, thfKeyed _ _⟩]
  blind j i i' _ e := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine .sample (.cut (fun _ => if_pos rfl) fun _ => if_pos rfl) fun a => .leaf ?_
    have out : ∀ i, GKeyed.line.Out ⟨i, .inr ⟨a, ()⟩⟩ = {π3 (keyAt i 0).1 a.2} := fun i => if_pos ⟨rfl, trivial, ordered1 _ _⟩
    exact (if_neg Bool.false_ne_true).trans (Eq.trans (congrArg some ((out i).trans
      ((congrArg (fun ak => {π3 ak a.2}) e).trans (out i').symm))) (if_neg Bool.false_ne_true).symm)
theorem toy_authority : AKeyed.Rules ∧ GKeyed.Hyp (AKeyed.toBreak fun _ _ => none) 1 0 1 1 2 (fun _ _ => 1) ∧
    GKeyed.line.law.P AKeyed.Thf = 1 / 2 := by
  refine ⟨rulesKeyed, hyp_trivial _ _ (params1 _ ?_ fun _ => trivial), (Tree.E_coin S3.oracle _).trans ?_⟩
  · rintro ⟨i, H | _⟩
    exacts [(congrArg (· + 1) (quiet _ H).2).le, le_rfl]
  · refine (sum_congr rfl fun i _ => congrArg _ ((Tree.E_sample S3.oracle _).trans ?_)).trans (Law.E_const _ (1 / 2))
    have no : ∀ H, ¬ AKeyed.Thf ⟨i, .inl H⟩ := fun H h => Bool.false_ne_true h.1
    simp only [ind_pos (thfKeyed _ _).1, ind_neg (no _), Law.E_const, mul_one, mul_zero, Law.total, half, zero_add]

/-! Toy 4: a spend (type false) and an approval (type true) with no label; the spend's witness names the key. -/
noncomputable abbrev S4 : Sys := { S3 with
  Ty := Bool
  finTy := inferInstance
  iop := fun id => triv fun X w => if id then Approval (L := L) X.2 w else w.2 = X.2
  depth := fun _ => 0
  D := fun _ _ _ => ()
  b := fun _ _ => 1
  K := fun _ _ => 1
  lab := fun _ => none }
def π4 (id ak ρ : Bool) : S4.Proof :=
  ⟨id, (txKeyed, 0), fun _ => (), fun _ => ρ, fun _ => (), ak, false, fun _ => (), fun _ => (),
    fun _ => ⟨((ak, false), ak), (), []⟩, none⟩
noncomputable def nxSigners (_ : Keys (S := S4) L 1) : Tree S4.Query S4.Ans :=
  .sample ((π4 false false false).q 0) .leaf fun _ => .sample ((π4 true false false).q 0) .leaf fun _ => .leaf
noncomputable def madeSigners : (keyTree nxSigners).Run → Option (Bool → S4.Proof)
  | ⟨i, .inr ⟨a, .inr ⟨a', _⟩⟩⟩ => some fun id => π4 id (keyAt i 0).1 (if id then a'.2 else a.2)
  | _ => none
theorem memSigners {H π} (h : π ∈ (madeSigners H).elim ∅ (image · univ)) : ∃ i a a' id, H = ⟨i, .inr ⟨a, .inr ⟨a', ()⟩⟩⟩ ∧
    π = π4 id (keyAt i 0).1 (if id then a'.2 else a.2) := by
  rcases H with ⟨i, _ | ⟨a, _ | ⟨a', _⟩⟩⟩
  iterate 2 exact absurd h (notMem_empty _)
  obtain ⟨id, -, e⟩ := mem_image.mp h
  exact ⟨i, a, a', id, rfl, e.symm⟩
noncomputable def GSigners : Game S4 (keyTree nxSigners) where
  fresh := by
    rintro ⟨i, _ | ⟨a, _ | ⟨a', _⟩⟩⟩
    exacts [List.nodup_nil, List.nodup_singleton _,
      List.nodup_cons.mpr ⟨fun h => (by cases List.mem_singleton.mp h), List.nodup_singleton _⟩]
  Acc H := (madeSigners H).isSome
  Reader _ := True
  Sel H := (madeSigners H).elim ∅ (image · univ)
  check _ _ _ _ h := by
    obtain ⟨i, a, a', id, rfl, rfl⟩ := memSigners h
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, Or.inr (by cases id <;> rfl)⟩
  derive _ _ _ _ h := by
    obtain ⟨i, a, a', _ | _, rfl, rfl⟩ := memSigners h
    exacts [List.cons_subset_cons _ (List.nil_subset _), List.subset_cons_self _ _]
  firsts _ _ _ _ h _ h' e := by
    obtain ⟨i, a, a', id, rfl, rfl⟩ := memSigners h
    obtain ⟨_, _, _, id', ⟨⟩, rfl⟩ := memSigners h'
    obtain rfl : id = id' := (Prod.mk.inj e).1
    rfl
  label _ _ _ _ h := by obtain ⟨i, a, a', id, rfl, rfl⟩ := memSigners h; rfl
theorem out4 (H) : GSigners.line.Out H = GSigners.Sel H := by
  rcases H with ⟨i, _ | ⟨a, _ | ⟨a', _⟩⟩⟩
  iterate 2 exact ite_self _
  exact if_pos ⟨rfl, trivial, fun _ h => List.singleton_sublist.mpr (h List.mem_cons_self)⟩
theorem fewSigners (H) : #{π ∈ GSigners.line.Out H | π.id = true} ≤ 1 := card_le_one.mpr fun π h π' h' => by
  obtain ⟨i, a, a', id, rfl, rfl⟩ := memSigners ((out4 H).le (mem_filter.mp h).1)
  obtain ⟨_, _, _, id', ⟨⟩, rfl⟩ := memSigners ((out4 _).le (mem_filter.mp h').1)
  obtain rfl : id = id' := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  rfl
noncomputable def D4 : Signers GSigners where
  Appr id := id = true
  tie H π := (madeSigners H).elim π (· false)
  name H π w := if w.2 = π.y ∧ π.y = (keyAt H.1 0).1 ∧ H.2.isRight then some (.inl (.c5 w.2 false)) else none
  port := id
  Hid a H := ∃ j, S4.h a = AuthData.ak H j ∧ ¬ H.2.isLeft
  nT := 1
  tie_mem H π h _ := by
    obtain ⟨i, a, a', id, rfl, rfl⟩ := memSigners ((out4 H).le h)
    exact ⟨(out4 _).ge (mem_image_of_mem _ (mem_univ false)), Bool.false_ne_true⟩
  tie_few H σ := (sum_le_sum fun _ _ => ind_le_one _).trans (by
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]; convert fewSigners H)
  name_ok H π w a h := by
    split_ifs at h with c
    cases h
    exact ⟨c.1, 0, c.1.trans c.2.1, Sum.not_isLeft.mpr c.2.2⟩
  Rev H _ := H.2.isLeft
  kf := S4.h
  Sec := L.Key
  key := Prod.fst
  sec := id
  mult := 1
  mult_le s := by
    rw [sum_ind]
    exact Nat.cast_le.mpr (card_le_one.mpr fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  nS := 1
  hid _ _ := Iff.rfl
  inj _ _ _ _ _ _ := Subsingleton.elim _ _
  few H := by convert fewSigners H
  blind j i i' _ e := by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine .sample (.cut (fun _ => if_pos rfl) fun _ => if_pos rfl) fun a => .sample (.leaf ?_) fun a' => .leaf ?_
    all_goals refine (if_neg Bool.false_ne_true).trans (Eq.trans (congrArg some ((out4 _).trans
      (Eq.trans ?_ (out4 _).symm))) (if_neg Bool.false_ne_true).symm)
    exacts [rfl, congrArg (fun ak => image (fun id => π4 id ak (if id then a'.2 else a.2)) univ) e]
noncomputable def b4 : Break S4 GSigners.line.Run := ⟨_, Found S4, some, fun z h => ⟨z, rfl, h⟩, fun H w =>
  ((madeSigners H).bind fun f => w (f true)).map fun z => (.inl (.c1 z.1), .inl (.c1 (keyAt H.1 0))), fun _ _ => False⟩
theorem toy_signers : D4.Witnessed b4 GSigners.Acc (fun _ => False) ∧ GSigners.line.law.P GSigners.Acc = 1 / 4 := by
  refine ⟨⟨fun _ h => h, ?_⟩, (Tree.E_coin S4.oracle _).trans ((sum_congr rfl fun i _ => congrArg _
    ((Tree.E_sample S4.oracle _).trans ?_)).trans (Law.E_const _ (1 / 4)))⟩
  · rintro ⟨i, _ | ⟨a, _ | ⟨a', _⟩⟩⟩ - ⟨⟩ - w hw
    have m := fun id => (out4 ⟨i, .inr ⟨a, .inr ⟨a', ()⟩⟩⟩).ge (mem_image_of_mem _ (mem_univ id))
    obtain ⟨z0, h0, w0⟩ := hw _ (m false) fun h => absurd h Bool.false_ne_true
    have nm : (w (D4.tie ⟨i, .inr ⟨a, .inr ⟨a', ()⟩⟩⟩ (π4 true (keyAt i 0).1 a'.2))).bind
        (D4.name ⟨i, .inr ⟨a, .inr ⟨a', ()⟩⟩⟩ (π4 true (keyAt i 0).1 a'.2)) = some (.inl (.c5 z0.2 false)) :=
      (congrArg (Option.bind · _) h0).trans (if_pos ⟨w0, rfl, rfl⟩)
    obtain ⟨z, h1, w1⟩ := hw _ (m true) fun _ h => by cases nm.symm.trans h
    by_cases e : z.1 = keyAt i 0
    · exact Or.inr ⟨_, m true, rfl, _, 0, z, nm, w0, h1, e⟩
    · exact Or.inl ⟨_, congrArg (Option.map _) h1, fun h => e (Call.c1.inj (Sum.inl.inj h)), Eq.symm w1⟩
  · have g : ∀ q, S4.oracle.γ q = 1 / 2 := fun _ => pow_one _
    simp only [Tree.E_sample, GSigners, madeSigners, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ind_neg not_false,
      ind_pos trivial, Law.E_const, mul_one, mul_zero, Law.total, g, zero_add, ← sum_mul]
    norm_num
end TapeTheorems.Toy
