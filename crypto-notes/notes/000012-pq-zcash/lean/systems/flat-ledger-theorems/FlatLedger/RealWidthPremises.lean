import FlatLedger.RealWidthToyProof
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace FlatLedger.ToyWidths
open Par Gate Gate.OneCallLayout
open Toy (Tm l0)
def hS : (Unit × Unit) ⊕ (Tm × Tm) → Tm
  | .inl _ => .z 1
  | .inr y => .c y.1 y.2
theorem hS_inj : Function.Injective hS := by
  rintro (⟨⟨⟩, ⟨⟩⟩ | ⟨a, a'⟩) (⟨⟨⟩, ⟨⟩⟩ | ⟨b, b'⟩) h <;> simp_all [hS]
noncomputable def sys : Sys where
  Ty := Unit
  Stmt := P.Stmt
  Port := P.Ports
  Msg := Unit
  Sym := Unit
  Chal := Bool
  Wit := Unit
  Nonce := Unit
  Salt := Unit
  Str := (Unit × Unit) ⊕ (Tm × Tm)
  Hash := Tm
  Dig := Tau P.Ports Tm Unit Unit
  Link := Fin (2 ^ 256)
  neLink := ⟨l0⟩
  iop _ := TapeTheorems.Toy.triv fun X _ => Rel X.1 X.2 w ∧ w.Rng X.1.f
  h := hS
  leaf := .inl
  leaf_inj := Sum.inl_injective
  node := .inr
  node_inj := Sum.inr_injective
  depth _ := 0
  D _ _ τ := τ
  b _ _ := 0
  K _ _ := 1
  lab _ := none
noncomputable def prf (a : sys.Ans) : sys.Proof :=
  ⟨(), stmt V.ch f, fun _ => .first q (.z 1) (), fun _ => a.2, fun _ => a.1, q, .z 1, fun _ => (), fun _ => (),
    fun _ => ⟨(), (), []⟩, none⟩
noncomputable def tree : Tree sys.Query sys.Ans := .sample ((prf (l0, true)).q 0) .leaf fun _ => .leaf
noncomputable def play : Play sys P tree where
  Str := List Gate.F
  h := H0
  enc := enc 0
  G := fm Z
  enc_inj := fm_inj Z
  h_eq _ _ := rfl
  emb _ := ([], [])
  emb_ok _ h := absurd (hS_inj h.2) h.1
  stm := id
  port := id
  wit _ := w
  nolab _ := rfl
  fresh := by rintro (_ | ⟨a, _⟩); exacts [List.nodup_nil, List.nodup_singleton _]
  Acc H := match H with | .inl _ => False | .inr ⟨a, _⟩ => a.2 = true
  Reader _ := True
  Clash _ := False
  view _ := V
  claims _ := [o]
  claims_named _ := List.Subset.refl _
  Rev _ _ := False
  job _ := J
  proofs H := match H with | .inl _ => [] | .inr ⟨a, _⟩ => [prf a]
  rows _ _ _ _ _ _ h := h
  native _ _ := valid
  tr _ _ := ⟨List.nodup_singleton _, fun _ _ _ => List.cons_ne_nil _ _⟩
  approved _ _ h := nomatch h
  ranged _ _ := ⟨fun _ h => List.mem_singleton.mp h ▸ fmt, fun _ h => (nomatch h),
    fun _ h => List.mem_singleton.mp h ▸ rng⟩
  read := by
    rintro (_ | ⟨a, _⟩) h _
    · exact h.elim
    · refine .cons ⟨rfl, rfl, List.Subset.refl _, rfl, ⟨fun i hi => ?_, fun _ _ => ⟨rfl, rfl⟩, Or.inl h⟩,
        ⟨fun _ _ => rfl, fun hp => (Bool.false_ne_true (pbf.symm.trans hp)).elim, rfl⟩⟩ .nil
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl

theorem noShortCol (H) : ¬ play.ShortCol H := play.not_found P.bits s1

theorem hyp (W : ℝ) (hW : 0 < W) : play.Premises 1 0 4 W (1 / 2 + 12 / W) W fun _ _ => W where
  queries := by rintro (_ | ⟨a, _⟩) <;> simp [tree, Tree.nq]
  QT := by norm_num
  T4 := le_rfl
  links := Fintype.card_fin _
  nolist _ _ := rfl
  reader := (Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le
  clash := (Law.P_false _).le.trans (by positivity)
  short := ((Law.P_mono _ fun H h => noShortCol H h).trans (Law.P_false _).le).trans (by positivity)
  W0 _ _ := hW
  Wc0 := hW
  digest id i hi := (TapeTheorems.Toy.never _ (by
    rintro H tp ⟨π, hπ, -, U, hU⟩
    rcases play.game.line.fail_solves hπ hi hU with ⟨h1, d, h2⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
    · obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp h1
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact ne ((h2 u hu).trans (h2 v hv).symm)
    · exact h.1 (hS_inj h.2))).trans (by positivity)
  wide := (TapeTheorems.Toy.never _ fun H tp h => by
    unfold MainLine.ExtBrk at h
    erw [dif_neg fun ⟨_, c, _⟩ => c.1 (hS_inj c.2)] at h
    refine play.brk_none (fun _ => nc fun x hx => ?_) h
    obtain ⟨_, _, e⟩ := List.mem_filterMap.mp hx
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
    exact e.symm).trans (by positivity)
  m0 := by positivity
  max id i hi := by
    have := one_div_pos.mpr hW
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp only [sys, TapeTheorems.Toy.triv]; norm_num; simp only [div_eq_mul_inv, one_mul] at this ⊢; linarith
/-- With a toy hash and a toy proof system, the hypotheses of the safety theorem hold at real widths, for every work factor, and a cheater nearly meets the bound. -/
theorem toyR (W : ℝ) (hW : 0 < W) : play.Premises 1 0 4 W (1 / 2 + 12 / W) W (fun _ _ => W) ∧
    play.game.line.law.P (fun H => play.Acc H ∧ play.Three H) = 1 / 2 ∧
    Play.epsC sys 1 0 4 W (1 / 2 + 12 / W) (fun _ _ => W) + 4 / W = 1 / 2 + 36 / 2 ^ 256 + 28 / W ∧
    ∀ H, Sup (play.view H).ch (play.claims H) := by
  refine ⟨hyp W hW, ?_, ?_, fun _ => sup⟩
  · have t : ∀ H, play.Three H := fun _ => Or.inl sup
    refine (congrArg play.game.line.law.P (funext fun H => propext (and_iff_left (t H)))).trans ?_
    refine (Tree.E_sample sys.oracle _).trans ?_
    have g0 : sys.oracle.γ ((prf (l0, true)).q 0) = 1 := pow_zero _
    simp only [play, Law.E_const, g0, sub_self, zero_mul, zero_add, one_mul]
    refine (Law.E_prod (Law.uniform sys.Link) (Law.uniform Bool) fun a => ind (a.2 = true)).trans
      ((Law.E_const (Law.uniform sys.Link) ((Law.uniform Bool).E fun b => ind (b = true))).trans ?_)
    simp [Law.E, Law.uniform, ind]
  · have k : sys.sumKinds (fun _ _ => 4 / W) = ∑ _ : Unit, ∑ _ ∈ Finset.range 1, 4 / W := rfl
    rw [Play.epsC, k]; simp; ring
end FlatLedger.ToyWidths
