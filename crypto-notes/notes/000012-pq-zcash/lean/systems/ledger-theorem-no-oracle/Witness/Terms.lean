import MainLines.Statements
/-! A prover with no witness that picks its column after the challenge. It always wins if the digest is constant
(weak = false) or if h is constant (weak = true). So the terms in W_i and in W* are needed. -/
open Finset BigOperators Classical
namespace TapeTheorems.Witness

noncomputable def guess : IOP (Unit × Unit) Unit (Fin 16) (Fin 16) Unit where
  last := 0
  ℓ := 1
  law _ := Law.uniform _
  pos _ := {0}
  pos_ne _ := singleton_nonempty _
  pos_sub _ := by simp
  V _ _ ρ f := ρ = f 0
  V_local X c ρ f f' h := by rw [h _ (mem_singleton_self _)]; exact id
  R _ _ := False
  ε _ := 1 / 16
  ε0 _ := by norm_num
  B _ _ _ _ := False
  B_small _ _ _ h := absurd h (Nat.not_lt_zero _)
  Dec _ _ _ := ()
  CK X f c _ _ A _ h := absurd h (not_lt.mpr ((Law.P_mono _ fun _ hρ => hρ.2).trans
    ((Law.P_uniform_eq (f 0)).trans (by simp)).le))
noncomputable def sysE (weak : Bool) : Sys where
  Ty := Unit
  Stmt := Unit
  Port := Unit
  Msg := Unit
  Sym := Fin 16
  Chal := Fin 16
  Wit := Unit
  Nonce := Unit
  Salt := Unit
  Str := (Unit × Fin 16) ⊕ (ℕ × ℕ)
  Hash := ℕ
  Dig := Tau Unit ℕ Unit Unit
  Link := Fin 16
  iop _ := guess
  h z := if weak then 0 else Encodable.encode z
  leaf := .inl
  leaf_inj := Sum.inl_injective
  node := .inr
  node_inj := Sum.inr_injective
  depth _ := 0
  D _ _ τ := if weak then τ else .first () 0 ()
  b _ _ := 0
  K _ _ := 1
  lab _ := none
variable (weak : Bool)
noncomputable def prfE (a : (sysE weak).Ans) : (sysE weak).Proof where
  id := ()
  x := ()
  d _ := .first () (0 : ℕ) ()
  ρ _ := a.2
  lk _ := a.1
  y := ()
  rt := (sysE weak).h ((sysE weak).leaf ((), a.2))
  ν _ := ()
  m _ := ()
  opn _ := ⟨a.2, (), []⟩
  β := none
noncomputable def treeE : Tree (sysE weak).Query (sysE weak).Ans :=
  .sample ⟨(), 0, (), [.first () (0 : ℕ) ()], none⟩ .leaf fun _ => .leaf
noncomputable def madeE : (treeE weak).Run → Finset (sysE weak).Proof
  | .inr ⟨a, _⟩ => {prfE weak a}
  | _ => ∅
theorem mem {H π} (h : π ∈ madeE weak H) : ∃ a u, H = .inr ⟨a, u⟩ ∧ π = prfE weak a := by
  rcases H with _ | ⟨a, u⟩ <;> simp only [madeE, notMem_empty, mem_singleton] at h
  exact ⟨a, u, rfl, h⟩
noncomputable def gameE : Game (sysE weak) (treeE weak) where
  fresh := by
    rintro (_ | ⟨a, _⟩)
    exacts [List.nodup_nil, List.nodup_singleton _]
  Acc H := (madeE weak H).Nonempty
  Reader _ := True
  Sel := madeE weak
  check H _ _ π h := by
    obtain ⟨a, u, rfl, rfl⟩ := mem weak h
    refine ⟨fun i hi => ?_, fun p _ => ⟨rfl, rfl⟩, rfl⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    cases weak <;> rfl
  derive H _ _ π h := by obtain ⟨a, u, rfl, rfl⟩ := mem weak h; exact List.Subset.refl _
  firsts H _ _ π h π' h' _ := by
    obtain ⟨a, u, rfl, rfl⟩ := mem weak h
    exact (mem_singleton.mp h').symm
  label H _ _ π h := by obtain ⟨a, u, rfl, rfl⟩ := mem weak h; rfl
noncomputable def brkE : Break (sysE weak) (treeE weak).Run :=
  ⟨_, Found (sysE weak), some, fun z h => ⟨z, rfl, h⟩, fun _ _ => none, fun _ _ => False⟩
theorem witnessedE : (gameE weak).Witnessed (brkE weak) (gameE weak).Acc fun _ => False :=
  ⟨fun _ h => h, fun _ _ ⟨π, hπ⟩ _ _ hw => by
    obtain ⟨z, -, h⟩ := hw π hπ
    exact h.elim⟩
theorem winsE : (gameE weak).line.law.P (gameE weak).Acc = 1 := by
  refine (Tree.E_sample (sysE weak).oracle _).trans ?_
  have y : ∀ a u, (gameE weak).Acc (.inr ⟨a, u⟩) := fun a u => singleton_nonempty _
  have g : ∀ q, (sysE weak).oracle.γ q = 1 := fun q => pow_zero _
  simp only [ind_pos (y _ _), Law.E_const, mul_one, Law.total, g, sub_self, zero_mul, zero_add]
theorem queriesE (H) : (treeE weak).nq H ≤ 1 := by rcases H with _ | _ <;> exact le_rfl

/-- Constant digest, injective h: Ext and Brk never find a collision, the prover always wins, and the terms without
W_i sum to 1/8 + 4/W*. -/
theorem digest_terms_needed (Wc : ℝ) (hW : 8 ≤ Wc) :
    (∀ H tp, ¬ (brkE false).Solved ((gameE false).line.ExtBrk (brkE false) H tp)) ∧
    ¬ (gameE false).line.law.P (gameE false).Acc ≤ 0 + 1 / 16 + 0 + 0 + 1 * (1 / 16 + 2 / Wc * 1) + 2 * 1 / Wc := by
  refine ⟨fun _ _ ⟨z, _, h⟩ => h.1 (Encodable.encode_injective (α := (Unit × Fin 16) ⊕ (ℕ × ℕ)) h.2), ?_⟩
  rw [winsE, not_le]
  have : 2 / Wc ≤ 2 / 8 := by gcongr
  simp only [mul_one]; linarith
/-- Constant h, injective digest: no filter fails, the prover always wins, and the terms without W* sum to
1/8 + 2/W. -/
theorem collision_terms_needed (W : ℝ) (hW : 8 ≤ W) :
    (∀ H tp, ¬ (gameE true).line.FWin () 0 H tp) ∧
    ¬ (gameE true).line.law.P (gameE true).Acc ≤ 0 + 1 / 16 + 0 + 0 + 1 * (1 / 16 + 1 / W) + 1 / W := by
  constructor
  · rintro H tp ⟨π, hπ, -, U, hU⟩
    have out : ∀ {H π}, π ∈ (gameE true).line.Out H → π.val 0 = (.first () (0 : ℕ) (), none) := fun {H π} h => by
      simp only [Game.line] at h
      split_ifs at h
      · obtain ⟨a, u, rfl, rfl⟩ := mem true h; rfl
      · exact absurd h (notMem_empty _)
    obtain ⟨s, hs, -⟩ := (gameE true).line.node_spec hπ 0 (Nat.zero_le _)
    obtain ⟨hat, h0⟩ := (gameE true).line.at_of_node hπ (Nat.zero_le _) hs
    simp only [MainLine.Fil, hs, Option.elim_some] at hU
    obtain ⟨h1, h2⟩ := fail_spec _ _ _ _ _ hU
    have : insert (π.val 0) U ⊆ {π.val 0} := fun u hu => mem_singleton.mpr <|
      (mem_insert.mp hu).elim id fun hu => by
        obtain ⟨a, -, ha⟩ := h2 u hu
        obtain ⟨π', h', rfl⟩ := (gameE true).line.val_eq.mp ha
        rw [h0, out h'.2.1, out hπ]
    have c : 1 + 1 ≤ 1 := le_trans (by convert h1; rfl) ((card_le_card this).trans (card_singleton _).le)
    omega
  · rw [winsE, not_le]
    have : 1 / W ≤ 1 / 8 := by gcongr
    linarith
end TapeTheorems.Witness
