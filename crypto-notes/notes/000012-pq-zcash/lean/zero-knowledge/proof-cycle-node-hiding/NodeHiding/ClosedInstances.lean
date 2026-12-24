import NodeHiding.CheckTiedCircuits
import NodeHiding.AllAttemptsSided
import NodeHiding.LedgerPrivacyInstance
import NodeHiding.UniformReductions
import NodeHiding.SplicePremiseTests
/-! The premises of the node, seeding and ledger theorems for toy circuits at |K| = 2^64, |F| = 2^192, n° = 42 and 54,
with no hypothesis left. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding World

abbrev Z256 := Fin 4 → K64
theorem card256 : Nat.card Z256 = 2 ^ 256 := by rw [Nat.card_fun, card64, Nat.card_fin, ← pow_mul]
def basis3 : Module.Basis (Fin 3) K64 F192 :=
  have : Module.Finite K64 F192 := Module.Finite.of_finite
  Module.finBasisOfFinrankEq _ _ rank3
/-- sizes 42 and 54, the table 𝖬 = 1, and coins of the fold that do not read the data -/
def reg0 (Pf Dt : Type) (e : ℕ) : Reg K64 F192 Bool K64 Pf Dt Z256 e :=
  ⟨0, fun _ => [], fun _ => True, fun i => if i then 54 else 42, fun _ => 1, 0, 0, 0, 0, fun _ _ _ _ => True,
    fun _ _ _ _ => True, 0, Prod.fst, fun _ _ _ _ _ l => (l.map Prod.fst).sum, by decide, by simp, fun _ p => p, pos_first _⟩
theorem reg0_le (Pf Dt e) : (reg0 Pf Dt e).n false ≤ (reg0 Pf Dt e).n true := by simp [reg0]

/-- Prem on the toy node, for salts of any length and any hashes, with two valid inputs of one statement and a valid input with a child -/
theorem prem_instance (e : ℕ) (h) : ∃ S : Setup K64 F192,
    let N := (Toy.node basis3 (reg0 _ _ e) (reg0_le _ _ _) h).node S
    N.Prem ∧ (∃ r x x', x ≠ x' ∧ N.R.Valid (false, r) x ∧ N.R.Valid (false, r) x') ∧
      ∃ o dt, N.R.Valid (true, 1) ([o], dt) := by
  obtain ⟨S⟩ := setup_exists
  obtain ⟨a, v, c, d, -⟩ := toy_family S basis3 (reg0 _ _ e) (reg0_le _ _ _) h
  obtain ⟨o, -, q, k⟩ := c (false, 1) ([], 0) 0 0
  refine ⟨S, node_premises S a, ⟨0, _, _, by simp, (v 0).1, (v 0).2⟩, o, 0, ?_⟩
  have := d o 0 k; rwa [show o.root = 1 from congrArg Prod.snd q] at this

/-- The premises of check_passes, and Prem, on the toy node whose proofs are whole records, for salts of any length and any
hash of the columns.  Every attempt on a valid input gives an object; one statement has two valid inputs, one has a child. -/
theorem tied_instance (e : ℕ) (H) : ∃ (S : Setup K64 F192) (Γ : _),
    let N := tied S basis3 (reg0 _ _ e) (reg0_le _ _ _) fun _ => ⟨H, Γ⟩
    N.ZSC S ∧ (N.node S).Prem ∧ (∃ B, N.Tied S B) ∧ N.R.Valid (false, 0) ([], 0, 1) ∧ N.R.Valid (false, 0) ([], 1, 0) ∧
      (∃ o dt, N.R.Valid (true, 1) ([o], dt)) ∧
      ∀ st inp d₁ d₂, N.R.Valid st inp →
        ∃ o, (N.node S).two.res st ((N.node S).two.att st inp d₁ d₂) = some (some o) := by
  obtain ⟨S⟩ := setup_exists
  obtain ⟨Γ, g⟩ := records_end (Z := Z256) (e := e) S card192
  refine ⟨S, Γ, ?_⟩
  intro N
  obtain ⟨a, ⟨B, t⟩, v, d⟩ : N.ZSC S ∧ (∃ B, N.Tied S B) ∧ (∀ r, N.R.Valid (false, r) ([], r, 1)) ∧
      ∀ o dt, N.R.Check o → N.R.Valid (true, o.root) ([o], dt) := tied_family S basis3 (reg0 _ _ e) (reg0_le _ _ _) (fun _ => ⟨H, Γ⟩) fun _ => rfl
  have k : ∀ st inp d₁ d₂, N.R.Valid st inp → ∃ o, (N.node S).two.res st ((N.node S).two.att st inp d₁ d₂) = some (some o) ∧
      o.root = st.2 ∧ N.R.Check o := fun st inp d₁ d₂ v => by
    have c := check_passes S a t v d₁ d₂
    have g : InCut S (prec (iop S (N.circ st.1)) (N.h st.1) (N.R.pub st inp d₁) (N.P.table st inp d₁) d₂).2.2.1.2.tail := g ..
    simp only [Node.two, NodeFormat.node, t.out, if_pos g, Option.map_some, Option.filter] at c ⊢
    generalize prec (iop S (N.circ st.1)) (N.h st.1) (N.R.pub st inp d₁) (N.P.table st inp d₁) d₂ = π at c ⊢
    by_cases m : N.R.Check ⟨st.1, st.2, N.R.acc st.1 (N.R.pt st inp d₁), π⟩
    · exact ⟨_, congrArg some (if_pos (decide_eq_true m)), rfl, m⟩
    · exact absurd (congrArg some (if_neg fun e => m (of_decide_eq_true e))) c
  obtain ⟨o, -, r, c⟩ := k _ _ 0 0 (v 1)
  have := d o 0 c
  rw [show o.root = 1 from r] at this
  exact ⟨a, node_premises S a, ⟨B, t⟩, v 0, ⟨trivial, .nil, (mul_zero _).symm⟩, ⟨o, 0, this⟩,
    fun st inp d₁ d₂ v => (k st inp d₁ d₂ v).imp fun _ x => x.1⟩

/-- The premises of seeded_swap_sided on the toy node.  The two sides ask for two steps on one child and one step without
a slot, with inputs that differ only in the secret; the table of the last step reads it.  The digest is the id, the outer
words are the input, and the other maps of the seeding are arbitrary. -/
theorem secret_swap_instance (h) (R₀ : Rows (Bool × K64 × K64) Z256 Z256 Bool Z256 Z256 Unit (Bool × K64 × K64) Z256
    (Pads K64 F192 8) (Dr (Mask K64 F192) (Fin n0) K64 55 8) 8) : ∃ (S : Setup K64 F192) (o : Obj Bool K64 F192 F192),
    let N := Toy.node basis3 (reg0 _ _ 8) (reg0_le _ _ _) h
    let R := { R₀ with dg := Prod.fst, tb := fun x _ => x }
    let dec := fun x : Bool × K64 × K64 => ((x.1, (0 : K64)), (if x.1 then [o] else [], x.2))
    N.ZSC S ∧ R.Secret Prod.fst ∧ (∀ x x', x.1 = x'.1 → N.R.pt (dec x).1 (dec x).2 = N.R.pt (dec x').1 (dec x').2) ∧
      N.R.slots true ≠ [] ∧ ∀ guess : _ → _ → _ → Bool,
      let a : Asker Unit Unit Unit Bool _ Bool Z256 Unit (Bool × K64 × K64) := ⟨ret (), fun _ => .req true fun r =>
        .req true fun r' => .req false fun r'' => .done (guess r r' r''), id, fun _ => 0, id, fun _ => (0, 0), fun _ => (),
        fun b q => (q, if b then (1, 0) else (0, 1))⟩
      let g := a.side' (fun _ _ => (0, 0)) (fun q => (N.node S).two.res (q, 0)) 8
      (∀ d, N.P.table (false, 0) (dec (a.inp false false)).2 d ≠ N.P.table (false, 0) (dec (a.inp true false)).2 d) ∧
      (∀ b q, (dec (a.inp b q)).1 = (q, 0) ∧ N.R.Valid (q, 0) (dec (a.inp b q)).2) ∧
      (a.A ()).Always (fun q' q =>
        ((g false).equal R (q', 0) = (g false).equal R (q, 0) ↔ (g true).equal R (q', 0) = (g true).equal R (q, 0)) ∧
        (N.R.slots q ≠ [] → ((g false).alike' R Prod.fst (q', 0) = (g false).alike' R Prod.fst (q, 0) ↔
          (g true).alike' R Prod.fst (q', 0) = (g true).alike' R Prod.fst (q, 0)))) [] ∧
      ((g false).A ()).Reqs 24 := by
  obtain ⟨S⟩ := setup_exists
  obtain ⟨a, -, c, v, s⟩ := toy_family S basis3 (reg0 _ _ 8) (reg0_le _ _ _) h
  obtain ⟨o, -, r, k⟩ := c (false, 0) ([], 0) 0 0
  have r : o.root = 0 := congrArg Prod.snd r
  refine ⟨S, o, a, ⟨fun _ _ e => e, fun _ _ _ _ e => e⟩, ?_, s, fun guess => ⟨fun d e => ?_, fun b q => ⟨rfl, ?_⟩, ?_,
    steps_reqs _ (List.finRange 8) _ 3 (by simp [Reqs])⟩⟩
  · rintro ⟨i, x⟩ ⟨_, x'⟩ rfl; rfl
  · refine one_ne_zero (α := F192) (basis3.repr.injective (Finsupp.ext fun j => ?_))
    have : nat (basis3.repr (algebraMap K64 F192 0)) j = nat (basis3.repr (algebraMap K64 F192 1)) j :=
      congrFun (congrFun e 65) j
    rw [map_zero, map_one] at this
    simpa only [nat, j.2, dif_pos] using this.symm
  · cases q
    · exact ⟨trivial, .nil, by cases b <;> simp [Toy.node, Toy.reg]⟩
    · exact r ▸ v o _ k
  · simp [Always, Side.equal, Side.alike, Side.alike', Asker.side', Asker.side]

/-- The premises of ledger_priv, ledger_priv_uniform and ledger_priv_ideal_splice on the toy ledger, with trapdoors of
256 bits and τ of 512 bits, for any hashes, generator and seeding.  No last step stops and no splice halts the game.
No value of prf, col, prg, e, e' is shown small. -/
theorem ledger_terms_instance (h) (Fn : Z256 → Fin 8 → K64) (stm) (H)
    (R : Rows ((Fin 8 → K64) × K64) Unit Z256 Z256 Z256 Z256 Unit Z256 Z256 _ _ 8) : ∃ S : Setup K64 F192,
    let Nd := Toy.nodeB basis3 (reg0 _ _ 8) (reg0_le _ _ _) h Fn
    let w := toyW S basis3 (reg0 _ _ 8) (reg0_le _ _ _) h Fn stm
    let P := PrunedLedger.ToySizeRuns.P
    let Sg := PrunedLedger.ToySizeRuns.S
    let Z := PrunedLedger.cZ 99999 60
    P.Ok ∧ Sg.Correct ∧ (∀ τ, (Nd τ).R.app = branch Toy.app w.Fn τ ∧ (Nd τ).ZSC S) ∧
    (∀ td i, (w.base td).w (some i) ≠ 0 → ∃ x r, (Nd (w.Fn td)).R.Valid (true, r) x ∧ i = fun _ => simIn td x) ∧
    Premise (U := 2) P splice never ∧
    (∃ prf col prg, w.Terms P Sg (2 ^ 256) H (PrunedLedger.tbl Z).atom R splice never prf col prg 0 0) ∧
    (∃ prf col prg, w.Terms P Sg (2 ^ 256) H (PrunedLedger.tbl Z).atom R never never prf col prg 0 0) ∧
    (∀ s, w.mean 8 (fun td i D => idealSplice P Sg (2 ^ 256) H Z (w.B 8 td i D) s) ≤ 0) ∧
    ∃ e e' : ℚ, (∀ td i D, Ledger P Sg (2 ^ 256) H (w.B 8 td i D) (PrunedLedger.cQ 60) Z e e' ∧
      LedgerSplice P Sg (2 ^ 256) H (w.B 8 td i D) (PrunedLedger.cQ 60) Z e e') ∧
      w.LedgerU P Sg (2 ^ 256) H 8 (PrunedLedger.cQ 60) Z e e' := by
  obtain ⟨S⟩ := setup_exists
  refine ⟨S, ?_⟩
  intro Nd w P Sg Z
  obtain ⟨a, b, ⟨p, q, r, t⟩, d, e, e', l0, u, l1, l2, l3, l4, l5, l6⟩ :=
    ledger_priv_instance S basis3 (reg0 _ _ 8) (reg0_le _ _ _) h Fn stm (2 ^ 256) H R
  have l : Ledger P Sg (2 ^ 256) H PrunedLedger.pairsStop (PrunedLedger.cQ 60) Z e (max e' 0) :=
    ⟨l0, u, l1, l2, l3, l4, l5, fun s j c => (l6 s j c).trans (le_max_left _ _)⟩
  have d : ∀ td i D, w.B 8 td i D = PrunedLedger.pairsStop := d
  obtain ⟨z, y⟩ := clean_premises (Q := PrunedLedger.cQ 60) (Z := Z) (e := e) (e' := max e' 0) P Sg (2 ^ 256) H _ clean_instance
  have bd : ∀ f : Bool → Bool → ℝ, ∃ c, ∀ s t, f s t ≤ c := fun f =>
    (Finite.exists_le fun p : Bool × Bool => f p.1 p.2).imp fun c q s t => q (s, t)
  refine ⟨PrunedLedger.ToySizeRuns.P_ok, PrunedLedger.ToySizeRuns.S_ok, a, b, .Y, ⟨p, q, r, t⟩,
    ⟨_, _, _, (bd _).choose_spec, (bd _).choose_spec, (bd _).choose_spec, t.stop, fun s => ?_⟩, fun s => ?_,
    e, max e' 0, fun td i D => by rw [d]; exact ⟨l, y l⟩, uniform_of_one _ _ _ _ w d l (le_max_right _ _)⟩
  · obtain ⟨m, n⟩ := w.never_zero P Sg (2 ^ 256) H (PrunedLedger.tbl Z).atom R s
    rw [m, n, add_zero]
  · simp only [d, z, Rat.cast_zero]
    exact w.mean_const le_rfl
end NodeHiding.HidingResults
