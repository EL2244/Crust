import FlatLedger.CombinedTheorem
import FlatLedger.RealWidthFormats
/-! The join at real widths: one function H on bit strings, cut to 416, 456 and 254 bits; the ledger's encoding is built. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace FlatLedger.Gate.OneCallLayout
open Par
deriving instance Countable for HX
/-- An escape for formal roots that are no tree of top nodes: strings of odd length, which no real input has. -/
noncomputable def code {α : Type} [Countable α] (a : α) : List F := List.replicate (2 * (exists_injective_nat α).choose a + 1) 0
theorem code_inj {α : Type} [Countable α] : Function.Injective (code (α := α)) := fun _ _ e =>
  (exists_injective_nat α).choose_spec (by simpa [code] using congrArg List.length e)
theorem code_odd {α : Type} [Countable α] (a : α) : (code a).length % 2 = 1 := by rw [code, List.length_replicate]; omega
def fr {W : Type} (tops : ℕ → W) : ℕ → ℕ → HX W
  | 0, q => .low (tops q) 9
  | k+1, q => .top (fr tops k (2 * q)) (fr tops k (2 * q + 1))
theorem fr_iff {W : Type} (a b : ℕ → W) (k) : ∀ q, fr a k q = fr b k q ↔ ∀ j, q * 2 ^ k ≤ j → j < (q + 1) * 2 ^ k → a j = b j := by
  induction k with
  | zero => intro q; simp only [fr, HX.low.injEq, and_true, pow_zero, mul_one]; exact ⟨fun e j _ _ => by rwa [show j = q by omega], fun e => e q le_rfl (by omega)⟩
  | succ k ih =>
    intro q
    simp only [fr, HX.top.injEq, ih, pow_succ]
    generalize 2 ^ k = n
    refine ⟨fun e j x y => ?_, fun e => ⟨fun j x y => e j (by nlinarith) (by nlinarith), fun j x y => e j (by nlinarith) (by nlinarith)⟩⟩
    by_cases c : j < (2 * q + 1) * n
    exacts [e.1 j (by nlinarith) c, e.2 j (by omega) (by nlinarith)]
def ext (T : Fin 128 → Bv 512) (j : ℕ) : Bv 512 := if h : j < 128 then T ⟨j, h⟩ else 0
variable (Z : Side)
  (FB FK FF : Type) [Field FB] [Field FK] [Field FF] [Algebra PaymentProof.F2 FB] [Algebra PaymentProof.F2 FK] [Algebra FB FF] [Fintype FK] [Fintype FF]
/-- What Build asks at real widths. Salts have 32 bytes; the first digest takes 128 top nodes. -/
structure Kit where
  (Ty Stmt Port Msg Sym Chal Nonce : Type)
  [finTy : Fintype Ty] [finChal : Fintype Chal] [inhSym : Inhabited Sym] [cP : Countable Port] [cN : Countable Nonce]
  stm : Stmt → (par Z).Stmt
  port : Port → (par Z).Ports
  iop : Ty → PaymentProof.Par PaymentProof.F2 FB FK FF (Stmt × Port)
  sized : ∀ ty, (iop ty).Sized
  K : Ty → ℕ
  small : ∀ ty, K ty < 2 ^ 12
  type : (par Z).Form → Option Ty
  classes : ∀ f ty, type f = some ty → Z.cap f.sd.rest f.sd.n f.l = some (K ty) ∧ f.sd.n ≤ 16 ∧ f.l < 2 ^ 64
  pm : ∀ ty, Msg → (iop ty).Msg
  ps : ∀ ty, Sym → (iop ty).Col
  pc : ∀ ty, Chal → (iop ty).Chal
  law : Ty → ℕ → Law Chal
  uniform : ∀ ty, Unif (iop ty) (pc ty) (law ty)
  read : ∀ ty, (iop ty).Wit → Bits (par Z)
  tables : ∀ ty X wt, (iop ty).Rel X wt → type (stm X.1).f = some ty → Rows (fmt Z) (K ty) (stm X.1) (port X.2) (read ty wt)
  /-- the compiler's own inputs of H -/
  col : Bv 256 × Sym → List F
  col_inj : Function.Injective col
  nd : ℕ → Bv 512 × Bv 512 → List F
  nd_inj : ∀ i, Function.Injective (nd i)
  dig : (Port × (Fin 128 → Bv 512) × Nonce) ⊕ (Bv 512 × Msg × Nonce) → List F
  dig_inj : Function.Injective dig
  dig_even : ∀ x, (dig x).length % 2 = 0
attribute [instance] Kit.cP Kit.cN
variable {Z FB FK FF}
noncomputable def Kit.digX (R : Kit Z FB FK FF) : (R.Port × HX (Bv 512) × R.Nonce) ⊕ (Bv 512 × R.Msg × R.Nonce) → List F
  | .inl x => if h : ∃ T, x.2.1 = fr (ext T) 7 0 then R.dig (.inl (x.1, h.choose, x.2.2)) else code x
  | .inr x => R.dig (.inr x)
theorem Kit.digX_pos (R : Kit Z FB FK FF) (y r ν) (h : ∃ T, r = fr (ext T) 7 0) :
    R.digX (.inl (y, r, ν)) = R.dig (.inl (y, h.choose, ν)) := by simp only [digX]; rw [dif_pos h]
theorem Kit.digX_inj (R : Kit Z FB FK FF) : Function.Injective R.digX := by
  have no : ∀ (x : R.Port × HX (Bv 512) × R.Nonce) y, code x ≠ R.dig y := fun x y e => by
    have := code_odd x; have := R.dig_even y; rw [← e] at this; omega
  rintro (x | x) (y | y) e <;> simp only [digX] at e
  · split_ifs at e with a b b
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inl.inj (R.dig_inj e))
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      exact congrArg _ (Prod.ext e1 (Prod.ext (a.choose_spec.trans (e2 ▸ b.choose_spec.symm)) e3))
    exacts [absurd e.symm (no _ _), absurd e (no _ _), congrArg _ (code_inj e)]
  · split_ifs at e
    exacts [(nomatch R.dig_inj e), absurd e (no _ _)]
  · split_ifs at e
    exacts [(nomatch R.dig_inj e), absurd e.symm (no _ _)]
  · exact congrArg _ (Sum.inr.inj (R.dig_inj e))
theorem Kit.digX_inr (R : Kit Z FB FK FF) (x) : R.digX (.inr x) = R.dig (.inr x) := rfl
attribute [local irreducible] Kit.digX
noncomputable def Kit.build (R : Kit Z FB FK FF) : Build (par Z) FB FK FF :=
  { R with dig := R.digX, dig_inj := R.digX_inj, Salt := Bv 256, Str := List F, Dig := Bv 416, Φ := fmt Z, h := Z.H, enc := enc Z.pid,
           G := fm Z, enc_inj := fm_inj Z, h_eq := fun _ _ => rfl, cut := fun x => res 416 (ex x) }
/-- On the formal root over 128 top nodes the first digest reads the real input. -/
theorem Kit.dig_real (R : Kit Z FB FK FF) (y : R.Port) (ν : R.Nonce) (tops : ℕ → Bv 512) :
    R.build.comp.dig (.inl (y, R.build.comp.form tops 7 0, ν)) = R.dig (.inl (y, fun j => tops j, ν)) := by
  have f : ∀ k q, R.build.comp.form tops k q = fr tops k q := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro q; rw [Comp.form, fr, ih, ih]
  have h : ∃ T, fr tops 7 0 = fr (ext T) 7 0 := ⟨fun j => tops j, (fr_iff _ _ _ _).mpr fun j _ h => by
    rw [ext, dif_pos (by omega)]⟩
  have e : h.choose = fun j : Fin 128 => tops j := funext fun j =>
    (((fr_iff _ _ _ _).mp h.choose_spec j (by omega) (by omega)).trans (dif_pos j.2)).symm
  have g : ∀ r (h : ∃ T, r = fr (ext T) 7 0), R.build.comp.dig (.inl (y, r, ν)) = R.dig (.inl (y, h.choose, ν)) :=
    fun r h => (congrFun (rfl : R.build.comp.dig = R.digX) _).trans (R.digX_pos y r ν h)
  rw [f, g _ h, e]
/-- If the reader's roots are trees of 128 top nodes, finder F_i holds real inputs only, never an escape. -/
theorem Kit.no_escape (R : Kit Z FB FK FF) (M : MainLine R.build.sys)
    (sh : ∀ H, ∀ π ∈ M.Out H, ∃ tops, π.rt = R.build.comp.form tops 7 0) {H tp π i U} (hπ : π ∈ M.Out H) (hi : i ≤ π.last)
    (h : M.Fil i H tp π = .fail U) : ∀ u ∈ insert (π.val i) U, u.2 = none ∧ ∀ a ∈ R.build.comp.allIn u.1, ∃ x, a = R.dig x := by
  have one : ∀ H, ∀ π ∈ M.Out H, ∀ j, (π.val j).2 = none ∧ ∀ a ∈ R.build.comp.allIn (π.val j).1, ∃ x, a = R.dig x := by
    refine fun H π hπ j => ⟨M.label H π hπ, ?_⟩
    obtain ⟨tops, e⟩ := sh H π hπ
    induction j with
    | zero => exact List.forall_mem_singleton.mpr ⟨_, (congrArg (fun r => R.build.comp.dig (.inl (π.y, r, π.ν 0))) e).trans (R.dig_real _ _ _)⟩
    | succ j ih => exact List.forall_mem_cons.mpr ⟨⟨_, R.digX_inr _⟩, ih⟩
  obtain ⟨s, hs, -⟩ := M.node_spec hπ i hi
  simp only [MainLine.Fil, hs, Option.elim_some] at h
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact one H π hπ i
  · obtain ⟨a, -, ha⟩ := (fail_spec _ _ _ _ _ h).2 u hu
    obtain ⟨π', b, rfl⟩ := M.val_eq.mp ha
    exact one a π' b.2.1 _
/-- Two distinct bit strings whose values under H agree on bits lo .. hi - 1. -/
def Agree (H : List F → Bv 512) (lo hi : ℕ) (x : List F × List F) : Prop :=
  x.1 ≠ x.2 ∧ ∀ i, lo ≤ i → i < hi → ex (H x.1) i = ex (H x.2) i
theorem agree_cut (H : List F → Bv 512) (n x) : Coll (fun s => res n (ex (H s))) x ↔ Agree H 0 n x :=
  and_congr_right fun _ => ⟨fun e i _ hi => congrFun e ⟨i, hi⟩, fun e => funext fun i => e i (Nat.zero_le _) i.2⟩
theorem agree_bits (x) : Coll (fun s => (par Z).bits (Z.H s)) x ↔ Agree Z.H 1 255 x :=
  and_congr_right fun _ => (bits_iff Z _ _).trans ⟨fun e i a b => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact e j (by omega), fun e i hi => e _ (by omega) (by omega)⟩
/-- The three finders of the premises win only with a collision of H on 416, 456 or 254 bits. -/
theorem Kit.widths {R : Kit Z FB FK FF} {t} (L : R.build.Line t) :
    (∀ ty i x, Coll (fun s => R.build.comp.cut ty i (R.build.comp.h s)) x ↔ Agree Z.H 0 416 x) ∧
    (∀ z, L.play.brk.Solved z ↔ ∃ x, z = some x ∧ Agree Z.H 0 456 x) ∧
    ∀ H, L.play.ShortCol H → ∃ a ∈ (L.view H).short ++ (L.job H).short (L.view H), ∃ b ∈ (L.view H).short ++ (L.job H).short (L.view H),
      Agree Z.H 1 255 (enc Z.pid a, enc Z.pid b) :=
  ⟨fun _ _ => agree_cut _ _, fun _ => exists_congr fun _ => and_congr_right fun _ => agree_cut _ _ _, fun H h => by
    obtain ⟨a, ha, b, hb, x, y, ne, e⟩ := L.play.found_calls _ h
    exact ⟨a, ha, b, hb, (agree_bits _).mp ⟨fun c => ne (fm_inj Z _ _ x y c), e⟩⟩⟩
/-- On witnesses, at real widths: the events give a collision of H between distinct strings, never of the encoding.
The format of forms follows from the validator's tests. -/
theorem on_strings {V : View (par Z)} {ws} (cl : V.Clean) (lg : ∀ z ∈ V.lg, TxF Z.eL (z.2.sd (V.A z.1)))
    (nm : ∀ o ∈ V.named, o.Rng) (hw : V.WitsR ws) (J : Job (par Z)) (Rev : ℕ → Prop) :
    (∃ a ∈ V.all ws ++ J.wide V, ∃ b ∈ V.all ws ++ J.wide V, Agree Z.H 0 456 (enc Z.pid a, enc Z.pid b)) ∨
    (∃ a ∈ V.short ++ J.short V, ∃ b ∈ V.short ++ J.short V, Agree Z.H 1 255 (enc Z.pid a, enc Z.pid b)) ∨
    ((∀ c ⊆ V.named, ¬ Sup V.ch c) ∧ ¬ Dbl V.ch V.named ∧ ¬ Dev V.A V.lg V.ch V.named ∧
      (Lost V.A V.lg V.ch → Miss V.A V.lg) ∧ (V.Thf Rev → V.Forge Rev) ∧ (J.Frz V Rev → V.Forge Rev ∨ J.Repeat V)) := by
  refine or_iff_not_imp_left.mpr fun n1 => or_iff_not_imp_left.mpr fun n2 =>
    Fm.six (G := fm Z) cl ⟨fun x hx => form_fmt Z (cl.valid.each x hx), lg, nm⟩ hw J Rev (fun a ha b hb e => ?_) fun a ha b hb e => ?_
  all_goals
    rw [Fm.mem_only] at ha hb
    refine fm_inj Z _ _ ha.2 hb.2 (by_contra fun c => ?_)
  exacts [n1 ⟨a, ha.1, b, hb.1, (agree_cut _ _ _).mp ⟨c, e⟩⟩, n2 ⟨a, ha.1, b, hb.1, (agree_bits _).mp ⟨c, e⟩⟩]
/-- Two openings in range with one cm give a collision of H between distinct strings. -/
theorem opening_binds {o o' : (par Z).Opening} (r : o.Rng) (r' : o'.Rng) (ne : o ≠ o') (e : o.cm = o'.cm) :
    ∃ a ∈ o.calls ++ o'.calls, ∃ b ∈ o.calls ++ o'.calls, Agree Z.H 0 456 (enc Z.pid a, enc Z.pid b) := by
  have i := (fm Z).app ((fm Z).opening r) ((fm Z).opening r')
  by_contra n
  exact ne (opening_eq (fun a ha b hb x => fm_inj Z _ _ (i a ha) (i b hb) (by_contra fun c =>
    n ⟨a, ha, b, hb, (agree_cut _ _ _).mp ⟨c, x⟩⟩)) (List.subset_append_left _ _) (List.subset_append_right _ _) e)
/-- For every Par, some chain has a live note on which Sup fails. -/
theorem live_without_sup {W} {P : Par W} (o : P.Opening) (r : P.Rest) : ∃ ch, Live ch o ∧ ∀ o', ¬ Sup ch [o'] :=
  ⟨[⟨0, ⟨0, -2 ^ 51, r, [], [], 0, 0⟩, 0, 0, o.cm, 0, 0⟩], ⟨_, mem_notes.mpr ⟨_, List.mem_singleton_self _, rfl, List.mem_cons_self⟩,
    fun _ _ _ => by simp [Par.F, slots, Mined.slots]⟩, fun o' ⟨_, a, b⟩ => by
    have := (a o' (List.mem_singleton_self _)).1.1
    simp [pool] at b; omega⟩
end FlatLedger.Gate.OneCallLayout
