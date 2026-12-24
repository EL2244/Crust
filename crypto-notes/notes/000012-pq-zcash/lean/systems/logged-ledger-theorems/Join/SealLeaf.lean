import Join.SealKinds
import Join.SlotChildren
/-! Heads, groups and pairs on the rig. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real
theorem Typed.mono {K Yy : Type} [Field K] [Algebra F2 K] [Fintype K] [Fintype Yy] [DecidableEq Yy] {k : Seal.Kp Yy} {S : CompiledLine.Sys} {F : Fmt S}
    {is : F.Is} {P : Par S.Hash} {Z : Reads (F.heads is) P} {bat kind Fit Fit' s n} (h : Typed K k Z bat kind Fit s n)
    (f : ∀ y, kind y → Fit' y → Fit y) : Typed K k Z bat kind Fit' s n :=
  h.imp fun _ => .imp fun _ => .imp_right (.imp_right (.imp_right fun x y a => (x y a).imp_right (· ∘ f y a)))
section
variable {B L : Type} [Field B] [Algebra F2 B] [Field L] (sy : Byte × Byte ≃ B) {C : Car} (R : Kit (bytes C)) (w : Wire (bytes C)) (V : Side L)
/-- Four words: y0, y0', B, B'. -/
noncomputable def port4 (s : Str) : Ports (Wd 64) := let x := fun a => (hshB sy).symm fun o => rdS sy s (a + o)
  ⟨fun j => x (32 * j), fun _ => x 128, x 64, x 96⟩
theorem port4_eq (s j o) : hshB sy (six (port4 sy s) j) o = rdS sy s (![0, 32, 128, 128, 64, 96] j + o) := by
  fin_cases j <;> exact congrFun ((hshB sy).apply_symm_apply _) o
/-- The type g carries statements st with fee 0: Tie can hold, no form is valid. -/
noncomputable def reads4 (hH : ∀ s, V.H s = R.h (31, s)) (st : C.Hd → V.par.Stmt) (fee : ∀ hd, (st hd).f.fee = 0) (no : C.Hd → Option C.Sl → ℕ)
    (pc : (bytes C).Port → Fin 7 → L) (g a : C.Ty) (m : C.Hd → Wd 32) (la : R.leaf a) (ar : ∀ hd q x, R.Rel a hd q x → V.par.Appr (pc q))
    (phi : ∀ id hd c r r' q Ω, R.φ id hd c [r, r'] q Ω → pc (R.slice id hd c [r, r'] 0 Ω).y = pc (R.slice id hd c [r, r'] 1 Ω).y) :
    Reads ((fm R w).heads (framed_is R w)) V.par := let k0 := V.par.k0
  ⟨fun c => (31, V.enc c), V.fm, fun a b x y e => V.enc_inj a b x y (Prod.mk.inj e).2, fun _ _ => hH _, st, no, port4 sy, pc,
    fun _ => ⟨z64, k0, k0, 0, 0, 0, 0, 0, 0, z64, 0, 0, 0, fun _ => z64, 0, fun _ => ⟨false, k0, k0, k0, k0, 0, 0, 0, k0, [],
      fun _ => ⟨0, 0, 0, 0, []⟩⟩, ⟨z64, z64, 0, false, ⟨zero 48, zero_len _⟩, z64, [], k0⟩⟩, R.w0, fun id _ _ => id = g,
    fun _ hd _ _ _ _ _ _ _ ok _ e => absurd ((fee hd).symm.trans (congrArg (·.f.fee) e)) ok.fee0.ne, (· = a), m, fun _ e => e ▸ la,
    fun _ hd q x e => e ▸ ar hd q x, phi⟩
variable {R w V} {K : Type} [Field K] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)} {D : Std C} {sy} {hR : R.h = hB sy p} (lay : ∀ id, Lay (bytesB sy p D R hR) id)
  (Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par)
def Fine (x : R.sys.Rec) (b : R.sys.Body) : Prop := (lay x.id).Range x ∧ (framed R D.w).sys.Check x b ∧ ∃ u ys, (lay x.id).Shows x u ys b
/-- Items with bodies in format that pass their tests. -/
def Fit : Shown (framed R D.w).sys → Prop
  | .inl z => ∃ b, Fine lay z.1.rc b ∧ Z.Ties z.1.rc ((fm R D.w).hd z.1.rc.id b.y b.rt) ∧ ∀ a ∈ z.2, ∃ b', Fine lay a.rc b' ∧ b.y.2.1 = b'.y.2.1
  | .inr (.inl x) => ∃ b, Fine lay x b ∧ Z.Ties x ((fm R D.w).hd x.id b.y b.rt)
  | .inr (.inr o) => ∃ b, Fine lay o.rc b
end
/-- Heads of g (none), g alone, g with a. -/
def leafKind {S : CompiledLine.Sys} (g a : S.Ty) (τ : Option Bool) (y : Shown S) : Prop := τ.elim (∃ x, y = .inr (.inl x) ∧ x.id = g)
  fun b => y.isLeft ∧ (recs y).map (·.id) = g :: (bif b then some a else none).toList
variable {B K' ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra B K'] [Fintype B] [Fintype K'] [Fintype ι]
  [Field E] [Algebra E B] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
theorem NarrowNodeRig.Rig.leaves {C : Car} [Algebra F2 C.K] [Algebra B C.K] [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Algebra E C.K]
    {T : NarrowNodeRig.Rig B K' C.K ι} {D : Std C} {R : Kit (bytes C)} {hR : R.h = hB T.sy T.P.p} {V : Side C.K} {g a} (G : T.Grp D hR g)
    {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {W} (A : T.App (p := p) D hR W a) (lay : ∀ id, Lay (bytesB T.sy T.P.p D R hR) id)
    (lg : lay g = G.lay hR) (la : lay a = A.lay hR) (Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par) {π} (lo : Low (K := C.K) T.sy π)
    (hV : V.fill = D.fill ∧ ∀ s, V.H s = hB T.sy T.P.p (31, s)) (po : Z.port = port4 T.sy) (pc : ∀ y y', y.2.1 = y'.2.1 → Z.pc y = Z.pc y')
    (d0 : Data (fm R D.w)) (r0 : (bytes C).Rec) (bat : Bool) (τ : Option Bool)
    (fl : ∀ m, D.fl m = 68 * ((m + 71) / 68)) (nt : G.nt = Nat.rec 2048 (fun i _ => ntG i) ∧ A.nt = Nat.rec 2048 fun i _ => ntA i)
    (h : R.sys.last g = 6 ∧ R.sys.last a = 2 ∧ G.nO = 128 ∧ A.nO = 0 ∧ G.nS = 512 ∧ A.nS = 177 ∧ D.dep g = 3 ∧ D.dep a = 0 ∧ R.depth g = 10 ∧
      R.depth a = 4 ∧ Nat.card G.Q = 40 ∧ Nat.card A.Q = 37) :
    ∃ s n, (s ≤ 1704 ∧ n ≤ 2 ^ 17) ∧ Typed C.K T.P.kp Z bat (leafKind g a τ) (Fit lay Z) s n := by
  have f : D.fl 64 = 68 := fl _
  have z : Nat.card G.ver.hl.Ca + Nat.card A.ver.hl.Ca ≤ 1698 ∧ Nat.card G.ver.hl.t.Cn + Nat.card A.ver.hl.t.Cn ≤ 4000 ∧
      D.fl (64 + G.nO) + D.dep g ≤ 999 := by
    rw [(G.sizes hR _).1, (G.sizes hR _).2, (A.sizes hR _).1, (A.sizes hR _).2, h.1, h.2.1,
      show Nat.card G.ver.t.Cn = Nat.card (Unit ⊕ Fin 5 ⊕ G.Q) from rfl, show Nat.card A.ver.t.Cn = Nat.card (Fin 3 ⊕ Fin 37 × Fin 4 ⊕ Fin 37) from rfl]
    simp only [fl, nt, h, G.pc, A.pc, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_unique]
    decide
  have ports : ∀ s : Str, s.length = 2 * G.nO → ∀ j o, hshB T.sy (six (Z.port s) j) o = _ := fun s _ => po ▸ port4_eq T.sy s
  rcases τ with _ | _ | _
  · refine ⟨_, _, ?_, (heads_typed lo hV hR T.P.kp_eq Z ports d0 r0 bat G.toLeafFmt rfl).mono ?_⟩
    · omega
    rintro _ ⟨x, rfl, rfl⟩ ⟨b, f, t⟩ _ ⟨⟩
    rw [Fine, lg] at f
    exact ⟨b, f.2.2.imp fun _ => .imp fun _ s => ⟨s, f.2.1, t⟩⟩
  · refine ⟨_, _, ?_, (full_typed lo hV hR T.P.kp_eq Z ports d0 bat (M := T.NN T.p1) T.N0ok.deg (a := none) (G.one r0) G.pt
      (fun _ _ => ⟨G.by_len _ 0 2, G.pt_eq _⟩) fun _ _ _ => fun | ⟨0, _⟩ => rfl).mono ?_⟩
    · rw [f]
      exact (by omega : ∀ x y w, x = Nat.card G.ver.hl.Ca → y = Nat.card G.ver.hl.t.Cn → w = 0 → x + 6 ≤ 1704 ∧ (x + 6) * 72 + (y + w + 166) ≤ 2 ^ 17)
        _ _ _ (Fin.sum_univ_one _) (Fin.sum_univ_one _) (Nat.card_of_isEmpty (α := Empty))
    rintro (⟨o, _⟩ | _) ⟨l, e⟩ f <;> cases l
    obtain rfl := (List.cons.inj e).1
    obtain ⟨b, f, t, -⟩ := f
    rw [Fine, lg] at f
    exact ⟨fun _ => b, trivial, t, fun | ⟨0, _⟩ => f⟩
  · refine ⟨_, _, ?_, (full_typed lo hV hR T.P.kp_eq Z ports d0 bat (M := T.NN T.p1) T.N0ok.deg (a := some a) (G.two A r0) G.pt
      (fun _ _ => ⟨G.by_len _ 0 2, G.pt_eq _⟩) fun _ _ e => fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => pc _ _ e).mono ?_⟩
    · rw [f, show ∑ j, _ = Nat.card G.ver.hl.Ca + Nat.card A.ver.hl.Ca from Fin.sum_univ_two _, show ∑ j, _ = Nat.card G.ver.hl.t.Cn +
        Nat.card A.ver.hl.t.Cn from Fin.sum_univ_two _, show Nat.card (G.two A r0).Cφ = 7 from Nat.card_fin 7]
      omega
    rintro (⟨o, _ | o'⟩ | _) ⟨l, e⟩ f <;> cases l
    · cases (List.cons.inj e).2
    obtain rfl := (List.cons.inj e).1
    obtain rfl := (List.cons.inj (List.cons.inj e).2).1
    obtain ⟨b, f, t, u⟩ := f
    obtain ⟨b', f', u⟩ := u o' rfl
    rw [Fine, lg] at f
    rw [Fine, la] at f'
    exact ⟨![b, b'], u, t, fun | ⟨0, _⟩ => f | ⟨1, _⟩ => f'⟩
end LoggedLedger
