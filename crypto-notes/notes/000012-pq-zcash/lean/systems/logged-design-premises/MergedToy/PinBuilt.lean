import MergedToy.PinCheck
import Join.PressWorld
/-! The kit meets Both, and its slices are the parse. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig 
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K) (w0 : V.par.Wit) (r : NRow)
/-- The same rig, with points for the wide node. -/
noncomputable abbrev wide : WideNodeRig.Rig B K' K ι :=
  ⟨T.toTow, T.ρ, T.sy, T.xg, T.xg_deg, T.xg_seen, T.τ, T.τ_out, T.βK, T.x1, T.pts _, T.z, T.pt, T.lo, T.lo1, T.A, T.d4, T.d1⟩
theorem unif_map {α β γ : Type} [Fintype α] [Fintype β] {i : Fintype γ} {μ : Law α} {c : α → γ} (u : Unif μ c) {f : α → β} {g : β → γ} (e : ∀ a, g (f a) = c a) :
    Unif (μ.map f) g := fun P => by
  have := u P
  simp only [Law.P, Law.E_map, e] at this ⊢
  exact this
noncomputable abbrev low (T : WideNodeRig.Rig B K' K ι) (x : Fin (4 * 31 + 3) ↪ K) : Rig B K' K ι :=
  ⟨T.toTow, T.ρ, T.sy, T.xg, T.xg_deg, T.xg_seen, T.τ, T.τ_out, T.βK, T.x1, x, T.z, T.pt, T.lo, T.lo1, T.A, T.d4, T.d1⟩
variable (Tw : WideNodeRig.Rig B K' K ι) (x2) (e : T.toRig = low Tw x2) (hR : (R0 T V w0 r).h = hB Tw.sy Tw.P.p)
include e in
theorem knot (pn) : WideNodeRig.Rig.Knot (C := car T V) K1 Tw x2 (std T V) (R0 := R0 T V w0 r) hR (r0 T V w0) T.p
    (framed (SK T V w0 r) (std T V).w) pn .one 402 ((S0 T V w0 r).kind .one) id ((S0 T V w0 r).slice .one) := by
  obtain ⟨T, κ1, sp, out, s0, g233, cs, dL, p, sz, Z, ord, Pk, Fk, hm⟩ := T
  dsimp only at e
  subst e
  let T : Full B K' K1 K ι E Gc Gs Cs Sp Tg := ⟨low Tw x2, κ1, sp, out, s0, g233, cs, dL, p, sz, Z, ord, Pk, Fk, hm⟩
  refine WideNodeRig.Rig.Knot.o31 (C := car T V) (T := Tw) (x := x2) (S := framed (SK T V w0 r) (std T V).w) (id := Mt.one) id (fun z : K × ℕ => z.1) (fun _ _ => gam T V w0 r) T.κ1 (fun z : Cg T => z.1.1.2) ?_ ?_ ?_ ?_
  · exact fun _ _ => rfl
  · exact ⟨rfl, rfl, le_rfl⟩
  · have s := halves (halves T.onto).1
    have t1 := halves s.2; have t2 := halves t1.2; have t3 := halves t2.2
    exact ⟨unif_map (unif_of t1.1) fun _ => rfl, unif_map (unif_of t2.1) fun _ => rfl, unif_map (unif_of t3.1) fun _ => rfl,
      unif_map (unif_of (halves t3.1).1) fun _ => rfl, unif_map (unif_of (halves t3.2).1) fun _ => rfl, unif_map (unif_of (halves t3.2).2) fun _ => rfl⟩
  · obtain ⟨s, e, -⟩ := sl_spec T V w0 r
    exact fun hd c _ => ⟨pair T V w0 r, 0, 0, gam_def T V w0 r, fun _ => ⟨_, s, e, fun _ _ x _ => x⟩⟩
include e in
theorem parsed : WideNodeRig.Rig.Parsed (C := car T V) K1 Tw x2 (std T V) (R0 := R0 T V w0 r) hR (r0 T V w0) T.p
    (framed (SK T V w0 r) (std T V).w) (fun _ => 402) (S0 T V w0 r).kind (S0 T V w0 r).emb (S0 T V w0 r).slice
  | .one => .inr (knot T V w0 r Tw x2 e hR True) | .grp => .inl rfl | .app => .inl rfl
noncomputable def press (h Γ s) (x : Hd V) (pc : Wd 112) :
    Press (C := car T V) T.σ (Q T V) (kit T V w0 r h Γ s) (std T V).w T.Pk T.Fk fun k z => (w0, k, z) :=
  ⟨.app, rfl, fun _ => rfl, 0, fun _ => rfl, Unit, fun _ => x, fun _ => pc, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [T.sz.1]; rfl⟩
theorem pay (k : r.Holds) : (framed (S0 T V w0 r) (std T V).w).Pay r .grp (tp T V w0 r) KitInstances.ρ0 := by
  have t := halves (halves (halves T.onto).2).1
  have t2 := halves t.2
  have t3 := halves t2.2
  exact ⟨rfl, ⟨.head _, k.wb.2.2.2.1, k.wb.2.1, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun e => one_ne_zero ((T.tip_τ (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e).symm.trans (LinearMap.congr_fun e 1)), ⟨by simp, by convert T.dL.near⟩,
    fun _ _ _ => ⟨(card_singleton _).trans_le (by decide), Nat.zero_le _⟩, ⟨unif_map (unif_of t.1) fun _ => rfl, unif_of Prod.snd_surjective,
      fun _ _ => ⟨unif_map (unif_of t3.1) fun _ => rfl, unif_map (unif_of t3.1) fun _ => rfl, unif_map (unif_of t3.1) fun _ => rfl⟩,
      unif_map (unif_of (halves t3.2).1) fun _ => rfl, unif_map (unif_of (halves t3.2).2) fun _ => rfl⟩,
    ⟨fun _ _ _ _ e => congrArg Subtype.val (T.pt.symm.injective (finProdFinEquiv.injective (Fin.ext e))), fun _ => Fin.is_lt _⟩,
    ⟨rfl, rfl, le_rfl, (card_singleton _).trans_le (by decide)⟩, fun _ _ _ h => ⟨fun i => (h i).symm, rfl⟩⟩
theorem appr : ∃ X : Signer (bytes (car T V)) B, (framed (S0 T V w0 r) (std T V).w).Appr .app X := by
  obtain ⟨a, -, w, -⟩ := (exQ T V).choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  exact Press.built (C := car T V) (press T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r) (r0 T V w0).hd ⟨zero 112, zero_len _⟩)
    T.ord.choose_spec a ⟨w1.symm ▸ unif_map (unif_of s.1) fun _ => rfl, (Prod.mk.inj w).1.symm ▸ unif_map (unif_of (halves s.2).1) fun _ => rfl,
      (Prod.mk.inj w).2.symm ▸ unif_map (unif_of (halves s.2).2) fun _ => rfl⟩ ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id
include e in
theorem both (k : r.Holds) (K0 : 402 + 1 ≤ r.K) : WideNodeRig.Rig.Both (C := car T V) K1 Tw x2 (std T V) (R0 := R0 T V w0 r) hR (r0 T V w0) T.p
    (framed (SK T V w0 r) (std T V).w) (fun _ => 402) (S0 T V w0 r).kind (S0 T V w0 r).emb r (fun _ _ _ => 8) (· = .app) := by
  have l : ∀ i, (framed (SK T V w0 r) (std T V).w).leaf i ↔ i ≠ .one := leaf T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r)
  obtain ⟨-, ⟨y1, y2, y3⟩, -⟩ := k.rd.1
  have lo : ∀ i hd c, (framed (SK T V w0 r) (std T V).w).Low i hd c := fun _ _ _ => by simp [Kit.Low, l]
  refine ⟨T.cs, fun (_ : (bytes (car T V)).Rec) (_ : (bytes (car T V)).Body) => (check_iff T V w0 r).1, ?_, ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => by norm_num, fun _ _ _ => (if_pos (lo _ _ _)).symm, fun _ _ _ => rfl, fun _ _ _ L u => ⟨by norm_num, u, ?_⟩,
      fun _ _ _ _ _ => by norm_num, k.wb.2.2.2.2.2.2.1⟩, fun i hd n _ => ⟨by simp; norm_num, fun _ _ => .inl ⟨le_rfl, .grp, rfl, nofun, .inr ⟨.app, rfl, rfl, rfl⟩⟩⟩,
    fun _ _ _ => ⟨by rw [if_pos ⟨.grp, .head _, rfl⟩]; exact ⟨rfl, rfl, rfl, rfl⟩, T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩,
    fun _ => K0, rfl, le_rfl, one_pos⟩
  · rintro (_ | _ | _)
    · exact .inr (.inr ⟨rfl, knot T V w0 r Tw x2 e hR False⟩)
    · exact .inl ⟨nofun, tp T V w0 r, KitInstances.ρ0, {pay T V w0 r k with}⟩
    · exact .inr (.inl ⟨rfl, (appr T V w0 r).imp fun _ a => {a with}⟩)
  · obtain ⟨g, a, rfl, ig, ia⟩ : ∃ g a, L = [g, a] ∧ g.id = .grp ∧ a.id = .app := by
      rcases L with _ | ⟨g, _ | ⟨a, _ | _⟩⟩ <;> simp_all
    simp [l, ig, ia]
end MergedToy
