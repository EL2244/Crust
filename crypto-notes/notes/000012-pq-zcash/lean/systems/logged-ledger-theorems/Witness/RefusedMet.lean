import Join.RefusedChallenges
import Join.WideKitInstances
import Join.NodeInstances
import Join.SealGroupApproval
/-! The bounds against a refusing oracle have instances whose answers are uniform bits; the exact oracle of the same kit has none. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof WitnessLedger WitnessLedger.Real
section
variable {S : CompiledLine.Sys} [Fintype S.Ty] (G : Loose S) {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- Answers are 256 + m uniform bits, and each challenge falls short of its due by at most 2^-m. -/
def Loose.Bits (m : ℕ) : Prop := (∀ a, G.μ.w a = 1 / 2 ^ (256 + m)) ∧
  ∀ id i x, (1 / 2) ^ S.b id i * (S.law id i).w x - 1 / 2 ^ m ≤ G.μ.P (G.par id i · = some x)
noncomputable def Loose.idle (Z : Reads (F.heads is) P) (ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id) (d0 : S.Rec × F.Head) (j : Par.Job P) : G.Told is P :=
  {toReads := Z, p := .done ⟨[], [], [], [], [], j, fun _ => False, [], False⟩, Q := 0, Fd := 0, δ := 0, d0 := d0, apart := ap, costs := trivial}
/-- Where nothing is to be extracted, the bound on the number of items is free. -/
theorem Use.Hyp.idle {B : Heads S} {M : Main S} {U : Use B M} {Q T N N' Ws Wd} (h : U.Hyp Q T N Ws Wd) (ne : ∀ H, M.Need H = ∅) (z : 0 < N' * S.wb)
    (N0 : 0 ≤ N') : U.Hyp Q T N' Ws Wd :=
  {h with hN := fun H => by simpa [ne] using N0, Z0 := z, dev := fun k => by simpa only [ne, sum_empty] using h.dev k
          col := by simpa only [ne, sum_empty] using h.col}
variable {Bs Ks Kt Yy J Bk : Type} [Field Ks] [Fintype Ks] [Algebra F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J]
theorem Types.on_bits {Z : Reads (F.heads is) P} (Θ : Types Ks Bs Kt Yy J ℕ (List Bk) Z) (d0 : Data F) (lk : Fintype.card S.Link = 2 ^ 256) (m : ℕ) :
    ∃ (G : Loose S) (c : Closer Bs Ks Kt Yy J Z G.pad Bk), c.toTypes = Θ ∧ Blind Prod.fst _ c.fmt ∧ G.Bits m := by
  obtain ⟨G, c, h, -⟩ := Θ.bits d0 (.plain _)
  obtain ⟨a, b, w, near⟩ := h (2 ^ m - 1)
  have e : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = 2 ^ m := by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow
  rw [e] at w near
  exact ⟨_, c _, a, b, fun x => by rw [w, lk, pow_add, Nat.cast_pow, Nat.cast_ofNat], near⟩
end
namespace WideNodeRig.Fixed
open LoggedLedger.NarrowNodeRig
noncomputable local instance : DecidableEq FlatLedger.Gate.KI := fun _ _ => propDecidable _
noncomputable abbrev kitOf (slice) := Rig.sizes (C := T.car) R (fun _ => 454) R.kind R.emb slice
noncomputable instance (slice) : Fintype (framed (kitOf slice) T.std.w).sys.Ty := inferInstanceAs (Fintype Ty)
/-- All premises of both_refused and of unsized_refused at work 2^111, on an oracle of uniform bits, with merge proofs of size j = 35 and an idle program. -/
theorem refused_met (m : ℕ) : ∃ x slice, let S := framed (kitOf R.slice) T.std.w
    r ∈ srows ∧ Rig.Both (C := T.car) tw.K1 T.toRig x T.std (R0 := T.R0 r) rfl T.r0 T.p S (fun _ => 454) R.kind R.emb r T.wt (· = .app) ∧
    (∀ id, T.std.node id = false ↔ (R.kind id).isLeft) ∧
    Rig.Parsed (C := T.car) tw.K1 T.toRig x T.std (R0 := T.R0 r) rfl T.r0 T.p S (fun _ => 454) R.kind R.emb slice ∧ ∃ (V : Side tw.K) (G : Loose _)
      (X : G.Told (framed_is (kitOf slice) T.std.w) V.par) (Θ : Closer tw.K' tw.K tw.K FlatLedger.Gate.KI (Fin 128) X.toReads G.pad tw.K) (ρ : Θ.Reader),
      let Γ := (X.told.bare.reading ρ.seals Θ.call).game
      G.Bits m ∧ Blind Prod.fst _ Θ.fmt ∧ ((2 ^ 111 : ℕ) : ℝ) ^ 10 ≤ 2 ^ r.bits ∧ X.Fd ≤ 8 * 2 ^ 111 ∧
      X.Q ≤ 2 ^ 111 ∧ (∀ N : ℝ, 0 < N → Γ.ledgerGame.use.Hyp X.Q (2 ^ 111) N (r.W (cutBytes V)) fun k => r.W (T.std.w.width k)) ∧
      Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * (2 ^ 111 : ℕ) / 2 ^ 127 := by
  obtain ⟨x, sl, a, h, b, u, V, G0, X, Θ, -, n, -⟩ := tied_met
  have k := (srows_sealed r row).holds
  obtain ⟨q, -⟩ := ok_exists V
  let j : Par.Job V.par := ⟨q, 0, 0, [], [], [], fun _ _ => V.par.k0, fun _ => V.par.k0, fun _ => ⟨zero 48, zero_len _⟩⟩
  obtain ⟨G, c, -, bl, bits⟩ := Θ.toTypes.on_bits Θ.d0 (by simp) m
  have wb : 0 < (framed (kitOf sl) T.std.w).sys.wb := lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1
  obtain ⟨f, w, s, -⟩ := idle_ok X.toReads X.apart X.d0 j G.pad (2 ^ 111) wb
    (k.W0 (cutBytes V)) fun c => k.W0 (T.std.w.width c)
  let Γ := (idle X.toReads X.apart X.d0 j G.pad).bare.game
  have tp : ∀ H o p, ¬ Placed (Γ.M.tops H) o p := fun H o p h => by
    induction h with
    | top m => exact nomatch m
    | kid _ _ _ ih => exact ih
  exact ⟨x, sl, a, h, b, u, V, G, G.idle X.toReads X.apart X.d0 j, c, c.table, bits, bl, n, f, Nat.zero_le _, fun N N0 => w.idle
    (fun H => eq_empty_of_forall_notMem fun a h => tp H _ _ (Γ.M.need_ok H a h).2.1) (mul_pos N0 wb) N0.le, s.trans (by rw [show r.ch = 1 from rfl]; positivity)⟩
/-- The premises are those of the two theorems. -/
example : True := by
  obtain ⟨x, sl, a, h, b, u, V, G, X, Θ, ρ, -, bl, n, f, q, w, s⟩ := refused_met 0
  have := Rig.both_refused (C := T.car) a h b u V G X Θ bl ρ 1 _ n (by norm_num) f (w 1 one_pos) s
  have := Rig.unsized_refused (C := T.car) h b u V G X Θ bl ρ _ le_rfl q f (fun _ => w _ (by positivity)) (s.trans_eq (by rw [show r.ch = 1 from rfl]; simp))
  trivial
/-- The exact oracle of this kit has no instance whose answers are uniform bits: round 7 of the four-slot merge proof draws off a subfield. -/
theorem exact_not_bits (slice) (G : Spec (framed (kitOf slice) T.std.w).sys) (n : ℕ) : ¬ ∀ a, G.μ.w a = 1 / 2 ^ n := fun h => by
  have lo : 2 ^ 128 ≤ #T.N0.Th + 2 ^ 64 := T.th
  have hi : #T.N0.Th < 2 ^ 128 := by
    rw [← T.p.hL]
    refine card_lt_univ_of_notMem (x := 0) fun z => ?_
    have d := (mem_filter.mp z).2
    have c := Module.card_eq_pow_finrank (K := F2) (V := tw.K)
    rw [minpoly.zero, Polynomial.natDegree_X] at d
    rw [← d, T.p.hL, ZMod.card] at c
    norm_num at c
  have : Nonempty T.N0.Th := (card_pos.mp (by omega)).to_subtype
  exact not_dvd (by omega) hi n ((Fintype.card_coe _).symm ▸ G.size_dvd h (id := .four) (i := 6) (show 6 ≤ 7 by decide) (T.coins (T.gam r 0 0)).1.2.2.2.1)
end WideNodeRig.Fixed
namespace NodeInstances
open LoggedLedger.NarrowNodeRig
noncomputable instance (r) : Fintype (framed (T.kit1 r) T.std1.w).sys.Ty := inferInstanceAs (Fintype Bool)
/-- All premises of stage1_refused and of sealed_refused at a row for kits with no merge proof, on an oracle of uniform bits, with an idle program. -/
theorem leaves_met {r : NRow} (row : r ∈ srows) (K0 : r.K = 0) {c : CRow} (hc : c ∈ crows) (m n : ℕ) : ∃ (V : Side g.K) (G : Loose _)
    (X : G.Told (framed_is (T.kit1 r) T.std1.w) V.par) (Θ : Closer g.K' g.K g.K g.ι (Fin 128) X.toReads G.pad g.K) (ρ : Θ.Reader)
    (built : (framed (T.kit1 r) T.std1.w).Built g.K' g.K1 (bytesB T.sy T.P.p T.std1 (T.kit1 r) rfl) r (fun _ _ _ => 0) (· = false)),
    G.Bits m ∧ Blind Prod.fst _ Θ.fmt ∧ Θ.Honest ∧ (∀ id, T.std1.node id = false ↔ (T.kit1 r).leaf id) ∧ (∀ id b l, X.typed id b l ↔ ¬ id = false) ∧ X.Fd ≤ 8 * n ∧
    (let Γ := (X.told.bare.whole.reading ρ.seals Θ.call).game;
      (X.told.bare.stage1 ρ.seals Θ.call (k := false) (no_node (built.sized (srows_sealed r row).holds) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q n
        (c.W (T.std1.w.width false)) (c.W (cutBytes V)) ∧ Γ.M.law.P Γ.ShortCol ≤ 0) ∧
    let Γ := (X.told.bare.reading ρ.seals Θ.call).game;
    (Γ.ledgerGame.use.Hyp X.Q n 1 (r.W (cutBytes V)) fun k => r.W (T.std1.w.width k)) ∧ Γ.M.law.P Γ.ledgerGame.ShortCol ≤ 0 := by
  have k := (srows_sealed r row).holds
  obtain ⟨x, X, Θ, d0, d, j, -, -, -, ⟨-, -, ty, hon, -⟩, -⟩ := T.met_one r k V g.ek g.rd g.dj g.lo K0 hc
    (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) fun _ => rfl
  obtain ⟨G, e, rfl, bl, bits⟩ := Θ.on_bits d0 (by simp) m
  have w : ∀ m, 0 < c.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (crows_hold.2 c hc).1.1)
  obtain ⟨f, u, s, -⟩ := idle_ok X.toReads X.apart d j G.pad n (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1)
    (k.W0 (cutBytes (T.sd V g.ek g.rd))) fun b => k.W0 (T.std1.w.width b)
  exact ⟨_, G, G.idle X.toReads X.apart d j, e, e.table, T.built1 r k, bits, bl, hon, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, ty, f,
    idle1 X.toReads X.apart d j G.pad e.table.seals e.call (k := false) (fun _ => rfl) (fun _ _ _ _ => rfl) n (w _) (w _), u, s⟩
/-- The premises are those of the two theorems. -/
example {r : NRow} (row : r ∈ srows) (K0 : r.K = 0) {c : CRow} (hc : c ∈ crows) : True := by
  obtain ⟨V, G, X, Θ, ρ, built, -, bl, -, hn, ty, f, ⟨a, b⟩, d, e⟩ := leaves_met row K0 hc 0 0
  have := stage1_refused (C := T.car1) (T.kit1 r) V X Θ bl ρ (srows_sealed r row).holds K0 built (fun _ _ _ h => (ty _ _ _).1 h) c hc 0 (by simp) f a (b.trans (by simp))
  have := sealed_refused (C := T.car1) (T.kit1 r) V hn X Θ bl ρ row built 1 0 (by simp) (by norm_num) f d (e.trans (by simp))
  trivial
/-- Such rows are listed, at 112.7 bits among them. -/
theorem leaf_row : n0_60_1a ∈ srows ∧ n0_60_1a.K = 0 ∧ n0_60_1a.bits = 1127 := ⟨by simp [srows, nrows], rfl, rfl⟩
end NodeInstances
end LoggedLedger
#print axioms LoggedLedger.WideNodeRig.Fixed.refused_met
#print axioms LoggedLedger.WideNodeRig.Fixed.exact_not_bits
#print axioms LoggedLedger.NodeInstances.leaves_met
#print axioms LoggedLedger.NodeInstances.leaf_row
