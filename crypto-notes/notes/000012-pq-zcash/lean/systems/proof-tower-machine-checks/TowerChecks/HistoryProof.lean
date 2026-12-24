import TowerChecks.ImageTest
import LedgerRules.HistorySoundness
import LedgerRules.RelationConverse
import LedgerRules.ChildCompleteness
/-! The history proof with no premise on the circuit files: its verifier is sound, rowsH has a converse, and the relation has a member with a port in use. -/
set_option maxRecDepth 20000
namespace Kit
open LedgerRules.ChainCircuits CompiledCircuits ChildWeights
attribute [local irreducible] HiddenChild.okAll OmPolyForm.omOk HiddenChild.text MaskedVerifierText.go TowerProofs.IOP.Safe in
/-- the verifier of the history proof is sound round by round at 2^-140 -/
theorem safeH : tree.Safe (1 / 2 ^ 140) (fun T b => ∀ x, Stm b x → Near T x) [] := safeH_of (HiddenChild.okAll_chid chid) (HiddenChild.omOk_true chid)
/-- the statement with the 54 words X and the mask μ -/
def stmH (X : ℕ → U) (μ : TowerField.K) : List TowerField.K := (List.range 54).map (fun i => (X i).toBitVec) ++ [μ]
theorem port_stmH (X μ) : ∀ i < 54, ChildWeights.port (stmH X μ) i = X i := fun i l => by
  rw [ChildWeights.port, stmH, List.getD_append _ _ _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
/-- files e = the nullifiers of epoch e, for e < n; ps = up to eight (in use, key, epoch of birth). If the wallet's program buildQuad finds its reads, at most 4,095 of them,
    then the table mkTab meets the rows, and each note born before n has its port -/
theorem fullH {files n nonce rows μ} {ps : List (Bool × W4 × U)} (cap : ∀ e, (files e).length / 3 < 4 ^ 14) (h : n ≤ 2 ^ 24) (c : ps.length ≤ 8)
    (e : buildQuad oQ c4.P false true 13 8 4095 files n ps = some rows) : let L := mkTab oQ false files chid QuadByteHash.p12 nonce 4096 n ps; let x := stmH L.X μ
    (HiddenChild.RH chid).Rows x (bitsOf L) ∧ (∀ n i, TowerProofs.Bit (bitsOf (F := TowerField.FF) L n i)) ∧ (∀ j < 8, ChildWeights.port x (11 + 6 * j) = 0 ∨ ChildWeights.port x (11 + 6 * j) = 1) ∧
      ∀ y ∈ ps.zipIdx, Duty L oQ (chQuad oQ false files n) n (y.1, if owesQuad n y.1 then some y.2 else none) := by
  intro L x
  obtain ⟨a, b⟩ := child_complete wi cap (nonce := nonce) h c e
  have f : ∀ j < 8, ChildWeights.port x (11 + 6 * j) = 0 ∨ ChildWeights.port x (11 + 6 * j) = 1 := fun j l => by
    rw [port_stmH _ _ _ (by omega)]
    show portX .. = _ ∨ portX .. = _
    rw [portX, if_neg (by omega), if_neg (by omega)]; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]; cases Row.b _ _ _ <;> simp [bU]
  exact ⟨rows_of_holds (r := 10) (j := 2) HiddenChild.gen f (Cfg.holds_congr (fun i l => (port_stmH _ μ i l).symm) a), bitsOf_bit L, f, b⟩
/-! Instances. Two epochs, with two nullifiers and with none; a note of value 5 born in the first is spent in the third, for an output of 3, change 1 and fee 1. -/
def files2 (e : ℕ) : List W4 := if e = 0 then [num 1, num 2] else []
def spend : Ps := ⟨true, true, false, 5, num 1, num 2, num 3, num 4, num 5, .replicate 57 (false, .z), ⟨[], [], [], []⟩⟩
def output : Ps := { spend with sp := false, r := false, v := 3 }
noncomputable def tab2 : Tab := mkTab oQ false files2 chid QuadByteHash.p12 (fun _ => 0) 4096 2 [(true, mk spend, 0)]
noncomputable def payW : VWit W4 U Bool := let ρ := H 34 [.z, cm .z spend]
  ⟨2, climb 18 (cm ρ spend) spend.path, w4 tab2.X 0, .z, .z, ρ, .z, cm .z spend, true, false, 2, [spend, output, output, output], { rk := .z, b := .z, rho := .z, s := 0, owed := false, x1 := 0 }, .z, 2, 1,
    [⟨[kaB 1 chid (mk spend)], [0], [true], []⟩]⟩
noncomputable def payX : VPub W4 U Bool := let w := payW
  let x : VPub W4 U Bool := ⟨H 17 [num 2, w.rt, w.hr, .z], true, true, false, cell .z .z .z 0 false 0, .z, .z,
    [(true, nf (mk spend) 2, nf (mk spend) 3), (true, cm w.rho output, psi w.rho output), (false, .z, .z), (false, .z, .z)], 0, 1, .z, 2⟩
  let A := cell (H 13 (.z :: w.pos.map (·.o))) (acts x w) w.rho 0 false 2
  { x with A := A, cmF := H 5 [.z, A, num 1] }
theorem build2 : (buildQuad oQ c4.P false true 13 8 4095 files2 2 [(true, mk spend, 0)]).isSome = true := by
  rw [buildQuad, Option.isSome_bind]
  simp only [List.zipIdx, poolQuad, if_true, runQuad, nxt]
  decide +kernel
theorem spend_cm (ρ) : cm .z spend = cm ρ spend := by simp only [cm, psi, show spend.sp = true from rfl, if_true]
attribute [local irreducible] H kaB in
/-- a payment meets the transaction statement, and the history relation has a table for the port that it shows: the premises of rowsH and of joined hold together -/
theorem member : ∃ y x W rs, VOut payX payW y ∧ (∃ q ∈ qs payX payW, q.1 ∧ q.2.sp ∧ birth q.2 < payW.e) ∧ Shows payW (ChildWeights.port x) ∧
    (∀ n i, TowerProofs.Bit (W n i)) ∧ (HiddenChild.RH chid).Rows x W ∧ Reads rs (ChildWeights.port x) := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 build2
  obtain ⟨a, b, c, -⟩ := fullH (nonce := fun _ => 0) (μ := 0) (fun e => by unfold files2; split <;> decide) (by decide) (by decide) e
  have z : birth spend = 0 := by decide
  have len : payX.g.length = 4 ∧ payW.pos.length = 4 ∧ ∀ p ∈ payW.pos, p.path.length = 57 := ⟨rfl, rfl, by rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩) <;> rfl⟩
  have all : ∀ {P : (Bool × W4 × W4) × Ps → Prop}, P ((true, nf (mk spend) 2, nf (mk spend) 3), spend) → P ((true, cm payW.rho output, psi payW.rho output), output) → P ((false, .z, .z), output) → ∀ q ∈ payX.g.zip payW.pos, P q := fun a b c => by
    rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩); exacts [a, b, c, c]
  have s : sum payX payW = 0 := by decide
  have v : VOut payX payW _ := ⟨rfl, len, ⟨rfl, rfl⟩, rfl, s ▸ rfl, ⟨fun _ => rfl, fun _ => rfl, nofun, fun _ => rfl, nofun, all (fun _ _ _ => spend_cm _) (fun _ => nofun) nofun⟩,
    ⟨by decide, by decide, by decide, by decide, fun _ => rfl, all (by decide) (by decide) (by decide)⟩, all (fun _ => rfl) (fun _ => rfl) nofun, all (fun _ _ => rfl) (fun _ => nofun) nofun, by
      rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩); exacts [fun _ _ _ => ⟨0, by decide, 0, z ▸ by decide, rfl⟩, fun _ => nofun, nofun, nofun]⟩
  have p : ∀ j < 8, (tab2.X (11 + 6 * j), w4 tab2.X (6 + 6 * j), tab2.X (10 + 6 * j)) = (bits [(port payW j).1], (port payW j).2) := by decide +kernel
  refine ⟨_, _, _, _, v, ⟨_, .head _, rfl, rfl, z ▸ by decide⟩, ⟨?_, fun j l => Eq.trans ?_ (p j l)⟩, b, a, rowsH b c a⟩ <;> simp (disch := omega) only [w4, port_stmH] <;> rfl
attribute [local irreducible] H kaB in
/-- the history of that payment has a read that is in order: it leaves the shown record, with the key of the spent note -/
theorem memberRd : ∃ r : Rd, r.Ok payW.hr ∧ r.ka = kaB 1 chid (mk spend) := by
  obtain ⟨_, x, _, rs, -, -, s, -, -, r⟩ := member
  have p := s.2 0 (by decide)
  obtain ⟨u, h, -⟩ := r 0 (by decide) (congrArg Prod.fst p)
  rw [s.1, show w4 (ChildWeights.port x) (6 + 6 * 0) = kaB 1 chid (mk spend) from congrArg (·.2.1) p] at h
  induction h with
  | first _ a b => exact ⟨_, b, a⟩
  | next _ _ _ _ ih => exact ih
attribute [local irreducible] H in
/-- the signature statement has a member for one key whose signature passes -/
theorem memberS {k m} {sg : W4 → W4 → Prop} (h : sg k (H 20 [m, ⟨0, 1, 0, 0⟩])) : ∃ y x w, SOk y x w sg ∧ x.m = m := by
  let p : List (Bool × W4) := .replicate 4 (false, .z); let rt := climb 193 (H 194 [k, .z]) p; let au := H 192 [⟨1, 1, 4, 0⟩, rt, .z]
  exact ⟨_, ⟨_, 0, m, .z⟩, ⟨au, .z, .z, .replicate 4 .z, 0, 1, _⟩, ⟨rfl, ⟨rfl, rfl⟩, (by decide : (0 : U) ≤ 0 ∧ (0 : U) < 1), rt, .z, 1, k, .z, p, k, .z, p, rfl, rfl, rfl, rfl, rfl, rfl, by decide, fun c => absurd c (by decide), h, h⟩, rfl⟩
#print axioms safeH
#print axioms fullH
#print axioms member
#print axioms memberRd
end Kit
