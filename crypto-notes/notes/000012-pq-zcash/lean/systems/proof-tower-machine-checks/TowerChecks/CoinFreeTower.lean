import TowerBytes.LongLeafCheck
import TowerBytes.StepHNarrowSlice
import TowerBytes.ClaimLift
/-! Coin-free restatements for top, batch and leaf. The premises on the byte string m are the test okBase and, for the decoders, that it has a top (has_top). -/
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option cleanup.letToHave false
open Classical
namespace Kit
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SlotProgramsModel TowerProofs.SliceQuantum TowerProofs.ReferenceVerifier Leaf TowerProofs.SliceQuantum.Bt TowerProofs.SliceQuantum.Nt TowerProofs.SliceQuantum.TL TowerProofs.ByteImages.FTwoLanes.Im
open TowerProofs.Rows (Client)
open TowerProofs.SlotProgramsModel.Rgs (dK0)
abbrev K := TowerField.K
variable (m : ByteArray)
/-- the top's relation: 2^g clients W, a list L of n words and then anchors -/
def RelT (g n : ℕ) (L : List Dg) (W : ℕ → Client) : Prop := let P := (pg (sec m 2)).P; let lb := min (hw m 11) 15; let N := 2 ^ (g + lb); let l := fun J => pq (slL N n L.toArray J)
  (n ≤ N ∧ n < L.length ∧ ⟨0, 0, 0, 0⟩ ∉ L.take n) ∧ (∀ k < 2 ^ g, (∀ c d, P.ct[ctq P.inb c]? = some d → RealB (Rows.gate ((W k).cal c) d)) ∧ P.Sat (wd (W k) 0)) ∧
  KL.Srt P g lb (min (hw m 14) 15) (fun a => l (N + a)) (fun k => wd (W k) 0) l
/-- the decoder of the top: the words that the op list reads, as items and bytes -/
def decT (W : Client) : List Dg × ByteArray := let R := pg (sec m 2); let ρ := R.op.toList.flatMap (rds R fun y => wd W 0 (lc R y)); let nb := 2 ^ min (hw m 11) 15
  ((List.range nb).map (item (ρ.map (·.1))), ser (ρ.drop (2 * nb)))
/-- Chk of the top, for any check C of batches: all children pass, and each listed word sits in a child at a place of its parity, even words under the hash with an anchor -/
def ChkT (C : List Dg × ByteArray → Prop) (g n : ℕ) (L : List Dg) (V : ℕ → List Dg × ByteArray) : Prop := (∀ k < 2 ^ g, C (V k)) ∧ ∀ J < n, ∀ y, L[J]? = some y →
  ∃ k < 2 ^ g, ∃ j u, (V k).1[j]? = some u ∧ j % 2 = J % 2 ∧ if J % 2 = 0 then ∃ A ∈ L.drop n, u = BlakeCipher.cvD (hashW (ws (sec m 3) 1024 8 ++ y.l ++ A.l)) else u = y
/-- the batch's relation: the slot program holds in every client, on true Keccak-f calls -/
def RelB (S : ℕ → Q) (ln : ℕ → ℕ → K) : Prop := let U := (KeccakPrograms.ByteWires.parse (sec m 4)).P
  ∀ J, 2 * J < 2 ^ min (hw m 11) 15 → (∃ val, U.Sat (ln J) (Vk.pubK S (2 * J)) val) ∧ ∀ c < U.ncall, RealK (KeccakPrograms.gate (ln J) c)
/-- the program of lane j (0 = the transaction statement, 1 = the signature statement), and the check of a leaf in long form -/
def prog (j : ℕ) : KeccakPrograms.ByteWires.Raw := KeccakPrograms.ByteWires.parse (sec m (if j = 0 then 16 else 15))
def long (j : ℕ) (y : Dg) (ln : ℕ → K) : OP KeccakPerm.S KeccakPerm.S Bool := KeccakPrograms.long (prog m j).P ln (y.l.getD · 0)
/-- the decoder of the batch: a renaming of lanes -/
def decB (ln : ℕ → ℕ → K) (J : ℕ) : ℕ → K := ln (J / 2) ∘ (if J % 2 = 0 then (opn m).em.1 else (opn m).em.2).lam (prog m (J % 2)).P
/-- the hash layout of the batch -/
@[reducible] noncomputable def layB (fd : Q × Q) (ro : ℕ → List ℕ) (dp : ℕ → ℕ) := ModelParams.nf (n := 0) (fun _ => fd) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _) id Function.injective_id (fun _ => ro) fun _ => ModelParams.tb1 1 dp
variable {m}
theorem kp_prog (j) : (opn m).kp j = prog m j := by unfold Im.kp prog; split <;> rfl
theorem fv_ren {VT μ} {P : Prog} (h : renOk VT μ P = true) (w s p) : (ByteImages.ren VT μ P).fv w s p = P.fv w s p := by
  simp only [renOk, vOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Array.all_eq_true_iff_forall_mem] at h
  have k : ∀ l : List (ℕ × ℕ × Q), (∀ t ∈ l, t.2.1 < P.view.size) → SlotProgramsModel.tsum VT w (l.map fun t => (t.1, μ t.2.1, t.2.2)) = SlotProgramsModel.tsum P.view w l := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons t l i => exact fun u => by simp only [List.map_cons, SlotProgramsModel.tsum, SlotProgramsModel.ap, (h.1 _ (u t (.head _))).2, i fun t m => u t (.tail _ m)]
  simp only [Prog.fv, ByteImages.ren, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases e : P.form[(s[p]?).getD 0]? with
  | none => rfl
  | some l => exact k l (h.2 l (Array.mem_of_getElem? e))
theorem rowv_ren {VT μ} {P : Prog} (h : renOk VT μ P = true) (w) : ∀ r, (ByteImages.ren VT μ P).rowv w r = P.rowv w r
  | [] => rfl
  | p :: l => by simp only [Prog.rowv, fv_ren h, rowv_ren h w l]; rfl
theorem sat_ren {VT μ} {P : Prog} (h : renOk VT μ P = true) (w) : (ByteImages.ren VT μ P).Sat w ↔ P.Sat w := forall_congr' fun r => forall_congr' fun _ => by rw [rowv_ren h]
theorem item_ren {VT μ} {P : Prog} (h : renOk VT μ P = true) {la} {T T' : ℕ → Q × Q} (e : ∀ a < 2 ^ la, T a = T' a) (w i y) : KL.Item (ByteImages.ren VT μ P) la T w i y ↔ KL.Item P la T' w i y := by
  simp only [KL.Item, KL.gv, fv_ren h, fun a => e _ (brev_lt la a)]; rfl
attribute [local irreducible] GSeal.ImagePinning.fdOf GSeal.ImagePinning.places
theorem gd_top {I : Im} {i} (c : I.top i) (tv) : I.gd tv i = liftD I.fd i 4 (I.tl I.R.P (.inl c0, []) i) id tv (0 : Fin 1) (I.fp i) := if_pos c
variable {σ τ ρ : Type} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin}
attribute [local irreducible] opOk okBack sym heads Im.lf FOneLane.Im.fdBatch Im.em Im.h checkL hw fmtK Vk.ni in
theorem parts3 {I : Im} (o : I.okDisj a f aL row pin = true) (u : I.ns < I.nf) : let t := I.tLanes a f; heads I.R I.R.op.toList I.nb = some I.sf ∧ (t.OkU 0 ∧ (t.vk 0).ni = 2 ∧ t.bat 0 = true ∧ min (hw I.m 11) 15 = (t.vk 0).f.gg + 4) ∧
    ∃ y : Adv σ × σ, checkL (t.T 15) y.1 y.2 (t.kid 0) (t.fd 0) I.h (min (hw I.m 14) 15) I.sf = true := by
  obtain ⟨o, k⟩ := okDisj_ok o; have b : (I.t0 a f).bat 0 = true := decide_eq_true u; have h := (FTwoLanes.Im.ok_all o).2.2.1.1.2 0 b
  have r := fun {x} (e : (decide (I.nf ≤ I.ns) || x) = true) => (Bool.or_eq_true_iff.1 e).resolve_left (by simpa using u)
  have c := Bool.and_eq_true_iff.1 (r (k _ (.tail _ (.tail _ (.tail _ (.head _)))))); have d := r (k _ (.head _)); have n : ((I.tLanes a f).vk 0).ni = 2 := of_decide_eq_true c.1
  simp only [okN, Bool.and_eq_true, Option.any_eq_true] at d; obtain ⟨-, X, e, -⟩ := d
  have z : (I.tLanes a f).ns 0 = _ := h.good.num.2.2.2.2.1
  rw [show (I.tLanes a f).ns 0 = I.nb from rfl, n, FOneLane.Im.nb] at z
  refine ⟨by rw [Im.sf, e]; rfl, ⟨h, n, b, ?_⟩, _, c.2⟩
  exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left two_pos z)
attribute [local irreducible] GSeal.ImagePinning.fmtT fmtK liftD liftS sealA sealC hw hdLanes TL.parts renOk FOneLane.Im.fdBatch Im.em Im.h Im.sf checkL okF Fmt.refMS Im.fp TL.gU GSeal.ImagePinning.goodP Im.lf Un Im.lu Vs.refU Vs.tvU Vk.ref Fmt.refML in
theorem top_ok {I : Im} (o : I.ok a f aL row pin = true) (i : Fin I.nf) (t : I.top i) (p : I.fp i) : let u := I.tl ((I.t0 a f).T 15) (a.lv (1 + i)) i; 4 ≤ u.f.X ∧ u.OkS := by
  simp only [Im.ok, Im.parts, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, List.not_mem_nil, false_implies, implies_true, and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
  have := o.2.2 i i.2; rw [if_pos t] at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, (okF_of rfl rfl rfl this.2).2 p⟩
variable (o : okBase (opn m) a f aL row pin = true)
include o
theorem pin_eq : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin := (finBytes (Bool.and_eq_true_iff.1 o).2).1
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpLane sec KeccakPrograms.ByteWires.parse KeccakPrograms.long KeccakPrograms.ByteWires.check Cel okDisj Im.ok in
/-- LEAF: a record that passes on bytes has a long form that passes -/
theorem leaf_long {j} (l : j < 2) (B b) (u : (KeccakPrograms.ByteWires.check (prog m j) b).Runs (KeccakPrograms.ByteWires.onL B) true) : ∃ ln, (long m j (itemB b) ln).Runs B true := by
  have r := fun B y ln => row_long (Bool.and_eq_true_iff.1 o).2 l B y ln; have k := (kp_eq (opn m) (a := a) (f := pinF (opn m) f) j l).2
  rw [kp_prog] at r k; generalize ((opn m).tLanes a (pinF (opn m) f)).lf j = y at r k
  exact (row_of k u).imp fun _ z => (r _ _ _).1 z
variable (u : (opn m).ns < (opn m).nf)
include u
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h KeccakPrograms.ByteWires.parse sec pg KeccakPrograms.long okDisj hw in
/-- BATCH, decoder -/
theorem batch_decodes {S ln L} (r : RelB m S ln) (e : (List.range (opn m).nb).map S = wds L) : ∀ J y, L[J]? = some y → (long m (J % 2) y (decB m ln J)).run KeccakPerm.f = true := fun J y q => by
  have o8 := (Bool.and_eq_true_iff.1 o).2; obtain ⟨-, ⟨h, n, -⟩, -⟩ := parts3 o8 u; have l := Nat.mod_lt J two_pos
  have z : 2 * 2 ^ min (hw m 11) 15 = 2 * L.length := by have := congrArg List.length e; rwa [List.length_map, List.length_range, wds_len] at this
  have j := (List.getElem?_eq_some_iff.1 q).1; obtain ⟨⟨v, s⟩, g⟩ := r (J / 2) (by omega)
  have := Lf.row_of (S := wds L) (h.un.2.2 (J % 2) (by rw [n]; exact l)).2 s g le_rfl fun i _ => by rw [← e, Nat.div_add_mod]; simp [show 2 * J + i < (opn m).nb from show _ < 2 * 2 ^ min (hw m 11) 15 by omega]
  rw [Nat.div_add_mod, item_get q] at this
  have k := (kp_eq (opn m) (a := a) (f := pinF (opn m) f) _ l).2; have w := (row_long o8 l _ _ _).1 this
  rw [kp_prog] at k w; change OP.Runs _ (KeccakPrograms.long _ (_ ∘ KeccakPrograms.Emb.lam _ (((opn m).tLanes a (pinF (opn m) f)).lf (J % 2)).KP) _) _ at w; rw [k] at w
  exact run_of w
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h KeccakPrograms.ByteWires.parse sec pg okDisj hw Im.cli checkL hashW Im.sf GSeal.ImagePinning.fmtT in
/-- TOP, decoder -/
theorem top_decodes {g n L W} (r : RelT m g n L W) : ChkT m (fun v => ((opn m).cli v.1 v.2).run Rows.E = true) g n L fun k => decT m (W k) := by
  have o8 := (Bool.and_eq_true_iff.1 o).2; obtain ⟨hs, ⟨h, ni, b, e⟩, y, c⟩ := parts3 o8 u; obtain ⟨-, rn, ok, -⟩ := FTwoLanes.Im.ok_all (okDisj_ok o8).1
  obtain ⟨⟨a1, a3, a5⟩, r, s⟩ := r; change min (hw m 11) 15 = _ at e
  have d : ∀ k < 2 ^ g, wds (decT m (W k)).1 = (ByteImages.ren a.VT (a.μ 0) (pg (sec m 2)).P).rdS (opn m).sf (wd (W k) 0) ∧ ((opn m).cli (decT m (W k)).1 (decT m (W k)).2).run Rows.E = true := fun k l => by
    obtain ⟨S, p, q⟩ := (both o8).2 ⟨_, u⟩ RealB (W k, (ByteImages.ren a.VT (a.μ 0) (pg (sec m 2)).P).rdS (opn m).sf (wd (W k) 0)) (by
      unfold Im.gs; dsimp only; rw [if_pos (show (opn m).top (opn m).ns = true from decide_eq_true le_rfl)]; exact ⟨(sat_ren rn _).2 (r k l).2, fun c d e => (ite_self _).mpr ((r k l).1 c d e), rfl⟩)
    obtain ⟨x, z⟩ := heads_rds (w := wd (W k) 0) (VT := a.VT) _ _ _ hs
    have v : 2 * S.length = 2 * 2 ^ min (hw m 11) 15 := ((both o8).1 _ _ _ q).2.1
    change _ = List.map (ev (atom a.VT (wd (W k) 0))) _ at p; rw [← p] at z
    suffices decT m (W k) = (S, (opn m).cutc (W k)) by rw [this]; exact ⟨p, run_of q⟩
    unfold decT; dsimp only; rw [show List.flatMap (ByteImages.rds (pg (sec m 2)) fun y => wd (W k) 0 (lc (pg (sec m 2)) y)) (pg (sec m 2)).op.toList = _ from z, List.drop_left' (by rw [List.length_map, wds_len, v])]
    refine Prod.ext (List.ext_getElem (by simp; omega) fun j _ t => ?_) rfl
    have t' : j < S.length := t
    rw [List.getElem_map, List.getElem_range, ← item_get (List.getElem?_eq_getElem t), List.map_append, List.map_map, item, item, List.getD_append _ _ _ _ (by rw [List.length_map, wds_len]; omega), List.getD_append _ _ _ _ (by rw [List.length_map, wds_len]; omega)]
    simp [Function.comp_def]
  refine ⟨fun k l => (d k l).2, fun J l z q => ?_⟩
  obtain ⟨k, k1, i, i1, ij, t⟩ := s.mem (by omega) (l.trans_le a1)
  have w : slL (2 ^ (g + min (hw m 11) 15)) n L.toArray J = z := by simp [slL, l, l.trans_le a1, q]
  have := (clientL (N := ((opn m).tLanes a (pinF (opn m) f)).NN) (tv := fun _ _ => 0) (B := RealB) c (TL.regd ok b) rfl (W k) 0 ((sat_ren rn _).2 (r k k1).2) (r k k1).1).2.2 _ i (show i < 2 * 2 ^ min (hw m 11) 15 / 2 by omega) (pq (slL (2 ^ (g + min (hw m 11) 15)) n L.toArray J))
    (fun x => a5 (pq_inj (b := ⟨0, 0, 0, 0⟩) (w ▸ x) ▸ List.mem_of_getElem? ((List.getElem?_take_of_lt l).trans q))) ((item_ren rn (fun _ _ => rfl) _ _ _).2 t)
  have ln : i < (decT m (W k)).1.length := by simpa [decT] using i1
  refine ⟨k, k1, i, _, List.getElem?_eq_getElem ln, ij, ?_⟩
  change Lnk _ _ _ _ ((ByteImages.ren a.VT (a.μ 0) (pg (sec m 2)).P).rdS _ _) _ _ at this
  rw [Lnk, ij, ← pq_item, ← (d k k1).1, item_get (List.getElem?_eq_getElem ln), w] at this
  rcases Nat.mod_two_eq_zero_or_one J with x | x <;> rw [x] at this ⊢
  · obtain ⟨j, -, j2⟩ := (if_neg zero_ne_one).mp this
    refine (if_pos rfl).mpr ⟨_, ?_, ((hsh_hash _ _ _ _).1 j2).symm⟩
    rw [slL, if_neg (by omega), Nat.add_sub_cancel_left]
    by_cases f : n + j < L.length
    exacts [List.mem_of_getElem? (i := j) (by simp [f]), List.mem_of_getElem? (i := 0) (by simp [f, a3])]
  · exact (if_neg one_ne_zero).mpr (pq_inj ((if_pos rfl).mp this)).symm
#print axioms pin_eq
#print axioms leaf_long
#print axioms batch_decodes
#print axioms top_decodes
end Kit
