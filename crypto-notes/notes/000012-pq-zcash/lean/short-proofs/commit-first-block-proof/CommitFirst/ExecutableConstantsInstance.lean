import CommitFirst.ClosedFrontAdmission
import CommitFirst.CidBinding
import CommitFirst.LevelRoutineRefinement
import CommitFirst.FrontRefinementLemmas
import CommitFirst.RecordChecker
/-! The closed protocol at the executable checker's fields, bases and bit orders; its cid is admitF's. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst
open TowerField CompiledCircuits LayoutChecks SampledLists SampledLists.Pt SampledLists.BuiltInstances ByteVerifier
open TerminalVerifier (D4 u64 u32 by8)
variable {l : List ℕ} {b c : ByteArray}
/-- **Soundness at V's constants**: t moves of the state-restoration game win with chance ≤ t 2^-(125+gg) -/
theorem fc_V [Fact (cOk = true)] (f : (shL l (parseF b)).fit = true) (H : (shL l (parseF b)).Cert) {O cid i rk h} (A : admitF O cid l b c i rk h = true) :
    let P := fc (envV f) (ax _ _) (lk0 (parseF b)) fun x v => RelF b (parseF b) (cnOf l) v x ∧ Seal c i rk (Leaf.d4 x 0) (tabOf b (cnOf l) h v)
    Holds id P ∧ ∀ N t v, SRVal id [grindL N True (gbits (125 + l[9]!)) P] t v → v ≤ t * (1 / 2 ^ (125 + l[9]!)) :=
  have f' := (admitF_ok A).2; have k := (fitF_ok (v := 0) (x := 0) f').1.2
  ⟨fc_seal _ _ H A, fun N _ _ => fc_sr _ _ H k.2 k.1 (lk0_ok k.2) (fun _ _ r => ⟨r, (fitF_ok f').2 r⟩) N⟩
def lD (x : D4) : List K := [x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec]
def dL (m : List K) (i : ℕ) : D4 := ⟨⟨m.getD i 0⟩, ⟨m.getD (i + 1) 0⟩, ⟨m.getD (i + 2) 0⟩, ⟨m.getD (i + 3) 0⟩⟩
/-- V's oracle as admitF's -/
def oOf (h : In → ByteVerifier.Out) (st m : List K) : List K := lD (h ⟨⟨m.getD 8 0⟩, dL st 0, dL m 0, dL m 4⟩).d
lemma cch_eq {lane kind n n' : ℕ} (h) {w w'} (e : ∀ i, w i = ⟨.ofNat 64 (w' i)⟩) (hn : (n + 15) / 16 = (n' + 15) / 16 ∧ n < 2 ^ 32 ∧ kind < 16 ∧ lane < 16) (st) :
    lD (cch lane h kind n w st) = (blkO w' n' kind lane).foldl (oOf h) (lD st) := by
  rw [cch, blkO, ← hn.1, Nat.mul_comm 2]
  have : (n + 15) / 16 * 2 ≤ 2 ^ 32 := by omega
  generalize (n + 15) / 16 * 2 = k at *
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.fold_succ, List.range_succ (n := k), List.map_append, List.foldl_append, ← ih (by omega)]
    have t : tg lane kind 0 (k / 2) (k % 2) = ⟨.ofNat 64 (k / 2 + kind * 2 ^ 44 + lane * 2 ^ 48 + k % 2 * 2 ^ 52 + 4 * 2 ^ 54)⟩ :=
      congrArg UInt64.ofNat (by omega)
    simp only [t, e]; rfl
lemma u64_wd (s : b.size % 8 = 0) (i) : u64 b (8 * i) = ⟨.ofNat 64 (wd b i)⟩ := by
  have y : ∀ j, by8 b j = .ofNat (if j < b.size then (b.get! j).toNat else 0) := fun j => by
    unfold by8; split
    · next p => rw [show b.get! j = b[j] from getElem!_pos b.data j p]; exact UInt64.toNat_inj.1 (by simp)
    · rfl
  show _ = UInt64.ofNat _
  unfold wd; split
  · simp (disch := omega) only [u64, u32, y, if_pos, le, UInt64.ofNat_add, UInt64.ofNat_mul, Nat.add_assoc, Nat.reduceAdd]
    refine UInt64.toNat_inj.1 ?_
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  · simp (disch := omega) only [u64, u32, y, if_neg]; rfl
/-- the cid that V computes is the cid that admitF tests (when shape entry 24 is 1) -/
theorem cid_eq {h cid i rk ht} (A : admitF (oOf h) cid l b c i rk ht = true) (mg : l[24]! = 1) (s : c.size < 2 ^ 32 ∧ b.size < 2 ^ 32) : lD (ByteVerifier.cidOf (shL l (parseF b)) h c b) = cid := by
  simp only [admitF, fitF, leF, exactF, framed, Bool.and_eq_true, decide_eq_true_eq] at A
  obtain ⟨⟨rfl, a1, -, -, a2, a3, a4⟩, ⟨⟨⟨⟨-, ⟨⟨⟨⟨⟨a5, -⟩, -⟩, -⟩, -⟩, -⟩⟩, -⟩, ⟨⟨⟨⟨⟨⟨⟨⟨-, a6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := A
  have g : ∀ k < 5, l[10 + k]! = [1, 0, 0, 0, 4][k]! := fun k p => by rw [← a3]; simp [p, a1, show 10 + k < 31 by omega]
  rw [cidF, msgF, List.foldl_append, List.foldl_append, List.foldl_append, ByteVerifier.cidOf,
    cch_eq h (w' := ([b.size / 8].getD · 0)) (n' := 1) (fun | 0 => rfl | _ + 1 => rfl) ⟨rfl, by omega, by omega, a2⟩, cch_eq h (u64_wd (by omega)) ⟨rfl, by omega, by omega, a2⟩,
    cch_eq h (u64_wd (by omega)) ⟨rfl, by omega, by omega, a2⟩, cch_eq h (w' := ((hdF l c).getD · 0)) (n := 40) (n' := 48) (fun j => ?_) ⟨rfl, by omega, by omega, a2⟩]
  · rfl
  refine congrArg UInt64.ofNat ?_
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  simp only [hdF, hdS, hdC, g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), mg, a4]; rfl
end CommitFirst
#print axioms CommitFirst.fc_V
#print axioms CommitFirst.cid_eq
