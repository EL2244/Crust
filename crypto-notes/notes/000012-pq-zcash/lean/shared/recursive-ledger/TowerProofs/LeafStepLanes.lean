import TowerProofs.ShortTowerLanes
import TowerProofs.PlainFirstStep
/-! The leaf step lane by lane, in plain words: one uniform permutation; the lanes need share no parameter, their bounds add. -/
open Classical
namespace TowerProofs.SliceQuantum
/-- a play against the permutation P: the attacker, the set-up calls -/
structure Play where
  β : Type
  A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.St) β
  Z : Finset FamilyFormats.St
  P : Pm
def Play.K (D : Play) : KeccakPerm.S × KeccakPerm.S → Prop := seen D.A D.P
theorem prp_mono {C E F : Pm → Prop} (h : ∀ P, E P → F P) : PrP C E ≤ PrP C F :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun π m => by simp only [Finset.mem_filter] at m ⊢; exact ⟨m.1, m.2.1, h π m.2.2⟩)) (Nat.cast_nonneg _)
theorem prp_sum {C} {E : ℕ → Pm → Prop} {b : ℝ} : ∀ n : ℕ, (∀ j < n, PrP C (E j) ≤ b) → PrP C (fun P => ∃ j < n, E j P) ≤ n * b
  | 0, _ => by simp [PrP]
  | n + 1, k => (prp_mono fun _ => Nat.exists_lt_succ_right.1).trans ((PrP_or ..).trans ((add_le_add (prp_sum n fun j u => k j (by omega)) (k n (by omega))).trans_eq (by push_cast; ring)))
namespace TLanes
variable {t : TLanes} (h : t.Ok)
def DecQ (D : Play) (w : ℕ × (ℕ → TowerField.K)) : Prop := ∃ u : w.1 < t.nL, DecP D.A (h.2 _ u).1 D.Z D.P w.2
def DownP (D : Play) : Prop := ∀ L : Lv, ∃ W : List (ℕ × (ℕ → TowerField.K)), (W.length ≤ L.length ∧ ∀ w ∈ W, DecQ h D w) ∧ ∀ y, t.EvBase D.K L y → ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w
theorem downP {D : Play} (k : ∀ j u, KnowP D.A (h.2 j u).1 D.Z D.P) : DownP h D := fun L =>
  (TShort.pool (A := fun x : Ty × _ => x.1.1 < t.nL ∧ (t.lf x.1.1).Row D.K x.1.2 x.2) (R := fun x l => ∃ w, (x.1.1, w) ∈ l ∧ (t.lf x.1.1).Cell x.1.2 w) (fun _ => 1)
    (fun x a => have ⟨w, u, v⟩ := k _ a.1 _ _ a.2; ⟨[(_, w)], le_rfl, List.forall_mem_singleton.2 ⟨a.1, u⟩, fun _ s => ⟨w, s (.head _), v⟩⟩) L).imp
    fun _ a => ⟨⟨by simpa using a.1, a.2.1⟩, fun _ ⟨u, _, m, r⟩ => a.2.2 _ (List.Subset.refl _) _ m ⟨u, r⟩⟩
attribute [local irreducible] PrP in
/-- Keccak-f ideal. P uniform among the permutations equal to g on Z; A makes Q calls. -/
theorem stepP {β : Type} (A : OP _ _ β) (Z : Finset FamilyFormats.St) (g : FamilyFormats.St → FamilyFormats.St) {Q : ℕ} (z : ∀ j < t.nL, ∀ z ∈ Z, FamilyFormats.kind (t.lf j).κ z = 0 ∨ 4 < FamilyFormats.kind (t.lf j).κ z) (q0 : Z.card + Q ≤ 2 ^ 130)
    (a : ∀ P, (A.calls (pair P)).length ≤ Q) : PrP (fun P => ∀ z ∈ Z, P z = g z) (fun P => ¬ DownP h ⟨β, A, Z, P⟩) ≤ t.nL * BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (Z.card + Q) :=
  (prp_mono fun P n => by_contra fun k => n (downP h fun j u => by_contra fun x => k ⟨j, u, u, x⟩)).trans
    (prp_sum (E := fun j P => ∃ u : j < t.nL, ¬ KnowP A (h.2 j u).1 Z P) _ fun j u => (prp_mono fun _ ⟨_, x⟩ => x).trans (step0P A (h.2 j u).1 Z (z j u) g q0 a))
#print axioms stepP
end TLanes
end TowerProofs.SliceQuantum
