import TowerProofs.LeafFromBytes
import TowerProofs.LeafStepHalfWeight
/-! The leaf theorem at weight 1/2, given the true values of the set-up calls (those behind cid), and on the check on bytes. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
/-- probability of E given C -/
noncomputable def Ideal.PrG {Qy Ent : Type} (I : Ideal Qy Ent) (C E : I.Ω → Prop) : ℝ := (#{ω | C ω ∧ E ω} : ℝ) / #{ω | C ω}
theorem Ideal.PrG_mono {Qy Ent : Type} (I : Ideal Qy Ent) {C E E' : I.Ω → Prop} (h : ∀ ω, E ω → E' ω) : I.PrG C E ≤ I.PrG C E' :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ⟨mem_univ _, (mf.mp m).2.imp_right (h ω)⟩)) (by positivity)
theorem Ideal.given {Qy Ent : Type} (I : Ideal Qy Ent) (Z : Finset Qy) {C : Finset Ent → Prop} {E : Finset Ent → I.Ω → Prop} {β : ℝ} (b0 : 0 ≤ β) (h : ∀ ω, I.PrC (Z.image (I.ans ω)) (E (Z.image (I.ans ω))) ≤ β) :
    I.PrG (fun ω => C (Z.image (I.ans ω))) (fun ω => E (Z.image (I.ans ω)) ω) ≤ β := by
  refine div_le_of_le_mul₀ (by positivity) b0 ?_
  have m : ∀ ω, ω ∈ I.con (Z.image (I.ans ω)) := fun ω => I.mem_con.mpr (forall_mem_image.mpr fun q _ => I.gr_ans ω q)
  rw [card_eq_sum_card_fiberwise (f := fun ω => Z.image (I.ans ω)) (t := univ.image fun ω => Z.image (I.ans ω)) (s := {ω | C (Z.image (I.ans ω))}) fun ω _ => mem_image_of_mem _ (mem_univ _), Nat.cast_sum, mul_sum]
  refine fiber_bound _ (fun ω => Z.image (I.ans ω)) _ _ (fun ω _ => mem_image_of_mem _ (mem_univ _)) (forall_mem_image.mpr fun ω _ => ?_)
  by_cases c : C (Z.image (I.ans ω))
  · refine le_trans (Nat.cast_le.mpr (card_le_card fun υ x => ?_)) (((div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨ω, m ω⟩))).mp (h ω)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun υ x => ?_)) b0))
    · obtain ⟨x, e⟩ := mf.mp x; rw [← e]; exact mf.mpr ⟨m υ, (mf.mp x).2.2⟩
    · have e : Z.image (I.ans υ) = Z.image (I.ans ω) := image_congr fun q u => I.ans_gr _ _ _ (I.mem_con.mp x _ (mem_image_of_mem _ u))
      exact mf.mpr ⟨mf.mpr ⟨mem_univ _, e ▸ c⟩, e⟩
  · exact le_trans (Nat.cast_le.mpr (card_le_card (t := ∅) fun υ x => (c ((mf.mp x).2 ▸ (mf.mp (mf.mp x).1).2.1)).elim)) (by rw [card_empty, Nat.cast_zero]; positivity)
namespace SliceQuantum
open FamilyFormats Leaf
variable {l : Lf} (h : l.Ok) (Z : Finset FamilyFormats.St) (hZ : ∀ z ∈ Z, kind l.κ z = 0 ∨ 4 < kind l.κ z) (g : FamilyFormats.St → FamilyFormats.St) {β : Type} {Q : ℕ} (q0 : #Z + Q ≤ 2 ^ 130) (A : OP (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell l.κ) β) (hQ : ∀ ω, (A.calls (l.I1.ans ω)).length ≤ Q)
/-- the log of A after the set-up calls Z -/
noncomputable def Lf.log (ω : l.I1.Ω) : l.Lg := l.I1.log ω A ((Z.image .inl).image (l.I1.ans ω))
include hZ q0 hQ
/-- The first step, for a permutation that is uniform among those equal to g on Z (calls of kinds other than 1..4) -/
theorem Lf.step0S : l.I1.PrG (fun ω => ∀ z ∈ Z, ω none z = g z) (fun ω => ¬ Lf.Know h (Lf.log Z A ω)) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (#Z + Q) := by
  have r0 := pow_nonneg (zero_le_one.trans BlakeCipher.rho1) 2
  have o : ∀ z ∈ Z, own l.κ z = (z, 0) := fun z m => own_plain _ (by have := hZ z m; omega)
  have w : ∀ ω, ∀ e ∈ (Z.image .inl).image (l.I1.ans ω), ¬ Wf l.κ e.1 := fun ω => forall_mem_image.mpr (forall_mem_image.mpr fun z m x => by
    replace x : Wf l.κ (own l.κ z).1 := x; rw [o z m] at x; have := hZ z m; have : 1 ≤ kind l.κ z ∧ kind l.κ z ≤ 3 := x.1; omega)
  refine le_of_eq_of_le (congrArg (l.I1.PrG · _) (funext fun ω => propext ?_)) (l.I1.given (Z.image .inl) (C := fun D => ∀ e ∈ D, e.2.1 0 = g e.1) (E := fun D ω => ¬ Lf.Know h (l.I1.log ω A D)) (by unfold BlakeCipher.NF.b1; positivity) fun ω => ?_)
  · simp only [forall_mem_image]
    refine forall₂_congr fun z m => ?_
    have := cell_own l.κ Lf.hK ω z
    show _ ↔ (pw l.κ Lf.hK).fw ω (.inl (own l.κ z).1) 0 = g (own l.κ z).1
    rw [o z m] at this ⊢; rw [this]
  have c : #((Z.image .inl).image (l.I1.ans ω)) ≤ #Z := card_image_le.trans card_image_le
  refine (l.I1.PrC_mono fun υ m c => by_contra fun n => c (Lf.know h fun f a e => (e.acc1 Lf.hK (Ideal.log_gr _ υ _ _ (l.I1.mem_con.mp m)) [] [] (Lf.loc h) rfl (by rintro _ ⟨⟩; exact ⟨fun z s j d => .start s j d, fun _ _ => rfl⟩)).imp fun _ k =>
    ⟨k, l.N.fmt.readout (ver := fun _ => up l.tree) (fun _ _ => id) n (up_safe (Lf.safe h)) k⟩)).trans ((l.I1.bound (by positivity) (by positivity) (step1 l.κ Lf.hK _ rfl (Bad := l.N.fmt.Bad (1 / 2 ^ 132) (fun _ => up l.tree) fun _ => Lf.Φ h) (ε := 1 / 2 ^ 132) (by norm_num)
      (fun B x => by convert l.N.fmt.bad_density (ε := 1 / 2 ^ 132) _ _ (by positivity) B x) fun _ _ ⟨_, _, _, c, _⟩ => (l.N.chain_w c).1) ?_ (by omega) A hQ).trans ?_)
  · rintro (⟨e, e', a, b, n, k, -⟩ | ⟨e, a, _, _, _, c, _⟩)
    · rw [show (sig l.κ).cls e.1 = .inr e.1 from if_neg (w ω e a), show (sig l.κ).cls e'.1 = .inr e'.1 from if_neg (w ω e' b)] at k
      obtain ⟨_, -, rfl⟩ := mem_image.mp a; obtain ⟨_, -, rfl⟩ := mem_image.mp b
      exact n (Prod.ext (Sum.inr.inj k) (congrArg ((twoIdeal l.κ Lf.hK _).fw ω) (Sum.inr.inj k)))
    · exact w ω e a (l.N.chain_w c).1
  · have : (#((Z.image .inl).image (l.I1.ans ω)) : ℝ) ≤ #Z := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ BlakeCipher.ρ ^ 2 * Q by positivity)
    have : (0 : ℝ) ≤ BlakeCipher.ρ ^ 2 * Q ∧ (0 : ℝ) ≤ BlakeCipher.ρ ^ 2 * #Z ∧ (0 : ℝ) ≤ BlakeCipher.ρ ^ 2 * #Z ^ 2 := ⟨by positivity, by positivity, by positivity⟩
    unfold BlakeCipher.NF.b1; nlinarith
theorem leaf_good_bound {c : Ce} (k : c.Ok l) : l.I1.PrG (fun ω => ∀ z ∈ Z, ω none z = g z) (fun ω => ¬ GoodProof h c (Lf.log Z A ω)) ≤ BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (#Z + Q) :=
  (l.I1.PrG_mono fun _ => mt (good0 k)).trans (Lf.step0S h Z hZ g q0 A hQ)
omit hZ q0 hQ
/-- on bytes: every record that the check accepts on logged calls has a decoded witness of the cell circuit -/
theorem Lf.Know.bytes {D} (n : Lf.Know h D) {R} (e : l.KP = R.P) {b} (r : (KeccakPrograms.ByteWires.check R b).Runs (KeccakPrograms.ByteWires.onL (prim l.κ (· ∈ D))) true) : ∃ w, Lf.Dec h D w ∧ l.Cell (itemB b) w :=
  have ⟨_, x⟩ := row_of e r; n _ _ x
/-- a call of KeccakPrograms.ByteWires.chain has its kind -/
theorem chain_kind (s u : List TowerField.K) (a : s.length = 4) (b : u.length = 16) {j k} (c : j < 2 ^ 32) (d : k < 256) :
    kind l.κ (fun i => (s ++ u ++ [BitVec.ofNat 64 (j + k <<< 32 + 0x9f <<< 56)]).getD i 0) = k := by
  show ((s ++ u ++ [_]).getD 20 0).toNat / _ % _ = _
  rw [List.getD_append_right _ _ _ _ (by simp [a, b]), List.length_append, a, b, List.getD_cons_zero, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
#print axioms leaf_good_bound
end SliceQuantum
end TowerProofs
