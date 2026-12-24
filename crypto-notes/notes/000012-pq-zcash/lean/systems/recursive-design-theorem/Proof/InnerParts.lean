import Proof.InnerInterfaces
import Proof.HistoryStepTheorem
import Proof.ServiceStepTheorem
/-! The inner parts, closed. -/
set_option linter.deprecated false
namespace ReadStatement
open InnerProofs List
variable {pk : W} {V : Validator} (n : Inned pk V)
theorem kd_val {a} (h : a < 512) : (kd a).1 = a := Nat.mod_eq_of_lt h
attribute [local irreducible] HistoryProof.tx ServiceProof.tx HistoryProof.rows ServiceProof.rows HistoryProof.lanes ServiceProof.lanes HistoryProof.T ServiceProof.T
include n
theorem insH {e : Node} (h : 256 ≤ e.kind.1) : V.ins e = HistoryProof.ins (toW pk) e.v := by rw [Validator.ins, n.2.1, lanesI, if_neg (by omega), if_neg (by omega)]; rfl
theorem insS {e : Node} (h : 192 ≤ e.kind.1 ∧ e.kind.1 < 256) : V.ins e = ServiceProof.ins (toW pk) e.v := by rw [Validator.ins, n.2.1, lanesI, if_neg (by omega), if_pos h.2]; rfl
theorem satH {fl} {e : Node} (h : 256 ≤ e.kind.1) : V.sat fl e ↔ ∀ r ∈ HistoryProof.rows (toW pk), r (asg e.y e.v (HistoryProof.ins (toW pk) e.v)) = 0 := by
  rw [Validator.sat, insH n h, (n.2.2 _ (by omega)).2.1, rowsI, if_neg (by omega)]; rfl
theorem satS {fl} {e : Node} (h : 192 ≤ e.kind.1 ∧ e.kind.1 < 256) : V.sat fl e ↔ ∀ r ∈ ServiceProof.rows (toW pk), r (asg e.y e.v (ServiceProof.ins (toW pk) e.v)) = 0 := by
  rw [Validator.sat, insS n h, (n.2.2 _ h.1).2.1, rowsI, if_pos h.2]; rfl
theorem fitsH : HistoryProof.Fits (toW pk) V := fun μ l z e => by
  have k : z.kind.1 = 256 + μ := e ▸ kd_val (by omega); have := n.2.2 z.kind (by omega)
  have v : lvI z.kind = HistoryProof.lv μ := by rw [lvI, if_neg (by omega), k, Nat.add_sub_cancel_left]
  exact ⟨v ▸ this.1, v ▸ this.2.2.2 z rfl, fun _ _ _ => satH n (by dsimp only; omega)⟩
theorem fitsS : ServiceProof.Fits (toW pk) V := fun μ l z e => by
  have k : z.kind.1 = 192 + μ := e ▸ kd_val (by omega); have := n.2.2 z.kind (by omega)
  have v : lvI z.kind = ServiceProof.lv μ := by rw [lvI, if_pos (by omega), k, Nat.add_sub_cancel_left]
  exact ⟨v ▸ this.1, v ▸ this.2.2.2 z rfl, fun _ _ _ => satS n (by dsimp only; omega)⟩
theorem inStep (k : KecEq) (w : World) : InStep V := ((HistoryProof.step (fitsH n) k w).or (ServiceProof.step (fitsS n) k w)).mono (fun _ _ _ _ ⟨i, y, z, l, a, g⟩ => by
  have a := a.1; simp only [n.1 _ _ _ _ l, accI, txI] at a; split at a; exacts [.inl ⟨i, y, z, a, g⟩, .inr ⟨i, y, z, a, g⟩]) (by norm_num) (by norm_num)
theorem inMet (k : KecEq) : InMet pk V := fun _ y v _ b h => h.elim (fun h => (satH n h.1).2 ((HistoryProof.sat_iff k y v).2 ⟨b, h.2⟩)) fun h => (satS n ⟨h.1, h.2.1⟩).2 ((ServiceProof.sat_iff k y v).2 ⟨b, h.2.2⟩)
theorem owed {C fl a σ L z} (l : a = 3 ∨ a = 4) (o : Owed V C fl [InnerProofs.item a σ] L) (h : On real C ((txI pk (a = 3)).acc · (InnerProofs.item a σ) = some z)) (d : ∃ d l, z.ds = d :: l ∧ ∃ u ∈ C, u.k = d) :
    ∃ v, (⟨InnerProofs.item a σ, z.kind, v⟩ : Node) ∈ L ∧ v.length = (V.code z.kind 0).k := by
  obtain ⟨d, r, e, u, m, rfl⟩ := d
  refine (if_neg (by simp [e])).mp (o _ (.head _) z ⟨fun g x => (n.1 _ _ _ _ ?_).trans (Eq.trans ?_ (h g x)), by rw [e]; rintro _ ⟨⟩; exact ⟨u, m, .head _⟩⟩) <;> obtain rfl | rfl := l
  exacts [(by decide : ¬ (3 : U) < 3), (by decide : ¬ (4 : U) < 3), rfl, rfl]
omit n in
theorem item_pt (a) (σ : ℕ → TowerField.K) {j} (l : j < 54) : (InnerProofs.item a σ).getD (43 + j) 0 = ⟨σ (193 + j)⟩ := congrArg UInt64.ofBitVec ((HistoryProof.sig_pt _ (by omega)).symm.trans (sig_item (by interval_cases j <;> rfl)))
theorem inEndH (r : RealEq) (k : KecEq) : InEndH pk V := fun o T cap find pv m p Ly w fl L c ⟨t, C, u, ow, s⟩ => by
  by_cases b : Bits (w ∘ m.c); swap
  · refine ⟨fun _ _ => 0, (b · |>.elim), fun _ _ i _ c x => mem_append_left _ ?_⟩
    obtain ⟨l, a, e⟩ := HistoryProof.ex_mem _ _ _ i c x; rw [e]; interval_cases l <;> first | exact .head _ | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _))
  obtain ⟨z, a, d, μ, l, e⟩ := HistoryProof.acc_of r (Bool.and_eq_true_iff.1 o).1 c t u b 3; obtain ⟨v, x, -⟩ := owed n (.inl rfl) ow a d
  have h : 256 ≤ z.kind.1 := by rw [e, kd_val (by omega)]; omega
  exact ⟨HistoryProof.T (v.getD · 0), fun _ => HistoryProof.holds_cg (fun _ => item_pt 3 _) ((HistoryProof.sat_iff k _ v).1 ((satH n h).1 (s _ x))).2, fun _ _ i j c y =>
    have ⟨_, a, e⟩ := HistoryProof.ex_mem _ _ _ i c y; mem_append_right _ (mem_flatMap.2 ⟨_, x, by rw [insH n h, e]; exact HistoryProof.ex_ins v j a⟩)⟩
theorem inEndS (r : RealEq) (k : KecEq) : InEndS pk V := fun o T cap find pv m p Ly w fl ad L c ⟨t, C, u, ow, s⟩ => by
  by_cases b : Bits (w ∘ m.c); swap; exact ⟨fun _ _ => 0, (b · |>.elim), fun _ _ h => absurd h (by decide : ¬ LedgerRules.ChainCircuits.ChildRows.tb 0 24 = true)⟩
  obtain ⟨z, a, d, μ, l, e⟩ := ServiceProof.acc_of r (Bool.and_eq_true_iff.1 o).2 c t u b 4; obtain ⟨v, x, q⟩ := owed n (.inr rfl) ow a d
  have h : 192 ≤ z.kind.1 ∧ z.kind.1 < 256 := by rw [e, kd_val (by omega)]; omega
  refine ⟨ServiceProof.T (v.getD · 0), fun _ => ServiceProof.holds_cg (fun _ => item_pt 4 _) ((ServiceProof.sat_iff k _ v).1 ((satS n h).1 (s _ x))).2, fun i j _ => ⟨fun c y => mem_flatMap.2 ⟨_, x, ?_⟩, fun _ _ c y =>
    have ⟨_, a, e⟩ := ServiceProof.ex_mem _ _ _ i c y; mem_flatMap.2 ⟨_, x, by rw [insS n h, e]; exact ServiceProof.ex_ins v j a⟩⟩⟩
  have ll : ∀ t, (link t).length = 4 := fun t => by simp [link, Msg.run, chunk]
  rw [(n.2.2 _ h.1).2.2.1, moreI, if_pos h, take_of_length_le (by rw [q, (fitsS n μ l z e).1]; simp only [length_flatMap, ll, map_const', sum_replicate, length_range]; exact (by decide : 4096 * 4 ≤ 64 * 30720))]
  exact mem_flatMap.2 ⟨i, mem_range.2 j, y⟩
omit n
theorem inLow : InLow pk := fun i => ⟨by unfold rowsI; split; exacts [ServiceProof.rows_low, HistoryProof.rows_low], by unfold lanesI; split; nofun; split; exacts [ServiceProof.lanes_low, HistoryProof.lanes_low], fun l q j => by
  unfold codeI code; split; exacts [code_low q j, ⟨.const _, .const _⟩]⟩
theorem inFew : InFew := fun i l => by
  unfold codeI code; split; swap
  · exact ⟨by simp [ReadStatement.nil], fun _ => (Set.encard_le_one_iff_subsingleton.2 fun _ a _ b => (length_eq_zero_iff.1 a.1).trans (length_eq_zero_iff.1 b.1).symm).trans (by norm_num)⟩
  have : ∀ L : InnerProofs.Lv, L.rs.route L.n ≠ [] := fun L => (congrArg pre (if_neg (lt_irrefl _))).trans_ne nofun
  unfold lvI; split
  · have h := ServiceProof.few (i.1 - 192) ‹_›; exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2, this _⟩, fun s => (few ((ServiceProof.lv_ok _).1 l ‹_›).1 h.2 s).trans (by norm_num)⟩
  · have h := HistoryProof.few (i.1 - 256) ‹_›; exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2, this _⟩, fun s => (few ((HistoryProof.lv_ok _).1 l ‹_›).1 h.2 s).trans (by norm_num)⟩
theorem shortListsI : ShortListsI pk := fun A i j v => by
  have : ∀ a σ, (InnerProofs.item a σ).length ≤ 2 ^ 19 := fun a σ => by rw [InnerProofs.item, length_append, length_map, length_range]; exact (by decide : 16 + 414720 ≤ 2 ^ 19)
  refine ⟨?_, ?_, by unfold lanesI; split; exact Nat.zero_le _; split; exacts [ServiceProof.lens.1, HistoryProof.lens.1], by unfold rowsI; split; exacts [ServiceProof.lens.2, HistoryProof.lens.2]⟩ <;> unfold kidsI <;> dsimp only <;> split_ifs <;> simp only [flatten_singleton, this, length_singleton, le_refl, length_nil, flatten_nil, Nat.zero_le]
#print axioms inStep
#print axioms inEndH
#print axioms inEndS
#print axioms inMet
#print axioms inLow
#print axioms inFew
#print axioms shortListsI
end ReadStatement
