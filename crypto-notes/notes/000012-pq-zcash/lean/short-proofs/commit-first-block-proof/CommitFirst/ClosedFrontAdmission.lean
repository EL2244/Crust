import CommitFirst.AdmissionSeal
import CommitFirst.SymbolicFront
import CommitFirst.CertifiedShapeInstance
/-! Soundness closed at oracle level: the front on the dump, the t3 back half behind it, the admission test: the extractor's array gives a witness of the file. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace CommitFirst
open TowerField CompiledCircuits LayoutChecks SampledLists SampledLists.Pt SampledLists.BuiltInstances
open ByteVerifier (Sh clog)
/-- the shape text (26 numbers, net, branch, chain id, lane, rank) on the dump B -/
@[reducible] def shL (l : List ℕ) (B : DB) : Sh := ⟨l[0]!, l[1]!, l[2]! / 32, l[2]! % 32, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, l[15]!, l[16]!, l[17]!, l[18]! / 32, l[18]! % 32,
  l[19]!, l[20]!, l[21]!, l[22]!, l[23]!, l[26]!, l[27]!, l[28]!, l[29]!, l[30]!, B.d.NI, B.d.RD⟩
/-- bit id ↦ (cell, place) -/
def lk0 (B : DB) (j : ℕ) : ℕ × ℕ := (B.BT.find? (·[3]! = j)).elim (0, 0) fun q => (q[4]!, q[5]!)
lemma zip_lt : ∀ s : List ℕ, (∀ p ∈ s.zip s.tail, p.1 < p.2) → s.IsChain (· < ·)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: s, h => .cons_cons (h (a, b) (by simp)) (zip_lt (b :: s) fun p m => h p (List.mem_cons_of_mem _ m))
theorem lk0_ok {B Cn r0} (h : wfF B Cn r0 = true) : lkOk B (lk0 B) = true := by
  simp only [wfF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have n : (B.BT.map (·[3]!)).Nodup := (List.mergeSort_perm _ _).nodup_iff.1 ((zip_lt _ h.1.1.1.2).pairwise.imp ne_of_lt)
  refine List.all_eq_true.2 fun q m => decide_eq_true ?_
  unfold lk0
  cases e : B.BT.find? (·[3]! = q[3]!) with
  | none => simpa using List.find?_eq_none.1 e q m
  | some y => rw [List.inj_on_of_nodup_map n (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e)]; rfl
lemma le_clog (a : ℕ) : a ≤ 2 ^ clog a := by
  unfold clog; split
  · simpa
  · have := Nat.lt_log2_self (n := a - 1); omega
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra (ZMod 2) F] [Algebra (ZMod 2) E] [Algebra F E] [IsScalarTower (ZMod 2) F E]
  {l : List ℕ} {b : ByteArray} (V : Env F E (Fin 128) (shL l (parseF b))) (a : Ax E (parseF b).d.NI (shL l (parseF b)).CBn) (lk : ℕ → ℕ × ℕ)
/-- cells, one and bits of an array of symbols -/
noncomputable def cells (om : Pl (Fin (parseF b).d.RD) (2 ^ l[8]!) l[0]! → E) : ℕ → K := vOf (cnOf l) lk (celOf fun p u => V.L1.B.e.repr (om p) u)
noncomputable def t3 := V.t3 (fun x => (a.fr b (cnOf l) lk x).run) (·.ok) (·.v) (Ws a.nC)
/-- The protocol; statement = the four public words -/
noncomputable def fc (Wit : (ℕ → K) → (ℕ → K) → Prop) : Pt Prop :=
  (t3 V a lk).tree (shL l (parseF b)).eps fun x g ac got => g → ac → got fun om => Wit x (cells V lk om)
variable {lk} {r0 : ℕ} (H : (shL l (parseF b)).Cert) (w : wfF (parseF b) (cnOf l) r0 = true) (g : gwF b (parseF b).d = true) (hl : lkOk (parseF b) lk = true)
  {Wit : (ℕ → K) → (ℕ → K) → Prop} (hW : ∀ x v, RelF b (parseF b) (cnOf l) v x → Wit x v)
include H
section
include w g hl hW
omit H in
lemma fc_front (x om) : Holds (fun o => ¬ Wit x (cells V lk om) → o.ok → o.v ≠ V.L1.tv (Ws a.nC o) om) (a.fr b (cnOf l) lk x).run := by
  have e : cnOf l = 2 * (2 ^ l[8]! * l[0]!) := Nat.mul_assoc ..
  unfold cells
  rw [e] at w hW ⊢
  exact (front_sym a (e ▸ le_clog _) w g hl x _).1.mono fun o k n => k fun r => n (hW _ _ r)
theorem fc_holds : Holds id (fc V a lk Wit) := V.sound H (fun x om => Wit x (cells V lk om)) (fc_front V a w g hl hW)
/-- **named first**: off two sets of pins that read columns only, the tables, the pins and y^E fix one array before the first row coin, for every statement -/
theorem fc_named : let P := t3 V a lk; let ε := (shL l (parseF b)).eps
    ∃ (bad : _ → _ → Prop) (badE : _ → _ → Prop), (∀ tb, UniformProbability.Pr (bad tb) ≤ ε.e0) ∧ (∀ m, UniformProbability.Pr (badE m) ≤ ε.eE) ∧ ∀ tb ω mE ωE yE, P.P1.ok ω → P.PE.ok ωE →
      ¬ bad tb ω → ¬ badE mE ωE → ∃ om, ∀ x, Holds id (P.mid ε (fun g ac got => g → ac → got fun u => u = om ∧ Wit x (cells V lk u)) x tb ω mE ωE yE) := by
  obtain ⟨t, εp, εg, La, kl, La2, k2, O1, O2, e0, ez⟩ := V.oks H (front := fun x => (a.fr b (cnOf l) lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws a.nC)
  exact T3.named O2 O1 (by rw [V.hK]; exact A_gen V.hF V.hK V.h1.1) e0 ez (fun x om => Wit x (cells V lk om)) (fc_front V a w g hl hW)
theorem fc_sr (N : Type) {t v} (hv : SRVal id [grindL N True (gbits (125 + l[9]!)) (fc V a lk Wit)] t v) : v ≤ t * (1 / 2 ^ (125 + l[9]!)) :=
  sr_sound (by positivity) hv fun _ ht => List.mem_singleton.1 ht ▸ ⟨(fc_holds V a H w g hl hW).grindL N trivial _, lab_grind N _ _ _⟩
end
/-- **Soundness, closed**: admitted dump, certified shape; round by round, an accepted run's extracted array gives the table tabOf, a witness of file c showing (1, x, id, rank, 0) -/
theorem fc_seal {O cid c i rk h} (A : admitF O cid l b c i rk h = true) :
    Holds id (fc V a (lk0 (parseF b)) fun x v => RelF b (parseF b) (cnOf l) v x ∧ Seal c i rk (Leaf.d4 x 0) (tabOf b (cnOf l) h v)) :=
  have f := (admitF_ok A).2; have k := (fitF_ok (v := 0) (x := 0) f).1.2
  fc_holds V a H k.2 k.1 (lk0_ok k.2) fun _ _ r => ⟨r, (fitF_ok f).2 r⟩
omit H in
/-- the front's rounds grind the checker's bits -/
theorem fc_bits : ∀ gg ∈ [7, 11], ∀ d ∈ [10, 4, 2], gbits (125 + gg) ((d : ℕ) / 2 ^ 128) = clog d + (gg - 3) := by decide +kernel
end CommitFirst
#print axioms CommitFirst.fc_seal
#print axioms CommitFirst.fc_sr
#print axioms CommitFirst.fc_named
