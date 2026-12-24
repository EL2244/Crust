import CheatingProver.Linking
/-! Lemma 3 and Theorem 1. -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section
variable {X Y Crs St Wit In Out : Type} [Fintype X] [Fintype Y] [Nonempty Y]
section one
variable (v : Pubs X Y In Out) (N : ℕ) (sm re : Maker X Y In)

def fin (mk : Maker X Y In) (i : ℕ) (G : X → Y) (K : Finset X) : ℝ≥0∞ := Pr ((final v mk i (res G K)).bind v.cout) G true
theorem acc_eq (mk j i) : acc v N mk j i = Ex (U (X → Y)) fun G => Ex (cont v N mk 0 ∅ G j) (fin v (mk j) i G) := by
  simp only [acc, Pr, body, val_bind, val_learn0]
  exact Ex_congr fun G => Ex_congr fun K => by simp only [fin, Pr, val_bind]
def tst (mk : Maker X Y In) (m j i : ℕ) : ℝ≥0∞ := Ex (U (X → Y)) fun O =>
  Ex ((learn v N (fun _ => sm) 0 (fun _ => none) (if j < m then 0 else m)).val O) fun k =>
    Ex (mk O) fun r => Pr (finish v N sm re m j i k r.1) r.2 true
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem join_pw (K S : Finset X) (O F : X → Y) : join (res (pw K O F) S) (res O K) = res (pw K O F) (K ∪ S) := by
  funext x; by_cases a : x ∈ S <;> by_cases b : x ∈ K <;> simp [join, res, pw, a, b]

/-- The distinguisher for session m plays the cheater whose session m uses the challenger's maker. -/
theorem tst_eq (mk : ℕ → Maker X Y In) (m j i : ℕ) (lo : ∀ t, t < m → mk t = sm) (hi : ∀ t, m < t → mk t = re) :
    tst v N sm re (mk m) m j i = acc v N mk j i := by
  rcases lt_trichotomy j m with h | rfl | h
  · have : acc v N mk j i = acc v N (fun _ => sm) j i := by
      rw [acc_eq, acc_eq, lo j h]
      exact Ex_congr fun G => by rw [cont_congr v N (mk' := fun _ => sm) 0 ∅ G j fun t ht => lo _ (by omega)]
    rw [this]; simp [tst, finish, h, acc, Pr, priv]
  · have := swap (loc_cont v N (fun _ => sm) 0 ∅ j) fun K G H => Ex (mk j H) fun r => Ex ((v.pubs r.1 i).pts r.2) fun D =>
      Ex ((v.rer r.1).val (pw D r.2 G)) fun o' => Pr (v.cout o') G true
    rw [acc_eq]
    refine Eq.trans ?_ (this.symm.trans (Ex_congr fun G => ?_))
    · simp only [tst, finish, lt_irrefl, if_false, if_true, val_learn0, Pr, priv, val_bind, val_trace, val_samp, val_ret,
        val_patch, atop_res, pts_run]
      refine Ex_congr fun O => Ex_congr fun K => ?_
      rw [Ex_comm (U (X → Y))]; exact Ex_congr fun r => Ex_comm _ _ _
    · rw [cont_congr v N (mk' := fun _ => sm) 0 ∅ G j fun t ht => lo _ (by omega)]
      exact Ex_congr fun K => by simp [fin, final, Pr, val_patch]
  · obtain ⟨n, rfl⟩ : ∃ n, j = m + (1 + n) := ⟨j - m - 1, by omega⟩
    have := swap (loc_cont v N (fun _ => sm) 0 ∅ m) fun K G H => Ex (mk m H) fun r => Ex ((v.pubs r.1 (N - 1)).pts r.2) fun S =>
      Ex (cont v N (fun _ => re) (m + 1) (K ∪ S) G n) (fin v re i G)
    rw [acc_eq]
    refine Eq.trans ?_ (this.symm.trans (Ex_congr fun G => ?_))
    · have e : m + (1 + n) - m - 1 = n := by omega
      simp only [tst, finish, if_neg h.not_gt, if_neg h.ne', val_learn0, Pr, priv, val_bind, val_trace, val_samp, val_ret,
        atop_res, pts_run, val_lookup, dom_res, Finset.toList_toFinset, join_pw, val_learn, e]
      refine Ex_congr fun O => Ex_congr fun K => ?_
      rw [Ex_comm (U (X → Y))]
      refine Ex_congr fun r => (Ex_comm _ _ _).trans (Ex_congr fun F => Ex_congr fun S => Ex_congr fun K' => ?_)
      simp only [fin, Pr, val_bind]
    · rw [cont_add, cont_congr v N (mk := mk) (mk' := fun _ => sm) 0 ∅ G m fun t ht => lo _ (by omega), hi _ h]
      refine Ex_congr fun K => ?_
      rw [cont_add]
      simp only [cont, step, Ex_bind, Ex_map, Ex_pure, Nat.zero_add, Nat.add_zero]
      exact Ex_congr fun F => Ex_congr fun r => Ex_congr fun S => by
        rw [cont_congr v N (mk := mk) (mk' := fun _ => re) (m + 1) _ G n fun t _ => hi _ (by omega)]
end one

variable (s : Scheme X Y Crs St Wit In Out) (M N : ℕ) [NeZero M] [NeZero N] {qP T : ℕ}

/-- Sessions before m are simulated. -/
def Scheme.hyb (m : ℕ) (c : Crs) (x : St) (w : Wit) (t : ℕ) : Maker X Y In :=
  if t < m then simulated (s.sim c x) else real (s.prove c x w)
/-- The probability that hybrid m is accepted. Hybrid 0 is the cheater of Section C. -/
def Scheme.hybAcc (m : ℕ) : ℝ≥0∞ :=
  s.mean fun c x w G => Pr ((cheat (s.pubs c x) N M (s.hyb m c x w)).bind (s.pubs c x).cout) G true
theorem hybAcc_eq (m) : s.hybAcc M N m =
    Ex s.setup fun c => Ex s.inst fun z => avg M N (acc (s.pubs c z.1) N (s.hyb m c z.1 z.2)) := by
  refine Ex_congr fun c => Ex_congr fun z => ?_
  simp only [cheat, Alg.bind, Pr, val_samp, avg, acc]
  rw [Ex_comm]; exact Ex_congr fun j => Ex_comm _ _ _
theorem link_eq (β) : s.link (s.linker M N) β =
    Ex s.setup fun c => Ex s.inst fun z => avg M N (lnk (s.pubs c z.1) N (s.prove c z.1 z.2) β) := by
  refine Ex_congr fun c => ?_
  simp only [Scheme.linker, Pr, val_bind, val_samp, val_learn0, val_trace, val_patch, val_ret, dom_res, atop_res]
  rw [Ex_comm]; refine Ex_congr fun z => ?_
  rw [Ex_comm]; refine Ex_congr fun j => ?_
  rw [Ex_comm]; refine Ex_congr fun i => ?_
  simp only [lnk, stage, hist, pts_run, chal, Pr, val_bind]
theorem zk_eq (m β) : s.zk (s.tester M N m) β = s.hybAcc M N (if β then m + 1 else m) := by
  rw [hybAcc_eq]
  refine Ex_congr fun c => Ex_congr fun z => ?_
  simp only [Scheme.tester, val_bind, val_samp, val_ret]
  rw [Ex_comm]; refine Ex_congr fun j => ?_
  rw [Ex_comm]; refine Ex_congr fun i => ?_
  rw [← tst_eq _ N (simulated (s.sim c z.1)) (real (s.prove c z.1 z.2)) _ m j i
    (fun t ht => by cases β <;> simp [Scheme.hyb, ht, ht.le]) (fun t ht => by cases β <;> simp [Scheme.hyb] <;> omega)]
  cases β <;> simp [Scheme.hyb, tst]

/-- Lemma 3, with the advantage of the one adversary that the proof builds. -/
theorem acceptance (b : s.Bounds qP T) (hN : 2 ≤ N) (εUL : ℝ≥0∞)
    (ul : s.link (s.linker M N) true ≤ s.link (s.linker M N) false + εUL) :
    1 ≤ s.hybAcc M N 0 + (2 * s.gamma + εUL + (qP + T) / M + qP / N) := by
  have t : 1 ≤ s.link (s.linker M N) true + 2 * s.gamma + (qP + T) / M := by
    rw [link_eq, Scheme.gamma, Scheme.mean, ← Ex_mul, ← Ex_add, ← Ex_const s.setup ((qP + T : ℝ≥0∞) / M), ← Ex_add]
    refine le_Ex fun c => ?_
    rw [← Ex_mul, ← Ex_add, ← Ex_const s.inst ((qP + T : ℝ≥0∞) / M), ← Ex_add]
    exact le_Ex fun z => avg_true _ N _ M (b.prove c _ _) (b.pub c _) hN
  have f : s.link (s.linker M N) false ≤ s.hybAcc M N 0 + qP / N := by
    rw [link_eq, hybAcc_eq, ← Ex_const s.setup ((qP : ℝ≥0∞) / N), ← Ex_add]
    refine Ex_mono fun c => ?_
    rw [← Ex_const s.inst ((qP : ℝ≥0∞) / N), ← Ex_add]
    exact Ex_mono fun z => avg_false _ N _ M (b.prove c _ _)
  refine t.trans ((add_le_add (add_le_add (ul.trans (add_le_add f le_rfl)) le_rfl) le_rfl).trans (le_of_eq ?_))
  ring

/-- Theorem 1, with the advantages of the adversaries that the proof builds. -/
theorem no_witness_of_reductions (b : s.Bounds qP T) (hN : 2 ≤ N) (εUL εZK : ℝ≥0∞)
    (ul : s.link (s.linker M N) true ≤ s.link (s.linker M N) false + εUL)
    (zk : ∀ m, m < M → s.zk (s.tester M N m) false ≤ s.zk (s.tester M N m) true + εZK) :
    1 ≤ s.accept (s.cheatS M N) + (2 * s.gamma + εUL + (qP + T) / M + qP / N) + M * εZK := by
  have h : ∀ m, m ≤ M → s.hybAcc M N 0 ≤ s.hybAcc M N m + m * εZK := fun m hm => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := zk m hm
      rw [zk_eq, zk_eq] at this
      refine (ih (by omega)).trans ((add_le_add this le_rfl).trans (le_of_eq ?_))
      push_cast; simp only [if_true]; ring
  have e : s.hybAcc M N M = s.accept (s.cheatS M N) := by
    refine Ex_congr fun c => Ex_congr fun z => Ex_congr fun G => ?_
    simp only [Scheme.cheatS, cheat, body, Pr, val_bind, val_samp, val_learn0]
    refine Ex_congr fun j => Ex_congr fun i => ?_
    rw [cont_congr _ N (mk' := fun _ => simulated (s.sim c z.1)) 0 ∅ G j fun t ht => if_pos (by omega),
      show s.hyb M c z.1 z.2 j = simulated (s.sim c z.1) from if_pos j.2]
  refine (acceptance s M N b hN εUL ul).trans ((add_le_add ((h M le_rfl).trans_eq (by rw [e])) le_rfl).trans (le_of_eq ?_))
  ring

/-- Theorem 1, with errors against all adversaries that make q* queries. -/
theorem no_witness (b : s.Bounds qP T) (hN : 2 ≤ N) (εUL εZK : ℝ≥0∞)
    (ul : s.Unlinkable ((M * (N - 1) + 1) * T + 2 * qP) εUL)
    (zk : s.ZeroKnowledge ((M * (N - 1) + 1) * T + 2 * qP) εZK) :
    (∀ c x, (s.cheatS M N c x).Asks (M * ((N - 1) * T))) ∧
    1 ≤ s.accept (s.cheatS M N) + (2 * s.gamma + εUL + (qP + T) / M + qP / N) + M * εZK := by
  refine ⟨asks_cheatS b hN, no_witness_of_reductions s M N b hN εUL εZK (ul _ (asks_linker b)).2 fun m hm => (zk _ ?_).1⟩
  obtain ⟨p, r, h, a⟩ := asks_tester (M := M) (N := N) b hm
  exact ⟨p, r, h.trans (by rw [add_mul, mul_assoc]; omega), a⟩

/-- Acceptance of at least 3/8 at the sizes and errors of the first row of the table in Section I: qP = T = 2^22, M = 2^26, N = 2^25, γ ≤ 1/16, and errors 1/8 and 2^-29 at 2^73 queries. -/
theorem first_row (b : s.Bounds (2 ^ 22) (2 ^ 22)) (g : s.gamma ≤ 1 / 16) (ul : s.Unlinkable (2 ^ 73) (1 / 8))
    (zk : s.ZeroKnowledge (2 ^ 73) (1 / 2 ^ 29)) : 3 / 8 ≤ s.accept (s.cheatS (2 ^ 26) (2 ^ 25)) := by
  have q : (2 ^ 26 * (2 ^ 25 - 1) + 1) * 2 ^ 22 + 2 * 2 ^ 22 ≤ 2 ^ 73 := by norm_num
  have := (no_witness s (2 ^ 26) (2 ^ 25) b (by norm_num) (1 / 8) (1 / 2 ^ 29)
    (fun A ⟨p, r, h, a⟩ => ul A ⟨p, r, h.trans q, a⟩) fun D ⟨p, r, h, a⟩ => zk D ⟨p, r, h.trans q, a⟩).2
  rw [add_assoc] at this
  refine le_trans ?_ (tsub_le_iff_right.2 (this.trans (add_le_add le_rfl (b := _) (d := 5 / 8) ?_)))
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_sub_of_le ?_ (by finiteness)]
    · norm_num
    · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
  · refine (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_right g 2) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    push_cast
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
end
end RerandBarriers
#print axioms RerandBarriers.resample
#print axioms RerandBarriers.acceptance
#print axioms RerandBarriers.no_witness_of_reductions
#print axioms RerandBarriers.no_witness
#print axioms RerandBarriers.first_row
