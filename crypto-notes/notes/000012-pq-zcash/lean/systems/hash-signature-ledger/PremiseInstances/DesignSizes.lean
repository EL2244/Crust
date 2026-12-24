import Ledger.Statements
/-! The premises at the constants of the page: with a hash of 256 bits on a short chain, and with an injective
function on a chain of any length. -/
namespace PrunedLedger.CheckInstances
open PrunedLedger PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
def PD : Params := ⟨4, 2100000000000000, 4095, 4096, 512, 65536, 4096, 29, 32⟩
theorem PD_ok : PD.Ok := by constructor <;> decide
def H2 : Hash Nat := fun t a => (H t a * 2 ^ 170 + H t (1 :: a) * 2 ^ 85 + H t (2 :: a)) % 2 ^ 256
def A2 := keys H2 S 1001
def B2 := keys H2 S 1002
def ad (K : Keys Nat) (k : Nat) : Nat := (K.full H2 k ⟨0, 0, 0, 0⟩).pk H2
/-- a deposit of the largest value into five notes, over two groups -/
def qa : Req Nat := ⟨[], [(ad A2 0, PD.M - 9), (ad A2 1, 1), (ad A2 0, 2), (ad A2 0, 0), (ad A2 3, 3)], ad A2 2, 3, 3, -PD.M, 77, [4], 9, [9]⟩
def Ra := (plan PD H2 A2 qa 1 id [9]).run
def ca : WChain := [[pform PD H2 S A2 (sigKey H2 1001) qa 1 [9] [] 0 1], []]
/-- a payment from two of them, with change, a fee and a withdrawal -/
def qb : Req Nat := ⟨[(0, outOf Ra (PD.M - 9)), (3, outOf Ra 3)], [(ad B2 0, PD.M - 100)], ad A2 4, 90, 5, 4, 0, [], 9, [9]⟩
def Rb := (plan PD H2 A2 qb 2 id [9]).run
def cb : WChain := ca ++ [[pform PD H2 S A2 (sigKey H2 1001) qb 2 [9] ca.pub 2 5]]
def owned : List Own := qb.ins.map fun x => (A2.full H2 x.1 x.2, A2.avk, A2.β x.1)
/-- The premises of Theorems 1 to 5 hold together, and the list of all calls is clean. -/
theorem design_sizes : PD.Ok ∧ (∀ t a, H2 t a < 2 ^ 256) ∧ Honest PD H2 S cb [Ra, Rb] owned ∧
    (Wd PD H2 ca ∧ qb.Ok PD H2 A2 ∧ Due PD H2 A2 qb (plan PD H2 A2 qb 2 id [9]) ca.pub 2 5) ∧ pool cb.pub = PD.M - 10 ∧
    Clean H2 (calls PD H2 cb ++ [Ra, Rb].flatMap (·.calls PD H2) ++ owned.flatMap (·.calls H2 (epochs PD cb)) ++
      planCalls PD H2 A2 qb 2 [9] (psig PD H2 S A2 (sigKey H2 1001) qb 2 [9]) ca.pub 2 5) :=
  ⟨PD_ok, fun _ _ => Nat.mod_lt _ (by decide), by unfold Honest Full.Of; decide +kernel, by kernel_run⟩

section
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}
theorem wd_wait {ch : WChain} (W : Wd P H ch) : ∀ k, ch.length + k < 2 ^ P.d' → Wd P H (ch ++ List.replicate k [])
  | 0, _ => by simpa using W
  | k + 1, h => by
    rw [List.replicate_succ', ← List.append_assoc]; exact (wd_wait W k (by omega)).empty (by simp; omega)
/-- the witnesses of S in a form that Prove builds carry the message of the plan's run -/
theorem pform_signed {K : Keys Nat} {r q z memo ch ℓ fee} {runs} (m : (plan P H K q z id memo).run ∈ runs) :
    NoForgery H S runs K.avk (pform P H S K r q z memo ch ℓ fee) := fun j hj _ _ => by
  have hj : j < q.c P := by rwa [pform, build_c] at hj
  exact ⟨_, m, rfl, by simp [pform, build, WForm.s, plan, List.getD, hj, Run.msg]⟩
/-- a sweep of an accepted note within the age cap is due at the tip -/
theorem sweep_due (hP : P.Ok) {K : Keys Nat} {k N pk z} {ch : WChain} (ok : (sweep P k N pk ch.length).Ok P H K) (a : Accept P H K ch.pub k N)
    (i : (build P H (plan P H K (sweep P k N pk ch.length) z id []) 0 ch.pub 0).ins = [K.full H k N])
    (age : ep P ch.length ≤ born ch.pub ((N.tri H).cm H) / P.E + P.K) :
    Due P H K (sweep P k N pk ch.length) (plan P H K (sweep P k N pk ch.length) z id []) ch.pub ch.length 0 := by
  refine ⟨by simp, ?_, le_rfl, le_rfl, fun y hy => ?_, .inl rfl, fun c hc => ?_⟩
  · have := heights hP ch.length; have := hP.L; rw [pub_len]; omega
  · obtain rfl := List.mem_singleton.1 hy
    exact ⟨a.2, by rw [List.take_of_length_le (by simp)]; exact a.2.1⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have s : (pcell P H K (sweep P k N pk ch.length) z id j).ins.Sublist [K.full H k N] := by
      rw [← i, WForm.ins, build_c]
      have := sub_flat (fun j => ((build P H (plan P H K (sweep P k N pk ch.length) z id []) 0 ch.pub 0).v j).ins) (List.singleton_sublist.2 hj)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, build_v (List.mem_range.1 hj)] at this
      exact this
    have e : (K.full H k N).cm H = (N.tri H).cm H := by
      rw [Full.cm, Full.tri, full_note ok (y := (k, N)) (by simp [sweep])]
    rcases List.sublist_singleton.1 s with s | s <;> rw [s] <;> simp
    rw [e]; omega
variable (P H S) in
/-- The premises of Theorems 1 to 5 for a note N of the account K that X makes in block 0 and Y spends in block k + 1:
the chain is witnessed and honest, with the runs that signed X and Y, and Y is the form of a request that is due. -/
def OldNote (k : Nat) : Prop := ∃ (K : Keys Nat) (r : Nat) (X Y : WForm) (N : Full Nat) (R : Run Nat) (q : Req Nat),
  let ch : WChain := [[X]] ++ List.replicate k []
  K.avk = S.pub r ∧ Honest P H S (ch ++ [[Y]]) [R, (plan P H K q 1 id []).run] [(N, K.avk, K.β 0)] ∧
  (Wd P H ch ∧ q.Ok P H K ∧ Due P H K q (plan P H K q 1 id []) ch.pub (k + 1) 0 ∧ Y = pform P H S K r q 1 [] ch.pub (k + 1) 0) ∧
  N.tri H = X.change ∧ N.v = P.M ∧ Y.ins = [N] ∧ Y.e = ep P (k + 1) ∧ ∀ s ∈ Y.spends, s.2.birth P = 0
/-- For any parameters and any injective H with nonzero values (so every list is clean): a note that is made in
block 0 is spent in block k + 1, at any age up to the cap. Its path opens birth 0, so V8 has a read for each epoch below e. -/
theorem old_note (hP : P.Ok) (hH : Inj H) (hS : S.Correct) (n : 1 ≤ P.nmax) (k : Nat) (room : k + 2 < 2 ^ P.d')
    (age : ep P (k + 1) ≤ P.K) : OldNote P H S k := by
  let K := keys H S 0; let pk := (K.full H 0 ⟨0, 0, 0, 0⟩).pk H
  let q : Req Nat := ⟨[], [(pk, 0)], pk, P.M, 0, -P.M, 1, [], 0, []⟩
  have ok : q.Ok P H K := by simp [Req.Ok, q, Req.n, n]
  have two : 1 < 2 ^ P.d' := by omega
  have a := spend_alone hP hH hS (K := K) (r := sigKey H 0) rfl q 0 [] [] 0 0
    ⟨⟨⟨by simp [WChain.pub], nofun, nofun, .nil⟩, nofun⟩, .nil⟩ two ok
    ⟨le_rfl, by have := hP.L; simp [WChain.pub]; omega, by simp [ep], le_rfl, nofun, .inr nofun, fun c m => by
      have : c.ins = [] := List.eq_nil_iff_forall_not_mem.2 fun N u => by obtain ⟨_, y, -⟩ := cell_ins hP m u; cases y
      simp [this]⟩
  obtain ⟨X, hX⟩ : ∃ X, X = pform P H S K (sigKey H 0) q 0 [] (WChain.pub []) 0 0 := ⟨_, rfl⟩
  have i0 : X.ins = [] := hX ▸ List.perm_nil.1 (build_ins hP)
  have c1 : q.c P = 1 := by have := hP.C; simp [Req.c, Req.n, q, this]
  let N : Note Nat := ⟨pk, P.M, X.eff.a (X.eff.c - 1), coin H K q 0 7 2⟩
  have ch : X.change = N.tri H := by
    simp [WForm.change, WForm.last, WForm.v, N, hX, pform, build, plan, Eff.c, c1, pcell, Note.tri, q]
  have W := wd_wait (hX ▸ a.2.2 : Wd P H ([] ++ [[X]])) k (by simp; omega)
  simp only [List.nil_append] at W
  have f : forms ([[X]] ++ List.replicate k []) = [(0, X)] := by
    clear * -
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', ← List.append_assoc, forms_concat, ih]; rfl
  have t : (K.full H 0 N).tri H = N.tri H := rfl
  have acc : Accept P H K (WChain.pub ([[X]] ++ List.replicate k [])) 0 N :=
    ⟨rfl, (W.credited_iff hP hH).2 ⟨by rw [made, f, t, ← ch]; simp [WForm.makes], by rw [spent, f]; simp [i0]⟩⟩
  have len : ([[X]] ++ List.replicate k ([] : List WForm)).length = k + 1 := by simp
  have old : ep P ([[X]] ++ List.replicate k ([] : List WForm)).length ≤ born (WChain.pub ([[X]] ++ List.replicate k [])) ((N.tri H).cm H) / P.E + P.K := by
    rw [len]; exact age.trans (Nat.le_add_left ..)
  obtain ⟨ok', b, i⟩ := sweep_accepted hP hH hS (K := K) (r := sigKey H 0) rfl 0 N pk 1 _ W (by omega) acc old
  have due := sweep_due (z := 1) hP ok' acc (List.perm_singleton.1 (build_ins hP)) old
  refine ⟨K, sigKey H 0, X, _, _, (plan P H K q 0 id []).run, _, rfl, ⟨b.2.2, fun x m => ?_, fun R m => ?_, fun o m => ?_⟩, ⟨W, ok', len ▸ due, by rw [← len]⟩,
    t.trans ch.symm, rfl, i, by simp [pform, build, WChain.pub], fun s m => ?_⟩
  · rw [forms_concat, f] at m; simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl
    · exact hX ▸ a.2.1.2.2.2.2.2
    · exact b.2.1.2.2.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact plan_device hP ok
    · exact plan_device hP ok'
  · obtain rfl := List.mem_singleton.1 m
    refine ⟨rfl, fun x m => ?_⟩
    rw [forms_concat, f] at m; simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at m
    rcases m with rfl | rfl
    · exact hX ▸ pform_signed (.head _)
    · exact pform_signed (.tail _ (.head _))
  obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 m
  obtain ⟨⟨-, Z, u, -⟩, -⟩ := (birth_order hP hH _ _ _ _ W.1 (by simp [pform, build, WChain.pub]) rfl
    (b.2.1.2.2.2.2.1 j (List.mem_range.1 hj))).2 s m
  rw [f, List.mem_singleton] at u
  simp [Evid.birth, (Prod.mk.inj u).1]
end
/-- at the constants of the page, for a note 4,096 epochs old -/
theorem old_note_design : ep PD (4096 * 4096 + 512 + 1) = 4096 ∧ ∃ H, Inj H ∧ OldNote PD H S (4096 * 4096 + 512) :=
  have ⟨H, i, _⟩ := transfer (H := H) (D := []) ⟨nofun, nofun⟩
  ⟨by decide, H, i, old_note PD_ok i S_ok (by decide) _ (by decide) (by decide)⟩
end PrunedLedger.CheckInstances
