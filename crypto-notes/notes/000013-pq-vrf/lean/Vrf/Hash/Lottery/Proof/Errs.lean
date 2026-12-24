import Common.Tools.OracleTable
import Vrf.Hash.Lottery.Proof.Bias
/-! # False tickets need a collision among the points of a seed -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias Function
open scoped ENNReal
variable {X α β : Type}
/-- The entries that a program reads. -/
def entries : Program X Node α → Program X Node (List (X × Node))
  | .ret _ => .ret []
  | .draw p k => .draw p fun b => entries (k b)
  | .ask x k => .ask x fun y => ((x, y) :: ·) <$> entries (k y)
theorem calls_entries {p : Program X Node α} {n} (h : Law.Plain (fun _ => true) p n) : Law.Plain (fun _ => true) (entries p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw => cases h
  | ask x k ih => exact ⟨rfl, h.2.1, fun y => Terms.plain_map (ih y (h.2.2 y)) _⟩
theorem fixed_entries {H : X → Node} {p : Program X Node α} {r} (h : run H p = some r) :
    fixed H (entries p) = .pure (r.2.map fun x => (x, H x)) := by
  induction p generalizing r with
  | ret => cases h; rfl
  | draw => cases h
  | ask x k ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    show fixed H (_ <$> _) = _
    rw [fixed_map, ih _ hu, PMF.pure_map]; rfl
theorem table_entries (p : Program X Node α) (T) : ∀ r ∈ (lawWith (ro fun _ => unif Node) (entries p) T).support,
    (∀ z ∈ r.1, r.2 z.1 = some z.2) ∧ ∀ x y, T x = some y → r.2 x = some y := by
  induction p generalizing T with
  | ret => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨nofun, fun _ _ => id⟩
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b T r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
    have a := ih _ _ _ hv
    have b := mem_ro _ hu
    refine ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => by subst e; exact a.2 _ _ (by rw [b.1]; exact update_self ..)) (a.1 z), fun x' y h => a.2 _ _ ?_⟩
    rw [b.1]
    by_cases e : x' = x
    · subst e; rw [update_self, b.2 y h]
    · rw [update_of_ne e, h]
def Meet2 (l : List (X × Node)) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ a.2 = b.2
theorem birthday {p : Program X Node α} {n : ℕ} (h : Law.Plain (fun _ => true) p n) :
    mean (random (entries p)) (fun l => ind (Meet2 l)) ≤ .ofReal (n ^ 2 / 2 ^ 256) := by
  have := ro_birthday (fun _ : X => unif Node) (fun _ y => y) (γ := .ofReal (1 / 2 ^ 256)) (fun _ _ w _ => by
    rw [← ofReal_pr, pr_eq_value, card_node]) (entries p) (calls_entries h).calls (s₀ := 0) (fun _ => none) (by simp [Tab.size, Tab.dom])
  dsimp only at this
  rw [ind_neg (by simp), zero_add] at this
  rw [random, lazy_eq_lawWith, Common.mean_map]
  refine ((mean_mono _ fun r hr => ind_mono fun ⟨a, x, b, y, c, d⟩ => ?_).trans this).trans (le_of_eq ?_)
  swap; · exact ⟨a.1, b.1, a.2, b.2, c, (table_entries p _ r hr).1 a x, (table_entries p _ r hr).1 b y, d⟩
  · rw [Nat.cast_zero, zero_add, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
theorem plain_mapM {f : α → Program X Node β} {c : α → ℕ} (h : ∀ a, Law.Plain (fun _ => true) (f a) (c a)) (l : List α) :
    Law.Plain (fun _ => true) (l.mapM f) (l.map c).sum := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => Terms.plain_map ih _
theorem plain_node {par : ℕ → ℕ → Node → Node → Program X Node Node} {leaf} {c : ℕ} (hp : ∀ l i x y, Law.Plain (fun _ => true) (par l i x y) 1)
    (hl : ∀ i, Law.Plain (fun _ => true) (leaf i) c) (l i : ℕ) : Law.Plain (fun _ => true) (node par leaf l i) (2 ^ l * (c + 1) - 1) := by
  induction l generalizing i with
  | zero => simpa [node] using hl i
  | succ l ih =>
    have : 0 < 2 ^ l * (c + 1) := by positivity
    exact ((ih _).bind fun _ => (ih _).bind fun _ => hp ..).mono (by rw [pow_succ, mul_right_comm]; omega)
theorem sum_pows (h c : ℕ) : ((List.range h).map fun l => 2 ^ l * (c + 1) - 1).sum ≤ 2 ^ h * (c + 1) := by
  induction h with
  | zero => simp
  | succ h ih => rw [List.range_succ, List.map_append, List.sum_append, pow_succ, mul_right_comm]; simp; omega
namespace Terms
variable (T : Terms) (e : Point Node Node Draw ↪ X)
theorem plain_secret (seed c j) : Law.Plain (fun _ => true) (ChainTree.secret (oracle e) T.shape seed c j) (T.shape.L + 1) :=
  ((plain_oracle e _).bind fun _ => plain_walk (fun _ _ => plain_oracle e _) ..).mono (by omega)
theorem plain_key (seed) : Law.Plain (fun _ => true) (ChainTree.key (oracle e) T.shape seed) T.makes :=
  (plain_node (fun _ _ _ _ => plain_oracle e _) (fun _ => T.plain_secret e ..) ..).mono (Nat.sub_le ..)
theorem plain_siblings (seed c) : Law.Plain (fun _ => true)
    (siblings (ChainTree.par (oracle e)) (ChainTree.secret (oracle e) T.shape seed · 0) T.h c) T.makes :=
  (plain_mapM (fun _ => plain_node (fun _ _ _ _ => plain_oracle e _) (fun _ => T.plain_secret e ..) ..) _).mono (sum_pows ..)
/-- The audit, with each path cut to h nodes. -/
def audit' (seed : Node) : Program X Node Unit := do
  let _ ← ChainTree.key (oracle e) T.shape seed
  let _ ← (List.range (2 ^ T.h)).mapM fun c => do
    let path ← siblings (ChainTree.par (oracle e)) (ChainTree.secret (oracle e) T.shape seed · 0) T.h c
    (List.range T.m).mapM fun d => do climb (ChainTree.par (oracle e)) 0 c (← ChainTree.secret (oracle e) T.shape seed c d) (path.take T.h)
  pure ()
def audits : ℕ := T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1))
theorem plain_audit (seed) : Law.Plain (fun _ => true) (T.audit' e seed) T.audits := by
  refine ((T.plain_key e seed).bind fun _ => plain_map (plain_mapM (c := fun _ => T.makes + T.m * (T.shape.L + T.h + 1)) (fun c =>
    ((T.plain_siblings e seed c).bind fun path => plain_mapM (c := fun _ => T.shape.L + T.h + 1) (fun d =>
      ((T.plain_secret e ..).bind fun _ => plain_climb (fun _ _ _ _ => plain_oracle e _) ..).mono ?_) _).mono (by simp)) _) _).mono (by simp [audits])
  have := List.length_take_le T.h path; omega
theorem run_audit (H : X → Node) (seed) : Bias.run H (T.audit' e seed) = some ((), (T.audit (noted (H ∘ e)) seed).2.map e) := by
  let S := Bias.logged e H
  have h (x) : S.rel (oracle e x) (noted (H ∘ e) x) := rfl
  have k : S.rel (T.audit' e seed) (do
      let _ ← ChainTree.key (noted (H ∘ e)) T.shape seed
      let _ ← (List.range (2 ^ T.h)).mapM fun c => do
        let path ← siblings (ChainTree.par (noted (H ∘ e))) (ChainTree.secret (noted (H ∘ e)) T.shape seed · 0) T.h c
        (List.range T.m).mapM fun d => do
          climb (ChainTree.par (noted (H ∘ e))) 0 c (← ChainTree.secret (noted (H ∘ e)) T.shape seed c d) (path.take T.h)
      pure ()) := S.bind (ChainTree.sim_key S h ..) fun _ => S.bind (S.mapM (fun _ => S.bind
    (S.siblings (fun _ _ _ _ => h _) (fun _ => ChainTree.sim_secret S h ..) ..) fun _ => S.mapM (fun _ => S.bind
      (ChainTree.sim_secret S h ..) fun _ => S.climb (fun _ _ _ _ => h _) ..) _) _) fun _ => S.pure _
  refine (show _ = _ from k).trans ?_
  have pf (c) : (siblings (ChainTree.par (noted (H ∘ e))) (ChainTree.secret (noted (H ∘ e)) T.shape seed · 0) T.h c).1.length = T.h :=
    (congrArg List.length ((Sim.value _).siblings (par := ChainTree.par (noted (H ∘ e))) (par' := ChainTree.par (M := Id) (H ∘ e)) (fun _ _ _ _ => rfl)
      (fun _ => ChainTree.sim_secret (Sim.value _) (H := noted (H ∘ e)) (H' := H ∘ e) (fun _ => rfl) ..) T.h c)).trans (siblingsI_length ..)
  have eq (c) (F : List Node → Log (Point Node Node Draw) (List Node)) :
      (siblings (ChainTree.par (noted (H ∘ e))) (ChainTree.secret (noted (H ∘ e)) T.shape seed · 0) T.h c >>= fun path => F (path.take T.h)) =
      siblings (ChainTree.par (noted (H ∘ e))) (ChainTree.secret (noted (H ∘ e)) T.shape seed · 0) T.h c >>= F := by
    refine Prod.ext ?_ ?_ <;> simp only [Log.bind_fst, Log.bind_snd, List.take_of_length_le (pf c).le]
  simp only [audit, Log.bind_snd, Log.pure_snd]
  congr 7; funext c
  exact eq c fun path => (List.range T.m).mapM fun d => do
    climb (ChainTree.par (noted (H ∘ e))) 0 c (← ChainTree.secret (noted (H ∘ e)) T.shape seed c d) path
/-- The chance that a program's result is bad is small, if under each hash a bad result needs a collision in the audit. -/
theorem clash_rare {p : Node → Program X Node α} {φ : α → ℝ≥0∞} {ψ : Node → Program X Node β} {φ' : β → ℝ≥0∞} (h1 : ∀ a, φ a ≤ 1)
    (h : ∀ H seed, ¬ Clash (H ∘ e) (T.audit (noted (H ∘ e)) seed).2 → mean (fixed H (p seed)) φ ≤ mean (fixed H (ψ seed)) φ') :
    mean (random (sample (unif Node) >>= p)) φ ≤ mean (random (sample (unif Node) >>= ψ)) φ' + .ofReal (T.audits ^ 2 / 2 ^ 256) := by
  have one (seed) : mean (random (p seed)) φ ≤ mean (random (ψ seed)) φ' + .ofReal (T.audits ^ 2 / 2 ^ 256) := by
    refine le_trans ?_ (add_le_add_right (birthday (T.plain_audit e seed)) _)
    have a : mean (random (do let l ← entries (T.audit' e seed); (l, ·) <$> ψ seed)) (fun r => φ' r.2) = mean (random (ψ seed)) φ' :=
      le_antisymm (random_le fun H => by simp [fixed_seq, fixed_map, fixed_entries (T.run_audit e H seed)])
        (random_le fun H => by simp [fixed_seq, fixed_map, fixed_entries (T.run_audit e H seed)])
    have b : mean (random (do let l ← entries (T.audit' e seed); (l, ·) <$> ψ seed)) (fun r => ind (Meet2 r.1)) ≤
        mean (random (entries (T.audit' e seed))) fun l => ind (Meet2 l) := random_le fun H => by simp [fixed_seq, fixed_map]
    refine le_trans ?_ (add_le_add a.le b)
    rw [← Common.mean_add]
    refine random_le fun H => ?_
    simp only [fixed_seq, fixed_map, fixed_entries (T.run_audit e H seed), PMF.pure_bind, Common.mean_map]
    rw [mean_add_const]
    by_cases c : Clash (H ∘ e) (T.audit (noted (H ∘ e)) seed).2
    · obtain ⟨x, hx, y, hy, n, k⟩ := c
      rw [ind_pos ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hx), _, List.mem_map_of_mem (List.mem_map_of_mem hy), e.injective.ne n, k⟩]
      exact (mean_le_one _ h1).trans le_add_self
    · exact (h H seed c).trans le_self_add
  show mean ((unif Node).bind fun s => random (p s)) φ ≤ mean ((unif Node).bind fun s => random (ψ s)) φ' + _
  rw [Common.mean_bind, Common.mean_bind, ← mean_add_const]
  exact mean_mono _ fun s _ => one s
theorem fixed_key (H : X → Node) (seed) :
    fixed H (ChainTree.key (oracle e) T.shape seed) = .pure (ChainTree.key (M := Id) (H ∘ e) T.shape seed) :=
  ChainTree.sim_key (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) ..
theorem fixed_claim (H : X → Node) (seed pk a β t r) :
    fixed H (T.claim (oracle e) seed pk a β t r) = .pure (T.claim (M := Id) (H ∘ e) seed pk a β t r) :=
  T.sim_claim (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) ..
end Terms
theorem noFalse : NoFalse := fun X T e A => by
  have := T.clash_rare e (ψ := fun _ => pure ()) (φ' := fun _ => 0) (φ := fun a : Prop => ind (id a)) (fun _ => ind_le_one _)
    (p := fun seed => do
      let pk ← ChainTree.key (oracle e) T.shape seed; let (a, β, t, r) ← A seed
      match ← T.claim (oracle e) seed pk a β t r with
      | some (y, π) => (· ≠ some y) <$> T.verify (oracle e) pk a β t r π
      | none => pure False) fun H seed no => by
    simp only [fixed_seq, T.fixed_key, PMF.pure_bind, Common.mean_bind, Common.mean_const]
    refine mean_le _ fun ⟨a, β, t, r⟩ _ => ?_
    simp only [T.fixed_claim, Common.mean_pure]
    split
    · next y π c =>
      rw [fixed_map, T.fixed_verify, ((correct T (H ∘ e) seed).resolve_left no) a β t r y π c]; simp
    · simp [fixed, Prog.pure_eq]
  rw [Common.mean_const, zero_add] at this
  have := (pr_le_iff (by positivity)).2 this
  refine le_trans this (le_of_eq ?_)
  simp [Terms.audits]
end Vrf.Hash.Lottery
