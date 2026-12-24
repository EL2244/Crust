import Vrf.Hash.Bias.Witness.Grind
import Vrf.Hash.Bias.Witness.Claims
import Quantum.Covers
/-! The two broken tables lose. -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {Msg : Type}
def tries (c : ℕ) (m : Msg) (i : Fin 1024) : Pt Msg := .output default (ix c) (ix 1) (secrets i) m
theorem tries_inj (c : ℕ) (m : Msg) : Function.Injective (tries c m) := fun i j h => by
  injection h with _ _ _ h; exact secrets.injective h
theorem one_half {Q α : Type} {R : Q → Type} {o} {c p : Prog Q R α → ℕ → Prop} {b} (h : Both o c p (half b)) (A q)
    (k : Law.Calls o A q) : c A q ∨ p A q := by
  cases b
  · exact .inl (h A q k)
  · obtain ⟨B, e, hB⟩ := covers Unit Q α R o (fun _ => A) 1 q fun _ => k
    exact .inr (by simpa only [e, zero_add] using h B 0 0 q hB)
theorem no_root {P e x y : ℝ} (hP : 3 / 4 ≤ P) (he : e ≤ 1 / 256) (hx : x ≤ 1 / 256) (hy : y ≤ 1 / 4) : ¬ √P ≤ √e + √x + y := by
  have a : 3 / 4 ≤ √P := Real.le_sqrt_of_sq_le (by linarith)
  have b {z : ℝ} (h : z ≤ 1 / 256) : √z ≤ 1 / 16 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have := b he; have := b hx; intro h; linarith
/-- The owner grinds each leaf, and then builds the tree. -/
def planter : Program (Pt Unit) Node (List (keyless Unit 2).Claim) := do
  let i ← grind (tries 0 ()); let j ← grind (tries 1 ()); let k ← grind (tries 2 ()); let m ← grind (tries 3 ())
  let a ← call (.leaf default (ix 0) (secrets i)); let b ← call (.leaf default (ix 1) (secrets j))
  let c ← call (.leaf default (ix 2) (secrets k)); let d ← call (.leaf default (ix 3) (secrets m))
  let l ← call (.parent a b); let r ← call (.parent c d)
  let pk : Table.Key := Fin.append (default : Half) (← call (.parent l r))
  pure [(pk, (0, ()), secrets i, [b, r]), (pk, (1, ()), secrets j, [a, r]), (pk, (2, ()), secrets k, [d, l]),
      (pk, (3, ()), secrets m, [c, l])]
theorem planted (H : Pt Unit → Node) {c : Fin (2 ^ 2)} {z : Half} {u v w : Node}
    (h : Table.root (M := Id) H 2 (Fin.append (default : Half) w) c (z, [u, v]) = w) :
    fixed H (Table.opens call 2 (Fin.append (default : Half) w) c (z, [u, v])) = .pure true :=
  (Table.sim_opens (Sim.fixed H) (H := call) (H' := H) (fun _ => rfl) ..).trans
    (congrArg _ ((Table.opens_iff ..).2 ⟨rfl, h.trans (Table.root_append ..).symm⟩))
theorem keyless_loses (half' : Bool) : ¬ Lists (keyless Unit 2) 4 (3 / 2 ^ 256) (half half') := fun h => by
  have b := one_half (h 4 (fun _ w => ∃ y : Fin (2 ^ 2) → Node, (∀ c, y c 0 = 0) ∧
      w = [((0, ()), y 0), ((1, ()), y 1), ((2, ()), y 2), ((3, ()), y 3)]) (1 / 2 ^ 32) (by positivity)
    fun pk => ⟨by simp, ?_⟩) planter 4103 (Prog.Calls.law ((calls_grind ..).bind fun _ => (calls_grind ..).bind fun _ =>
      (calls_grind ..).bind fun _ => (calls_grind ..).bind fun _ => (Prog.Calls.call_one _).bind fun _ =>
      (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ =>
      (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => .pure _ 0))
  · have four : Leaves (·.length ≤ 4) planter :=
      leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ => leaves_bind fun _ _ _ _ _ _ _ _ => le_rfl
    replace b := (b.imp (· four) (· four)).elim (·.trans (show _ ≤ (1 / 2 : ℝ) by norm_num)) (·.trans (by norm_num))
    simp only [Verifier.displays, env_pr] at b
    have inj : Function.Injective fun u : Fin 4 × Fin 1024 => tries u.1 () u.2 := fun u v e => by
      injection e with _ a _ c
      exact Prod.ext (Fin.ext (ix_inj (by omega) (by omega) a)) (secrets.injective c)
    have lo := (random_ge inj (good := fun ω : _ → Node => ∀ c, ∃ i, ω (c, i) 0 = 0) fun H g => ?_).trans b
    · have := pr_exists Finset.univ (unif (Fin 4 × Fin 1024 → Node)) (fun c ω => ¬ ∃ i, ω (c, i) 0 = 0) fun c _ =>
        (pr_comp (s := (c, ·)) (Prod.mk_right_injective c) fun f : Fin 1024 → Node => ¬ ∃ i, f i 0 = 0).trans_le seldom
      simp only [Finset.mem_univ, true_and, ← not_forall, pr_not] at this
      norm_num at this lo; linarith
    · simp only [planter, fixed_seq, fixed_grind, PMF.pure_bind, fixed_map, show ∀ x, fixed H (call x : Program _ Node Node) = .pure (H x)
        from fun _ => rfl, show ∀ (α : Type) (a : α), fixed H (pure a : Program _ Node α) = .pure a from fun _ _ => rfl, List.foldr]
      iterate 4 rw [planted _ (by simp only [Table.root, Table.salt_append]; rfl)]
      simp only [PMF.pure_bind, if_true, fixed_map, Table.output, show ∀ x, fixed H (call x : Program _ Node Node) = .pure (H x)
        from fun _ => rfl, PMF.pure_map]
      exact ⟨_, rfl, _, _, ⟨fun c => H (tries c () (pick (H ∘ tries c ()))), fun c => pick_spec (g c), rfl⟩, List.forall_mem_cons.2
        ⟨.head _, List.forall_mem_cons.2 ⟨.tail _ (.head _), List.forall_mem_cons.2 ⟨.tail _ (.tail _ (.head _)),
          List.forall_mem_cons.2 ⟨.tail _ (.tail _ (.tail _ (.head _))), fun _ h => nomatch h⟩⟩⟩⟩⟩
  · refine (pr_mono _ (E' := fun f : _ → Node => ∀ c : Fin (2 ^ 2), (f ∘ fun c => (c, ())) c 0 = 0) ?_).trans ?_
    · rintro f ⟨_, ⟨y, a, rfl⟩, k⟩ c
      simp only [List.forall_mem_cons] at k
      fin_cases c
      exacts [(congrFun k.1 0).trans (a _), (congrFun k.2.1 0).trans (a _), (congrFun k.2.2.1 0).trans (a _),
        (congrFun k.2.2.2.1 0).trans (a _)]
    · refine (pr_comp (Prod.mk_left_injective ()) fun f : Fin (2 ^ 2) → Node => ∀ c, f c 0 = 0).trans_le ?_
      rw [pr_all _ fun y : Node => y 0 = 0, pr_zero]
      norm_num
theorem tried (m : Node) {α : Type} (f : Fin 1024 → α) (last : α → Program (Pt Node) Node Prop)
    (h : ∀ H i, H (tries 0 m i) 0 = 0 → fixed H (last (f i)) = .pure True) :
    3 / 4 ≤ pr (random (f <$> grind (tries 0 m) >>= last)) id := by
  refine le_trans ?_ (random_ge (tries_inj 0 m) (good := fun ω : _ → Node => ∃ i, ω i 0 = 0) fun H g => ⟨True, ?_, trivial⟩)
  · have := misses; rw [pr_not] at this; linarith
  · rw [bind_map_left, fixed_seq, fixed_grind, PMF.pure_bind, h H _ (pick_spec g)]
/-- With two accounts and two beacons, the owner wins on the second beacon. -/
theorem accounts_loses (half' : Bool) : ¬ Accounts (unchecked Node 0) 2 (3 / 2 ^ 256) (half half') := fun h => by
  have b := one_half (h Bool (fun _ => true) (·.2) 2 1 (fun f w => ∃ y : Node, y 0 = 0 ∧ w = [((0, f.2 1), y)]) (1 / 256) (by positivity)
    fun keys => ?_) (.ask (.inr default) fun b => left ((fun i _ => ((0, b 1), secrets i, [])) <$> grind (tries 0 (b 1)))) 1024
    ⟨Nat.zero_le _, fun _ => (calls_left (calls_grind ..).map).law⟩
  · simp only [registered, steers, late_first] at b
    refine (fun lo : 3 / 4 ≤ _ => b.elim (fun b => absurd (lo.trans b) (by norm_num))
      (no_root lo le_rfl (by norm_num) (by norm_num))) (le_pr_bind fun u => ?_)
    refine tried (u 1) _ _ fun H i k => ?_
    · have : ∃ j, u 1 = u j := ⟨1, rfl⟩
      simp only [accepted, each_succ, each_zero, if_pos this, Option.elim]
      exact congrArg PMF.pure (eq_true ⟨_, ⟨_, k, rfl⟩, fun _ h => h⟩)
  · refine pr_prod_le (by positivity) fun u => ?_
    rw [← pr_zero]
    refine le_of_le_of_eq (pr_mono _ ?_) (pr_point (0, u 1) _)
    rintro f ⟨_, ⟨y, a, rfl⟩, k⟩
    exact (congrFun (k _ List.mem_cons_self) 0).trans a
theorem unbiased_loses (half' : Bool) : ¬ Unbiased (unchecked Node 0) 2 (3 / 2 ^ 256) (half half') := fun h => by
  have b := one_half (h 1 Unit ((unif Node).map fun u _ => (0, u)) (fun _ y => ∃ z ∈ y 0, z 0 = 0) (1 / 2 ^ 256) (fun i => ?_)
    (by positivity)) (.ask (.inr default) fun x => left ((fun i _ => some (secrets i, [])) <$> grind (tries 0 (x 0).2))) 1024
    ⟨Nat.zero_le _, fun _ => (calls_left (calls_grind ..).map).law⟩
  · have one {α : Type} (f : Fin 1 → α) : Function.Injective f := fun _ _ _ => Subsingleton.elim ..
    simp only [Within, Bool.false_eq_true, if_false, Verifier.steers, Verifier.allowed, core_late, late_first, one, if_true] at b
    refine (fun (lo : 3 / 4 ≤ _) (hi : _ ≤ 1 / 256) => b.elim
      (fun b => absurd (lo.trans (b.trans (add_le_add_left (add_le_add_left hi _) _))) (by norm_num))
      (no_root lo hi (by norm_num) ?_)) (le_pr_bind fun u => ?_) (pr_bind_le (by positivity) fun u => ?_)
    · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨show (0 : ℝ) ≤ 1 / 8 by norm_num, by norm_num⟩) zero_le_two).trans (by norm_num)
    · refine tried (u 0).2 _ _ fun H i k => ?_
      have : (u 0).1 = 0 := Fin.ext (by have := (u 0).1.2; omega)
      simp only [each_succ, each_zero, Option.elim, Table.output, this]
      exact congrArg PMF.pure (eq_true ⟨_, rfl, k⟩)
    · rw [random, extra, lazy_map, pr_map, show lazy _ (sample _) _ = _ from PMF.bind_pure _, ← unif_pi, ← pr_zero]
      refine le_of_le_of_eq (pr_mono _ ?_) (pr_point 0 _)
      rintro y ⟨s, z, a, c⟩
      split at a <;> cases a; exact c
  · rw [pr_map, ← card_node, ← pr_eq_value i.2]
    exact pr_mono _ fun u ⟨_, e⟩ => congrArg Prod.snd e
end Vrf.Hash.Bias.Witness
