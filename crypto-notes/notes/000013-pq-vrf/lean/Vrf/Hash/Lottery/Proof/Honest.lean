import Common.Hops.Proof.Basic
import Vrf.Hash.Lottery.Proof.Errs
/-! # The outputs of an honest key are uniform, and chances by counting -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function
open scoped ENNReal
variable {X α β P : Type}
set_option synthInstance.maxSize 1024 in
instance : Fintype (Point Node Node Draw) := Fintype.ofEquiv _ (proxy_equiv% (Point Node Node Draw))
/-- A program that reads the oracle through e alone meets a uniform function. -/
theorem random_factor [Fintype P] (e : P ↪ X) {p : Program X Node α} {F : (P → Node) → PMF α} (h : ∀ H, fixed H p = F (H ∘ e))
    (φ : α → ℝ≥0∞) : mean (random p) φ = mean (unif (P → Node)) fun g => mean (F g) φ := by
  let q := Fintype.equivFin P
  let p' : Program P Node α := each _ (fun i => call (q.symm i)) >>= fun v => sample (F (v ∘ q))
  have a (g) : fixed g p' = F g := by
    rw [fixed_seq, fixed_each g (v := fun i => g (q.symm i)) fun _ => rfl, PMF.pure_bind, fixed_sample]
    congr 1; funext x; simp
  have v (H : X → Node) (r : Program P Node α) : fixed H (r.via fun x => (call (e x) : Program X Node Node)) = fixed (H ∘ e) r := by
    induction r with
    | ret => rfl
    | draw _ _ ih => exact congrArg _ (funext ih)
    | ask _ _ ih => exact ih _
  rw [← Common.mean_bind, ← funext a, ← random_fun, ← (randomFunction P Node α p').2 X e]
  exact le_antisymm (random_le fun H => by rw [v, a, h]) (random_le fun H => by rw [v, a, h])
namespace Terms
variable (T : Terms)
theorem secret_inner {g g' : Fn} (h : ∀ x, inner x → g x = g' x) (seed c j) :
    ChainTree.secret (M := Id) g T.shape seed c j = ChainTree.secret (M := Id) g' T.shape seed c j :=
  Sim.equal.bind (h _ trivial) fun _ => Sim.equal.walk (fun _ x => h (.step x) trivial) ..
theorem key_inner {g g' : Fn} (h : ∀ x, inner x → g x = g' x) (seed) :
    ChainTree.key (M := Id) g T.shape seed = ChainTree.key (M := Id) g' T.shape seed :=
  Sim.equal.node (fun _ _ l r => h (.parent l r) trivial) (fun _ => T.secret_inner h ..) ..
/-- The outputs of the key of a seed. -/
abbrev honest (g : Fn) (seed : Node) : T.In → Node := T.outputs (M := Id) g seed (ChainTree.key (M := Id) g T.shape seed)
theorem mean_honest [Fintype Fn] (seed : Node) (φ : (T.In → Node) → ℝ≥0∞) :
    mean (unif Fn) (fun g => φ (T.honest g seed)) = mean (unif (T.In → Node)) φ := by
  let E := Equiv.piEquivPiSubtypeProd (inner (Pk := Node) (Sc := Node) (Msg := Draw)) fun _ => Node
  rw [← mean_unif_congr E.symm, mean_unif_prod]
  refine (mean_congr _ fun a _ => ?_).trans (Common.mean_const ..)
  let g₀ := E.symm (a, default)
  let s (x : T.In) : {x : Point Node Node Draw // ¬ inner x} := ⟨(chainPaths (.refl _) T.shape).keyed
    ((ChainTree.key (M := Id) g₀ T.shape seed, x), .inr (ChainTree.secret (M := Id) g₀ T.shape seed x.1.1 (x.1.2 + 1))), id⟩
  have hs : Injective s := fun x y h =>
    congrArg (·.1.2) ((chainPaths (.refl _) T.shape).keyed.injective (congrArg Subtype.val h))
  rw [← mean_comp hs]
  refine mean_congr _ fun b _ => congrArg φ (funext fun x => ?_)
  have i (z) (hz : inner z) : E.symm (a, b) z = g₀ z := by simp [E, g₀, Equiv.piEquivPiSubtypeProd, hz]
  show E.symm (a, b) (.output (ChainTree.key (M := Id) _ T.shape seed) _ _ (ChainTree.secret (M := Id) _ T.shape seed _ _) _) = _
  rw [T.key_inner i, T.secret_inner i]
  exact dif_neg id
variable (e : Point Node Node Draw ↪ X)
theorem plain_run {skip value} {a b : ℕ} (h : ∀ s, Law.Plain (fun _ => true) (skip s) a) (k : ∀ s, Law.Plain (fun _ => true) (value s) b)
    (stop s) : Law.Plain (fun _ => true) (T.run (M := Program X Node) skip value stop s) ((stop - s.slot) * (a + b)) := by
  induction hn : stop - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [run]
  split_ifs with c
  swap; · trivial
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by omega)
  refine ((h s).bind (b := b + n * (a + b)) fun g => ?_).mono (le_of_eq (by ring))
  have := T.lt_next s g
  have := (ih _ (by omega) (T.next s g) rfl).mono (Nat.mul_le_mul_right (a + b) (show _ ≤ n by omega))
  cases T.lands s g with
  | none => exact this.mono (by omega)
  | some t => exact (k s).bind fun _ => plain_map this _
theorem plain_outputs (seed pk x) : Law.Plain (fun _ => true) (T.outputs (oracle e) seed pk x) (T.shape.L + 2) :=
  (T.plain_secret e ..).bind fun _ => plain_oracle e _
theorem plain_prove (seed p) : Law.Plain (fun _ => true) (ChainTree.prove (oracle e) T.shape seed p) (T.shape.L + 1 + T.makes) :=
  (T.plain_secret e ..).bind fun _ => plain_map (T.plain_siblings e ..) _
theorem plain_claim (seed pk a β t r) : Law.Plain (fun _ => true) (T.claim (oracle e) seed pk a β t r)
    (T.window * (2 * (T.shape.L + 2)) + (T.shape.L + 1 + T.makes)) := by
  refine Law.Plain.bind ((plain_map (T.plain_run (fun _ => plain_map (T.plain_outputs e ..) _) (fun _ => T.plain_outputs e ..) ..) _).mono ?_)
    fun c => ?_
  · have := T.lt_wends ⟨t, 0⟩
    rw [two_mul]; refine Nat.mul_le_mul_right _ ?_
    simp only [wends, add_mul, start_slot] at *; omega
  · cases c with
    | none => trivial
    | some c => dsimp only; split_ifs; exacts [plain_map (T.plain_prove e ..) _, trivial]
end Terms
/-- The top four bits of a hash. -/
def nib (y : Node) : Fin 16 := ⟨val y / 2 ^ 252, by have := Terms.val_lt y; omega⟩
theorem unif_nib : (unif Node).map nib = unif (Fin 16) := PMF.ext fun j => by
  have a := pr_split (unif Node) (val · < (j + 1) * 2 ^ 252) (val · < j * 2 ^ 252)
  have := j.2
  rw [pr_val _ (by omega), pr_congr _ (F := (val · < j * 2 ^ 252)) fun y => by omega, pr_val _ (by omega),
    pr_congr _ (F := (nib · = j)) fun y => by simp only [nib, Fin.ext_iff]; omega, ← pr_map _ nib (· = j), pr_point] at a
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [eq_sub_of_add_eq' a.symm, unif_apply]; simp; ring
theorem pr_card {A : Type} [Fintype A] [Nonempty A] (E : A → Prop) [DecidablePred E] :
    pr (unif A) E = (Finset.univ.filter E).card / Fintype.card A := by
  have : ∑ a, Common.ind (E a) = (Finset.univ.filter E).card := by
    rw [Finset.card_filter]; push_cast; exact Finset.sum_congr rfl fun a _ => by simp [Common.ind]
  rw [pr_mean, mean_unif, this]; simp
/-- The top bit of a hash. -/
def bit (y : Node) : Bool := 8 ≤ nib y
theorem unif_bit : (unif Node).map bit = unif Bool := PMF.ext fun j => by
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
  rw [← pr_point, ← pr_point, pr_map, show pr (unif Node) (bit · = j) = pr ((unif Node).map nib) (fun k => decide (8 ≤ k) = j) by rw [pr_map]; simp only [bit], unif_nib,
    pr_card, pr_card]
  cases j <;> (rw [show (Finset.filter _ _).card = 8 by decide, show (Finset.filter _ _).card = 1 by decide]; norm_num)
/-- A chance on r distinct points is a count over their top bits. -/
theorem count {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] {f : Node → A} (hf : (unif Node).map f = unif A) {r : ℕ}
    {s : Fin r → ι} (hs : Injective s) (E : (Fin r → A) → Prop) [DecidablePred E] :
    pr (unif (ι → Node)) (fun G => E fun i => f (G (s i))) = (Finset.univ.filter E).card / Fintype.card A ^ r := by
  have : mean (unif (ι → Node)) (fun G => ind (E fun i => f (G (s i)))) = mean (unif (Fin r → A)) fun u => ind (E u) := by
    refine (mean_comp hs fun u => ind (E fun i => f (u i))).trans ?_
    rw [unif_pi, unif_pi (α := A), ← hf, ← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map, Common.mean_map]
  rw [pr_mean, this, ← pr_mean, pr_card]; simp
end Vrf.Hash.Lottery
