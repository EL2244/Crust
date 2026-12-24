import Vrf.Lattice.Proof.Secrecy.KeysBase
import Vrf.Lattice.Proof.Streams.Main
import Common.Tools.Product
/-! # One layer of step 5 -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Keys
open Classical Common Vrf.Core Vrf.Streams Vrf.Lattice.Streams Function Matrix
open scoped ENNReal
variable {q r n n' : ℕ} [NeZero q]

/-- A vector of r·n elements, as r blocks. -/
def blocks (α : Type) (r n : ℕ) : (Fin (r * n) → α) ≃ (Fin r → Fin n → α) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (.refl α)).trans (Equiv.curry ..)
theorem blocks_apply {α : Type} (v : Fin (r * n) → α) (a l) : blocks α r n v a l = v (finProdFinEquiv (a, l)) := rfl
theorem each_blocks {α : Type} (p : PMF α) : (each (r * n) fun _ => p).map (blocks α r n) = each r fun _ => each n fun _ => p := by
  ext b
  rw [Subgaussian.map_equiv_apply]
  simp only [each_apply]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  exact Finset.prod_congr rfl fun x _ => by simp [blocks]; rfl
theorem mean_blocks (φ : Blocks r n → ℝ≥0∞) :
    mean (vecLaw tern (r * n)) (fun v => φ (blocks R r n v)) = mean (blocksLaw tern r n) φ :=
  (mean_map _ _ φ).symm.trans (congrArg (mean · φ) (each_blocks (α := R) _))
theorem coef_mod (a : R) : coef (· % q) a = .of fun u => (Digest.Poly.map (Int.castRingHom (ZMod q)) a u).val :=
  Digest.Poly.ext fun _ => (ZMod.val_intCast _).symm
theorem map_lift (b : Fin n → Ring q) (l) : Digest.Poly.map (Int.castRingHom (ZMod q)) (liftVec b l) = b l :=
  Digest.Poly.ext fun u => by simp [liftVec]
theorem uniform_side (m : Blocks r n) (φ : Blocks r n → ℝ≥0∞) :
    mean (unif (Fin (r * n) → Ring q)) (fun u => φ fun a l => coef (· % q) (m a l + liftVec u (finProdFinEquiv (a, l)))) =
      mean (uniformT q r n) φ := by
  rw [uniformT, mean_map, ← mean_unif_congr ((blocks (Ring q) r n).trans (Equiv.addLeft fun a => modq q (m a)))]
  refine congrArg _ (funext fun u => congrArg φ (funext fun a => funext fun l => ?_))
  rw [coef_mod, map_add, map_lift]; rfl
theorem real_side (M : Matrix (Fin (r * n)) (Fin n') (Ring q)) (m : Blocks r n) (s : Vec n') (e : Vec (r * n)) :
    (fun a l => coef (· % q) (m a l + liftVec (M *ᵥ modq q s + modq q e) (finProdFinEquiv (a, l)))) =
      (Layer.make q (liftMat fun a l => -M (finProdFinEquiv (a, l))) m (blocks R r n e) s).t := by
  funext a l
  simp only [Layer.make, coef_mod, map_add, map_sub, map_lift, Mat.app, map_sum, map_mul, liftMat, blocks_apply]
  congr! 4
  simp [mulVec, dotProduct, modq]; ring

variable (P : Params) [NeZero P.q] (D : Player P Prop)
/-- What the step uses of layer i + 1. -/
structure Lens (i : Fin 6) (q r n n' : ℕ) [NeZero q] (msg : Secrets P → Blocks r n) (set : Head P → Blocks r n → Head P) where
  (mat : Shared P → Mat r n n') (χ : PMF (Vec n')) (upd : Secrets P → Vec n' → Blocks r n → Secrets P)
  reads : ∀ s, mat (Shared.draw P s) = Mat.draw r n n' q (s i)
  again : ∀ φ, mean (idealSecrets P) φ = mean χ fun s => mean (blocksLaw tern r n) fun e => mean (idealSecrets P) fun S => φ (upd S s e)
  keeps : ∀ S s e, (upd S s e).k = S.k ∧ (upd S s e).e7 = S.e7
  mix : ∀ A S s e (φ : Head P → ℝ≥0∞), mean (uniformHead P A) (fun U => φ (.mix i U (.make A (upd S s e)))) =
    mean (uniformHead P A) fun U => φ (.mix (i + 1) (set U (Layer.make q (mat A) (msg S) e s).t) (.make A S))
  fresh : ∀ A φ, mean (uniformHead P A) φ = mean (uniformT q r n) fun t => mean (uniformHead P A) fun U => φ (set U t)

theorem step {i : Fin 6} {msg set} (Λ : Lens P i q r n n' msg set) :
    |hyb P D i - hyb P D (i + 1)| ≤ |mlwe (rom P) (Λ.χ.map (modq q)) (ternaryVec q (r * n)) ((keyReduction P (i + 1) q r n n' msg set).run D)| +
      (runOut P.stream 0 q (256 * n' * n * r)).toReal := by
  let p₀ := xofIn P 0 [Fin.ofNat 256 (i.val + 1)]
  let neg (M : Matrix (Fin (r * n)) (Fin n') (Ring q)) : Fin r → Fin n → Fin n' → Ring q := fun a l => -M (finProdFinEquiv (a, l))
  let val (κ) (T) : ℝ≥0∞ := lazy (ν P) (whole P D κ) T True
  let κ (u : Fin (r * n) → Ring q) (A : Shared P) (S : Secrets P) (U : Head P) :=
    Head.mix (i + 1) (set U fun a l => coef (· % q) (msg S a l + liftVec u (finProdFinEquiv (a, l)))) (.make A S)
  let κ' (s : Vec n') (e : Blocks r n) (A : Shared P) (S : Secrets P) (U : Head P) :=
    Head.mix (i + 1) (set U (Layer.make q (Λ.mat A) (msg S) e s).t) (.make A S)
  obtain ⟨-, fil, back, -⟩ := Main.plant P.stream q r n n'
  have red (M u) : (rom P).law ((keyReduction P (i + 1) q r n n' msg set).run D (M, u)) True =
      mean (unif P.Stream) fun σ => val (κ u) (only p₀ (plantMat σ (neg M))) := by
    rw [rom, Env.law_random, keyReduction, run_eq P D _ _ p₀ (fun (z : Instance q (r * n) n') s => plantMat s (neg z.1))
      (fun _ h => by simp [p₀, xofIn_inj] at h) (fun _ h => by simp [p₀, xofIn_inj] at h), lazy_via]
  have mix (κ) : mean (unif (Matrix (Fin (r * n)) (Fin n') (Ring q))) (fun M => mean (unif P.Stream) fun σ =>
      val κ (only p₀ (plantMat σ (neg M)))) = val κ fun _ => none := by
    simp only [val]
    rw [lazy_only p₀, mean_comm]
    refine Eq.trans ?_ (congrArg (mean · _) fil)
    rw [mean_bind]
    refine congrArg _ (funext fun σ => ?_)
    rw [mean_map]
    exact mean_unif_congr ((Equiv.neg _).trans (blocks (Fin n' → Ring q) r n)) fun A => lazy (ν P) (whole P D κ) (only p₀ (plantMat σ A)) True
  have hy (j : ℕ) : hyb P D j = (val (fun A S U => .mix j U (.make A S)) fun _ => none).toReal := by
    rw [hyb, Env.Pr, rom, Env.law_random, hyb_eq]
  have ideal : mean (unif (Matrix (Fin (r * n)) (Fin n') (Ring q))) (fun M => mean (unif (Fin (r * n) → Ring q)) fun u =>
      mean (unif P.Stream) fun σ => val (κ u) (only p₀ (plantMat σ (neg M)))) =
      val (fun A S U => .mix (i + 1) U (.make A S)) fun _ => none := by
    rw [mean_comm]; simp only [mix]; simp only [val, lazy_whole]
    rw [mean_comm]; refine congrArg _ (funext fun x => ?_)
    rw [mean_comm]; refine congrArg _ (funext fun S => ?_)
    rw [Λ.fresh, ← uniform_side (msg S)]
  have before : val (fun A S U => .mix i U (.make A S)) (fun _ => none) =
      mean (unif (Matrix (Fin (r * n)) (Fin n') (Ring q))) fun M => mean Λ.χ fun s => mean (vecLaw tern (r * n)) fun e =>
        mean (unif P.Stream) fun σ => val (κ' s (blocks R r n e)) (only p₀ (plantMat σ (neg M))) := by
    rw [mean_comm]
    conv_rhs => enter [2, s]; rw [mean_comm]
    simp only [mix]
    conv_rhs => enter [2, s]; rw [mean_blocks fun e => val (κ' s e) fun _ => none]
    simp only [val, lazy_whole]
    conv_rhs => enter [2, s]; rw [mean_comm]
    rw [mean_comm Λ.χ]; refine congrArg _ (funext fun x => ?_)
    rw [Λ.again]
    simp only [(Λ.keeps _ _ _).1, (Λ.keeps _ _ _).2]
    exact congrArg _ (funext fun s => congrArg _ (funext fun e => congrArg _ (funext fun S =>
      Λ.mix x.1 S s e fun K => lazy (ν P) (tail P D K S.k S.e7) x.2 True)))
  have same (M s e σ) (h : ¬ RunsOut σ 0 q (256 * n' * n * r)) : val (κ (M *ᵥ modq q s + modq q e)) (only p₀ (plantMat σ (neg M))) =
      val (κ' s (blocks R r n e)) (only p₀ (plantMat σ (neg M))) := by
    simp only [val, lazy_whole]
    refine mean_congr _ fun x hx => ?_
    obtain ⟨t, e₁, e₂⟩ := shared_reads P _ i _ (only_self ..) x hx
    simp only [κ, κ', real_side, e₁, Λ.reads, e₂, back σ _ h, neg]
  have le1 (κ T) : val κ T ≤ 1 := PMF.coe_le_one ..
  have key (F F' : _ → _ → _ → P.Stream → ℝ≥0∞) (l : ∀ M s e σ, F M s e σ ≤ 1) (l' : ∀ M s e σ, F' M s e σ ≤ 1)
      (h : ∀ M s e σ, ¬ RunsOut σ 0 q (256 * n' * n * r) → F M s e σ = F' M s e σ) :
      (mean (unif (Matrix (Fin (r * n)) (Fin n') (Ring q))) fun M => mean Λ.χ fun s => mean (vecLaw tern (r * n)) fun e =>
        mean (unif P.Stream) (F M s e)).toReal ≤
      (mean (unif (Matrix (Fin (r * n)) (Fin n') (Ring q))) fun M => mean Λ.χ fun s => mean (vecLaw tern (r * n)) fun e =>
        mean (unif P.Stream) (F' M s e)).toReal + (runOut P.stream 0 q (256 * n' * n * r)).toReal := by
    refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (l' _ _ _))
      (event_ne_top _ _) ?_
    simp only [← mean_add_const]
    refine mean_mono _ fun M _ => mean_mono _ fun s _ => mean_mono _ fun e _ => ?_
    rw [mean_add_const, runOut, ← mean_ind]
    exact mean_le_add_bad _ (l M s e) fun σ _ hb => (h M s e σ hb).le
  have pr {β : Type} (l : PMF β) (f : β → Hashing P Prop) : (rom P).Pr (sample l >>= f) = (mean l fun b => (rom P).law (f b) True).toReal := by
    rw [Env.Pr, Env.law_sample_seq]; rfl
  have a := key _ _ (fun _ _ _ _ => le1 _ _) (fun _ _ _ _ => le1 _ _) same
  have b := key _ _ (fun _ _ _ _ => le1 _ _) (fun _ _ _ _ => le1 _ _) fun M s e σ h => (same M s e σ h).symm
  rw [hy, hy, ← ideal, before]
  simp only [mlwe, mlweShown, Common.tell, pr, ternaryVec, mean_bind', mean_pure', mean_map, id, red]
  have fin {x y z ε : ℝ} (a : x ≤ y + ε) (b : y ≤ x + ε) : |y - z| ≤ |x - z| + ε :=
    abs_le.2 ⟨by linarith [neg_abs_le (x - z)], by linarith [le_abs_self (x - z)]⟩
  exact fin a b
end Vrf.Lattice.Secrecy.Keys
