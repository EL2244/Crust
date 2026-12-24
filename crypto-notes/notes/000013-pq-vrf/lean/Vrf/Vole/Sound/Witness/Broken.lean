import Vrf.Vole.Sound.Witness.Toy
import Vrf.Vole.Sound.Witness.Beat
import Vrf.Vole.Rounds.Main
import Vrf.Math.UnifHom
import Vrf.Nizk.Proof.Counts
/-! # The small instance is sound, and three variants are not

With four lines and 256-bit salts and commitments, 71 calls win with chance below 2^-20. With no line, with a salt of one
value, or with commitments of one value, 71 calls win with chance above 1 - 2^-20. -/
noncomputable section
namespace Vrf.Vole.Toy
open Classical Common Gadget Shape Fintype Nizk
variable {ln : ℕ} {Salt Com : Type} [Fintype Salt] [Nonempty Salt] [Fintype Com] [Inhabited Com]

/-- The tags cancel the first constant of s₀ in every line. -/
def Cancels (s₀ : St) (tag : Rel.Mat (S := S ln Salt Com) R → K → Fin 128 → K) (M : Rel.Mat (S := S ln Salt Com) R) : Prop :=
  ∀ Δ r, ∑ k, M r (.inl (.inl (.inl k))) * tag M Δ k + M r (.inr (.inr ())) * (Δ ^ 2 * s₀.1.1) = 0
def bad (s₀ : St) (tag : Rel.Mat (S := S ln Salt Com) R → K → Fin 128 → K) : (u : Pt R (X ln Salt Com)) → u.Ans → Prop
  | .one _, v => ¬ Cancels s₀ tag v.1
  | .delta .., c => c = 0
  | _, _ => False
theorem accepted {s₀ pick tag} (salt : Subsingleton Salt ∨ ∀ χ, pick χ = s₀) (com : Subsingleton Com ∨ tag = 0)
    (first : ∀ χ, (pick χ).1.1 = s₀.1.1) (dot : ∀ χ, ∑ k, χ k * (pick χ).1.2 k = 0)
    (g : (u : Pt R (X ln Salt Com)) → u.Ans) (good : ∀ u, ¬ bad s₀ tag u (g u)) :
    let y := val g (cheat s₀ pick tag); val g ((system ln Salt Com).verify y.1 y.2) = true := by
  let σ := g (.salt s₀ ())
  let f : (S ln Salt Com).First := (fun i j => (g (.leaf σ i j 0)).1, 0, 0)
  let h₁ := g (.first none σ f ())
  let h₂ := g (.second h₁ 0 0 ())
  let h₃ := g (.third h₂ 0 0)
  let c := g (.delta h₃ (0 : Fin 1))
  let s := pick (g (.chi h₂))
  let q := tag (g (.one h₁)).1 (iso c)
  let π : Proof (F ln Salt Com).ops := proof c (seeds q) fun i => (g (.leaf σ i (part (S := G) c i) 0)).1
  have hy : val g (cheat s₀ pick tag) = (s, π) := by
    rw [cheat, val_bind, val_bind, val_all]; rfl
  have e₀ : val g ((F ln Salt Com).ops.salt s π.sent) = σ := by
    rcases salt with _ | e
    exacts [Subsingleton.elim (α := Salt) .., congrArg (fun s => g (.salt s ())) (e _)]
  have e₁ : val g ((F ln Salt Com).ops.recover σ π) = some (f, Sum.elim (Sum.elim q nofun) nofun, 0) := by
    refine (recover g σ c q _).trans (congrArg some (Prod.ext (Prod.ext (funext fun i => funext fun j => ?_) rfl) rfl))
    rcases com with _ | e
    · exact Subsingleton.elim (α := Com) ..
    · have : seeds q = 0 := by funext p k; simp [seeds, q, e]
      dsimp only; split
      · next h => rw [h]
      · rw [this]; rfl
  have hΔ : G.lift π.later.c ≠ 0 := fun e => good (.delta h₃ (0 : Fin 1)) (iso.map_eq_zero_iff.1 e)
  have eβ : (F ln Salt Com).ops.C.β g s σ f (Sum.elim (Sum.elim q nofun) nofun, 0) π.later = 0 := funext fun r => by
    have := not_not.1 (good (.one h₁)) (iso c) r
    rw [← first (g (.chi h₂))] at this
    simp only [Chain.β, Rel.beta, Rel.lines, Fintype.sum_sum_type, homog_ne _ hΔ]
    refine Eq.trans ?_ this
    simp [π, proof]
    exact congrArg₂ _ rfl (Fintype.sum_unique (ι := Unit) _)
  have e₂ : ((F ln Salt Com).ops.C.stage g s σ f (Sum.elim (Sum.elim q nofun) nofun, 0) π.later 0).1 = h₂ := by
    exact congrArg (fun b => g (.second h₁ 0 b ())) eβ
  have eχ : (F ln Salt Com).ops.C.χ g s σ f (Sum.elim (Sum.elim q nofun) nofun, 0) π.later = g (.chi h₂) :=
    congrArg (fun h => g (.chi h)) e₂
  have e₃ : (F ln Salt Com).ops.C.h₃ g s σ f (Sum.elim (Sum.elim q nofun) nofun, 0) π.later = h₃ := by
    have : (F ln Salt Com).ops.C.a₀ g s σ f (Sum.elim (Sum.elim q nofun) nofun, 0) π.later = 0 := by
      simp only [Chain.a₀, Chain.φ, eχ, Rel.const, homog_ne _ hΔ, Rel.batch]
      simpa using .inr (dot _)
    exact congrArg₂ (fun h a => g (.third h 0 a)) e₂ this
  intro y
  rw [show y = _ from hy]
  refine (congrArg (val g) (if_pos trivial)).trans ?_
  show val g ((F ln Salt Com).ops.verify s π) = true
  unfold Ops.verify
  rw [val_bind, e₀, val_bind, e₁]
  refine ((replays _ _ _ _ _ _ (F ln Salt Com).ops.C g s σ f _ π.later).2).2 ⟨good (.delta h₃ (0 : Fin 1)), ?_⟩
  rw [e₃]
  show val g (lastCall (X := X ln Salt Com) h₃ (0 : Fin 1)) = some c
  rw [lastCall, val_bind, if_pos (show _ < 1 from Fin.is_lt _)]
  rfl
theorem brief_verify (s π) : Brief ((system ln Salt Com).verify s π) 272 := by
  have h : Brief ((F ln Salt Com).ops.verify s π) 272 := ((F ln Salt Com).small.verify s π).mono (by simp [Shape.width, plain])
  exact .ite h (.pure _ _)
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
theorem mean_one (h : X.D) [i : Fintype R.Mat] (φ : R.Mat → ENNReal) :
    mean (Pt.law (R := R) (.one h)) (fun v => φ v.1) = mean (unif R.Mat) φ := by
  have := mean_unif_prod fun v : R.Mat × R.Ch => φ v.1
  simp only [mean_const] at this
  rw [← this, Pt.law]; congr!
theorem mean_delta (h : X.D) (i) : mean (Pt.law (R := R) (.delta h i)) (fun c => ind (c = 0)) = (card S.Chal : ENNReal)⁻¹ :=
  (mean_ind_eq _ _).trans (unif_apply _)
end
theorem card_Ch' {i : Fintype Ch} : @card Ch i = 2 ^ 32 := Subsingleton.elim i _ ▸ card_Ch
theorem none_true (s) : ¬ ∃ w, (Outer.fixed (S := S ln Salt Com) R say).rel s w := all_false s
theorem wins {s₀ pick tag} (salt : Subsingleton Salt ∨ ∀ χ, pick χ = s₀) (com : Subsingleton Com ∨ tag = 0)
    (first : ∀ χ, (pick χ).1.1 = s₀.1.1) (dot : ∀ χ, ∑ k, χ k * (pick χ).1.2 k = 0)
    (rare : mean (unif (Rel.Mat (S := S ln Salt Com) R)) (fun M => ind (¬ Cancels s₀ tag M)) ≤ .ofReal (1 / 2 ^ 32)) :
    1 - 1 / 2 ^ 20 ≤ (system ln Salt Com).sound (rom .closed Pt.law) (own (cheat s₀ pick tag)) := by
  refine le_trans (by norm_num) (beats (system ln Salt Com) .closed Pt.law _ (ε := 1 / 2 ^ 32) (brief_cheat s₀ pick tag)
    brief_verify (bad s₀ tag) (by positivity) (by norm_num) (fun u => ?_)
    fun g good => ⟨accepted salt com first dot g good, none_true _⟩)
  · cases u
    case one h => exact (mean_one h fun M => ind (¬ Cancels s₀ tag M)).trans_le rare
    case delta h i =>
      refine (mean_delta h i).trans_le ?_
      rw [card_Ch', one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      simp [ENNReal.ofReal_pow]; norm_num
    all_goals simp [bad, ind]

def one : St := ⟨(1, 0), by simp⟩
/-- **No line check.** The quadratic constraint 1 = 0 goes unseen. -/
theorem noLines : 1 - 1 / 2 ^ 20 ≤ (system 0 Long Long).sound (rom .closed Pt.law) (own (cheat one (fun _ => one) 0)) :=
  wins (.inr fun _ => rfl) (.inr rfl) (fun _ => rfl) (fun _ => by simp [one])
    (by simp [ind, show ∀ M, Cancels (ln := 0) (Salt := Long) (Com := Long) one 0 M from fun _ _ => nofun])
/-- A statement that χ does not see. -/
def unseen (χ : Fin 2 → K) : St := if h : χ = 0 then ⟨(0, 1), by simp⟩ else ⟨(0, ![χ 1, -χ 0]), fun e => h (by
  have e := congrArg Prod.snd e
  funext k; fin_cases k
  exacts [neg_eq_zero.1 (congrFun e 1), congrFun e 0])⟩
/-- **A short salt.** The challenges do not depend on the statement, which is chosen after χ. -/
theorem shortSalt : 1 - 1 / 2 ^ 20 ≤ (system 4 Unit Long).sound (rom .closed Pt.law) (own (cheat (unseen 0) unseen 0)) :=
  wins (.inl inferInstance) (.inr rfl) (fun χ => by unfold unseen; split <;> simp)
    (fun χ => by unfold unseen; split <;> simp [*, mul_comm])
    (by simp [ind, show ∀ M, Cancels (ln := 4) (Salt := Unit) (Com := Long) (unseen 0) 0 M from fun _ _ _ => by simp [unseen]])
abbrev Mat := Rel.Mat (S := S 4 Long Unit) R
/-- The columns of the witness, as a map. -/
def cols (M : Mat) : (Fin 128 → K) →ₗ[K] Fin 4 → K := Matrix.mulVecLin fun r k => M r (.inl (.inl (.inl k)))
/-- Tags that cancel Δ² in every line. -/
def cancelling (M : Mat) (Δ : K) : Fin 128 → K := Function.invFun (cols M) fun r => -(M r (.inr (.inr ())) * Δ ^ 2)
theorem exists_vec {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ] (A : Matrix ρ κ K) (h : ¬ Function.Surjective A.mulVecLin) :
    ∃ y : ρ → K, y ≠ 0 ∧ ∀ k, ∑ r, y r * A r k = 0 := by
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mt LinearMap.range_eq_top.1 h))
  refine ⟨fun r => f (Pi.single r 1), fun e => f0 (LinearMap.pi_ext' fun r => LinearMap.ext_ring (congrFun e r)), fun k => ?_⟩
  have := LinearMap.mem_ker.1 (hf ⟨Pi.single k 1, rfl⟩)
  rw [LinearMap.pi_apply_eq_sum_univ] at this
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) this
  rw [mul_comm, smul_eq_mul, show (fun j => if r = j then 1 else 0) = Pi.single r (1 : K) from funext fun j => by
    simp [Pi.single_apply, eq_comm]]
  simp
theorem exists_row {M : Mat} (h : ¬ Cancels one cancelling M) :
    ∃ y ∈ Finset.univ.erase (0 : Fin 4 → K), (fun k => ∑ r, y r * M r (.inl (.inl (.inl k)))) = (0 : Fin 128 → K) := by
  obtain ⟨y, y0, hy⟩ := exists_vec (fun r k => M r (.inl (.inl (.inl k))) : Matrix (Fin 4) (Fin 128) K) fun e => h fun Δ r => by
    have := congrFun (Function.rightInverse_invFun e fun r => -(M r (.inr (.inr ())) * Δ ^ 2)) r
    rw [show one.1.1 = 1 from rfl, mul_one]
    exact add_eq_zero_iff_eq_neg.2 this
  exact ⟨y, Finset.mem_erase.2 ⟨y0, Finset.mem_univ _⟩, funext hy⟩
theorem rare_row {y : Fin 4 → K} (h : y ≠ 0) : mean (unif Mat)
    (fun M => ind ((fun k => ∑ r, y r * M r (.inl (.inl (.inl k)))) = (0 : Fin 128 → K))) = ((2 ^ 32) ^ 128)⁻¹ := by
  obtain ⟨r₀, h⟩ := Function.ne_iff.1 h
  let φ : Mat →+ (Fin 128 → K) := ⟨⟨fun M k => ∑ r, y r * M r (.inl (.inl (.inl k))), by ext; simp⟩,
    fun _ _ => by ext; simp [mul_add, Finset.sum_add_distrib]⟩
  have onto : Function.Surjective φ := fun v => ⟨Pi.single r₀ (Sum.elim (Sum.elim (Sum.elim (fun k => (y r₀)⁻¹ * v k) 0) 0) 0), by
    ext k
    refine (Finset.sum_eq_single r₀ (fun r _ n => ?_) fun n => (n (Finset.mem_univ _)).elim).trans ?_
    · rw [Pi.single_eq_of_ne n]; exact mul_zero _
    · rw [Pi.single_eq_same]; exact mul_inv_cancel_left₀ h _⟩
  refine (mean_map (unif Mat) φ fun v => ind (v = 0)).symm.trans ?_
  rw [Math.unif_map_hom φ onto, mean_ind_eq, unif_apply, Fintype.card_fun, card_K, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
/-- **Commitments dropped.** The seeds are chosen after the challenge. -/
theorem noCommitments : 1 - 1 / 2 ^ 20 ≤ (system 4 Long Unit).sound (rom .closed Pt.law) (own (cheat one (fun _ => one) cancelling)) := by
  refine wins (.inr fun _ => rfl) (.inl inferInstance) (fun _ => rfl) (fun _ => by simp [one]) ?_
  refine (mean_ind_mono _ fun M _ => exists_row).trans ((mean_ind_exists_le ..).trans ?_)
  rw [Finset.sum_congr rfl fun y hy => rare_row (Finset.mem_erase.1 hy).1, Finset.sum_const, nsmul_eq_mul]
  have : ((Finset.univ.erase (0 : Fin 4 → K)).card : ENNReal) ≤ (2 ^ 32) ^ 4 := by
    exact_mod_cast Finset.card_erase_le.trans (by simp [card_K])
  refine (mul_le_mul_left this _).trans ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.le_inv_iff_mul_le, mul_right_comm, ← pow_succ, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by norm_num))
/-- **The instance itself is sound,** against all programs with as many calls. -/
theorem sound (H : LeanExtracts) {G : Type} {RG : G → Type} (E : Env G RG) (B) (hB : Law.Calls Sum.isRight B 71) :
    (system 4 Long Long).sound (rom E Pt.law) B ≤ 1 / 2 ^ 20 := by
  have c : (2 ^ 256 : ℝ) ≤ card Long := by simp [ZMod.card]; norm_num
  refine ((H (F 4 Long Long) _ _ _ _ 0 (2 ^ 256) _ iso.injective graded boolean
    (fixed_reads (S := S 4 Long Long) (plain_flat _ _) say 0) (fixed_carries (S := S 4 Long Long) say) (by positivity)
    (.inr c) c c).simSound.sound (fun _ => rfl) G RG E B 71 hB).trans ?_
  have e := nv_eq (ln := 4) (Salt := Long) (Com := Long)
  simp only [roundErr, e]
  rw [show card (F 4 Long Long).S.K = 2 ^ 32 from card_K, card_Ch']
  norm_num
theorem cheat_calls (s₀ pick tag) : Law.Calls Sum.isRight
    (own (cheat (ln := ln) (Salt := Salt) (Com := Com) s₀ pick tag) : World (fun _ : Empty => Unit) _ _) 71 :=
  calls_own (brief_cheat s₀ pick tag).2.law
end Vrf.Vole.Toy
