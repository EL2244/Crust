import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Lattice.Proof.Lifts.Main
import Vrf.Lattice.Proof.Claims
import Vrf.Qrom.Rerand
import Vrf.Qrom.Played
import Vrf.Core.Proof.Tables
/-! # Step 6: the values become uniform -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Vrf.Core Vrf.Lattice.Streams Qrom Claims Subgaussian Vrf.Streams

theorem pi_comp {ι κ β : Type} [Fintype ι] [Fintype κ] (P : κ → PMF β) {f : ι → κ} (hf : Function.Injective f) :
    (Subgaussian.pi P).map (· ∘ f) = Subgaussian.pi fun i => P (f i) := by
  ext z
  let g (k : κ) (b : β) : ENNReal := ∏ i, if f i = k then ind (b = z i) else 1
  have e (y : κ → β) : ind (y ∘ f = z) = ∏ k, g k (y k) := by
    rw [Finset.prod_comm]
    simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true, funext_iff, ind, Fintype.prod_ite_zero, Finset.prod_const_one]
    exact if_congr .rfl rfl rfl
  rw [← mean_ind_eq, mean_map]
  simp only [e]
  rw [mean_pi_prod, pi_apply, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)), Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [g, Function.Embedding.coeFn_mk, hf.eq_iff, Finset.prod_ite_eq', Finset.mem_univ, if_true, mean_ind_eq]
  · intro k _ hk
    have : ∀ i, f i ≠ k := fun i e => hk (Finset.mem_map.2 ⟨i, Finset.mem_univ _, e⟩)
    simp [g, this]
theorem vecLaw_pi (p : PMF ℤ) (n : ℕ) : vecLaw p n = Subgaussian.pi fun _ => Subgaussian.pi fun _ : Fin 256 => p := by
  simp only [pi_eq_each]; rfl
theorem tern_small {n : ℕ} {k : Vec n} (h : k ∈ (vecLaw tern n).support) (l u) : |k l u| ≤ 1 := by
  rw [PMF.mem_support_iff, vecLaw_pi] at h
  have := Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (show ∏ l, ∏ u, tern (k l u) ≠ 0 from h) l (Finset.mem_univ _)) u (Finset.mem_univ _)
  obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 ((PMF.mem_support_iff ..).2 this)
  rw [← e, abs_le]; omega
instance someReply (P : Params) : ∀ x, Nonempty (Reply P x)
  | .inl _ => inferInstanceAs (Nonempty P.Stream)
  | .inr (.output _) | .inr (.act (.corrupt _)) => ⟨none⟩
  | .inr (.act (.prove ..)) => ⟨none, [], none, []⟩
/-- The real game, once the key and the shown value are drawn. -/
def realAt (T : Rerand.Setting) {Q : Type} {R : Q → Type} (D : T.Player R) (s : T.K × T.I) : Prog Q R Prop :=
  aside (fun _ : T.X => unif T.Y) <| (D s.2).via fun
    | .inl y => call (R := Two R _) (.inl y)
    | .inr (.hash x) => call (R := Two R _) (.inr x)
    | .inr (.request x) => (fun y => T.g x y (T.value s.1 y)) <$> call (R := Two R fun _ => T.Y) (.inr x)
open Rerand in
/-- `Rerand.Classical`, for a problem whose law differs in the noise alone. -/
theorem classical_with (T : Rerand.Setting) (χ : PMF (T.K × T.I × (Fin T.m → T.V)))
    (same : χ.map (fun s => (s.1, s.2.1)) = T.χ.map fun s => (s.1, s.2.1)) {Q : Type} {R : Q → Type} {E : Env Q R} {a} {D : T.Player R}
    {j q d c n : ℕ} {τ η : ℝ} (tab : Quantum.Tabled E a) (fit : T.Fits D a false j q d c) (sound : { T with χ }.Sound false τ) (rare : T.Rare η)
    (req : T.Requests D n) : let e := n * η + Rerand.loss j q d c (T.leftover + τ) + Rerand.loss j q d c T.leftover
    T.real E D - T.ideal E D ≤ { T with χ }.lwe E ((T.reduction R (some True)).run D) + e ∧
    T.ideal E D - T.real E D ≤ -{ T with χ }.lwe E ((T.reduction R (some False)).run D) + e := by
  have one (p : PMF (T.K × T.I × (Fin T.m → T.V))) : E.law (sample p >>= fun s => realAt T D (s.1, s.2.1)) =
      (p.map fun s => (s.1, s.2.1)).bind fun r => E.law (realAt T D r) := by rw [Env.law_sample_seq, PMF.bind_map]; rfl
  have e : T.real E D = E.Pr (sample χ >>= fun s => realAt T D (s.1, s.2.1)) :=
    congrArg (fun p : PMF Prop => (p True).toReal) ((one T.χ).trans (same ▸ (one χ).symm))
  rw [e]
  clear one e
  have := fun D fit req => Rerand.classical { T with χ } Q R E a D j q d c tab fit τ η n sound rare req
  revert D
  revert this
  -- The two settings give the same types and code once the matches on calls are unfolded.
  delta realAt realAt.match_1 Setting.real Setting.ideal Setting.Fits Setting.Requests Layer.run Setting.reduction Setting.marks Setting.Player
    Setting.Reply Setting.real.match_1 Setting.ideal.match_1 Setting.reduction.match_1 Setting.Reply.match_1
  exact id
variable (S : Step6) [NeZero S.P.q]
omit [NeZero S.P.q] in
theorem pos_injective (h : Claims.Fits S.P) : Function.Injective (Step6.pos S.P) := fun i j e => by
  have m : S.P.m ≤ 8 := Nat.le_of_dvd (by norm_num) h.1
  have := congrArg Fin.val e
  simp only [Step6.pos, Fin.val_ofNat] at this
  exact Fin.ext (by omega)
def chi (e : PMF (Fin (S.P.bind + S.M) → Ring S.Q')) : PMF (S.Wide × Instance S.Q' S.P.bind S.P.n6 × (Fin S.M → S.Low)) := do
  let s ← ternaryVec _ _; let e ← e; let M ← unif (Matrix _ _ (Ring S.Q'))
  pure (s, (M, M.mulVec s + fun i => e (.castAdd _ i)), fun n => S.shown (e (.natAdd _ n)))
/-- The setting `rerand`, with the noise `e`. -/
abbrev noised (e : PMF (Fin (S.P.bind + S.M) → Ring S.Q')) : Rerand.Setting := { S.rerand with χ := chi S e }
variable (ψ : PMF ℤ)
def graded : PMF (Vec (S.P.bind + S.M)) :=
  Subgaussian.pi fun i => Subgaussian.pi fun _ : Fin 256 => if i.val < S.P.bind then tern else ψ
omit [NeZero S.P.q] in
theorem noise_eq : S.noise ψ = (graded S ψ).map (modq _) := by
  simp only [Step6.noise, graded, pi_eq_each]; exact congrArg _ (pi_eq_each _).symm
omit [NeZero S.P.q] in
theorem noise_top : (S.noise ψ).map (fun e i => e (.castAdd _ i)) = ternaryVec S.Q' S.P.bind := by
  have b := pi_comp (fun i : Fin (S.P.bind + S.M) => Subgaussian.pi fun _ : Fin 256 => if i.val < S.P.bind then tern else ψ)
    (Fin.castAdd_injective S.P.bind S.M)
  simp only [Fin.val_castAdd, Fin.is_lt, if_true] at b
  rw [noise_eq, ternaryVec, vecLaw_pi, ← b, PMF.map_comp]; exact (PMF.map_comp (· ∘ Fin.castAdd S.M) (graded S ψ) (modq S.Q')).symm
/-- The key and the whole samples do not depend on ψ. -/
theorem head_law : (noised S (S.noise ψ)).χ.map (fun s => (s.1, s.2.1)) = S.rerand.χ.map fun s => (s.1, s.2.1) := by
  have one (ψ) : (chi S (S.noise ψ)).map (fun s => (s.1, s.2.1)) =
      (ternaryVec _ _).bind fun s => (ternaryVec S.Q' S.P.bind).bind fun e => (unif _).map fun M => (s, M, M.mulVec s + e) := by
    refine ext_mean fun φ => ?_
    rw [← noise_top S ψ]
    simp only [chi, mean_map, mean_bind, mean_bind', mean_pure']
  refine (one ψ).trans ((one tern).symm.trans ?_)
  rw [noise_tern]; rfl
theorem secret_law (ok : Ok S.P) : (chi S (S.noise ψ)).map (fun s =>
    ((fun l => .of fun u => (s.1 l u).valMinAbs : Vec S.P.n6), s.2.2)) = S.secretWith ψ := by
  have big : 2 < S.Q' := ok.big.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have low : (graded S ψ).map (fun e (j : Fin S.M) i => e (.natAdd _ j) (Step6.pos S.P i)) =
      Subgaussian.pi fun _ => Subgaussian.pi fun _ => ψ := by
    have a := pi_comp (fun _ : Fin 256 => ψ) (pos_injective S ok.fits)
    have b := pi_comp (fun i : Fin (S.P.bind + S.M) => Subgaussian.pi fun _ : Fin 256 => if i.val < S.P.bind then tern else ψ)
      (Fin.natAdd_injective S.M S.P.bind)
    simp only [Fin.val_natAdd, add_lt_iff_neg_left, Nat.not_lt_zero, if_false] at b
    rw [← a, pi_map, ← b, PMF.map_comp]; rfl
  refine ext_mean fun φ => ?_
  simp only [Step6.secretWith, ← low, chi, noise_eq, ternaryVec, mean_map, mean_bind, mean_bind', mean_pure', mean_const]
  rw [show (Subgaussian.pi fun _ => Subgaussian.pi fun _ : Fin 256 => Leftover.ternary) = vecLaw tern S.P.n6 from (vecLaw_pi ..).symm]
  refine mean_congr _ fun k hk => mean_congr _ fun e _ => congrArg φ (Prod.ext (funext fun l => funext fun u => ?_) rfl)
  have := abs_le.1 (tern_small hk l u)
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, show _ < k l u * 2 by omega, show k l u * 2 ≤ _ by omega⟩
theorem dot_scalars (s b : S.Wide) : S.rerand.dot s b = Leftover.scalars (Step6.pos S.P) (fun l => .of fun u => (s l u).valMinAbs) b := by
  have e (l) : Digest.Poly.map (Int.castRingHom (ZMod S.Q')) (.of fun u => (s l u).valMinAbs) = s l := funext fun u => ZMod.coe_valMinAbs _
  funext i
  simp only [Leftover.scalars, e, mul_comm (b _)]; rfl
omit [NeZero S.P.q] in
theorem shown_onto (h : Claims.Fits S.P) : Function.Surjective S.shown := fun v =>
  ⟨Function.extend (Step6.pos S.P) v 0, funext fun _ => (pos_injective S h).extend_apply ..⟩
theorem lwe_term (h : Claims.Fits S.P) (v : Prop) (D : Player S.P Prop) :
    (noised S (S.noise ψ)).lwe (rom S.P) ((S.rerand.reduction _ (some v)).run (S.around.run D)) = S.termWith ψ v D := by
  refine .trans ?_ (Rerand.module (Ring S.Q') _ S.Low _ _ _ Input _ _ _ _ _ _ (ternaryVec S.Q' S.P.n6) (S.noise ψ) id
    S.shown S.rerand.hash S.rerand.guess S.rerand.value S.rerand.g S.rerand.fragile S.rerand.near (rom S.P) _ (shown_onto S h))
  have : S.rerand.μ = (do pure (← unif _, id (← unif _)) : PMF (Instance S.Q' S.P.bind S.P.n6)) := unif_prod
  simp only [Rerand.Setting.lwe, this]; rfl
theorem around_fair {D : Player S.P Prop} {q d h N : ℕ} (F : Fair S.P D q d h N) :
    S.rerand.Fits (S.around.run D) all false 1 q d (h + 2 * N) ∧ S.rerand.Requests (S.around.run D) N := by
  refine ⟨fun z => ?fit, fun z => ?req⟩
  case fit =>
    refine ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (Qrom.around _ _ _ _ _ _ _ _ D S.around _ _ _ _ 1 q d h 1 0 ((1 + 1) * N) 0 F.1 ?_ (fun z => ?_)
      fun _ _ => trivial)).1 z |>.mono le_rfl le_rfl le_rfl (by omega)
    · rintro (p | c) s a
      · refine ⟨_, Lifts.lookup_reads ?_ s.2, rfl⟩
        refine ⟨rfl, Nat.zero_le _, fun σ => ?_⟩
        dsimp only [Prog.bind]
        split
        exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
      · cases a
    · unfold Step6.around
      refine Lifts.own F.2 (fun j => ?_) (Lifts.request_calls (fun _ _ => ?one) (fun _ _ _ => ?two) fun _ _ => Hop.calls_one _) z
      · exact Hop.calls_add (n := 0) (m := 0) (Lifts.left_free (fun _ => rfl) _) fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
      all_goals
        refine ⟨Nat.zero_le _, fun σ => ?_⟩
        dsimp only [Prog.bind]
        split
        exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  case req =>
    unfold Step6.around
    refine Law.calls_mono (n := 0 + N) (Lifts.simCode_requests (fun j => ?_) (fun _ _ => ?_) (fun _ _ => ?_) F.2 z) ?_
    · exact Hop.calls_add (n := 0) (m := 0) (Lifts.left_free (fun _ => rfl) _) fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
    · refine ⟨le_rfl, fun σ => ?_⟩
      dsimp only [Prog.bind]
      split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    · exact Hop.calls_one _
    · omega
theorem gain_mono {q d h : ℕ} {ε ε' : ℝ} (l : ε ≤ ε') : gain q d h ε ≤ gain q d h ε' := by unfold gain; gcongr
theorem premises (ok : Ok S.P) {lucky twice : ℕ} (H : S.Bears ψ lucky twice) :
    (noised S (S.noise ψ)).Sound false (1 / 2 ^ lucky) ∧ S.rerand.leftover ≤ 1 / 2 ^ (4 * S.P.T + 1) := by
  have := meetsWith S H S.Wide (Instance S.Q' S.P.bind S.P.n6) Input (Option Bytes × Bytes) (chi S (S.noise ψ)) S.rerand.μ S.rerand.dot
    (fun s l => .of fun u => (s l u).valMinAbs) (fun _ _ claim digits => (claim, digits)) (secret_law S ψ ok) fun s _ b => dot_scalars S s.1 b
  have e : S.setting (K := S.Wide) (I := Instance S.Q' S.P.bind S.P.n6) (X := Input) (chi S (S.noise ψ)) S.rerand.μ S.rerand.dot
    (fun s l => .of fun u => (s l u).valMinAbs) (fun _ _ claim digits => (claim, digits)) = noised S (S.noise ψ) := by
    delta noised Step6.rerand Step6.setting; rfl
  have l (T : Rerand.Setting) (χ) : { T with χ }.leftover = T.leftover := rfl
  rw [e] at this
  exact ⟨this.1, l S.rerand _ ▸ this.2.2⟩
theorem mixed : Mixed := by
  intro S _ D q d h N ok F ψ lucky twice H ε
  obtain ⟨sound, left⟩ := premises S ψ ok H
  have B0 : 0 ≤ S.B := by unfold Step6.B; positivity
  have rare' : S.rerand.Rare (fragile S.P S.B : ℚ) := ⟨le_trans ENNReal.toReal_nonneg (rare _ ok.fits _ B0), fun _ _ => rare _ ok.fits _ B0⟩
  obtain ⟨fit, req⟩ := around_fair S F
  have := classical_with S.rerand _ (head_law S ψ) (E := rom S.P) (Core.Proof.whole_tabled (Core.Proof.whole_random _) all) fit sound rare' req
  have loss (ε) : Rerand.loss (1 : ℕ) q d (h + 2 * N : ℕ) ε = 2 * gain q d (h + 2 * N) ε := by simp [Rerand.loss, gain]
  dsimp only at this
  rw [lwe_term S ψ ok.fits, lwe_term S ψ ok.fits, loss, loss] at this
  have a : gain q d (h + 2 * N) (S.rerand.leftover + 1 / 2 ^ lucky) ≤ gain q d (h + 2 * N) (ε + 1 / 2 ^ lucky) :=
    gain_mono (add_le_add_left left _)
  have b : gain q d (h + 2 * N) S.rerand.leftover ≤ gain q d (h + 2 * N) ε := gain_mono left
  have c := (le_abs_self (S.termWith ψ True D)).trans (le_max_left _ |S.termWith ψ False D|)
  have e := (neg_le_abs (S.termWith ψ False D)).trans (le_max_right |S.termWith ψ True D| _)
  rw [abs_sub_le_iff]
  constructor <;> linarith [this.1, this.2]
end Vrf.Lattice.Secrecy
