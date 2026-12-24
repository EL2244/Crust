import Vrf.Qrom.Witness.Rerand
import Quantum.Witness.MoreBase
/-! # Pins and further controls for rerandomisation -/
noncomputable section
namespace Vrf.Qrom.Rerand.Witness
open Classical Common Quantum Vrf.Core
open scoped ENNReal

/-- Inputs, hash values and values lie modulo 16. The value is the hash value, a request shows it, and it is fragile where it
equals the input. -/
abbrev ring (guess : ZMod 16 × ZMod 16 → ZMod 16) : Setting := {
  K := Unit, I := Unit, B := ZMod 16, V := ZMod 16, C := Unit, Y := ZMod 16, W := ZMod 16, X := ZMod 16, Z := ZMod 16, m := 16
  χ := pure ((), (), 0), μ := pure (), dot _ := .id _, hash _ := id, guess _ := guess, value _ := id
  g _ _ := id, fragile x _ := (· = x), near := Eq }
/-- Asks `c`, then `c'`, and says whether the answers are equal. -/
def twice (guess) (c c' : Ask (ZMod 16)) : (ring guess).Player None := fun _ =>
  let read : (c : Ask (ZMod 16)) → (ring guess).Reply c → ZMod 16 | .hash _, y => y | .request _, z => z
  .ask (.inr c) fun r => .ask (.inr c') fun r' => .ret (read c r = read c' r')
/-- **The games.** A real request reads the hash value of its input. An ideal one does not, repeats at one input, and is fresh
at another. -/
def Games : Prop := ∀ guess, let S := ring guess
  S.real .closed (twice guess (.hash 0) (.request 0)) = 1 ∧ S.ideal .closed (twice guess (.hash 0) (.request 0)) = 1 / 16 ∧
  S.ideal .closed (twice guess (.request 0) (.request 0)) = 1 ∧ S.ideal .closed (twice guess (.request 0) (.request 1)) = 1 / 16
/-- **The counts.** A call of `H` is no request, and both count as calls. -/
def Counts : Prop := ∀ guess n, ((ring guess).Requests (twice guess (.hash 0) (.request 0)) n ↔ 1 ≤ n) ∧
  ∀ all, let A : (ring guess).Circuit None := ⟨bare, fun _ => 1, fun _ => .ask (.inr (.hash 0)) fun _ => .ask (.inr (.request 0)) fun _ => .ret True⟩
  (ring guess).Keeps A (fun _ => true) all 0 0 0 n ↔ 2 ≤ n
/-- One call in superposition, whose answer is dropped. -/
def query (S : Setting) (c : Unit ⊕ Ask S.X) : S.Circuit fun _ : Unit => Unit :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .layer Finset.univ (fun _ => .ask c fun _ => .ret ()) (.ret True)⟩
/-- **Superposition.** `H` may be called so also where requests are classical. A call below may if `a` marks it, and it does not
count in `j`. -/
def Marks : Prop := ∀ (S : Setting) a all j q d c, (∀ x, S.Keeps (query S (.inr (.hash x))) a all j q d c ↔ 1 ≤ j ∧ 1 ≤ q ∧ 1 ≤ d) ∧
  (S.Keeps (query S (.inl ())) a all j q d c ↔ a () ∧ 1 ≤ q ∧ 1 ≤ d)
/-- **Rarity is a bound on each input.** Each value is fragile at some input, and the premises hold at 1/16 and no lower. -/
def EachInput : Prop := let S := ring Prod.snd
  (∀ all, S.Sound all 0) ∧ (∀ w, ∃ x, ∀ y, S.fragile x y w) ∧ ∀ η, (S.Rare η ↔ 1 / 16 ≤ η) ∧ (S.RareAtKeys η 0 ↔ 1 / 16 ≤ η)
/-- **The coin must be exact.** If the guess is the hash value, it is the true value on all samples. Then `exact` alone fails, the
reduction gains nothing, and the player gains 15/16. -/
def NeedsExact : Prop := let S := ring Prod.fst; let D := twice Prod.fst (.hash 0) (.request 0)
  (∀ x y w w', S.near w w' → S.g x y w = S.g x y w') ∧ (∀ k t u, S.near (S.value k (S.pair t u).1) (S.pair t u).2) ∧ (∀ all τ, ¬ S.Sound all τ) ∧
  S.RareAtKeys (1 / 16) 0 ∧ (∀ all, S.Fits D (fun _ => true) all 0 0 0 2) ∧ S.lwe .closed ((S.reduction None none).run D) = 0 ∧
  loss 0 0 0 2 (1 / 16 + S.leftover) + loss 0 0 0 2 S.leftover < S.real .closed D - S.ideal .closed D
/-- **The second sign.** The player that says the opposite loses 15/16, and its reduction loses at least 1/2. -/
def Minus : Prop := let S := toy 10 (pure 0) Eq ⊥
  let D : S.Player None := fun _ => .ask (.inr (.request ())) fun z => .ret (z ≠ 0)
  S.ideal .closed D - S.real .closed D = 15 / 16 ∧ S.lwe .closed ((S.reduction None (some False)).run D) ≤ -(1 / 2)
/-- **The term for queries.** A circuit makes its one request in a layer and measures whether the answer is 0. It makes no
classical call, the samples are hard and `β = 0`, so the term of `loss` in `q d` alone covers its gain. -/
def NeedsLayers : Prop := let S := toy 10 (unif _) ⊤ ⊤
  let A : S.Circuit None := ⟨More.reg Unit 1, More.point (fun _ => (), 0, ()), fun _ => .layer Finset.univ
    (fun _ => .ask (.inr (.request ())) fun z => .ret (if z = 0 then 0 else 1)) (.act 1 (More.tiltOp 1) fun o => .ret (o = 0))⟩
  S.Keeps A (fun _ => true) true 1 1 1 0 ∧ Hard S ∧ S.Sound true 0 ∧ S.RareAtKeys 1 0 ∧
    S.real .closed A.shadow - S.ideal .closed A.shadow = 15 / 16
/-- **All premises of `Page` with content.** Modulo `2^160`, in rank 2, with Gaussian noise of width 1 and the top bit, `η = 2^-148`
and `β = 0`. So at work `2^128` the bounds are `2^-59` for `2^64` classical requests, and `2^-8` for requests in superposition. -/
def PageDeep : Prop := let V := ZMod (2 ^ 160); let ι : (Fin 1 → ℤ) →+ V := (Int.castAddHom V).comp (Pi.evalAddMonoidHom _ 0)
  let χ : PMF (V × Unit × (Fin (480 + 512) → Fin 1 → ℤ)) := (unif V).bind fun k =>
    (Subgaussian.pi fun _ : Fin (480 + 512) × Fin 1 => gauss 1).map fun e => (k, (), Function.curry e)
  let dot (k : V) : V × V →+ V := (AddMonoidHom.id V).coprod (.mulLeft k)
  let g (w : V) := decide (w.val < 2 ^ 159)
  let fragile (w : V) := w.val < 700 ∨ (2 ^ 159 - 700 ≤ w.val ∧ w.val < 2 ^ 159 + 700) ∨ 2 ^ 160 - 700 ≤ w.val
  Fintype.card ((V × V) × V) ≤ 2 ^ 480 ∧ Subgaussian.Proxy χ (fun s (i : Fin (480 + 512) × Fin 1) => s.2.2 i.1 i.2) (1 ^ 2) ∧
  (∀ w δ, ¬ fragile w → (∀ i, |(δ i : ℝ)| ≤ 20 * 1 * √((480 : ℕ) + 512)) → g (w + ι δ) = g w) ∧
  Core.mass (unif V) {w | fragile w} ≤ 1 / 2 ^ 148 ∧ Core.mass χ {s | ¬ Function.Surjective (dot s.1)} ≤ 0 ∧
  (∀ k, ¬ Function.Injective (dot k)) ∧ g 0 ≠ g (2 ^ 159 : ℕ) ∧
  let S := page ι χ (pure ()) dot (fun _ : ℕ => g) (fun _ => fragile) (20 * 1 * √((480 : ℕ) + 512))
  ∀ (A : S.Circuit None) (q d h : ℕ), let D := A.shadow; let gap := S.real .closed D - S.ideal .closed D
  (A.Caps (S.marks all false) 1 q d h → S.Requests D (2 ^ 64) → work q d (h + (2 ^ 64 : ℕ)) ≤ 2 ^ 128 →
    gap ≤ S.lwe .closed ((S.reduction None (some True)).run D) + 1 / 2 ^ 59) ∧
  (A.Caps (S.marks all true) 1 q d h → work q d h ≤ 2 ^ 128 → |gap - S.lwe .closed ((S.reduction None none).run D)| ≤ 1 / 2 ^ 8)
/-- **Module-LWE with a shown part.** One sample modulo 16 is shown whole, and of the others the low bit. -/
def Shown : Prop := let A := ZMod 16; let π := (ZMod.castHom (show 2 ∣ 16 by decide) (ZMod 2)).toAddMonoidHom
  Function.Surjective π ∧ ∀ k m (χ : PMF (Fin k → A)) (ψ : PMF (Fin (1 + m) → A)) P, Setting.lwe {
    K := Fin k → A, I := Matrix (Fin 1) (Fin k) A × (Fin 1 → A), B := Fin k → A, V := ZMod 2, C := Unit, Y := Unit, W := Unit, X := Unit
    Z := Unit, m, hash _ _ := (), guess _ _ := (), value _ _ := (), g _ _ _ := (), fragile := ⊥, near := ⊤
    χ := do let s ← χ; let e ← ψ; let M ← unif (Matrix (Fin 1) (Fin k) A)
            pure (s, (M, M.mulVec s + fun i => e (.castAdd m i)), fun n => π (e (.natAdd 1 n)))
    μ := do pure (← unif _, ← unif _), dot s := π.comp (dotProductBilin A A s).toAddMonoidHom } .closed P =
  mlweShown .closed χ ψ (fun u => (fun i => u (.castAdd m i), fun n => π (u (.natAdd 1 n)))) fun z =>
    P ((z.1.submatrix (.castAdd m) id, z.2.1), fun n => (z.1 (.natAdd 1 n), z.2.2 n))
def Pins : Prop := Shown ∧ Games ∧ Counts ∧ Marks ∧ EachInput ∧ NeedsExact ∧ Minus ∧ NeedsLayers ∧ PageDeep

theorem law_play (S : Setting) (stop f ν) (p : Asks None S.Reply Prop) : Env.closed.law (S.play stop f ν p) True =
    Quantum.mean Env.closed.answer (low (fun _ : S.X => ν) (run S.rd (S.up stop) f p False) fun _ => none) () fun r => ind r.1 := by
  rw [← mean_ind_true, Setting.play, aside_eq_low]
  exact (Common.mean_bind ..).trans ((mean_pure ..).trans (Common.mean_map ..))
theorem law_two (S : Setting) (ν) (c c' : Ask S.X) (φ : S.Reply c → S.Reply c' → Prop) : Env.closed.law (S.play none (fun a _ => a) ν
    (R := None) (.ask (.inr c) fun r => .ask (.inr c') fun r' => .ret (φ r r'))) True = Common.mean ν fun u =>
      if c'.point = c.point then ind (φ (S.rd c u) (S.rd c' u)) else Common.mean ν fun u' => ind (φ (S.rd c u) (S.rd c' u')) := by
  rw [law_play]
  refine (congrArg (Quantum.mean Env.closed.answer · () fun r => ind r.1) (low_none (fun _ : S.X => ν) (z := c.point)
    (fun u => .ask (.inr c'.point) fun u' => .ret (φ (S.rd c u) (S.rd c' u'))) rfl)).trans
    ((Quantum.mean_draw ..).trans (tsum_congr fun v => congrArg _ ?_))
  split_ifs with e
  · rw [low_some (v := v) _ _ (by rw [e]; exact Function.update_self ..)]; exact Quantum.mean_ret ..
  · rw [low_none _ _ (upd_ne e ..)]
    exact (Quantum.mean_draw ..).trans (tsum_congr fun v' => congrArg _ (Quantum.mean_ret ..))
theorem law_hash (guess ν i) : Env.closed.law ((ring guess).play none (fun a _ => a) ν (twice guess (.hash 0) (.request 0) i)) True =
    Common.mean ν fun u => ind (u.1 = u.2) := (law_two ..).trans (congrArg _ (funext fun _ => if_pos rfl))
theorem law_again (guess ν i) : Env.closed.law ((ring guess).play none (fun a _ => a) ν (twice guess (.request 0) (.request 0) i)) True =
    Common.mean ν fun u => ind (u.2 = u.2) := (law_two ..).trans (congrArg _ (funext fun _ => if_pos rfl))
theorem law_apart (guess ν i) : Env.closed.law ((ring guess).play none (fun a _ => a) ν (twice guess (.request 0) (.request 1) i)) True =
    Common.mean ν fun u => Common.mean ν fun u' => ind (u.2 = u'.2) :=
  (law_two ..).trans (congrArg _ (funext fun _ => if_neg (show ¬ (1 : ZMod 16) = 0 by decide)))
theorem games : Games := by
  intro guess S
  have flip (a : ZMod 16) : Common.mean (unif (ZMod 16)) (fun b => ind (a = b)) = 16⁻¹ := by
    simp only [@eq_comm _ a, mean_ind_eq, unif_apply]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Setting.real_eq, mean_congr _ fun _ _ => law_hash ..]
    simp [Setting.truth, Common.mean_map, Common.mean_const, S]
  · rw [Setting.ideal_eq, mean_congr _ fun _ _ => law_hash ..]
    simp only [S, mean_unif_prod, flip, Common.mean_const]; norm_num
  · rw [Setting.ideal_eq, mean_congr _ fun _ _ => law_again ..]
    simp [Common.mean_const]
  · rw [Setting.ideal_eq, mean_congr _ fun _ _ => law_apart ..]
    simp only [S, mean_unif_prod, flip, Common.mean_const]; norm_num
theorem counts : Counts := fun guess n =>
  ⟨⟨fun h => (((h ()).2 0).1 :), fun h _ => ⟨Nat.zero_le _, fun _ => ⟨h, fun _ => trivial⟩⟩⟩, fun all =>
    ⟨fun h => by have a := (h.2 ()).1; have b := ((h.2 ()).2 0).1; simp at a b; omega, fun h =>
      ⟨⟨mass_bare, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ => ⟨by simp; omega, fun _ => ⟨by simp; omega, fun _ => trivial⟩⟩⟩⟩⟩
theorem marks : Marks := by
  intro S a all j q d c
  have one (c) : Quantum.mass (query S c).start = 1 := by simp [query, Quantum.mass]; rfl
  exact ⟨fun x => ⟨fun h => ⟨((h.1.2 S.μ.support_nonempty.some).1 ()).2.1, (h.1.2 S.μ.support_nonempty.some).2.1,
      (h.1.2 S.μ.support_nonempty.some).2.2.1⟩,
    fun h => ⟨⟨one _, fun _ => ⟨fun _ => ⟨rfl, h.1, fun _ => trivial⟩, h.2.1, h.2.2, trivial⟩⟩, fun _ => Live.all _ fun _ => trivial⟩⟩,
    fun h => ⟨((h.1.2 S.μ.support_nonempty.some).1 ()).1, (h.1.2 S.μ.support_nonempty.some).2.1, (h.1.2 S.μ.support_nonempty.some).2.2.1⟩,
    fun h => ⟨⟨one _, fun _ => ⟨fun _ => ⟨h.1, Nat.zero_le _, fun _ => trivial⟩, h.2.1, h.2.2, trivial⟩⟩, fun _ => Live.all _ fun _ => trivial⟩⟩
theorem point (x : ZMod 16) : Core.mass (unif (ZMod 16)) {w | w = x} = 1 / 16 := by
  rw [Core.mass, ← mean_ind, mean_ind_eq, unif_apply]; simp
theorem keys (guess) (η : ℝ) : (ring guess).RareAtKeys η 0 ↔ 1 / 16 ≤ η := by
  refine ⟨fun h => by_contra fun u => ?_, fun h => ⟨by linarith, mass_none _ fun _ _ ⟨x, u⟩ => u.not_ge ((point x).trans_le h)⟩⟩
  have := h.2
  rw [Core.mass, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun s _ => by exact ⟨0, (not_le.1 u).trans_eq (point 0).symm⟩] at this
  norm_num at this
theorem eachInput : EachInput := by
  refine ⟨fun all => ⟨ext_mean fun φ => ?_, fun _ _ _ _ h _ => h, le_of_eq ?_⟩, fun w => ⟨w, fun _ => rfl⟩, fun η =>
    ⟨⟨fun h => (point 0).ge.trans (h.2 0 0), fun h => ⟨by linarith, fun x _ => (point x).trans_le h⟩⟩, keys _ η⟩⟩
  · rw [Common.mean_map, mean_unif_prod]; exact Common.mean_const (unif Unit) (Common.mean (unif (ZMod 16 × ZMod 16)) φ)
  · rw [Core.mass, ← mean_ind]
    simp [Setting.pair, Setting.noisy, Prod.snd_sum, Prod.fst_sum, apply_ite Prod.snd, apply_ite Prod.fst]
theorem needsExact : NeedsExact := by
  unfold NeedsExact
  intro S D
  obtain ⟨a, b, -⟩ := games Prod.fst
  refine ⟨fun _ _ _ _ h => h, fun _ _ _ => rfl, fun all τ h => ?_, (keys _ _).2 le_rfl,
    fun all i => .classical ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩, ?_, ?_⟩
  · have : ((0, 1) : ZMod 16 × ZMod 16) ∈ (unif (S.Y × S.W)).support := by simp
    rw [← h.exact, PMF.support_map] at this
    obtain ⟨u, -, e⟩ := this
    exact absurd ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)) (by decide)
  · rw [Setting.lwe_eq, show Setting.fin none = fun a _ => a by funext a s; simp [Setting.fin], mean_congr _ fun _ _ => law_hash ..,
      mean_congr _ fun _ _ => law_hash ..]
    simp [Setting.cell, Common.mean_map, Setting.pair, S, Common.mean_const]
  · have : √((Fintype.card (ZMod 16 × ZMod 16) : ℝ) / 2 ^ 16) ≤ 1 / 16 := Real.sqrt_le_iff.2 ⟨by norm_num, by simp; norm_num⟩
    rw [a, b]; simp only [loss, Setting.leftover, zero_mul, Real.sqrt_zero]; linarith
theorem minus : Minus := by
  unfold Minus
  intro S D
  have law (ν i) : Env.closed.law (S.play none (fun a _ => a) ν (D i)) True = Common.mean ν fun z => ind (z.2 ≠ 0) := by
    rw [law_play]
    exact (congrArg (Quantum.mean Env.closed.answer · () fun r => ind r.1) (low_none (fun _ : Unit => ν) (z := ())
      (fun v => .ret (v.2 ≠ 0)) rfl)).trans ((Quantum.mean_draw ..).trans (tsum_congr fun v => congrArg _ (Quantum.mean_ret ..)))
  have rest : (Common.mean (unif (ZMod 16)) fun w => ind (w ≠ 0)).toReal = 15 / 16 := by
    have := congrArg ENNReal.toReal (mean_ind_add_not (unif (ZMod 16)) (· = 0))
    rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind_eq, unif_apply] at this
    norm_num at this ⊢; linarith
  have gap : S.ideal .closed D - S.real .closed D = 15 / 16 := by
    rw [Setting.real_eq, Setting.ideal_eq]
    simp only [law, Setting.truth, Common.mean_map, mean_unif_prod, Common.mean_const]
    simpa [S, Common.mean_const] using rest
  have calls (c : Empty ⊕ Ask Unit → Bool) (i) : Law.Calls c (D i) 1 := ⟨by cases c _ <;> simp, fun _ => trivial⟩
  have := (classical _ _ _ .closed _ D _ _ _ _ (Puncture.tabled_still (a := fun _ => true) fun x => x.elim)
    (fun i => .classical (calls _ i)) 0 0 1 (clean ..) (rare ..).1 (calls _)).2
  have l := (gains 10 (pure 0) Eq ⊥).2.2.2 rfl
  simp only [add_zero, mul_zero, Nat.cast_zero, Nat.cast_one] at this
  exact ⟨gap, by linarith⟩
theorem needsLayers : NeedsLayers := by
  unfold NeedsLayers
  intro S A
  have keep := More.tilt_keeps (S := More.reg Unit 1) zero_le_one le_rfl
  have b (z) : born (S := More.reg Unit 1) (More.tiltOp 1) (More.point z) = .pure (if ∃ i, z.2.1 i ≠ 0 then 1 else 0) :=
    PMF.ext fun o => (born_apply keep (More.point_ne z) o).trans (by
      rw [More.mass_point, div_one, More.mass_diagonal]
      by_cases e : ∃ i, z.2.1 i ≠ 0 <;> simp only [e, if_true, if_false] <;> fin_cases o <;> simp)
  have sh (i) : A.shadow i = .ask (.inr (.request ())) fun z => .draw (PMF.pure (if z = 0 then (0 : Fin 2) else 1)) fun o => .ret (o = 0) := by
    refine (More.layer_unit ..).trans (congrArg (Prog.ask _) (funext fun z => ?_))
    refine (congrArg (Tree.shadow _) (More.shift_point ..)).trans (congrArg (Prog.draw · _) ((b _).trans (congrArg _ ?_)))
    by_cases e : z = 0 <;> simp [e]
  have law (ν i) : Env.closed.law (S.play none (fun a _ => a) ν (A.shadow i)) True = Common.mean ν fun z => ind (z.2 = 0) := by
    rw [sh, law_play]
    refine (congrArg (Quantum.mean Env.closed.answer · () fun r => ind r.1) (low_none (fun _ : Unit => ν) (z := ())
      (fun v => .draw (PMF.pure (if v.2 = 0 then (0 : Fin 2) else 1)) fun o => .ret (o = 0)) rfl)).trans
      ((Quantum.mean_draw ..).trans (tsum_congr fun v => congrArg _ ((Quantum.mean_draw ..).trans ((tsum_pure_mul' ..).trans
        ((Quantum.mean_ret ..).trans (ind_congr ?_))))))
    by_cases e : v.2 = 0 <;> simp [e]
  obtain ⟨⟨g, h, s, -, r, -⟩, -⟩ := needed true
  refine ⟨⟨⟨More.mass_point _, fun _ => ⟨fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, le_rfl, le_rfl, keep, fun _ => trivial⟩⟩,
    fun _ => Live.all _ fun _ _ _ => trivial⟩, h, s, r, .trans ?_ g.2.2.1⟩
  simp only [Setting.real_eq, Setting.ideal_eq, law, S, law_ask]
theorem proxy {K : Type} (κ : PMF K) (m : ℕ) : Subgaussian.Proxy (κ.bind fun k => (Subgaussian.pi fun _ : Fin m × Fin 1 => gauss 1).map
    fun e => (k, (), Function.curry e)) (fun s (i : Fin m × Fin 1) => s.2.2 i.1 i.2) (1 ^ 2) := fun a => by
  rw [Common.mean_bind]
  refine (Common.mean_mono _ fun _ _ => ?_).trans (Common.mean_const ..).le
  exact (Common.mean_map ..).trans_le ((Subgaussian.proxy_gauss one_pos).pi a)
theorem pageDeep : PageDeep := by
  unfold PageDeep
  intro V ι χ dot g fragile
  suffices u : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ by
    refine ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2, fun A q d h => ?_⟩
    obtain ⟨a, b⟩ := pageClaim V Unit (V × V) V ℕ Bool Empty None 480 1 ι χ (pure ()) dot (fun _ => g) (fun _ => fragile) 1 (1 / 2 ^ 148)
      u.1 (by norm_num) one_pos (by positivity) u.2.1 (fun _ => u.2.2.1) (fun _ => u.2.2.2.1) .closed all A q d h
      (Puncture.tabled_still fun x => x.elim)
    refine ⟨fun c r w => (a _ c r w).1.trans ?_, fun c w => (b 0 c w u.2.2.2.2.1).trans ?_⟩
    · rw [add_assoc]; exact add_le_add_right (by norm_num) _
    · have : √(work q d h * (1 / 2 ^ 148)) ≤ 1 / 2 ^ 10 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
      linarith
  refine ⟨by rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ← pow_add, ← pow_add], proxy _ _, fun w δ f h => ?_, ?_, mass_none _ fun s _ h => h fun v => ⟨(v, 0), by simp [dot]⟩,
    fun k h => absurd (congrArg Prod.snd (h (a₁ := (0, 1)) (a₂ := (k, 0)) (by simp [dot]))) ?_, ?_⟩
  · have r : √(((480 : ℕ) : ℝ) + 512) ≤ 35 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have b : |δ 0| ≤ 700 := by exact_mod_cast (h 0).trans (by linarith : _ ≤ (700 : ℝ))
    have e : ((w + ι δ).val : ℤ) = (w.val + δ 0) % (2 ^ 160 : ℕ) := by
      rw [← ZMod.val_intCast]; simp [ι]
    have := w.val_lt
    simp only [g, fragile, abs_le, decide_eq_decide] at *
    omega
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_ind_set ..).ge.trans ((mean_unif_set _ 2800 ?_).trans ?_))
    · refine (Set.encard_le_encard_of_injOn (f := ZMod.val) (t := ↑(Finset.range 700 ∪ Finset.Ico (2 ^ 159 - 700) (2 ^ 159 + 700) ∪
        Finset.Ico (2 ^ 160 - 700) (2 ^ 160))) (fun w h => ?_) (ZMod.val_injective _).injOn).trans ?_
      · have := w.val_lt
        replace h : fragile w := h
        simp only [fragile, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at *
        omega
      · rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Finset.card_union_le ..).trans ((Nat.add_le_add_right (Finset.card_union_le ..) _).trans (by simp))
    · rw [ZMod.card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have : Fact (1 < 2 ^ 160) := ⟨by norm_num⟩
    exact one_ne_zero
  · simp only [g, V, ZMod.val_zero, ZMod.val_natCast]; norm_num
theorem shown : Shown := ⟨by decide, fun k m χ ψ P => module _ _ _ _ _ _ _ _ _ _ k 1 m χ ψ id _ _ _ _ _ _ _ _ P (by decide)⟩
theorem pins : Pins := ⟨shown, games, counts, marks, eachInput, needsExact, minus, needsLayers, pageDeep⟩
end Vrf.Qrom.Rerand.Witness
