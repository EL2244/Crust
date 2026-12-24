import Reproof.UniversalKeys
import Reproof.TreeSaltCompiled
import Reproof.FormalDegree
import Reproof.HedgeRandomFunction
import Reproof.GeneratorSumcheck
import Reproof.InstanceSoundness
/-! The statements.
|Σ| = Nat.card Z, N = Fintype.card J, δ = |Σ| m with m = 2^-ℓ.  Nothing is assumed of any hash. -/
open Finset Classical
noncomputable section
namespace Reproofs.ReproofResults
open Reproofs Law

/-- sanity: KLle is reflexive at 0, forces δ ≥ 0, and gives Pinsker's bound -/
theorem kl_self {α : Type} (p q : Law α) (δ : ℝ) :
    KLle p p 0 ∧ (KLle p q δ → 0 ≤ δ ∧ SD p q ≤ √(δ / 2)) :=
  ⟨(DV.refl p).kl, fun h => ⟨h.dv.nonneg, SD_le fun ψ a b => by
    linarith [(abs_le.mp (h.dv.pinsker ψ a b)).1]⟩⟩

section one
variable {X W Ω Msg C J A V Z P : Type}

/-- perfect honest-verifier zero knowledge with uniform challenges gives PWI -/
theorem hvzk_gives_pwi [Finite C] [Nonempty C] (I : IOP X W Ω Msg C J A) (Sim : X → Law (View Msg C))
    (h : ∀ x w, I.R x w → ((unif (Fin I.n → C)).bind fun c =>
      (I.coins x w).map fun r => (fed (I.msg x w r) (List.ofFn c), List.ofFn c)) = Sim x) :
    I.PWI fun _ _ => True := hvzk_pwi I Sim h

theorem run_transcript_iff (Pv : List C → Msg) (S : List Msg → C) (n : ℕ) (m : List Msg) (c : List C) :
    run Pv S n = (m, c) ↔ (c.length = n ∧ chal S m = c) ∧ fed Pv c = m := run_eq_iff Pv S n (m, c)

theorem pwi_adaptive_law (I : IOP X W Ω Msg C J A) {Good} (pwi : I.PWI Good) {Ω' : Type} (ν : Law Ω')
    (S : Ω' → List Msg → C) {x w w'} (hw : I.R x w) (hw' : I.R x w') :
    let law := fun w => ν.bind fun r' => (I.coins x w).map fun r =>
      let v := run (I.msg x w r) (S r') I.n; (r', if Good x v then some v else none)
    law w = law w' := by
  refine congrArg ν.bind (funext fun r' => ?_)
  have := fixed_coins_law (I.coins x w) (I.coins x w') _ _ _ _ _ (Good x)
    (fun r => run_eq_iff (I.msg x w r) (S r') I.n) (fun r => run_eq_iff (I.msg x w' r) (S r') I.n)
    fun v c g => pwi x w w' v hw hw' c.1 g
  simpa only [map_map] using congrArg (fun μ => Law.map μ fun o => (r', o)) this

theorem hankel_universal {𝕂 : Type} [Field 𝕂] [Finite 𝕂] (a e : ℕ) :
    Universal ((unif (Fin (a + e - 1) → 𝕂)).map hankel) := hankel_univ

variable [AddCommGroup A] [AddCommGroup V] [Finite A] [Finite Z]

theorem keyedLeafBound {τ : Law (V →+ A)} (hτ : Universal τ) (ϖ : Law V) (h : A × V → Z) {m : ℝ}
    (hm : ∀ s, ϖ.w s ≤ m) :
    (τ.bind fun T => (unif A).bind fun u => leafLaw ϖ h T u) = meanLaw ϖ h ∧
    (∀ T u d, (meanLaw ϖ h).w d = 0 → (leafLaw ϖ h T u).w d = 0) ∧
    (τ.E fun T => (unif A).E fun u => chi2 (leafLaw ϖ h T u) (meanLaw ϖ h)) ≤ Nat.card Z * m :=
  ⟨by simp only [leaf_mean, bind_const], leaf_ac ϖ h, leaf_hiding_chi2 hτ ϖ h hm⟩

variable [Fintype J] (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P) {m R : ℝ}

omit [Finite A] [Finite Z] in
/-- R may be the cap -/
theorem cap_bounds_attempts : AttemptsLe I K K.cap := attemptsLe_cap I K

theorem wi_kl_bound_form (pwi : I.PWI K.Good) (hD : Draws I K m) (hR : AttemptsLe I K R) :
    ∃ D : X → Law (Option P), ∀ x w, I.R x w →
      KLle (prove I K x w) (D x) (R * Fintype.card J * (Nat.card Z * m)) := by
  obtain ⟨D, h⟩ := wi_kl_bound' I K pwi hD hR
  exact ⟨fun x => (D x).map Prod.snd, fun x w hw => ((h x w hw).map _).kl⟩

/-- the answers hold the records of all attempts -/
theorem wi_game_bound (pwi : I.PWI K.Good) (hD : Draws I K m) (hR : AttemptsLe I K R) (R0 : 0 ≤ R)
    (Adv : Adversary (Request I.R) _) (Q : ℕ) :
    adv (game Adv (proveAll I K) Q false) (game Adv (proveAll I K) Q true)
      ≤ √(2 * Q * R * Fintype.card J * (Nat.card Z * m)) := by
  obtain ⟨D, h⟩ := wi_kl_bound' I K pwi hD hR
  have m0 := hD.m_nonneg
  exact (game_two Adv (by positivity) h Q).trans (le_of_eq (by ring_nf))

theorem wi_shared_key_form (pwi : I.PWI K.Good) (hD : Draws I K m) (h₀ : J → A × V → Z)
    (hh : ∀ x, K.h x = h₀) (Adv : (V →+ A) → Adversary (Request I.R) _) (Q : ℕ) :
    let world := fun b => K.key.bind fun T => game (Adv T) (proveAll I {K with key := ret T}) Q b
    adv (world false) (world true) ≤ √(2 * Q * K.cap * Fintype.card J * (Nat.card Z * m)) :=
  (wi_shared_key' I K pwi hD h₀ hh Adv Q).trans (le_of_eq (by ring_nf))

/-- All functions may read a fresh public nonce ν.  With a trivial nonce this is the bound
for one attempt (hD of salt_attempt_bound_form). -/
theorem wi_nonce {N : Type} (μ : Law N) (K : N → Compiler X Msg C J A V Z P)
    (pwi : ∀ ν, I.PWI (K ν).Good) (hD : ∀ ν, Draws I (K ν) m) (cap : ℕ) :
    let att := fun x w => μ.bind fun ν =>
      ((K ν).key.bind fun T => attemptT I (K ν) T x w).map fun rc => (ν, rc)
    ∃ D : X → Law _, ∀ x w, I.R x w → KLle (att x w) (D x) (Fintype.card J * (Nat.card Z * m)) ∧
      KLle (retry (att x w) (fun o => (K o.1).result x o.2) cap)
        (retry (D x) (fun o => (K o.1).result x o.2) cap)
        (cap * (Fintype.card J * (Nat.card Z * m))) := by
  choose D h using fun ν => attempt_law I (K ν) (pwi ν) (hD ν)
  refine ⟨fun x => μ.bind fun ν => (D ν x).map fun rc => (ν, rc), fun x w hw => ?_⟩
  have a := (DV.bindR μ fun ν _ => (h ν x w hw).map fun rc => (ν, rc)).mono (E_const _ _).le
  exact ⟨a.kl, ((retry_dv a _ cap).mono (mul_le_mul_of_nonneg_right (retry_len _ _ _) a.nonneg)).kl⟩

/-- private coins or advice r of the adversary: every game bound survives averaging -/
theorem private_coins {Ω' : Type} (μ : Law Ω') (g : Ω' → Bool → Law Bool) {ε : ℝ}
    (h : ∀ r, adv (g r false) (g r true) ≤ ε) :
    adv (μ.bind fun r => g r false) (μ.bind fun r => g r true) ≤ ε :=
  (adv_bind _ _ _).trans (E_le _ h)

omit [Finite A] [Finite Z] [Fintype J] in
/-- decode reads leaf j only to give leaf j, so the query count is unchanged -/
theorem encode_preserves_rbr_form [Finite C] [Nonempty C] (R : X → W → Prop)
    (Acc : X → List ((Msg × (J → A)) × C) → Prop) (Ext ε) (h : RBR R Acc Ext ε) :
    RBR (Mv := EncMove Msg J A V) R (fun x tr => Acc x (decode tr)) (fun x tr => Ext x (decode tr)) ε :=
  encode_preserves_rbr h

omit [Finite A] [Finite Z] in
/-- Prove is "first" of the law of one attempt's result -/
theorem prove_eq_first (x w) :
    prove I K x w = first ((K.key.bind fun T => attemptT I K T x w).map (K.result x)) K.cap :=
  retry_first _ _ _
end one

section coins
/-- o: all other draws.  They fix the leaf values, the opened set Jf o as a function of the root,
and the result res o as a function of the root and the shown data. -/
theorem tree_replace_bound {Nd : ℕ → Type} {B L V Z O Res : Type} [AddCommGroup L] [∀ i, Finite (Nd i)]
    [Finite B] [Nonempty B] [Finite L] [Finite V] [Nonempty V] [Finite Z] (t : ℕ) (μ : Law O)
    (G : O → Forest Nd B L V Z) (hG : ∀ o, (G o).OK t) (Jf : O → Z → Finset (Nd 0))
    (hJ : ∀ o d, (Jf o d).card ≤ t) (res : O → _ → Res) :
    KLle (μ.bind fun o => (G o).gen.map fun s => res o ((G o).seen (Jf o) s))
      (μ.bind fun o => (unif (Nd 0 → V)).map fun s => res o ((G o).seen (Jf o) s))
      (Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  have := fun i => Fintype.ofFinite (Nd i); have := Fintype.ofFinite B
  have a := DV.bindR μ fun o _ => ((G o).forest_bound (hG o).cut (hG o).key (by simpa using (hG o).pool)
    (by simpa using (hG o).top) (Jf o) (hJ o)).map (res o)
  simpa only [map_map, E_const, Nat.card_eq_fintype_card] using a.kl

/-- the game bound of tree_replace_bound, for any change of the attempts by KL ≤ ε -/
theorem tree_replace_game {X W P : Type} {R : X → W → Prop} (Adv : Adversary (Request R) (Option P))
    (att att' : X → W → Law (Option P)) {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ x w, R x w → KLle (att' x w) (att x w) ε) (cap Q : ℕ) :
    let g := fun a : X → W → Law (Option P) => game Adv (fun x w => first (a x w) cap) Q
    adv (g att' false) (g att' true) ≤ adv (g att false) (g att true) + √(2 * (Q * (cap * ε))) := by
  simpa only [ret_bind] using swap_pub (ret ()) (fun _ => Adv) (att := fun _ => att)
    (att' := fun _ => att') (fun _ => h0) (by simp) (fun _ x w r => (h x w r).dv) cap Q

/-- several rounds: att i has the first i trees replaced -/
theorem tree_replace_rounds {X W P : Type} {R : X → W → Prop} (Adv : Adversary (Request R) (Option P))
    (att : ℕ → X → W → Law (Option P)) (ε : ℕ → ℝ) (h0 : ∀ i, 0 ≤ ε i)
    (h : ∀ i x w, R x w → KLle (att (i + 1) x w) (att i x w) (ε i)) (cap Q k : ℕ) :
    let g := fun i => game Adv (fun x w => first (att i x w) cap) Q
    adv (g k false) (g k true)
      ≤ adv (g 0 false) (g 0 true) + ∑ i ∈ range k, √(2 * (Q * (cap * ε i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    exact (tree_replace_game Adv _ _ (h0 k) (h k) cap Q).trans
      ((add_le_add ih le_rfl).trans (add_assoc _ _ _).le)

/-- wi_game_bound and tree_replace_bound together for a compiler on one tree: salts come from the generator -/
theorem tree_replace_compiled {X W Ω Msg C A P B L V Z : Type} {Nd : ℕ → Type} [AddCommGroup A]
    [AddCommGroup V] [AddCommGroup L] [Fintype (Nd 0)] [∀ i, Finite (Nd i)] [Finite A] [Finite B]
    [Nonempty B] [Finite L] [Finite V] [Finite Z] (I : IOP X W Ω Msg C (Nd 0) A)
    (K : Compiler X Msg C (Nd 0) A V Z P) (G : Forest Nd B L V Z) (t : ℕ) (h : OnTree I K G t)
    (hG : G.OK t) (pwi : I.PWI K.Good) (hs : K.salt = unif V) (hD : Draws I K (Nat.card V : ℝ)⁻¹)
    (Adv : Adversary (Request I.R) (Option P)) (Q : ℕ) :
    let g := game Adv (fun x w =>
      first ((K.key.bind fun T => attemptS I K G.gen T x w).map (K.result x)) K.cap) Q
    adv (g false) (g true) ≤ √(2 * Q * K.cap * Nat.card (Nd 0) * (Nat.card Z / Nat.card V))
      + √(2 * Q * K.cap * Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  obtain ⟨D, hD⟩ := wi_kl_bound_form I K pwi hD (cap_bounds_attempts I K)
  refine (tree_replace_game Adv _ _ (by positivity) (fun x w _ => (forest_bound_attempt h hG hs x w).kl) K.cap Q).trans
    (add_le_add ?_ (le_of_eq (by ring_nf)))
  simp only [← prove_eq_first, Nat.card_eq_fintype_card (α := Nd 0)]
  exact (game_two Adv (by positivity) (fun x w r => (hD x w r).dv) Q).trans (le_of_eq (by ring_nf))

theorem polynomial_pool {α 𝕂 L : Type} [Field 𝕂] [AddCommGroup L] [Module 𝕂 L] [Finite L]
    (pt : α → 𝕂) (hp : Function.Injective pt) (q : ℕ) :
    Wise q ((unif (Fin q → L)).map fun c a => ∑ j : Fin q, pt a ^ (j : ℕ) • c j) := poly_wise pt hp q

theorem attempt_leaf_hiding {X W P In D V : Type} {R : X → W → Prop} [Finite In] [Finite P]
    [AddCommGroup D] [AddCommGroup V] [Finite D] (inp : X → W → In) (att : In → D → Option P)
    {τ : Law (V →+ D)} (hτ : Universal τ) (ϖ : Law V) {m : ℝ} (hm : ∀ s, ϖ.w s ≤ m)
    (Adv : (V →+ D) × D → Adversary (Request R) (Option P)) (cap Q : ℕ) :
    let pub := τ.bind fun T => (unif D).map fun k => (T, k)
    let weak := fun b => pub.bind fun p =>
      game (Adv p) (fun x w => first (ϖ.map fun s => att (inp x w) (p.2 + p.1 s)) cap) Q b
    let true' := fun b => pub.bind fun p =>
      game (Adv p) (fun x w => first ((unif D).map (att (inp x w))) cap) Q b
    adv (weak false) (weak true) ≤ adv (true' false) (true' true)
      + √(2 * (Q * (cap * (Nat.card In * (Nat.card (Option P) * m))))) :=
  universal_key_draw inp att hτ ϖ hm Adv cap Q

theorem salt_uniform_form {In T₀ T₁ : Type} [AddGroup T₀] [AddGroup T₁] [Finite T₀] [Finite T₁]
    (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (i : In) :
    (unif (T₀ × T₁)).map (saltDraw F₁ F₂ i) = unif T₁ := salt_uniform F₁ F₂ i

/-- QR attempts.  O b q: the attempt on true salts; hD is the one-attempt bound (ε₁ = Nδ), hO is
the bound of tree_replace_bound (ε₂ = 0 without the generator, by kl_self); the distinguisher runs world b. -/
theorem salt_attempt_bound_form {In T₀ T₁ Req Ans Key : Type} [Finite In] [Finite T₀] [Finite T₁]
    [AddCommGroup T₀] [AddCommGroup T₁] {R : ℕ} (Adv : Adversary Req Ans)
    (pr : Bool → Req → In × T₀ × T₁) (rc : In → T₁ → Ans) (num : In → Fin R) (Q : ℕ)
    (hA : ∀ hist q, (Adv.ask hist).w (some q) ≠ 0 → TapeRule pr num Q (q :: hist.map Prod.fst))
    (O : Bool → Req → Law Ans) (D : Req → Law Ans) {ε₁ ε₂ prf : ℝ} (h0 : 0 ≤ ε₁) (h1 : 0 ≤ ε₂)
    (hO : ∀ b q, KLle ((unif T₁).map (rc (pr b q).1)) (O b q) ε₂) (hD : ∀ b q, KLle (O b q) (D q) ε₁)
    (key : Law Key) (F : Key → (In × T₁ → T₀) × (In × T₀ → T₁)) :
    let g := saltedGame Adv pr rc (Q * R)
    (∀ b, adv (key.bind fun K => g b (F K)) ((unif _).bind (g b)) ≤ prf) →
    adv (key.bind fun K => g false (F K)) (key.bind fun K => g true (F K))
      ≤ √(2 * Q * R * ε₁) + 2 * prf + R * Q ^ 2 / Nat.card T₀ + √(2 * Q * R * ε₂) := fun hprf =>
  (adv_three _ _ _ _).trans ((add_le_add (add_le_add (salt_attempt_bound Adv pr rc num Q (Q * R) hA O D h0 h1
    (fun b q => (hO b q).dv) fun b q => (hD b q).dv) (hprf false)) (hprf true)).trans (le_of_eq (by push_cast; ring_nf)))
end coins

section Proofs
variable {F X P Dt CW D A' V' Z' Sl Cl : Type} [Field F] [AddCommGroup A'] [AddCommGroup V']
  {n n'' : ℕ} (c : Circuit F X P Dt CW D A' V' Z' Sl Cl n n'')

theorem formal_degree (p : MvPolynomial (Fin n) F) (h : ∀ i, p.degreeOf i ≤ 1) :
    MultiAffine fun ρ => MvPolynomial.eval ρ p := multiAffine_of_degree p h

/-- given b, R* holds exactly on the computed wires of advice that satisfies Holds -/
theorem rstar_iff (b : c.LastBlock) (st a ws) :
    c.Rstar b st (a, ws) ↔ ws = wiresOf (b.inp st a) b.gs ∧ c.Holds st a := c.rstar_iff b st a ws

theorem accumulate_holds (hE : ∀ d, MultiAffine (c.E d)) {x inp} (h : c.Valid x inp) (η k s T) :
    let o := c.acc x inp η k s T
    c.Holds (x, o.1, mle c.μ o.1) o.2 := c.acc_holds hE h η k s T

theorem accumulate_holds_rows (b : c.LastBlock) {x inp} (h : c.Valid x inp) (η k s T) :
    let o := c.acc x inp η k s T
    let st := (x, o.1, mle c.μ o.1)
    c.Rstar b st (o.2, wiresOf (b.inp st o.2) b.gs) :=
  (c.rstar_iff b _ _ _).mpr ⟨rfl, c.acc_holds b.degree h η k s T⟩

/-- two pads that open one (T', k', d') collide under h₀, or their coset leaves collide under h' -/
theorem pad_collision_split (η₁ η₂ : Fin n → F) (s₁ s₂ : V') (T : V' →+ A') (k : A') (d : Z') :
    let y₁ := (c.h₀ η₁ + k + T s₁, s₁)
    let y₂ := (c.h₀ η₂ + k + T s₂, s₂)
    η₁ ≠ η₂ → c.h' y₁ = d → c.h' y₂ = d →
      (η₁ ≠ η₂ ∧ c.h₀ η₁ = c.h₀ η₂) ∨ (y₁ ≠ y₂ ∧ c.h' y₁ = c.h' y₂) := by
  intro y₁ y₂ hη h₁ h₂
  refine (or_iff_not_imp_left.mpr fun h e => ?_ : c.h₀ η₁ = c.h₀ η₂ ∨ y₁ ≠ y₂).imp
    (⟨hη, ·⟩) (⟨·, h₁.trans h₂.symm⟩)
  obtain ⟨a, rfl⟩ := Prod.mk.inj e; exact h (add_right_cancel (add_right_cancel a))

variable [Finite F]
/-- round by round: a false running sum stays false, up to the stated errors -/
theorem false_sum_stays :
    (∀ ch, (∃ ι, ¬ c.TrueClaim (c.cl ch ι)) →
      ((unif F).Pr fun γ => c.Γ₀ ch γ = cube (c.U ch γ * mle c.μ)) ≤ (n'' - 1 : ℕ) / Nat.card F) ∧
    (∀ k (U M : (Fin (k + 1) → F) → F) Γ ms η, MultiAffine U → MultiAffine M → Γ ≠ cube (U * M) →
      ((unif F).Pr fun g => gpoly Γ ms (g + η) = cube (fix U (g + η) * fix M (g + η)))
        ≤ 2 / Nat.card F) ∧
    (∀ (U M : (Fin 0 → F) → F) Γ y ρ, Γ ≠ cube (U * M) → y * U ρ = Γ → y ≠ M ρ) :=
  ⟨c.false_claim_caught, fun _ _ _ _ ms η hU hM h => sound_round hU hM h ms η,
    fun U M Γ y ρ h e y' => h (by rw [cube_zero _ ρ, ← e, y', mul_comm]; rfl)⟩

/-- end to end: G_0 = γ and G_i = g i uniform, messages read only earlier challenges -/
theorem false_sum_total (hE : ∀ d, MultiAffine (c.E d)) (ch η) (h : ∃ ι, ¬ c.TrueClaim (c.cl ch ι))
    (ms : F → (Fin n → F) → Fin n → F × F)
    (hc : ∀ γ g g' i, (∀ j < i, g j = g' j) → ms γ g i = ms γ g' i) :
    ((unif (F × (Fin n → F))).Pr fun p => gamEnd (p.2 + η) (ms p.1 p.2) (c.Γ₀ ch p.1)
        = c.U ch p.1 (p.2 + η) * mle c.μ (p.2 + η))
      ≤ (n'' - 1 : ℕ) / Nat.card F + n * (2 / Nat.card F) := by
  refine le_trans ?_ (add_le_add (c.false_claim_caught ch h) le_rfl)
  rw [Pr_ind, Pr_ind, E_unif_prod, ← (unif F).E_const (n * _), ← E_add]
  refine E_mono _ fun γ => ?_
  by_cases b : c.Γ₀ ch γ = cube (c.U ch γ * mle c.μ)
  · exact (E_le _ fun _ => ind_mono fun _ => b).trans (le_add_of_nonneg_right (by positivity))
  · exact (sumcheck_sound n _ _ η _ (ms γ) (c.U_aff hE _ _) (mle_aff _) b (hc γ)).trans
      (le_add_of_nonneg_left (ind_nonneg _))

variable [Finite V'] [Finite Z'] [Finite A']
theorem accumulate_output_kl (hτ : c.PadDraws) (x inp) :
    KLle ((c.accLaw x inp).map Prod.fst) (unif (Fin n → F)) (Nat.card Z' / Nat.card V') :=
  (c.acc_near_uniform hτ x inp).kl

variable {W Ω Msg C J A V Z : Type} [AddCommGroup A] [AddCommGroup V] [Finite A] [Finite Z]
  [Fintype J] (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A)
  (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z P)
  (wires : X × (Fin n → F) × F → Advice F X P Dt CW A' V' Sl n → W) {m R : ℝ}

/-- hE, hS: the computed wires satisfy R* once Holds does, for a key and a shift that can be drawn -/
theorem circuit_wi_bound_form (hE : ∀ d, MultiAffine (c.E d))
    (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a))
    (hτ : c.PadDraws) (pwi : I.PWI K.Good) (hD : Draws I K m)
    (hR : AttemptsLe I (c.checked K) R) (R0 : 0 ≤ R) :
    let ε := Nat.card Z' / Nat.card V' + R * Fintype.card J * (Nat.card Z * m)
    (∃ Ds : X → Law _, ∀ x inp, c.Valid x inp → KLle (c.derive I K wires x inp) (Ds x) ε) ∧
    (∀ (Adv : Adversary (Request c.Valid) _) (Q : ℕ),
      adv (game Adv (c.derive I K wires) Q false) (game Adv (c.derive I K wires) Q true)
        ≤ √(2 * Q * ε)) ∧
    (∀ x inp π ρ y, (c.derive I K wires x inp).w (some π, ρ, y) ≠ 0 → c.Check (true, x, π, ρ, y)) := by
  obtain ⟨Ds, h⟩ := c.circuit_wi_bound I K wires hE hS hτ (wi_kl_bound' I (c.checked K) pwi ⟨hD.1, hD.2, hD.3⟩ hR)
  have m0 := hD.m_nonneg
  exact ⟨⟨Ds, fun x inp hv => (h x inp hv).kl⟩,
    fun Adv Q => (game_two Adv (by positivity) h Q).trans (le_of_eq (by ring_nf)),
    c.derive_check I K wires⟩

/-- circuit_wi_bound_form for a last block b, with an IOP that accepts R* at every key and shift that can be drawn -/
theorem circuit_wi_rows (b : c.LastBlock) (I : IOP (X × (Fin n → F) × F) _ Ω Msg C J A)
    (hI : ∀ st W, c.Drawable W.1 → c.Rstar b st W → I.R st W) (hτ : c.PadDraws) (pwi : I.PWI K.Good) (hD : Draws I K m)
    (hR : AttemptsLe I (c.checked K) R) (R0 : 0 ≤ R) :
    let der := c.derive I K fun st a => (a, wiresOf (b.inp st a) b.gs)
    let ε := Nat.card Z' / Nat.card V' + R * Fintype.card J * (Nat.card Z * m)
    (∃ Ds : X → Law _, ∀ x inp, c.Valid x inp → KLle (der x inp) (Ds x) ε) ∧
    (∀ (Adv : Adversary (Request c.Valid) _) (Q : ℕ),
      adv (game Adv der Q false) (game Adv der Q true) ≤ √(2 * Q * ε)) ∧
    (∀ x inp π ρ y, (der x inp).w (some π, ρ, y) ≠ 0 → c.Check (true, x, π, ρ, y)) :=
  circuit_wi_bound_form c I K _ b.degree (fun st a d h => hI _ _ d ((c.rstar_iff b st a _).mpr ⟨rfl, h⟩)) hτ pwi hD hR R0

/-- each attempt draws its own pad: Derive with cap 1, repeated; all (ρ, y) may be shown -/
theorem circuit_wi_own_pads (hE : ∀ d, MultiAffine (c.E d))
    (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a)) (hτ : c.PadDraws) (pwi : I.PWI K.Good)
    (hD : Draws I K m) (h1 : K.cap = 1) (cap : ℕ) :
    let der := fun x inp => retry (c.derive I K wires x inp) (fun o => o.1.map fun π => (π, o.2)) cap
    let ε := cap * (Nat.card Z' / Nat.card V' + Fintype.card J * (Nat.card Z * m))
    (∃ Ds : X → Law _, ∀ x inp, c.Valid x inp → KLle (der x inp) (Ds x) ε) ∧
    ∀ (Adv : Adversary (Request c.Valid) _) (Q : ℕ),
      adv (game Adv der Q false) (game Adv der Q true) ≤ √(2 * Q * ε) := by
  obtain ⟨Ds, h⟩ := c.circuit_wi_bound I K wires hE hS hτ
    (wi_kl_bound' I (c.checked K) pwi ⟨hD.1, hD.2, hD.3⟩ (attemptsLe_cap _ _))
  simp only [Circuit.checked, h1, Nat.cast_one, one_mul] at h
  have a := fun x inp hv => (retry_dv (h x inp hv) (fun o => o.1.map fun π => (π, o.2)) cap).mono
    (mul_le_mul_of_nonneg_right (retry_len _ _ _) (h x inp hv).nonneg)
  have m0 := hD.m_nonneg
  exact ⟨⟨_, fun x inp hv => (a x inp hv).kl⟩,
    fun Adv Q => (game_two Adv (by positivity) a Q).trans (le_of_eq (by ring_nf))⟩

/-- circuit_wi_bound_form with own pads and salts from the tree generator -/
theorem circuit_wi_generator {Nd : ℕ → Type} {B L : Type} [AddCommGroup L] [Fintype (Nd 0)]
    [∀ i, Finite (Nd i)] [Finite B] [Nonempty B] [Finite L] [Finite V]
    (I : IOP (X × (Fin n → F) × F) W Ω Msg C (Nd 0) A)
    (K : Compiler (X × (Fin n → F) × F) Msg C (Nd 0) A V Z P) (hE : ∀ d, MultiAffine (c.E d))
    (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a)) (hτ : c.PadDraws) (pwi : I.PWI K.Good)
    (hs : K.salt = unif V) (hD : Draws I K (Nat.card V : ℝ)⁻¹) (G : Forest Nd B L V Z) (t : ℕ)
    (h : OnTree I K G t) (hG : G.OK t) (Adv : Adversary (Request c.Valid) _) (cap Q : ℕ) :
    let g := game Adv (fun x inp => first (c.deriveS I K wires G.gen x inp) cap) Q
    adv (g false) (g true)
      ≤ √(2 * Q * cap * (Nat.card Z' / Nat.card V' + Nat.card (Nd 0) * (Nat.card Z / Nat.card V)))
        + √(2 * Q * cap * Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) := by
  obtain ⟨D, hD⟩ := c.deriveS_law I K wires hE hS hτ pwi hD
  refine (tree_replace_game Adv (c.deriveS I K wires (pi fun _ => K.salt)) _
    (ε := Nat.card (Nd 0) * (Nat.card Z ^ 2 / Nat.card L)) (by positivity) (fun x w _ => ?_) cap Q).trans
    (add_le_add ((game_two Adv (by positivity) (fun x w r => first_dv (hD x w r) cap) Q).trans
      (le_of_eq (by rw [Nat.card_eq_fintype_card (α := Nd 0)]; ring_nf))) (le_of_eq (by ring_nf)))
  rw [c.deriveS_eq, c.deriveS_eq]
  exact ((DV.bindR _ fun o _ => (forest_bound_attempt h hG hs _ _).map _).mono (E_const _ _).le).kl

theorem derive_sd_bound {O : Type} (Acc : O → Prop) (der : O → Law (Option O)) (Ds : Law (Option O))
    {ε₀ : ℝ} (h1 : ∀ o o', Acc o → (der o).w (some o') ≠ 0 → Acc o')
    (h2 : ∀ o, Acc o → SD (der o) Ds ≤ ε₀) (h3 : ∃ o, Acc o) :
    1 - 2 * Ds.w none - 4 * ε₀ ≤ (Ds.bind fun a => Ds.map fun b => (a, b)).Pr fun p =>
      ∃ o o', p = (some o, some o') ∧ (der o).w (some o') ≠ 0 ∧ (der o').w (some o) ≠ 0 :=
  accept_pair_bound Acc der Ds h1 h2 h3

theorem descent_step_count (Φ : X → (Sl → Bool × X) → Dt → Prop) (θ : X → ℕ)
    (hΦ : ∀ x ch w l, Φ x ch w → (ch l).1 = true → θ (ch l).2 < θ x) (xs : ℕ → X) (k : ℕ)
    (h : ∀ i < k, ∃ ch w l, Φ (xs i) ch w ∧ ch l = (true, xs (i + 1))) : k + θ (xs k) ≤ θ (xs 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ch, w, l, a, b⟩ := h k (by omega)
    have := hΦ _ _ _ l a (by rw [b]); rw [b] at this
    have := ih fun i hi => h i (by omega)
    simp only at *; omega

theorem unique_preimage_bound {S : Type} [Finite S] [Nonempty S] (h'' : S → Z) :
    ((unif S).Pr fun ω => ¬ ∃ ω', ω' ≠ ω ∧ h'' ω' = h'' ω) ≤ Nat.card Z / Nat.card S := unique_hash_rare h''

/-- the KL premise has the form of the first conclusion of circuit_wi_bound_form, for the circuit with string ω (O is Derive);
sim ω: the input with null triples, ω' and data that pass the guard -/
theorem branch_wi {S Inp Ans : Type} [Finite S] [Nonempty S] (h'' : S → Z)
    (Valid : S → X → Inp → Prop) (O : S → X → Inp → Law Ans) {ε : ℝ} (h0 : 0 ≤ ε)
    (hkl : ∀ ω, ∃ Ds : X → Law Ans, ∀ x inp, Valid ω x inp → KLle (O ω x inp) (Ds x) ε)
    (sim : S → Inp) (hsim : ∀ ω x, (∃ ω', ω' ≠ ω ∧ h'' ω' = h'' ω) → Valid ω x (sim ω))
    (Adv : ∀ ω, Adversary {q : X × Inp // Valid ω q.1 q.2} Ans) (Q : ℕ) :
    adv ((unif S).bind fun ω => (Adv ω).play (fun q => O ω q.1.1 q.1.2) Q [])
        ((unif S).bind fun ω => (Adv ω).play (fun q => O ω q.1.1 (sim ω)) Q [])
      ≤ √(2 * (Q * ε)) + Nat.card Z / Nat.card S :=
  adv_mix h'' _ _ (by positivity) fun ω e => sim_adv h0 (hkl ω) (fun x => hsim ω x e) (Adv ω) Q

/-- Ch b ω: challenger b and the adversary together -/
theorem branch_game {S Inp Ans : Type} [Finite S] [Nonempty S] (h'' : S → Z)
    (Valid : S → X → Inp → Prop) (O : S → X → Inp → Law Ans) {ε ε' : ℝ} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε')
    (hkl : ∀ ω, ∃ Ds : X → Law Ans, ∀ x inp, Valid ω x inp → KLle (O ω x inp) (Ds x) ε)
    (sim : S → Inp) (hsim : ∀ ω x, (∃ ω', ω' ≠ ω ∧ h'' ω' = h'' ω) → Valid ω x (sim ω))
    (Ch : Bool → ∀ ω, Adversary {q : X × Inp // Valid ω q.1 q.2} Ans) (Q : ℕ)
    (hCh : ∀ ω, (∃ ω', ω' ≠ ω ∧ h'' ω' = h'' ω) →
      adv ((Ch false ω).play (fun q => O ω q.1.1 (sim ω)) Q [])
        ((Ch true ω).play (fun q => O ω q.1.1 (sim ω)) Q []) ≤ ε') :
    adv ((unif S).bind fun ω => (Ch false ω).play (fun q => O ω q.1.1 q.1.2) Q [])
        ((unif S).bind fun ω => (Ch true ω).play (fun q => O ω q.1.1 q.1.2) Q [])
      ≤ ε' + 2 * √(2 * (Q * ε)) + Nat.card Z / Nat.card S :=
  adv_mix h'' _ _ (by positivity) fun ω e => by
    have a := fun b => sim_adv h0 (hkl ω) (fun x => hsim ω x e) (Ch b ω) Q
    exact (adv_three _ _ _ _).trans
      ((add_le_add (add_le_add (hCh ω e) (a false)) (a true)).trans (by linarith))

omit [Finite F] [Finite V'] [Finite Z'] [Finite A'] [Finite Z] in
/-- Sim's input is valid for every x at which it passes the guard, which gives hsim above -/
theorem branch_sim_valid {S Dv : Type} (h'' : S → Z) (Ψ : X → (Sl → Bool × X) → Dv → Prop) (ω : S) :
    (∀ st a, (c.branch h'' Ψ ω).Holds st a →
      (∃ w, a.w = .inl w ∧ c.Φ st.1 (fun l => ((a.ch l).1.1, (a.ch l).1.2.1)) w) ∨
      ∃ v ω', a.w = .inr (v, ω') ∧ ω' ≠ ω ∧ h'' ω' = h'' ω) ∧
    ∀ x null v ω', c.Check null → Ψ x (fun _ => (null.1, null.2.1)) v → ω' ≠ ω → h'' ω' = h'' ω →
      (c.branch h'' Ψ ω).Valid x (fun _ => null, .inr (v, ω')) := by
  refine ⟨fun st a h => ?_, fun x null v ω' a b d e => ⟨fun _ => a, b, d, e⟩⟩
  have := h.2.1
  cases e : a.w with
  | inl w => rw [e] at this; exact Or.inl ⟨w, rfl, this⟩
  | inr v => rw [e] at this; exact Or.inr ⟨v.1, v.2, rfl, this.2⟩

omit [Finite F] [Finite V'] [Finite Z'] [Finite A'] [Finite Z] in
/-- With the prototype's guard the branch has the form of Appendix E: Φ holds for a private
statement x', which equals x unless the data hold a second preimage. -/
theorem branch_overrides {S : Type} (h'' : S → Z) (ω : S) (x ch w) (ω' : S) :
    (c.branch h'' c.Overrides ω).Φ x ch (.inl w) ∨ (c.branch h'' c.Overrides ω).Φ x ch (.inr (w, ω')) ↔
      ∃ x', c.Φ x' ch w ∧ (x = x' ∨ ω' ≠ ω ∧ h'' ω' = h'' ω) :=
  ⟨fun h => h.elim (fun a => ⟨x, a, .inl rfl⟩) fun ⟨⟨x', a⟩, b⟩ => ⟨x', a, .inr b⟩,
    fun ⟨x', a, b⟩ => b.elim (fun e => .inl (e ▸ a)) fun b => .inr ⟨⟨x', a⟩, b⟩⟩

/-- circuit_wi_bound_form for the circuits with the branch, closed; ω' picks a second preimage if any -/
theorem branch_wi_closed {S Z'' Dv : Type} [Finite S] [Nonempty S] [Finite Z''] (h'' : S → Z'')
    (c : S → Circuit F X P Dt CW D A' V' Z' Sl Cl n n'') (Ψ : S → X → (Sl → Bool × X) → Dv → Prop)
    (b : ∀ ω, ((c ω).branch h'' (Ψ ω) ω).LastBlock)
    (I : S → IOP (X × (Fin n → F) × F) _ Ω Msg C J A)
    (K : S → Compiler (X × (Fin n → F) × F) Msg C J A V Z P)
    (hI : ∀ ω st W, ((c ω).branch h'' (Ψ ω) ω).Drawable W.1 → Circuit.Rstar _ (b ω) st W → (I ω).R st W)
    (hτ : ∀ ω, (c ω).PadDraws)
    (pwi : ∀ ω, (I ω).PWI (K ω).Good) (hD : ∀ ω, Draws (I ω) (K ω) m)
    (hR : ∀ ω, AttemptsLe (I ω) (((c ω).branch h'' (Ψ ω) ω).checked (K ω)) R) (R0 : 0 ≤ R)
    (null : S → Trip F X P n) (v : S → Dv)
    (hn : ∀ ω, (c ω).Check (null ω) ∧ ∀ x, Ψ ω x (fun _ => ((null ω).1, (null ω).2.1)) (v ω))
    (ω' : S → S)
    (hω : ∀ ω, (∃ a, a ≠ ω ∧ h'' a = h'' ω) → ω' ω ≠ ω ∧ h'' (ω' ω) = h'' ω)
    (Adv : ∀ ω, Adversary {q : X × _ // ((c ω).branch h'' (Ψ ω) ω).Valid q.1 q.2} _) (Q : ℕ) :
    let der := fun ω => ((c ω).branch h'' (Ψ ω) ω).derive (I ω) (K ω)
      fun st a => (a, wiresOf ((b ω).inp st a) (b ω).gs)
    adv ((unif S).bind fun ω => (Adv ω).play (fun q => der ω q.1.1 q.1.2) Q [])
        ((unif S).bind fun ω => (Adv ω).play
          (fun q => der ω q.1.1 (fun _ => null ω, .inr (v ω, ω' ω))) Q [])
      ≤ √(2 * (Q * (Nat.card Z' / Nat.card V' + R * Fintype.card J * (Nat.card Z * m))))
        + Nat.card Z'' / Nat.card S :=
  branch_wi h'' _ _ (by have := (hD (Classical.arbitrary S)).m_nonneg; positivity)
    (fun ω => (circuit_wi_rows _ (K ω) (b ω) (I ω) (hI ω) (hτ ω) (pwi ω) (hD ω) (hR ω) R0).1) _
    (fun ω x e => (branch_sim_valid (c ω) h'' (Ψ ω) ω).2 x _ _ _ (hn ω).1 ((hn ω).2 x)
      (hω ω e).1 (hω ω e).2) Adv Q
end Proofs

section inst
variable {F κ : Type} [Field F] [Finite F] [Fintype κ] (S : Inst F κ)

theorem correlated_agreement_form {ι : Type} [Finite ι] (Code : Submodule F (ι → F)) (Δ : ℕ)
    (hd : DistAbove Code (3 * Δ)) (hF : Δ + 2 ≤ Nat.card F) (u₀ : ι → F) (u : κ → ι → F)
    (h : (Δ + 1 : ℝ) / (Nat.card F - 1)
      < (unif (κ → F)).Pr fun α => Close Code Δ (u₀ + ∑ k, α k • u k)) :
    ∃ B : Finset ι, B.card ≤ Δ ∧ Agree Code B u₀ ∧ ∀ k, Agree Code B (u k) := correlated_agreement hd hF u₀ u h

/-- coins are uniform on a finite non-empty set; complete; PWI with every view good; no shift -/
theorem sealed_complete_pwi (hI : S.I.Nonempty) (hL : Disjoint S.I S.L) (ht : 1 ≤ S.t) :
    (∀ w, (S.coinSet w).Finite ∧ (S.coinSet w).Nonempty) ∧
    (∀ x w r c₁ c₂, S.Rel x w → r ∈ S.coinSet w →
      S.Accept x c₁ c₂ (S.msg r [c₁]).1 (S.msg r [c₂, c₁]).2) ∧
    S.iop.PWI (fun _ _ => True) ∧
    (∀ x w ζ, (S.iop.coins x w).map (fun r => S.iop.leaf x w r [] ζ) = unif (Inst.Col F κ)) :=
  ⟨S.coins_ok, fun _ _ _ c₁ c₂ hw hr => S.complete hI hw hr c₁ c₂, S.pwi hI hL,
    fun _ w ζ => S.leaf_unif hI hL ht w ζ⟩

/-- f: the sealed leaves.  The extractor is unique decoding of f (its cost is not modelled). -/
theorem sealed_unique_decode [Nonempty S.L] (hI : S.I.Nonempty) (ht : 1 ≤ S.t) (Δ : ℕ)
    (hΔ : 3 * Δ + S.lam1 ≤ S.L.card) :
    (∀ f a b, S.Decodes Δ f a → S.Decodes Δ f b → a = b) ∧
    ∃ (Bad₁ : _ → _ → S.Chal → Prop) (Bad₂ : _ → S.Chal → _ → S.Chal → Prop),
      (∀ x f, (unif S.Chal).Pr (Bad₁ x f)
        ≤ max ((Δ + 1 : ℝ) / (Nat.card F - 1)) (S.nM / Nat.card F)) ∧
      (∀ f c₁ ψ, (unif S.Chal).Pr (Bad₂ f c₁ ψ) ≤ (1 - (Δ + 1) / S.L.card) ^ S.t) ∧
      ∀ x f c₁ ψ c₂, S.Accept x c₁ c₂ ψ f → ¬ Bad₁ x f c₁ → ¬ Bad₂ f c₁ ψ c₂ →
        ∃ ŵ, S.Decodes Δ f ŵ ∧ S.Rel x fun i a => (ŵ i).eval a :=
  ⟨fun _ _ _ => S.decodes_unique (by have := hI.card_pos; unfold Inst.lam1 Inst.lam0 at *; omega),
    S.bad_event_bounds hI ht hΔ⟩

/-- the same in the format of encode_preserves_rbr_form -/
theorem sealed_decode_rbr [Nonempty S.L] (hI : S.I.Nonempty) (ht : 1 ≤ S.t) (Δ : ℕ)
    (hΔ : 3 * Δ + S.lam1 ≤ S.L.card) :
    RBR S.Rel S.Acc (fun _ => S.Ext Δ) fun i => if i = 0 then
      max ((Δ + 1 : ℝ) / (Nat.card F - 1)) (S.nM / Nat.card F) else (1 - (Δ + 1) / S.L.card) ^ S.t :=
  S.rbr hI ht hΔ

/-- wi_game_bound and sealed_complete_pwi together: no hypothesis on h, H, Out, Good or the shifts -/
theorem instance_wi (hI : S.I.Nonempty) (hL : Disjoint S.I S.L) (ht : 1 ≤ S.t) {V Z P : Type}
    [AddCommGroup V] [Finite V] [Finite Z] (K : Compiler _ S.Mes S.Chal S.L (Inst.Col F κ) V Z P)
    (hτ : Universal K.key) (hs : K.salt = unif V) (Adv : Adversary (Request S.Rel) _) (Q : ℕ) :
    adv (game Adv (proveAll S.iop K) Q false) (game Adv (proveAll S.iop K) Q true)
      ≤ √(2 * Q * K.cap * S.L.card * (Nat.card Z / Nat.card V)) := by
  have := wi_game_bound S.iop K (m := (Nat.card V : ℝ)⁻¹)
    (fun x w w' v a b c _ => S.pwi hI hL x w w' v a b c trivial)
    ⟨hτ, fun s => by simp [hs], Or.inr ⟨fun _ => rfl, fun _ w ζ _ => S.leaf_unif hI hL ht w ζ⟩⟩
    (cap_bounds_attempts _ K) (Nat.cast_nonneg _) Adv Q
  rw [Fintype.card_coe, ← div_eq_mul_inv] at this; exact this
end inst
end Reproofs.ReproofResults
