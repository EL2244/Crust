import WholeIop
import AndLayer

/-! Round-by-round soundness with grinding, and salted state restoration, for the whole interactive oracle proof. -/
open Polynomial Finset
namespace StateRestoration
open ComposedSoundness (Pr Pr_mono Pr_false Pr_nonneg)
open ZerocheckDescent (finalForm mle top_inner next fold recomb newForm descent_exists)
set_option linter.unusedSectionVars false

/-- Public-coin interaction tree.  round g M C: the prover sends m : M, then ONE oracle answer gives
the challenge c : C and g bits that must be zero.  A leaf carries the winning condition. -/
inductive Tree : Type 1
  | done (p : Prop) : Tree
  | round (g : ℕ) (M C : Type) (fin : Fintype C) (k : M → C → Tree) : Tree

/-- round-by-round doom: each round errs w.p. at most ε after grinding -/
inductive Doomed (ε : ℚ) : Tree → Prop
  | done {p} : ¬ p → Doomed ε (.done p)
  | round {g M C} {fin : Fintype C} {k} (bad : M → C → Prop) (hB : ∀ m, Pr (bad m) / 2 ^ g ≤ ε)
      (h : ∀ m c, ¬ bad m c → Doomed ε (k m c)) : Doomed ε (.round g M C fin k)

/-- perfect completeness, for every challenge (the zero bits are found by repeating the move) -/
inductive Wins : Tree → Prop
  | done {p} : p → Wins (.done p)
  | round {g M C fin k} (m) (h : ∀ c, Wins (k m c)) : Wins (.round g M C fin k)

/-- State-restoration adversary with at most t moves.  l = nodes reached so far.  A move picks any
reached node and a message and gets a FRESH answer (salt/nonce under the challenge); the child is
reached only if the g bits are zero; the adversary sees the whole answer. -/
inductive Adv : List Tree → ℕ → Type 1
  | stop {l t} : Adv l t
  | move {l t} (g : ℕ) (M C : Type) (fin : Fintype C) (k : M → C → Tree)
      (h : Tree.round g M C fin k ∈ l) (m : M)
      (nxt : ∀ cz : C × Fin (2 ^ g), Adv (if cz.2.val = 0 then k m cz.1 :: l else l) t) :
      Adv l (t+1)

open Classical in
/-- probability that a true leaf has been reached when the adversary stops -/
noncomputable def win : {l : List Tree} → {t : ℕ} → Adv l t → ℚ
  | l, _, .stop => if ∃ p : Prop, Tree.done p ∈ l ∧ p then 1 else 0
  | _, _, .move g _ C _ _ _ _ nxt => (∑ cz, win (nxt cz)) / Fintype.card (C × Fin (2 ^ g))

lemma win_le_one {l t} (A : Adv l t) : win A ≤ 1 := by
  induction A with
  | stop => unfold win; split_ifs <;> norm_num
  | move g M C fin k h m nxt ih =>
    unfold win
    refine div_le_one_of_le₀ ((sum_le_sum fun c _ => ih c).trans ?_) (by positivity)
    simp

lemma Pr_grind {C : Type} [Fintype C] (g : ℕ) (bad : C → Prop) :
    Pr (fun cz : C × Fin (2 ^ g) => bad cz.1 ∧ cz.2.val = 0) ≤ Pr bad / 2 ^ g := by
  unfold Pr
  rw [Fintype.card_prod, Fintype.card_fin, div_div]
  push_cast
  gcongr
  refine card_le_card_of_injOn (fun cz => cz.1) (fun cz h => ?_) fun a ha b hb e => ?_
  · have := ComposedSoundness.mf (mem_coe.1 h)
    simpa using this.1
  · have h1 := ComposedSoundness.mf (mem_coe.1 ha)
    have h2 := ComposedSoundness.mf (mem_coe.1 hb)
    exact Prod.ext e (Fin.ext (h1.2.trans h2.2.symm))

/-- **RBR + grinding ⇒ state-restoration soundness t·ε.** -/
theorem sr_sound {ε : ℚ} (hε : 0 ≤ ε) {l t} (A : Adv l t) (hl : ∀ T ∈ l, Doomed ε T) :
    win A ≤ t * ε := by
  classical
  induction A with
  | stop =>
    unfold win
    rw [ite_eq_right]
    · positivity
    · rintro ⟨p, h1, h2⟩
      cases hl _ h1 with
      | done h => exact h h2
  | @move l t g M C fin k h m nxt ih =>
    cases hl _ h with
    | round bad hB hk =>
    unfold win
    have hb := (Pr_grind g (bad m)).trans (hB m)
    have e : ∑ cz, win (nxt cz) ≤ ∑ cz : C × Fin (2 ^ g),
        ((if bad m cz.1 ∧ cz.2.val = 0 then 1 else 0) + (t : ℚ) * ε) :=
      sum_le_sum fun cz _ => by
        by_cases hc : bad m cz.1 ∧ cz.2.val = 0
        · rw [ite_eq_left hc]
          exact (win_le_one _).trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hc, zero_add]
          refine ih cz fun T hT => ?_
          split_ifs at hT with h0
          · rcases List.mem_cons.1 hT with rfl | hT
            · exact hk _ _ fun hb => hc ⟨hb, h0⟩
            · exact hl T hT
          · exact hl T hT
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul] at e
    rcases (Nat.cast_nonneg (α := ℚ) (Fintype.card (C × Fin (2 ^ g)))).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; positivity
    unfold Pr at hb
    rw [div_le_iff₀ h0] at hb ⊢
    refine e.trans (le_trans (add_le_add (by convert hb) le_rfl) (le_of_eq ?_))
    push_cast; ring

lemma Doomed.all {ε : ℚ} (hε : 0 ≤ ε) {g M C} {fin : Fintype C} {k : M → C → Tree}
    (h : ∀ m c, Doomed ε (k m c)) : Doomed ε (.round g M C fin k) :=
  .round (fun _ _ => False) (fun _ => by rw [Pr_false (by simp)]; simpa using hε) fun m c _ => h m c

lemma gle {a b ε : ℚ} {g : ℕ} (h : a ≤ b) (h' : b / 2 ^ g ≤ ε) : a / 2 ^ g ≤ ε :=
  le_trans (by gcongr) h'

section Descent
variable (K M : Type) [Field K] [Fintype K] [AddCommGroup M] [Module K M]

/-- descent from K-valued F-linear claims to K-linear claims, round-by-round (g = grinding) -/
structure Desc (F : Type) [Field F] [Algebra F K] [Module F M] where
  tree : ℕ → (M →ₗ[F] K) → K → ((M →ₗ[K] K) → K → Tree) → Tree
  doomed : ∀ ε g lam y cont s, 1 / (Fintype.card K : ℚ) / 2 ^ g ≤ ε → lam s ≠ y →
    (∀ l' y', l' s ≠ y' → Doomed ε (cont l' y')) → Doomed ε (tree g lam y cont)
  triv : ∀ ε g lam y cont, 0 ≤ ε → (∀ l' y', Doomed ε (cont l' y')) → Doomed ε (tree g lam y cont)
  wins : ∀ g lam cont s, (∀ l', Wins (cont l' (l' s))) → Wins (tree g lam (lam s) cont)

def Desc.top : Desc K M K where
  tree _ lam y cont := cont lam y
  doomed _ _ _ _ _ _ _ h hc := hc _ _ h
  triv _ _ _ _ _ _ hc := hc _ _
  wins _ _ _ _ hc := hc _

variable {K M}
open Classical in
/-- prepend one trace-descent step F ≤ F' -/
noncomputable def Desc.step {F F' U : Type} [Field F] [Field F'] [Algebra F F'] [Algebra F K]
    [Algebra F' K] [Module F M] [Module F' M] [IsScalarTower F F' M] [Fintype U]
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (b : Module.Basis U F K)
    (D : Desc K M F') : Desc K M F where
  tree g lam y cont := .round g (U → F') (U → K) inferInstance fun yy β =>
    if recomb b yy = y then D.tree g (newForm (descent_exists (F' := F') b lam).choose β)
      (∑ u, β u * algebraMap F' K (yy u)) cont else .done False
  doomed ε g lam y cont s hg h hc := by
    refine .round (fun yy β => recomb b yy = y ∧
      newForm (descent_exists (F' := F') b lam).choose β s = ∑ u, β u * algebraMap F' K (yy u))
      (fun yy => gle ?_ hg) fun yy β hb => ?_
    · by_cases hy : recomb b yy = y
      · exact (Pr_mono fun β hβ => hβ.2).trans (ZerocheckDescent.descent_sound b lam _
          (descent_exists (F' := F') b lam).choose_spec s y h yy hy)
      · rw [Pr_false fun β hβ => hy hβ.1]; positivity
    · split_ifs with hy
      · exact D.doomed _ _ _ _ _ s hg (fun e => hb ⟨hy, e⟩) hc
      · exact .done id
  triv ε g lam y cont hε hc := .all hε fun yy β => by
    split_ifs
    · exact D.triv _ _ _ _ _ hε hc
    · exact .done id
  wins g lam cont s hc := by
    obtain ⟨yy, h1, h2⟩ :=
      ZerocheckDescent.descent_complete b lam _ (descent_exists (F' := F') b lam).choose_spec s
    refine .round yy fun β => ?_
    rw [ite_eq_left h1, ← h2]; exact D.wins _ _ _ _ hc
end Descent

/-- A reduction from "Wit st s" to a K-valued F0-linear claim.  Its first challenge (C1,
grinding g) is drawn right after z1; rest is the remainder. -/
structure Mid (F0 K M X : Type) [Field F0] [Field K] [Algebra F0 K] [AddCommGroup M]
    [Module F0 M] where
  C1 : Type
  fin : Fintype C1
  g : ℕ
  rest : X → C1 → ((M →ₗ[F0] K) → K → Tree) → Tree

section Mid
variable {F0 K M X : Type} [Field F0] [Field K] [Algebra F0 K] [AddCommGroup M] [Module F0 M]

structure Mid.Sound (P : Mid F0 K M X) (Wit : X → M → Prop) (ε : ℚ) : Prop where
  doomed : ∀ st s, ¬ Wit st s → ∃ bad : P.C1 → Prop, @Pr _ P.fin bad / 2 ^ P.g ≤ ε ∧
    ∀ c, ¬ bad c → ∀ cont, (∀ l y, l s ≠ y → Doomed ε (cont l y)) → Doomed ε (P.rest st c cont)
  triv : ∀ st c cont, (∀ l y, Doomed ε (cont l y)) → Doomed ε (P.rest st c cont)

def Mid.Complete (P : Mid F0 K M X) (Wit : X → M → Prop) : Prop :=
  ∀ st s, Wit st s → ∀ c cont, (∀ l, Wins (cont l (l s))) → Wins (P.rest st c cont)

variable [Fintype K]

/-- sumcheck rounds ((q1,q2) → r), then ((a,b) → β); cont r values β -/
def scT (g3 g4 : ℕ) : (n : ℕ) → (Fin n → K) → K →
    ((Fin n → K) → (Fin 3 → K) → (Fin 3 → K) → Tree) → Tree
  | 0, τ, v, cont => .round g4 (K × K) (Fin 3 → K) inferInstance fun m β =>
      cont τ ![m.1, m.2, m.1 * m.2 - v] β
  | n+1, τ, v, cont => .round g3 (K × K) K inferInstance fun m r =>
      scT g3 g4 n (Fin.tail τ) (next (τ 0) v m.1 m.2 r) fun rs => cont (Fin.cons r rs)

lemma scT_doomed {ε : ℚ} {g3 g4 : ℕ} (h3 : 2 / (Fintype.card K : ℚ) / 2 ^ g3 ≤ ε)
    (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε) : ∀ (n : ℕ) (τ : Fin n → K) (v : K) cont
    (a b c : (Fin n → Bool) → K), ZerocheckDescent.S τ a b c ≠ v →
    (∀ r y β, ∑ u, β u * ![mle a r, mle b r, mle c r] u ≠ ∑ u, β u * y u → Doomed ε (cont r y β)) →
    Doomed ε (scT g3 g4 n τ v cont)
  | 0, τ, v, cont, a, b, c, hv, hc => by
    refine .round _ (fun m => gle (ZerocheckDescent.batch_sound (w := ![mle a τ, mle b τ, mle c τ])
      (y := ![m.1, m.2, m.1 * m.2 - v]) fun h => hv ?_) h4) fun m β hb => hc _ _ _ hb
    simp only [ZerocheckDescent.mle_zero, Matrix.vecCons_inj, and_true] at h
    rw [ZerocheckDescent.S, ZerocheckDescent.mle_zero, Pi.sub_apply, Pi.mul_apply, h.1, h.2.1, h.2.2]; ring
  | n+1, τ, v, cont, a, b, c, hv, hc => by
    rw [← Fin.cons_self_tail τ] at hv
    refine .round _ (fun m => gle (ZerocheckDescent.round_sound _ _ a b c v hv m.1 m.2) h3) fun m r hr =>
      scT_doomed h3 h4 n _ _ _ _ _ _ hr fun rs y β h => hc _ _ _ ?_
    simpa only [ZerocheckDescent.mle_cons] using h

lemma scT_triv {ε : ℚ} (hε : 0 ≤ ε) (g3 g4 : ℕ) : ∀ (n : ℕ) (τ : Fin n → K) (v : K) cont,
    (∀ r y β, Doomed ε (cont r y β)) → Doomed ε (scT g3 g4 n τ v cont)
  | 0, _, _, _, hc => .all hε fun _ _ => hc _ _ _
  | n+1, _, _, _, hc => .all hε fun _ _ => scT_triv hε g3 g4 n _ _ _ fun _ _ _ => hc _ _ _

lemma scT_wins (g3 g4 : ℕ) : ∀ (n : ℕ) (τ : Fin n → K) cont (a b c : (Fin n → Bool) → K),
    (∀ r β, Wins (cont r ![mle a r, mle b r, mle c r] β)) →
    Wins (scT g3 g4 n τ (ZerocheckDescent.S τ a b c) cont)
  | 0, τ, cont, a, b, c, hc => by
    refine .round (a default, b default) fun β => ?_
    have := hc τ β
    simpa [ZerocheckDescent.S, ZerocheckDescent.mle_zero] using this
  | n+1, τ, cont, a, b, c, hc => by
    obtain ⟨q1, q2, h⟩ := ZerocheckDescent.round_complete (τ 0) (Fin.tail τ) a b c
    rw [Fin.cons_self_tail] at h
    refine .round (q1, q2) fun r => ?_
    rw [← h]
    refine scT_wins g3 g4 n _ _ _ _ _ fun rs β => ?_
    simpa only [ZerocheckDescent.mle_cons] using hc (Fin.cons r rs) β

variable {ν : ℕ} (A B C : M →ₗ[F0] ((Fin ν → Bool) → K)) (a0 b0 c0 : X → (Fin ν → Bool) → K)

/-- zerocheck for the affine R1CS of statement st -/
def zero (g2 g3 g4 : ℕ) : Mid F0 K M X where
  C1 := Fin ν → K
  fin := inferInstance
  g := g2
  rest st τ cont := scT g3 g4 ν τ 0 fun r y β => cont (finalForm A B C r β)
    (∑ u, β u * y u - ∑ u, β u * ![mle (a0 st) r, mle (b0 st) r, mle (c0 st) r] u)

def R1CS (st : X) (s : M) : Prop := (A s + a0 st) * (B s + b0 st) = C s + c0 st

lemma final_eq (st : X) (s : M) (r : Fin ν → K) (β : Fin 3 → K) :
    ∑ u, β u * ![mle (A s + a0 st) r, mle (B s + b0 st) r, mle (C s + c0 st) r] u -
      ∑ u, β u * ![mle (a0 st) r, mle (b0 st) r, mle (c0 st) r] u = finalForm A B C r β s := by
  change _ = ∑ u, β u * ![mle (A s) r, mle (B s) r, mle (C s) r] u
  have ad := fun a b => (ZerocheckDescent.mle_linear r).map_add a b
  simp only [Fin.sum_univ_three, ad, Matrix.cons_val]
  ring

lemma zero_sound {ε : ℚ} {g2 g3 g4 : ℕ} (h2 : ν / (Fintype.card K : ℚ) / 2 ^ g2 ≤ ε)
    (h3 : 2 / (Fintype.card K : ℚ) / 2 ^ g3 ≤ ε) (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε) :
    (zero A B C a0 b0 c0 g2 g3 g4).Sound (R1CS A B C a0 b0 c0) ε where
  doomed st s h := ⟨_, gle (ZerocheckDescent.tau_round _ (sub_ne_zero.2 h)) h2, fun τ hτ cont hc =>
    scT_doomed h3 h4 ν τ 0 _ _ _ _ hτ fun r y β hne => hc _ _ fun e => hne (by
      rw [← final_eq A B C a0 b0 c0 st] at e; exact sub_left_injective e)⟩
  triv st τ cont hc := scT_triv (le_trans (by positivity) h4) _ _ _ _ _ _ fun _ _ _ => hc _ _

lemma zero_complete (g2 g3 g4 : ℕ) :
    (zero A B C a0 b0 c0 g2 g3 g4).Complete (R1CS A B C a0 b0 c0) := by
  intro st s h τ cont hc
  have e : ZerocheckDescent.S τ (A s + a0 st) (B s + b0 st) (C s + c0 st) = 0 := by
    have h' : (A s + a0 st) * (B s + b0 st) = C s + c0 st := h
    unfold ZerocheckDescent.S; rw [h']; simp [mle]
  show Wins (scT g3 g4 ν τ 0 _)
  rw [← e]
  exact scT_wins _ _ _ _ _ _ _ _ fun r β => by rw [final_eq]; exact hc _
end Mid

section GKR
open LayeredSumcheck.AndLayerRounds (Circ Claim circP gkrP)
variable {F1 σ : Type} [Fintype F1] [Nonempty F1]

open Classical in
/-- a GKR interaction tree as a Tree, every round ground with g bits -/
noncomputable def embed (g : ℕ) : LayeredSumcheck.AndLayerRounds.Proto F1 σ → (σ → Tree) → Tree
  | .done s, cont => cont s
  | .round a b k, cont => .round g (Fin a → F1) (Fin b → F1) inferInstance fun m c =>
      embed g (k m c) cont

lemma embed_doomed {ε : ℚ} {g : ℕ} (hg : 2 / (Fintype.card F1 : ℚ) / 2 ^ g ≤ ε) {ok : σ → Prop}
    {p : LayeredSumcheck.AndLayerRounds.Proto F1 σ} {n : ℕ} (h : LayeredSumcheck.AndLayerRounds.Doomed ok p n) (cont : σ → Tree)
    (hc : ∀ s, ¬ ok s → Doomed ε (cont s)) : Doomed ε (embed g p cont) := by
  induction h with
  | done hs => exact hc _ hs
  | @round a b k d n hd bad hB _ ih =>
    refine .round bad (fun m => gle ?_ hg) ih
    unfold Pr
    rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)]
    have := (hB m).trans (Nat.mul_le_mul_right _ hd)
    norm_cast

lemma embed_triv {ε : ℚ} (hε : 0 ≤ ε) (g : ℕ) (p : LayeredSumcheck.AndLayerRounds.Proto F1 σ) (cont : σ → Tree)
    (hc : ∀ s, Doomed ε (cont s)) : Doomed ε (embed g p cont) := by
  induction p with
  | done s => exact hc s
  | round a b k ih => exact .all hε ih

lemma embed_wins (g : ℕ) {ok : σ → Prop} {p : LayeredSumcheck.AndLayerRounds.Proto F1 σ} (h : LayeredSumcheck.AndLayerRounds.Wins ok p)
    (cont : σ → Tree) (hc : ∀ s, ok s → Wins (cont s)) : Wins (embed g p cont) := by
  induction h with
  | done hs => exact hc _ hs
  | round m _ ih => exact .round m ih
end GKR

section GKRReduction
open LayeredSumcheck.AndLayerRounds (Circ Claim circP)
variable {F0 F1 K M X I : Type} [Field F0] [Fintype F0] [Field F1] [Fintype F1] [Algebra F0 F1]
  [Field K] [Fintype K] [Algebra F0 K] [AddCommGroup M] [Module F0 M] [Fintype I]
  {a q E : ℕ} (b : Module.Basis I F0 F1) (m1 : ℕ) (Ck : Circ F0 I a q) (π : M →ₗ[F0] (Fin a → F0))
  (Λ : X → Fin E → (Fin q → F0) →ₗ[F0] F0) (d : X → Fin E → F0)

noncomputable instance finLin : Fintype (F1 →ₗ[F0] K) :=
  @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)

/-- random combination of Λ (grinding g2), the GKR layers over F1 (g3; together = gkrP), then
re-randomisation into K by a uniform F0-linear map (g4) -/
noncomputable def gkr (g2 g3 g4 : ℕ) : Mid F0 K M X where
  C1 := Fin E → F1
  fin := inferInstance
  g := g2
  rest st β cont := embed g3 (circP b m1 Ck ⟨∑ e, (Λ st e).smulRight (β e), ∑ e, d st e • β e⟩)
    fun c => .round g4 Unit (F1 →ₗ[F0] K) inferInstance fun _ φ => cont (φ ∘ₗ c.A ∘ₗ π) (φ c.v)

def CircWit (st : X) (s : M) : Prop := ∀ e, Λ st e (Ck.eval (π s)) = d st e

lemma gkr_sound (hm : Module.finrank F0 F1 ≤ 2 ^ m1) {ε : ℚ} {g2 g3 g4 : ℕ}
    (h2 : 1 / (Fintype.card F1 : ℚ) / 2 ^ g2 ≤ ε) (h3 : 2 / (Fintype.card F1 : ℚ) / 2 ^ g3 ≤ ε)
    (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε) :
    (gkr (K := K) b m1 Ck π Λ d g2 g3 g4).Sound (CircWit Ck π Λ d) ε where
  doomed st s h := by
    refine ⟨_, gle (ZerocheckDescent.batch_sound (w := fun e => algebraMap F0 F1 (Λ st e (Ck.eval (π s))))
      (y := fun e => algebraMap F0 F1 (d st e)) fun h0 => h fun e =>
        (algebraMap F0 F1).injective (congrFun h0 e)) h2, fun β hβ cont hc =>
      embed_doomed h3 (LayeredSumcheck.AndLayerRounds.circ_doomed b m1 hm (π s) Ck _ fun h' => hβ ?_) _ fun c hne => ?_⟩
    · simp only [Claim.ok, LinearMap.sum_apply, LinearMap.smulRight_apply, Algebra.smul_def] at h'
      simpa only [mul_comm] using h'
    · refine .round (fun _ φ => φ (c.A (π s)) = φ c.v) (fun _ => gle ?_ h4) fun _ φ hφ => hc _ _ hφ
      classical
      have := LayeredSumcheck.FrobeniusHalving.rerandomise (K := F0) (V' := K) _ _ hne
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      unfold Pr
      rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos),
        one_mul]
      norm_cast
      convert this.le
  triv st β cont hc :=
    have hε : 0 ≤ ε := le_trans (by positivity) h4
    embed_triv hε _ _ _ fun _ => .all hε fun _ _ => hc _ _

lemma gkr_complete (hm : Module.finrank F0 F1 ≤ 2 ^ m1) (g2 g3 g4 : ℕ) :
    (gkr (K := K) b m1 Ck π Λ d g2 g3 g4).Complete (CircWit Ck π Λ d) := by
  intro st s h β cont hc
  refine embed_wins _ (LayeredSumcheck.AndLayerRounds.circ_wins b m1 hm (π s) Ck _ ?_) _ fun c hok =>
    .round () fun φ => ?_
  · have h' : ∀ e, Λ st e (Ck.eval (π s)) = d st e := h
    simp [Claim.ok, h']
  · have e : c.A (π s) = c.v := hok
    rw [← e]; exact hc _
end GKRReduction

section OracleProofTree
variable {F0 F K G R J X ι Ω Qs : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F0 K] [Algebra F K] [AddCommGroup G] [Module F G] [Fintype G]
  [Fintype R] [DecidableEq R] [Fintype J] [Fintype ι] [Fintype Ω] [Fintype Qs]

/-- public parameters of the commitment part; k = κ+1 -/
structure Par (F K R J Ω Qs : Type) [Field F] [Field K] [Algebra F K] (κ : ℕ) where
  ζ : J → K
  hat : (R → J → K) → R → F[X]
  hdeg : ∀ ψ i, (hat ψ i).natDegree ≤ κ
  hval : ∀ ψ i j, aeval (ζ j) (hat ψ i) = ψ i j
  ψ0 : Ω → R → J → K
  pos : Qs → Finset F

variable {κ : ℕ} (pp : Par F K R J Ω Qs κ) (e : ℕ)

/-- The tree of the oracle proof with rational opening.  First message: statement and committed points (x,v).  A leaf is true iff all
checks pass and the clause φ(statement, points, c, z1) holds. -/
noncomputable def rot (P : Mid F0 K (R → J → K) X) (D : Desc K (R → J → K) F0) (g1 g4 g5 : ℕ)
    (φ : X → (ι → F) → (ι → R → F) → (R → Fin e → G) → (Fin (κ + e) → G) → Prop) : Tree :=
  .round g1 (X × (ι → F) × (ι → R → F)) (R → Fin e → G) inferInstance fun ⟨st, x, v⟩ c =>
  .round P.g (Fin (κ + e) → G) P.C1 P.fin fun z1 τ =>
  P.rest st τ fun lam y => D.tree g4 lam y fun l' y' =>
  .round g4 Unit Ω inferInstance fun _ ω =>
  .round g4 K K inferInstance fun y0 γ =>
  .round g5 F[X] Qs inferInstance fun z2 q =>
  .done (φ st x v c z1 ∧ z2.natDegree ≤ 2 * κ ∧ ∑ j, aeval (pp.ζ j) z2 = y' + γ * y0 ∧
    ∀ a ∈ pp.pos q, ∃ s, x s = a ∧
      ∑ t : Fin (κ + e), x s ^ (t : ℕ) • z1 t = ∑ i, v s i • ∑ t : Fin e, x s ^ (t : ℕ) • c i t ∧
      z2.eval (x s) = ∑ i, (pp.hat (fun i j => (top_inner l').choose i j + γ * pp.ψ0 ω i j) i).eval
        (x s) * v s i)

/-- **Round-by-round knowledge soundness** of the oracle proof with any middle reduction -/
theorem rot_doomed [Nonempty Ω] (P : Mid F0 K (R → J → K) X) (D : Desc K (R → J → K) F0)
    (Wit : X → (R → J → K) → Prop) {ε εQ : ℚ} (hP : P.Sound Wit ε) (s0 g1 g4 g5 : ℕ)
    (he : 1 ≤ e) (hek : e ≤ κ) (hK : RationalOpening.Killer pp.ψ0)
    (hQ : ∀ A : Finset F, A.card ≤ 2 * κ + s0 → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (Ext : (ι → F) → (ι → R → F) → (R → Fin e → G) → (Fin (κ + e) → G) → (R → J → K))
    (hExt : ∀ x v c z, ComposedSoundness.IsExt κ s0 x v pp.ζ (LigeroProximity.agree x v c z) (Ext x v c z))
    (h1 : LigeroProximity.pinError (Fintype.card ι) (Fintype.card R) (κ + 1) e s0 (Fintype.card G) / 2 ^ g1 ≤ ε)
    (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε) (h5 : εQ / 2 ^ g5 ≤ ε) :
    Doomed ε (rot pp e P D g1 g4 g5 fun st x v c z => ¬ Wit st (Ext x v c z)) := by
  classical
  have hε : 0 ≤ ε := le_trans (by positivity) h4
  have hQ0 : 0 ≤ εQ := (Pr_nonneg _).trans (hQ ∅ (by simp))
  have hK0 : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hΩ0 : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine .round _ (fun m => gle (ComposedSoundness.pin (G := G) m.2.1 m.2.2 κ e s0 he) h1) ?_
  rintro ⟨st, x, v⟩ c hc
  have hg : ∀ z, RationalOpening.PinGood κ e s0 x v (LigeroProximity.agree x v c z) := fun z => by
    by_contra h; exact hc ⟨_, h⟩
  have H : ∀ z : Fin (κ + e) → G, ∃ bad : P.C1 → Prop, @Pr _ P.fin bad / 2 ^ P.g ≤ ε ∧
      ∀ τ, ¬ bad τ → ¬ Wit st (Ext x v c z) → ∀ cont,
        (∀ l y, l (Ext x v c z) ≠ y → Doomed ε (cont l y)) → Doomed ε (P.rest st τ cont) := by
    intro z
    by_cases hw : Wit st (Ext x v c z)
    · exact ⟨fun _ => False, by rw [@Pr_false _ P.fin _ (by simp)]; simpa using hε,
        fun _ _ h => absurd hw h⟩
    · obtain ⟨bad, a, b⟩ := hP.doomed st _ hw
      exact ⟨bad, a, fun τ h _ => b τ h⟩
  choose bad hb1 hb2 using H
  refine .round bad hb1 fun z τ hτ => ?_
  by_cases hw : Wit st (Ext x v c z)
  · exact hP.triv _ _ _ fun _ _ => D.triv _ _ _ _ _ hε fun _ _ => .all hε fun _ _ =>
      .all hε fun _ _ => .all hε fun _ _ => .done fun h => h.1 hw
  refine hb2 z τ hτ hw _ fun lam y hy => D.doomed _ _ _ _ _ _ h4 hy fun l' y' hy' => ?_
  obtain ⟨B, hB, hs⟩ := ComposedSoundness.rbr_ext hK hek (hg z) pp.ζ _ (hExt x v c z)
  refine .round (fun _ ω => ω ∈ B) (fun _ => gle ?_ h4) fun _ ω hω => ?_
  · unfold Pr
    rw [div_le_div_iff₀ hΩ0 hK0, one_mul]
    simp only [filter_mem_eq_inter, univ_inter]
    exact_mod_cast hB
  choose γ0 h0 using hs (top_inner l').choose y'
    (fun h => hy' (((top_inner l').choose_spec _).trans h)) ω hω
  refine .round (fun y0 γ => γ = γ0 y0) (fun y0 => gle ?_ h4) fun y0 γ hγ => ?_
  · unfold Pr
    gcongr
    exact_mod_cast card_le_one.2 fun a ha b hb => by
      have h1 := ComposedSoundness.mf ha
      have h2 := ComposedSoundness.mf hb
      exact Eq.trans h1 (Eq.symm h2)
  refine .round _ (fun z2 => gle ?_ h5) fun _ _ h => .done h
  by_cases hz : z2.natDegree ≤ 2 * κ ∧ ∑ j, aeval (pp.ζ j) z2 = y' + γ * y0
  · refine le_trans (Pr_mono ?_) (hQ _ (h0 y0 γ hγ _ _ (pp.hdeg _) (pp.hval _) hz.1 hz.2))
    intro q hq a ha
    obtain ⟨t, h1, h2, h3⟩ := hq.2.2.2 a ha
    exact mem_image.2 ⟨t, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, h3⟩, h1⟩
  · rw [Pr_false (fun q h => hz ⟨h.2.1, h.2.2.1⟩)]; exact hQ0

/-- **Completeness** of the same tree: for a true statement st0 the honest prover reaches a leaf
where all checks pass and the statement in the first message is st0. -/
theorem rot_wins (P : Mid F0 K (R → J → K) X) (D : Desc K (R → J → K) F0)
    (Wit : X → (R → J → K) → Prop) (hP : P.Complete Wit) (g1 g4 g5 : ℕ)
    (x : ι → F) (hpos : ∀ q, ∀ a ∈ pp.pos q, ∃ s, x s = a) (st0 : X) (w : R → J → K)
    (hw : Wit st0 w) :
    Wins (rot (G := G) (ι := ι) pp e P D g1 g4 g5 fun st _ _ _ _ => st = st0) := by
  refine .round (st0, x, fun s i => (pp.hat w i).eval (x s)) fun c =>
    .round (fun n => ∑ i, ∑ t : Fin e, (Polynomial.X ^ (t : ℕ) * pp.hat w i).coeff n • c i t)
    fun τ => hP st0 w hw τ _ fun lam => D.wins _ _ _ _ fun l' => .round () fun ω =>
    .round (RationalOpening.pair (pp.ψ0 ω) w) fun γ =>
    .round (∑ i, pp.hat (fun i j => (top_inner l').choose i j + γ * pp.ψ0 ω i j) i * pp.hat w i)
    fun q => .done ?_
  obtain ⟨c1, c2, c3⟩ := RationalOpening.complete_sum
    (pp.hdeg fun i j => (top_inner l').choose i j + γ * pp.ψ0 ω i j) (pp.hdeg w)
    (pp.hval _) (pp.hval w)
  refine ⟨rfl, c1, ?_, fun a ha => ?_⟩
  · rw [c2, RationalOpening.pair_add]
    congr 1
    exact ((top_inner l').choose_spec w).symm
  · obtain ⟨s, hs⟩ := hpos q a ha
    refine ⟨s, hs, ?_, c3 _⟩
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_smul]
    congr 1
    have hd : (Polynomial.X ^ (t : ℕ) * pp.hat w i).natDegree < κ + e := by
      have h1 := natDegree_mul_le (p := Polynomial.X ^ (t : ℕ)) (q := pp.hat w i)
      have h2 := pp.hdeg w i
      have h3 := t.2
      rw [natDegree_X_pow] at h1; omega
    have := eval_eq_sum_range' hd (x s)
    rw [Finset.sum_range, eval_mul, eval_pow, eval_X] at this
    rw [mul_comm (eval _ _), this]
    exact sum_congr rfl fun n _ => mul_comm _ _

variable [Nonempty Ω] (D : Desc K (R → J → K) F0) {ε εQ : ℚ} (s0 g1 g2 g3 g4 g5 : ℕ)
  (Ext : (ι → F) → (ι → R → F) → (R → Fin e → G) → (Fin (κ + e) → G) → (R → J → K))

/-- **Affine R1CS: state-restoration knowledge error t·ε.** -/
theorem rot_r1cs_sr {ν : ℕ} (A B C : (R → J → K) →ₗ[F0] ((Fin ν → Bool) → K))
    (a0 b0 c0 : X → (Fin ν → Bool) → K) (he : 1 ≤ e) (hek : e ≤ κ) (hK : RationalOpening.Killer pp.ψ0)
    (hQ : ∀ A : Finset F, A.card ≤ 2 * κ + s0 → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (hExt : ∀ x v c z, ComposedSoundness.IsExt κ s0 x v pp.ζ (LigeroProximity.agree x v c z) (Ext x v c z))
    (h1 : LigeroProximity.pinError (Fintype.card ι) (Fintype.card R) (κ + 1) e s0 (Fintype.card G) / 2 ^ g1 ≤ ε)
    (h2 : ν / (Fintype.card K : ℚ) / 2 ^ g2 ≤ ε) (h3 : 2 / (Fintype.card K : ℚ) / 2 ^ g3 ≤ ε)
    (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε) (h5 : εQ / 2 ^ g5 ≤ ε) (t : ℕ)
    (Ad : Adv [rot pp e (zero A B C a0 b0 c0 g2 g3 g4) D g1 g4 g5
      fun st x v c z => ¬ R1CS A B C a0 b0 c0 st (Ext x v c z)] t) : win Ad ≤ t * ε :=
  sr_sound (le_trans (by positivity) h4) Ad fun T hT => by
    rw [List.mem_singleton.1 hT]
    exact rot_doomed pp e _ D _ (zero_sound A B C a0 b0 c0 h2 h3 h4) s0 g1 g4 g5 he hek hK hQ
      Ext hExt h1 h4 h5

/-- **Layered-circuit last layer (GKR over F1, re-randomise, descend, open): error t·ε.**
Used by the page keccak-layer-tower. -/
theorem rot_gkr_sr {F1 I : Type} [Fintype F0] [Field F1] [Fintype F1] [Algebra F0 F1] [Fintype I]
    {a q E : ℕ} (b : Module.Basis I F0 F1) (m1 : ℕ) (hm : Module.finrank F0 F1 ≤ 2 ^ m1)
    (Ck : LayeredSumcheck.AndLayerRounds.Circ F0 I a q) (π : (R → J → K) →ₗ[F0] (Fin a → F0))
    (Λ : X → Fin E → (Fin q → F0) →ₗ[F0] F0) (d : X → Fin E → F0)
    (he : 1 ≤ e) (hek : e ≤ κ) (hK : RationalOpening.Killer pp.ψ0)
    (hQ : ∀ A : Finset F, A.card ≤ 2 * κ + s0 → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (hExt : ∀ x v c z, ComposedSoundness.IsExt κ s0 x v pp.ζ (LigeroProximity.agree x v c z) (Ext x v c z))
    (h1 : LigeroProximity.pinError (Fintype.card ι) (Fintype.card R) (κ + 1) e s0 (Fintype.card G) / 2 ^ g1 ≤ ε)
    (h2 : 1 / (Fintype.card F1 : ℚ) / 2 ^ g2 ≤ ε) (h3 : 2 / (Fintype.card F1 : ℚ) / 2 ^ g3 ≤ ε)
    (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε) (h5 : εQ / 2 ^ g5 ≤ ε) (t : ℕ)
    (Ad : Adv [rot pp e (gkr b m1 Ck π Λ d g2 g3 g4) D g1 g4 g5
      fun st x v c z => ¬ CircWit Ck π Λ d st (Ext x v c z)] t) : win Ad ≤ t * ε :=
  sr_sound (le_trans (by positivity) h4) Ad fun T hT => by
    rw [List.mem_singleton.1 hT]
    exact rot_doomed pp e _ D _ (gkr_sound b m1 Ck π Λ d hm h2 h3 h4) s0 g1 g4 g5 he hek hK hQ
      Ext hExt h1 h4 h5

/-- descents exist: the one-step instance (longer towers: iterate Desc.step) -/
noncomputable example [Fintype F0] : Desc K (R → J → K) F0 :=
  have : Module.Finite F0 K := Module.Finite.of_finite
  Desc.step (F' := K) (Module.finBasis F0 K) (Desc.top K _)
end OracleProofTree
end StateRestoration
#print axioms StateRestoration.sr_sound
#print axioms StateRestoration.Desc.step
#print axioms StateRestoration.zero_sound
#print axioms StateRestoration.zero_complete
#print axioms StateRestoration.gkr_sound
#print axioms StateRestoration.gkr_complete
#print axioms StateRestoration.rot_doomed
#print axioms StateRestoration.rot_wins
#print axioms StateRestoration.rot_r1cs_sr
#print axioms StateRestoration.rot_gkr_sr
