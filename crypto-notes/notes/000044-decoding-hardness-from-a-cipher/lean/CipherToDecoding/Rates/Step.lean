import CipherToDecoding.Rates.Filling
import CipherToDecoding.Rates.Support

/-!
# From noisy equations to more exact ones

Lemma 14.7. Scatter the noisy equations `(A, A e + ν)` over the rows of a much taller matrix, add the sparse noise `Ξ`
to it, and multiply by a uniform `H`. This gives exact equations for a longer secret, which consists of `e` and all the
errors `Ξ e + ν`. Their matrix looks uniform even to someone who knows this secret, although it has more rows than there
were equations.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

section Scatter
variable {Q B C : Type} [Fintype Q] [Fintype B]

open Classical in
/-- Row `q` goes to the place `p q` of the block `q`. -/
def scatter (p : Q → B) : Matrix (Q × B) Q F2 := of fun i q => if q = i.1 then (if i.2 = p i.1 then 1 else 0) else 0

omit [Fintype B] in
theorem scatter_mulVec [DecidableEq B] (p : Q → B) (v : Q → F2) (i : Q × B) :
    (scatter p *ᵥ v) i = if i.2 = p i.1 then v i.1 else 0 := by
  classical
  by_cases h : i.2 = p i.1 <;> simp [scatter, mulVec, dotProduct, h]

omit [Fintype B] in
theorem scatter_mul [DecidableEq B] (p : Q → B) (A : Matrix Q C F2) (i : Q × B) (j : C) :
    (scatter p * A) i j = if i.2 = p i.1 then A i.1 j else 0 := scatter_mulVec p (A · j) i

theorem hammingNorm_scatter (p : Q → B) (v : Q → F2) : hammingNorm (scatter p *ᵥ v) = hammingNorm v := by
  classical
  simp only [hammingNorm_eq_sum, Fintype.sum_prod_type, scatter_mulVec]
  exact Finset.sum_congr rfl fun q _ => (Fintype.sum_eq_single (p q) fun b ne => by simp [ne]).trans (by simp)

theorem hammingNorm_sumElim (v : Q → F2) (w : B → F2) : hammingNorm (Sum.elim v w) = hammingNorm v + hammingNorm w := by
  simp only [hammingNorm_eq_sum]
  exact Fintype.sum_sum_type _

/-- The new secret: `e`, followed by the errors `Ξ e + ν`, where `ν` is scattered at random. -/
def withErrors [Fintype C] [Nonempty B] (μ : Law ((C → F2) × (Q → F2))) (Ξ : Law (Matrix (Q × B) C F2)) :
    Law (C ⊕ Q × B → F2) :=
  μ.bind fun c => (unif (Q → B)).bind fun p => Ξ.map fun N => Sum.elim c.1 (N *ᵥ c.1 + scatter p *ᵥ c.2)

end Scatter

variable {A B C I J Q R : ℕ → Type} [∀ s, Fintype (B s)] [∀ s, Fintype (C s)] [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
  [∀ s, Fintype (Q s)] [∀ s, Fintype (R s)] [Few B] [Few C] [Few I] [Few J] [Few Q] [Few R]

/-- The three hybrids of Lemma 14.7. Thanks to the noise, uniform rows on the secret set `S` look like rows `Z F` of low
rank. Behind `H`, such rows on `S` look like such rows everywhere. And thanks to the noise, those look uniform. -/
theorem Fills.hidden_mul {Ξ : ∀ s, Law (Matrix (I s) (C s) F2)} {e : ∀ s, C s → F2} (fills : Fills J Ξ e)
    {σ : ∀ s, Law (A s)} {S : ∀ s, A s → I s → Prop}
    (support : Hidden fun s => (σ s).bind fun a => (unif (Matrix (I s) (J s) F2)).bind fun Z =>
      law fun H : Matrix (R s) (I s) F2 => (H, H * (keep (S s a) * Z)))
    (room : Negl fun s => 2 ^ card (R s) / 2 ^ card (I s)) :
    Hidden fun s => (σ s).bind fun a => (unif (Matrix (R s) (I s) F2)).bind fun H => (Ξ s).bind fun N =>
      law fun U : Matrix (I s) (C s) F2 => ((H, N *ᵥ e s), H * (keep (S s a) * U + N)) := by
  obtain ⟨γ, marginal, fills⟩ := fills
  simp only [marginal, Law.map_bind]
  have lowRank : (fun s => (σ s).bind fun a => (unif (Matrix (R s) (I s) F2)).bind fun H => (γ s).bind fun c =>
        law fun U : Matrix (I s) (C s) F2 => ((H, c.2 *ᵥ e s), H * (keep (S s a) * U + c.2))) ≋
      fun s => (σ s).bind fun a => (unif (Matrix (R s) (I s) F2)).bind fun H => (γ s).bind fun c =>
        law fun Z : Matrix (I s) (J s) F2 => ((H, c.2 *ᵥ e s), H * (keep (S s a) * (Z * c.1) + c.2)) := by
    refine .bind _ fun a _ => .bind _ fun H _ => ?_
    have behind := (fills fun s => S s (a s)).symm.map
      (((Easy.const H).prodMk Easy.id.snd.fst).prodMk ((Easy.const H).matMul Easy.id.snd.snd))
    exact behind.congr (by same_draws) (by same_draws)
  have spread : (fun s => (σ s).bind fun a => (unif (Matrix (R s) (I s) F2)).bind fun H => (γ s).bind fun c =>
        law fun Z : Matrix (I s) (J s) F2 => ((H, c.2 *ᵥ e s), H * (keep (S s a) * (Z * c.1) + c.2))) ≋
      fun s => (unif (Matrix (R s) (I s) F2)).bind fun H => (γ s).bind fun c =>
        law fun W : Matrix (R s) (J s) F2 => ((H, c.2 *ᵥ e s), W * c.1 + H * c.2) := by
    refine (alike_bind_map support.alike γ (fun s c p => ((p.1, c.2 *ᵥ e s), p.2 * c.1 + p.1 * c.2)) fun c =>
      (Easy.id.fst.prodMk (.const _)).prodMk ((Easy.id.snd.matMul (.const fun s => (c s).1)).add
        (Easy.id.fst.matMul (.const fun s => (c s).2)))).congr (fun s => ?_) fun s => ?_
    all_goals
      same_law φ
      draw c from γ s
    · simp only [Matrix.mul_add, Matrix.mul_assoc]
      exact Law.ex_congr _ fun a => Law.ex_comm _ _ _
    · simp only [Law.ex_const]
  have everywhere : Hidden fun s => (γ s).bind fun c =>
      law fun Z : Matrix (I s) (J s) F2 => (c.2 *ᵥ e s, Z * c.1 + c.2) := by
    have all (s) (U : Matrix (I s) (C s) F2) : keep (fun _ => True) * U = U :=
      Matrix.ext fun i j => (keep_mul _ U i j).trans (ite_eq_left trivial)
    refine .of_alike_prod (π := fun s => (γ s).map (·.2 *ᵥ e s))
      (((fills fun _ _ => True).map Easy.id.snd).congr (fun s => ?_) fun s => ?_)
    all_goals
      same_law φ
      simp only [all]
    exact Law.ex_congr _ fun c => ex_shift c.2 fun U => φ (c.2 *ᵥ e s, U)
  refine Hidden.of_alike (.bind_of_good _ (fun _ H => Surjective H.mulVec) (room.mono fun _ => pr_not_surjective)
    fun H _ onto => ?_) (lowRank.trans spread)
  refine (everywhere.map ((Easy.const H).prodMk .id) ((Easy.const H).matMul Easy.id.snd)
    (onto.mono fun _ onto _ => law_mul_of_surjective onto)).of_alike (.of_eventually_eq (onto.mono fun s onto => ?_))
  same_law φ
  simp only [Matrix.mul_add, ← Matrix.mul_assoc]
  exact Law.ex_congr _ fun c => (ex_unif_comp (law_mul_of_surjective onto) _).symm

variable [∀ s, Nonempty (B s)] {Ξ : ∀ s, Law (Matrix (Q s × B s) (C s) F2)}

/-- The wrong equations and their places are part of the new secret, so we fix them. The others are uniform rows at
secret places. -/
theorem hidden_scattered {e : ∀ s, C s → F2} {ν : ∀ s, Q s → F2}
    (h : Hidden fun s => (unif (Q s → B s)).bind fun p => (unif (Matrix (R s) (Q s × B s) F2)).bind fun H =>
      (Ξ s).bind fun N => law fun U : Matrix (Q s × B s) (C s) F2 =>
        ((H, N *ᵥ e s), H * (keep (Used {q | ν s q = 0} p) * U + N))) :
    Hidden fun s => (unif (Q s → B s)).bind fun p => (unif (Matrix (R s) (Q s × B s) F2)).bind fun H =>
      (Ξ s).bind fun N => law fun A : Matrix (Q s) (C s) F2 =>
        ((H, Sum.elim (e s) (N *ᵥ e s + scatter p *ᵥ ν s)), H * (scatter p * A + N)) := by
  classical
  have fixed : Hidden fun s => (unif (Q s → B s)).bind fun p₀ => (unif (Matrix (Q s) (C s) F2)).bind fun A₀ =>
      (unif (Q s → B s)).bind fun p => (unif (Matrix (R s) (Q s × B s) F2)).bind fun H => (Ξ s).bind fun N =>
        law fun U : Matrix (Q s × B s) (C s) F2 => ((H, Sum.elim (e s) (N *ᵥ e s + scatter p₀ *ᵥ ν s)),
          H * (keep (Used {q | ν s q = 0} p) * U + N) + H * (scatter p₀ * (keep (ν s · ≠ 0) * A₀))) := by
    refine .bind _ fun p₀ _ => .bind _ fun A₀ _ => ?_
    have secret : Easy fun s (v : Q s × B s → F2) => Sum.elim (e s) (v + scatter (p₀ s) *ᵥ ν s) :=
      (Easy.proj fun s => (IsProj.const (e s)).sumElim .id).comp (Easy.id.add (.const fun s => scatter (p₀ s) *ᵥ ν s))
    have shifted := hidden_add h (Easy.id.fst.prodMk (secret.comp Easy.id.snd))
      (Easy.id.fst.matMul (.const fun s => scatter (p₀ s) * (keep (ν s · ≠ 0) * A₀ s)))
    exact shifted.congr (by same_draws)
  refine fixed.congr fun s => ?_
  same_law φ
  refine (ex_unif_split (ν s · = 0) _).trans (Law.ex_congr _ fun p₀ => ?_)
  draw p from unif (Q s → B s)
  draw H from unif (Matrix (R s) (Q s × B s) F2)
  draw N from Ξ s
  refine (ex_rows_split (ν s · = 0) _).trans <| Law.ex_congr _ fun A => ?_
  rw [← law_rows (J := C s) (f := fun q => (q, p q)) fun _ _ h => congrArg Prod.fst h, ex_law]
  refine Law.ex_congr _ fun U => ?_
  rw [← Matrix.mul_add, add_right_comm]
  refine congrArg₂ (fun v T => φ ((H, Sum.elim (e s) (N *ᵥ e s + v)), H * (T + N))) (funext fun i => ?_)
    (Matrix.ext fun i j => ?_)
  · by_cases zero : ν s i.1 = 0 <;> simp [scatter_mulVec, zero]
  · obtain ⟨q, b⟩ := i
    by_cases zero : ν s q = 0 <;> by_cases here : b = p q <;> simp [scatter_mul, keep_mul, Used, zero, here]

/-- The reduction of Lemma 14.7. It poses the matrix `(H (A + Ξ) | H)` and the syndrome `H (A e + ν)`, with the rows of
`A` and of `A e + ν` scattered. -/
theorem hard_scattered {μ : ∀ s, Law ((C s → F2) × (Q s → F2))} (hard : Hard fun s => noisy (μ s))
    (hidden : Hidden fun s => (μ s).bind fun c => (unif (Q s → B s)).bind fun p =>
      (unif (Matrix (R s) (Q s × B s) F2)).bind fun H => (Ξ s).bind fun N => law fun A : Matrix (Q s) (C s) F2 =>
        ((H, Sum.elim c.1 (N *ᵥ c.1 + scatter p *ᵥ c.2)), H * (scatter p * A + N))) :
    Hard fun s => syndrome (R s) (withErrors (μ s) (Ξ s)) := by
  let problem (s) (x : (Matrix (R s) (Q s × B s) F2 × (C s ⊕ Q s × B s → F2)) × Matrix (R s) (C s) F2) :=
    ((fromCols x.2 x.1.1, fromCols x.2 x.1.1 *ᵥ x.1.2), x.1.2)
  have easy : Easy problem := ((easy_fromCols Easy.id.snd Easy.id.fst.fst).prodMk
    ((easy_fromCols Easy.id.snd Easy.id.fst.fst).mulVec Easy.id.fst.snd)).prodMk Easy.id.fst.snd
  have posed := Hard.reduce (π := fun s => (μ s).prod (unif (Matrix (Q s) (C s) F2)))
    (x := fun _ ω => (ω.2, ω.2 *ᵥ ω.1.1 + ω.1.2)) (y := fun _ ω => ω.1.1) hard
    (fun s => (unif (Q s → B s)).prod ((unif (Matrix (R s) (Q s × B s) F2)).prod (Ξ s)))
    (fun _ a x => (fromCols (a.2.1 * (scatter a.1 * x.1 + a.2.2)) a.2.1, a.2.1 *ᵥ scatter a.1 *ᵥ x.2))
    (fun _ a ω => Sum.elim ω.1.1 (a.2.2 *ᵥ ω.1.1 + scatter a.1 *ᵥ ω.1.2)) (fun _ _ z j => z.2 (.inl j))
    (fun a => (easy_fromCols ((Easy.const fun s => (a s).2.1).matMul (((Easy.const fun s => scatter (a s).1).matMul
      Easy.id.fst).add (.const fun s => (a s).2.2))) (.const fun s => (a s).2.1)).prodMk
      ((Easy.const fun s => (a s).2.1).mulVec ((Easy.const fun s => scatter (a s).1).mulVec Easy.id.snd)))
    (fun _ => .pi fun j => Easy.id.snd.apply fun s => Sum.inl (j s)) (.of_forall fun _ _ _ _ _ => rfl)
  refine posed.of_alike ((Alike.map hidden easy).congr (fun s => ?_) fun s => ?_)
  · same_law φ
    draw c from μ s
    simp only [problem, fromCols_mulVec_sumElim, ← mulVec_mulVec, add_mulVec, mulVec_add, add_assoc,
      LinearBits.add_add_cancel_left]
  · unfold syndrome withErrors
    same_law φ
    simp only [Law.ex_const]
    refine Law.ex_congr _ fun c => Law.ex_congr _ fun p => ?_
    draw N from Ξ s
    exact ex_fromCols _

/-- The new secret is usually light. The noise avoids the added coordinates, so only the original ones count for
`Ξ e`. -/
theorem likely_light {O C Q B : Type} [Fintype O] [Fintype C] [DecidableEq C] [Fintype Q] [Fintype B] {old : O ↪ C}
    {Ξ : Law (Matrix (Q × B) C F2)} {k t : ℕ} (rare : ∀ i j, (Ξ.pr fun N => N i j ≠ 0) ≤ 1 / 2 ^ k)
    (avoids : ∀ N ∈ Ξ.support, ∀ i, ∀ j ∈ (Finset.univ.map old)ᶜ, N i j = 0) (e : C → F2) (ν : Q → F2) (p : Q → B)
    (pos : 0 < t) (mean : 2 * (card (Q × B) * hammingNorm (e ∘ old)) ≤ t * 2 ^ k) : 1 / 2 ≤ Ξ.pr fun N =>
      hammingNorm (Sum.elim e (N *ᵥ e + scatter p *ᵥ ν)) ≤ hammingNorm e + (t + hammingNorm ν) := by
  refine (likely_sparse Ξ (fun N => N) e (Finset.map old {j | e (old j) ≠ 0}) (d := 1) pos rare
    (fun N hN i j noise used => ?_) (by rw [one_mul, Finset.card_map]; exact mean)).trans (Ξ.pr_mono fun N sparse => ?_)
  · have original : j ∈ Finset.univ.map old := by_contra fun added => noise (avoids N hN i j (Finset.mem_compl.2 added))
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 original
    exact Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, used⟩, rfl⟩
  · have triangle := hammingNorm_add_le (N *ᵥ e) (scatter p *ᵥ ν)
    rw [hammingNorm_scatter] at triangle
    rw [hammingNorm_sumElim]
    omega

/-- One step turns a noise rate `λ ^ (v - c)` into `λ ^ (c + x)` exact equations. It adds about `λ ^ (c + q x)`
coordinates, and hardly any weight, if the weight on the original coordinates is small enough. -/
def Steps (q K : ℕ) : Prop :=
  ∀ (S : Shape) (w c v x : ℕ), S.Weight w → w + q * x + K ≤ v → v < c → S.Reaches c v →
    ∃ T : Shape, S.ExtendsTo T (c + q * x + K) ∧ T.Weight (v + K) ∧ T.Exact (c + x)

/-- A secret of `S`, followed by the coordinates `I`, with total weight at most `λ ^ v`. -/
abbrev Shape.append (S : Shape) (I : ℕ → Type) [∀ s, Fintype (I s)] [Few I] (v : ℕ) : Shape where
  Col s := S.Col s ⊕ I s
  ok s e := S.ok s (e ∘ .inl) ∧ hammingNorm e ≤ 2 ^ (v * s)

theorem Shape.extendsTo_append (S : Shape) {c : ℕ} (size : UpTo c fun s => card (I s)) (v : ℕ) :
    S.ExtendsTo (S.append I v) c :=
  ⟨fun _ => ⟨.inl, Sum.inl_injective⟩, fun _ _ h => h.1,
    size.of_le fun s => Nat.sub_le_iff_le_add'.2 (Fintype.card_sum (α := S.Col s) (β := I s)).le⟩

/-- **Lemma 14.7,** from the sparse noise and the syndromes with a common support. -/
theorem NoiseFills.steps {q K L : ℕ} (noise : NoiseFills K) (support : CommonSupport q L) (pos : 0 < q) :
    Steps q (K + 2 * L + 4) := by
  classical
  rintro S w c v x light room lt ⟨T, longer, weight, noisy⟩
  have ⟨old, restricts, few_added⟩ := longer
  have x_le : x ≤ q * x := Nat.le_mul_of_pos_left x pos
  -- we take the noisy equations `Q`, and give each a block of places `B`
  let Q (s : ℕ) := Fin (2 ^ ((c + K + L + 1) * s))
  let B (s : ℕ) := Fin (2 ^ ((q * x + L) * s))
  have places (s : ℕ) : card (Q s × B s) = 2 ^ ((c + K + L + 1 + (q * x + L)) * s) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add, ← add_mul]
  have few_places := (UpTo.self _).of_le fun s => (places s).le
  obtain ⟨μ, ok, hard⟩ := noisy Q
  have wrong : ∀ᶠ s in atTop, ∀ p ∈ (μ s).support, hammingNorm p.2 ≤ 2 ^ ((v + K + L + 1) * s) := by
    filter_upwards [ok] with s ok p hp
    refine Nat.le_of_mul_le_mul_left ((ok p hp).2.trans_eq ?_) (Nat.two_pow_pos ((c - v) * s))
    rw [Fintype.card_fin, ← pow_add, ← add_mul, show c - v + (v + K + L + 1) = c + K + L + 1 by omega]
  obtain ⟨J, _, _, size, noise⟩ := noise c
  obtain ⟨Ξ, rare, avoids, fills⟩ := noise (fun s => Q s × B s) T.Col (fun s => (Finset.univ.map (old s))ᶜ)
    (few_added.of_le fun s => by simp [Finset.card_compl])
  refine ⟨_, (longer.trans (T.extendsTo_append few_places (v + (K + 2 * L + 4)))).weaken (by omega),
    .of_forall fun _ _ h => h.2, fun R _ _ checks => ?_⟩
  -- the new secret is hard to find, because at least half of the equations are true
  have extended : Hard fun s => syndrome (R s) (withErrors (μ s) (Ξ s)) := by
    refine hard_scattered hard (.bind μ fun p hp => ?_)
    have sparse : UpTo v fun s => hammingNorm (p s).1 := (ok.and weight).mono fun s h => h.2 _ (h.1 _ (hp s)).1
    have live : ∀ᶠ s in atTop, 2 ^ ((c + K + L) * s) ≤ Finset.card {i | (p s).2 i = 0} := by
      filter_upwards [wrong, ((UpTo.self (c + K + L)).add (.self (v + K + L + 1))).weaken (b := c + K + L + 1)]
        with s wrong room
      have := wrong _ (hp s)
      have := (card_zero_add_hammingNorm (p s).2).trans (Fintype.card_fin _)
      omega
    have wide : Negl fun s => 2 ^ card (R s) / 2 ^ card (Q s × B s) := checks.negl_of_le fun s =>
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right s (by omega))).trans (places s).ge
    exact hidden_scattered (e := fun s => (p s).1) (ν := fun s => (p s).2)
      ((fills _ sparse.weaken).hidden_mul (support (c + K) x R J Q _ checks.weaken size live) wide)
  -- it is light with probability 1/2, and we condition on that
  refine exists_hard_of_likely _ extended (.const 2) ?_
  filter_upwards [ok, wrong, weight, light, rare,
    ((UpTo.of_small (.const 2)).mul (few_places.mul (.self w))).weaken (b := v + c),
    ((UpTo.self v).add ((UpTo.self v).add (.self (v + K + L + 1)))).weaken (b := v + (K + 2 * L + 4))]
    with s ok wrong weight light rare mean total
  rw [add_mul v, pow_add] at mean
  rw [Nat.cast_ofNat, ← div_le_iff₀' two_pos]
  simp only [withErrors, Law.pr_bind, Law.pr_map]
  refine Law.const_le_ex_support _ fun ⟨e, ν⟩ mem => Law.const_le_ex _ fun p => ?_
  refine (likely_light rare (avoids s) e ν p (Nat.two_pow_pos (v * s)) (le_trans ?_ mean)).trans
    (Law.pr_mono _ fun N sparse => ⟨(ok _ mem).1, sparse.trans (le_trans ?_ total)⟩)
  · exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (light _ (restricts s e (ok _ mem).1)))
  · exact add_le_add (weight e (ok _ mem).1) (add_le_add le_rfl (wrong _ mem))

end CipherToDecoding.Rates
