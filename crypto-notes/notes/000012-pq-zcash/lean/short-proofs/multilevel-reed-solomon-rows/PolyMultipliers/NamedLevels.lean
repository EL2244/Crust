import PolyMultipliers.RankKeepingHash
import PolyMultipliers.ProductMultipliers
/-! The theorem on named levels: assembly and completeness. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K F L' I W M Ch Uu Ξ Y Y' St O Msg Wit Q J : Type} [Field B] [Field K] [Field F] [Field L']
  [Algebra B K] [Algebra B F] [Algebra B L'] [Fintype I] [Fintype W] [Fintype M] [Fintype Ch]
  [Fintype Uu] [Fintype Ξ] [Fintype Q] [Fintype J] {Dom : Finset B} {s N As k r μ : ℕ}

theorem level_second [Fintype K] [Fintype F] [Algebra K F] [FiniteDimensional B F] (σ : Split B B I μ)
    {H L d τ τ' : ℕ} {ε : ℝ≥0} {Off : Set (Fin s → Unit → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {Xb : ℕ → K[X]} {Δ : K[X] →ₗ[K] K[X]} {θ : ℕ → K} {Pt : Finset K} (hX : ∀ c, (Xb c).degree = c)
    (hΔ : ∀ c < s * N, Δ (Xb c) = θ c • Xb c) (hθ : Set.InjOn θ (Set.Iio (s * N)))
    (hP : s * N + τ - 1 ≤ #Pt) (hN : N ≤ As) (hd : 0 < d) (hH : 0 < H)
    (h1 : FewLive Off z N As (μ * H) r L ε) {π : St → Proto O} {y' : O → W × Unit → F}
    {y'' : O → I → F} {Adm : O → Set F[X]} {Rel : St → Table B ((W × Unit) × I) H → Prop}
    (s1 : ∀ st, S1 (Rel st) (π st) (fun o j => y' o j.1 * y'' o j.2) Adm) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver (μ * H) r Dom W Unit) (pr : Projection B H) :
    (level Off (ε + L.choose (d + 1) * (1 / Fintype.card K ^ (τ * d))) z
      (fun (u : Fin d → Pt → K) g => rankHash Xb Δ τ u (concat g))
      (⌊(((#Dom - N + 1) / (As - N + 1) : ℝ)) ^ (d - 1)⌋₊.choose 2 * ((s * N : ℕ) / Fintype.card F) ^ τ')
      (fun (ξ : Fin τ' → F) (g : Resp K Unit s N) i => aeval (ξ i) (concat g))
      fun st => upToZeta (π st) H ((H + r - 1 : ℕ) / #Z) Z).RBR fun p =>
      ∀ f, p.Valid (σ.lastChecks y' y'' Adm (μ * H + (finrank B F - 1) * μ))
        (max As (μ * H + (finrank B F - 1) * μ + r) - 1) f →
        Rel p.st fun j => pr.pr (σ.cmpRat (A.fracs p.U
          (agree p.U₀ p.U p.z fun a c => f.1 a c) j.1) j.2) := by
  refine (level_sound (Rd := fun φ => some fun j : (W × Unit) × I => pr.pr (σ.cmpRat (φ j.1) j.2))
    (fin := σ.lastChecks y' y'' Adm (μ * H + (finrank B F - 1) * μ)) (Rel := Rel)
    (Θ := max As (μ * H + (finrank B F - 1) * μ + r) - 1) A hN hd h1
    (εh := 1 / Fintype.card K ^ (τ * d)) (εp := ((s * N : ℕ) / Fintype.card F) ^ τ')
    (by simpa using hash_keepsRank hX hΔ hθ hP) (by simpa using points_keepRank τ') (by omega)
    fun st => ?_).mono fun p hp f hf => ?_
  · have := second_projected σ hH (r := r) (Z := Z) (fun o ζ h =>
      realises_product σ (hZ ζ h) (y' o) (y'' o)) (Nat.sub_le_sub_right (le_max_right As _) 1) pr (s1 st)
    rw [second_eq, finrank_self, one_mul] at this
    exact this
  · obtain ⟨_, e, h⟩ := hp f hf
    exact Option.some_inj.1 e ▸ h

theorem next_tables [Fintype F] {l n H Θ : ℕ} {εq : ℝ≥0} {pts : Q → Set Dom} (hq : LastRound pts Θ εq)
    (p : Stage St K W M O Dom s N) (fin : O → Msg → Final (W × M) L')
    (read : Table B J H → Resp K M s N × Msg) (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      p.named (read f).1 ∧ (p.state fin (read f)).accepts (pts q)) :
    S1 (fun f => p.Valid fin Θ (read f)) (handDown εq w v) (fun o j => eqw o.1 (idx j))
      fun o => {h | o.2.1 h = o.2.2} :=
  handDown_tables idx w v fun f hf => (Pr_mono (h f)).trans (invalid_points hq hf)

theorem linear_form {n H : ℕ} {idx : J → Fin n → Bool} (hi : idx.Injective)
    (l : Table B J H →ₗ[B] F) : ∃ w : (Fin n → Bool) → Dual F F[X],
      ∀ f, l f = ∑ j, w (idx j) ((f j : B[X]).map (algebraMap B F)) := by
  refine ⟨Function.extend idx (fun j => ∑ a : Fin H,
    l (Pi.single j (degreeLT.basis B H a)) • lcoeff F a) 0, fun f => ?_⟩
  conv_lhs => rw [← univ_sum_single f, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have e := (l ∘ₗ LinearMap.single B _ j).congr_arg ((degreeLT.basis B H).sum_repr (f j))
  rw [map_sum] at e
  rw [hi.extend_apply, LinearMap.sum_apply]
  refine e.symm.trans (sum_congr rfl fun a _ => ?_)
  simp [Algebra.smul_def, mul_comm]

theorem handDown_complete [Fintype F] {l n H : ℕ} {εq : ℝ≥0} (idx : J → Fin n → Bool)
    (w : Q → (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : Q → (Fin l → Bool) → F)
    (f : Table B J H) (h : ∀ q a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) :
    (handDown εq w v).Complete fun o =>
      o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2 := by
  intro c
  have := cube_complete n (fun b => ∑ a, eqw c.2 a • w c.1 a b)
    fun b => ∑ j with idx j = b, (f j : B[X]).map (algebraMap B F)
  have key : ∀ {A : Type} [AddCommMonoid A] (g : (Fin n → Bool) → J → A),
      ∑ b, ∑ j with idx j = b, g b j = ∑ j, g (idx j) j := fun g => by
    rw [← sum_fiberwise univ idx]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
  simp only [map_sum, smul_sum, key] at this
  convert this using 2
  · simp only [fold, C_mul', map_sum]
  · simp only [← h, mul_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact sum_comm

theorem level_complete {e : ℕ} {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {ε₁ ε₂ : ℝ≥0} {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L'} (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N)
    (hOff : 0 ∈ Off) (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ((π st).bind fun o => .send Msg fun m => .done (fin o m)).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (level Off ε₁ z name ε₂ name' π).Complete fun p =>
      p.st = st ∧ ∃ f', p.named f'.1 ∧ (p.state fin f').accepts Set.univ := by
  refine ⟨(⟨0, hOff⟩, fun i c => ev (f (i, c))), fun c => ?_⟩
  let g : Resp K M s N := fun a m => ⟨∑ i, z c.1 a i * (f (i, m)).map (algebraMap B K), mem_degreeLT.2
    (deg_sum_lt _ fun i _ => deg_mul_lt (hz _ a i) (by rw [degree_map]; exact hf _) hN)⟩
  refine ⟨name c.2 g, fun ξ => ⟨name' ξ g, st, (Proto.complete_bind _ _).2
    (((Proto.complete_bind _ _).1 hπ).mono fun o ⟨m, hm⟩ => ⟨rfl, (g, m), ⟨rfl, rfl⟩, hm.1,
      fun x _ => ⟨mem_agree.2 fun a m => ?_, fun E hE => hm.2 E hE x⟩⟩)⟩⟩
  simp [g, ev_sum, ev_map]

theorem compose_complete {P St' Wit' : Type} {first : Proto P} {st : P → St} {st₀ : St}
    {ext : P → Wit' → Option Wit} {next : P → Proto (Outcome St' Wit')}
    (h : first.Complete fun p => st p = st₀ ∧ (next p).Complete Outcome.accept) :
    (first.bind fun p => (next p).bind fun o => .done (⟨st p, o.accept, o.extracted.bind (ext p)⟩ :
      Outcome St Wit)).Complete fun o => o.st = st₀ ∧ o.accept :=
  (Proto.complete_bind _ _).2 (h.mono fun _ hp => (Proto.complete_bind _ _).2
    (hp.2.mono fun _ ho => ⟨hp.1, ho⟩))
end PolyMultLevels
