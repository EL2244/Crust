import RedrawFloors.ShortSignatureStatements
import RedrawFloors.RewindFloor
import RedrawFloors.AzumaFloorEvent
/-! What a forger can do from what it knows of the oracle. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S α : Type}

lemma simR_nr {k : α → LateR X Y M S} (hk : ∀ r, (k r).NoRew) :
    ∀ (t : Q X Y α) (c : X → Option Y), (simR t c k).NoRew
  | .ret _, _ => hk _
  | .ask x k', c => by
      unfold simR
      split
      · exact simR_nr hk _ _
      · exact fun y => simR_nr hk _ _
lemma rej_nr (x : X) (p : Y → Prop) {k : Y → ℕ → LateR X Y M S} (hk : ∀ y n, (k y n).NoRew) :
    ∀ n, (rej x p k n).NoRew
  | 0 => trivial
  | n + 1 => fun y => by
      dsimp only
      split_ifs
      · exact hk y n
      · exact rej_nr x p hk n

def qER : Q X Y α → (α → EarlyR X Y M S) → EarlyR X Y M S
  | .ret a, k => k a
  | .ask x k', k => .query x fun y => qER (k' y) k
lemma qER_calls {n b : ℕ} {k : α → EarlyR X Y M S} (hk : ∀ r, (k r).Calls n b) :
    ∀ {t : Q X Y α} {a : ℕ}, t.Depth a → (qER t k).Calls n (a + b)
  | .ret _, _, _ => (hk _).mono (by omega)
  | .ask _ _, _, h => ⟨by have := h.1; omega, fun y =>
      (qER_calls hk (h.2 y)).mono (by have := h.1; omega)⟩
lemma qER_nr {k : α → EarlyR X Y M S} (hk : ∀ r, (k r).NoRew) : ∀ t : Q X Y α, (qER t k).NoRew
  | .ret _ => hk _
  | .ask _ _ => fun _ => qER_nr hk _

variable [Fintype X] [Fintype Y]
lemma plant_nr (μ : X → Law Y) (G : ℝ) (goal : (X → Option Y) → Finset X → Prop)
    {kont : (X → Option Y) → Finset X → LateR X Y M S} (hk : ∀ c B, (kont c B).NoRew) :
    ∀ (t : Q X Y α) c B n, (plant μ G goal kont t c B n).NoRew
  | .ret _, _, _, _ => hk _ _
  | .ask x k, c, B, n => by
      unfold plant
      split
      · exact plant_nr μ G goal hk _ _ _ _
      · split_ifs
        · exact plant_nr μ G goal hk _ _ _ _
        · exact rej_nr _ _ (fun y n => plant_nr μ G goal hk _ _ _ _) n

/-- the table c is real off B -/
def RealT (c : X → Option Y) (B : Finset X) (f : X → Y) : Prop := ∀ x y, c x = some y → x ∉ B → f x = y

variable [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

def Can (nr : Prop) (T : ℕ) (W : ℝ) (pk : PK) (ms : List M) (P : (X → Y) → Prop) : Prop :=
  ∃ a : LateR X Y M S, a.Calls T ∧ (nr → a.NoRew) ∧
    ∀ f tab, P f → W ≤ sc.winLateR (sc.verPay pk) ms a f tab

variable {sc} in
lemma Can.mono {nr T T' W W' pk ms} {P P' : (X → Y) → Prop} (h : sc.Can nr T W pk ms P)
    (hT : T ≤ T') (hW : W' ≤ W) (hP : ∀ f, P' f → P f) : sc.Can nr T' W' pk ms P' :=
  let ⟨a, h1, h2, h3⟩ := h
  ⟨a, h1.mono hT, h2, fun f tab hf => hW.trans (h3 f tab (hP f hf))⟩

def FinOK (nr : Prop) (T : ℕ) (W : ℝ) (pk : PK) (B : Finset X) (m : M) (r : S × List (X × Y)) : Prop :=
  ∀ ms, m ∉ ms → sc.Can nr T W pk ms fun f => ∀ p ∈ r.2, p.1 ∉ B → f p.1 = p.2

def tryQ (nr : Prop) (T : ℕ) (W : ℝ) (pk : PK) (sk' : SK) (c : X → Option Y) (B : Finset X) : ℝ :=
  sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
    ind (sc.FinOK nr T W pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f')))

variable {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v)
include hb in
lemma can_tries0 {nr T W pk ms sk' c B} (W0 : 0 ≤ W) (p : ℝ) (hp1 : p ≤ 1)
    (hp : p ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
      ind (sc.FinOK nr T W pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f')) ∧ ρ.1 ∉ ms)) :
    ∀ K : ℕ, sc.Can nr (K * (qS + v) + T) (W * (1 - (1 - p) ^ K)) pk ms (RealT c B)
  | 0 => ⟨.giveup, trivial, fun _ => trivial, fun _ _ _ => by simp [winLateR]⟩
  | K + 1 => by
      obtain ⟨a, a1, a2, a3⟩ := can_tries0 W0 p hp1 hp K
      refine ⟨.coin (M × R) sc.rho fun ρ => simR (sc.tryV sk' pk ρ) c fun r =>
        if h : sc.FinOK nr T W pk B ρ.1 r ∧ ρ.1 ∉ ms then (h.1 ms h.2).choose else a,
        fun ρ => ?_, fun hn ρ => simR_nr (fun r => ?_) _ _, fun f tab hf => ?_⟩
      · rw [show (K + 1) * (qS + v) + T = (qS + v) + (K * (qS + v) + T) by ring]
        refine simR_calls (fun r => ?_) c
          (Q.Depth.bind (fun s => Q.Depth.traceV _ (hb.ver _ _ _)) (hb.sign _ _ _))
        split_ifs with h
        · exact (h.1 ms h.2).choose_spec.1.mono (by omega)
        · exact a1
      · split_ifs with h
        · exact (h.1 ms h.2).choose_spec.2.1 hn
        · exact a2 hn
      have hK : 0 ≤ W * (1 - p) ^ K := mul_nonneg W0 (pow_nonneg (by linarith) _)
      calc W * (1 - (1 - p) ^ (K + 1)) = W * (1 - (1 - p) ^ K) + p * (W * (1 - p) ^ K) := by ring
        _ ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' => W * (1 - (1 - p) ^ K) +
              ind (sc.FinOK nr T W pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f')) ∧ ρ.1 ∉ ms)
                * (W * (1 - p) ^ K) := by
            simp only [Law.E_add, Law.E_const, Law.E_mul']
            have := mul_le_mul_of_nonneg_right hp hK
            linarith
        _ ≤ _ := by
            refine Law.E_mono _ fun ρ => ?_
            refine sc.win_simR ms _
              (fun r => W * (1 - (1 - p) ^ K)
                + ind (sc.FinOK nr T W pk B ρ.1 r ∧ ρ.1 ∉ ms) * (W * (1 - p) ^ K)) _ c f tab
              fun g f2 tab2 h1 h2 h3 => ?_
            split_ifs with h
            · rw [ind_pos h]
              refine le_trans (by linarith) ((h.1 ms h.2).choose_spec.2.2 f2 tab2 fun z hz hB => ?_)
              simp only [tryV, Q.run_bind, Q.run_traceV, List.mem_map] at hz
              obtain ⟨x, hx, rfl⟩ := hz
              cases hcx : c x with
              | none => exact h3 x (by simp [tryV, Q.calls_bind, Q.calls_traceV, hx]) hcx
              | some y => rw [h2 x y hcx, hf x y hcx hB]; exact (h1 x y hcx).symm
            · rw [ind_neg h]
              have := a3 f2 tab2 fun x y hx hm => by rw [h2 x y hx, hf x y hx hm]
              linarith

include hb in
lemma can_tries {nr T W pk sk' c B} {ms : List M} (W0 : 0 ≤ W) {ε : ℝ}
    (hM : (ms.length : ℝ) / Fintype.card M ≤ ε / 2) (h : ε ≤ sc.tryQ nr T W pk sk' c B) (K : ℕ) :
    sc.Can nr (K * (qS + v) + T) (W * (1 - Real.exp (-(K * ε / 2)))) pk ms (RealT c B) := by
  have hε : ε ≤ 1 := h.trans (Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _)
  refine (sc.can_tries0 hb (sk' := sk') W0 (ε / 2) (by linarith) ?_ K).mono le_rfl ?_ fun _ h => h
  · refine le_trans (b := sc.rho.E fun ρ => ((Law.pi sc.μ).E fun f' =>
      ind (sc.FinOK nr T W pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f'))))
          - ind (ρ.1 ∈ ms)) ?_ (Law.E_mono _ fun ρ => ?_)
    · rw [Law.E_sub]
      exact le_trans (by linarith : ε / 2 ≤ ε - ε / 2) (sub_le_sub h ((sc.pr_signed ms).trans hM))
    · by_cases hm : ρ.1 ∈ ms
      · rw [ind_pos hm]
        exact le_trans (sub_nonpos.2 (Law.E_le _ fun _ => ind_le_one _))
          (Law.E_nonneg _ fun _ => ind_nonneg _)
      · rw [ind_neg hm, sub_zero]
        exact Law.E_mono _ fun _ => ind_mono fun H => ⟨H, hm⟩
  · have h1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      have := Real.add_one_le_exp (-(ε / 2)); linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 K
    rw [← Real.exp_nat_mul, show K * -(ε / 2) = -(K * ε / 2) by ring] at h2
    exact mul_le_mul_of_nonneg_left (by linarith) W0

lemma can_plant {nr T W pk} {ms : List M} {G : ℝ} {goal : (X → Option Y) → Finset X → Prop}
    (W0 : 0 ≤ W) (hG : 1 ≤ G) (hg : ∀ c B, goal c B → sc.Can nr T W pk ms (RealT c B))
    {t : Q X Y α} {d : ℕ} (hd : t.Depth d) {c B} (hw : Win sc.μ G goal t c B) (N : ℕ) :
    sc.Can nr (N + T) (W * (1 - d * G / (N + 1))) pk ms (RealT c B) := by
  refine ⟨plant sc.μ G goal (fun c B => if h : goal c B then (hg c B h).choose else .giveup) t c B N,
    plant_calls _ _ _ (fun c B => ?_) _ _ _ _, fun hn => plant_nr _ _ _ (fun c B => ?_) _ _ _ _,
    fun f tab hf => ?_⟩
  · split_ifs with h
    · exact (hg c B h).choose_spec.1
    · trivial
  · split_ifs with h
    · exact (hg c B h).choose_spec.2.1 hn
    · trivial
  · refine le_trans (le_of_eq ?_) (sc.win_plant ms (lam := W / (N + 1)) goal _ (by positivity) hG N
      (fun c B f tab h1 h2 => ?_) t d c B N f tab hd hw le_rfl hf)
    · field_simp
    · rw [div_mul_cancel₀ _ (by positivity), dif_pos h1]
      exact (hg c B h1).choose_spec.2.2 f tab h2

lemma can_finish {γ : ℝ} {V : Finset X} {acc A : (X → Y) → Prop} {I : (X → Y) → Finset X}
    (h : Imp sc.μ γ V acc A I) {g : X → Y} (hg : A g) {n : ℕ} (hn : 1 ≤ n) {m : M} (s : S) {ms pk}
    (hm : m ∉ ms) (hv : V.card ≤ v) :
    sc.Can False (v * n + v) (1 - V.card * (2 : ℝ) ^ γ / n) pk ms fun f => (∀ x ∈ I g, f x = g x) ∧
      ∀ f2, (∀ x ∉ V, f2 x = f x) → acc f2 → (sc.Ver pk m s).run f2 = true := by
  refine ⟨finish sc.μ V (I g) g acc n m s, finish_calls _ _ _ _ _ _ _ _ hv, False.elim,
    fun f tab ⟨hf, hp⟩ => ?_⟩
  have := sc.win_finish (pay := fun _ _ f2 => ind (acc f2)) ms h hg hn (s := s) hm
    (fun f h => (ind_pos h).ge) f tab hf
  refine (h.hit g hg n hn).trans (sc.win_samp ms (fun p : V × Fin n => (p.1 : X)) _ _ _ f tab
    fun w f2 tab2 _ h2 h3 => ?_)
  split_ifs with hc
  swap
  · rw [ind_neg hc]; exact le_refl _
  rw [ind_pos hc, sc.win_rew ms _ tab2
    (fun x => if hx : x ∈ V ∧ x ∉ I g then w (⟨x, hx.1⟩, hc.choose ⟨x, hx.1⟩) else f2 x)]
  · simp only [winLateR, if_neg hm]
    refine (ind_pos (hp _ (fun x hx => ?_) (hc.choose_spec _ (fun x hx => ?_) fun i hi => ?_))).ge
    · rw [dif_neg fun h => hx h.1, h2 x]
      intro p _ e
      exact hx (e ▸ p.1.2)
    · rw [dif_neg fun h => h.2 hx, h2 x, hf x hx]
      intro p hp e
      simp only [mem_toList, mem_filter] at hp
      exact hp.2 (e ▸ hx)
    · rw [dif_pos ⟨i.2, hi⟩]
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact h3 (i, hc.choose i) (by simpa using hi)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    simp only [mem_toList, mem_filter] at hi
    exact dif_pos ⟨i.2, hi.2⟩
  · intro x hx
    refine dif_neg fun h => hx _ (List.mem_map.2 ⟨⟨x, h.1⟩, ?_, rfl⟩) rfl
    simpa using h.2

def phaseR (pk : PK) (fn : List M → List (X × Y) → LateR X Y M S) :
    ℕ → List M → List (X × Y) → EarlyR X Y M S
  | 0, ms, tr => .late (fn ms tr)
  | n + 1, ms, tr => .coin M (Law.unif M) fun m => .sign m fun s =>
      qER ((sc.Ver pk m s).traceV id) fun tr' => phaseR pk fn n (m :: ms) (tr' ++ tr)

include hb in
lemma phaseR_calls (pk : PK) (fn : List M → List (X × Y) → LateR X Y M S) (T : ℕ)
    (hf : ∀ ms tr, (fn ms tr).Calls T) :
    ∀ n N ms tr, n ≤ N → (sc.phaseR pk fn n ms tr).Calls N (n * v + T)
  | 0, _, ms, tr, _ => by simpa [phaseR, EarlyR.Calls] using hf ms tr
  | n + 1, N, ms, tr, h => fun m => ⟨by omega, fun s => by
      rw [show (n + 1) * v + T = v + (n * v + T) by ring]
      exact qER_calls (fun _ => phaseR_calls pk fn T hf n _ _ _ (by omega))
        (Q.Depth.traceV _ (hb.ver _ _ _))⟩
lemma phaseR_nr (pk : PK) (fn : List M → List (X × Y) → LateR X Y M S)
    (hf : ∀ ms tr, (fn ms tr).NoRew) : ∀ n ms tr, (sc.phaseR pk fn n ms tr).NoRew
  | 0, ms, tr => hf ms tr
  | n + 1, _, _ => fun _ _ => qER_nr (fun _ => phaseR_nr pk fn hf n _ _) _

lemma win_qER (pay) (sk : SK) (f : X → Y) (ms : List M) (k : α → EarlyR X Y M S) :
    ∀ t : Q X Y α, sc.winEarlyR pay sk f (qER t k) ms = sc.winEarlyR pay sk f (k (t.run f)) ms
  | .ret _ => rfl
  | .ask x k' => win_qER pay sk f ms k (k' (f x))

lemma win_phaseR (pay) (r0 : R0) (f : X → Y) (fn : List M → List (X × Y) → LateR X Y M S) :
    ∀ (n : ℕ) (l : List (M × R)),
    sc.winEarlyR pay (sc.sk r0 f) f
        (sc.phaseR (sc.pk r0 f) fn n (l.map Prod.fst) (sc.Tr r0 f l)) (l.map Prod.fst)
      = sc.rho.iid n l fun l =>
        sc.winLateR pay (l.map Prod.fst) (fn (l.map Prod.fst) (sc.Tr r0 f l)) f []
  | 0, _ => rfl
  | n + 1, l => by
      simp only [phaseR, winEarlyR, Law.iid, win_qER, Q.run_traceV]
      rw [rho, Law.E_prod]
      congr 1; funext m; congr 1; funext r
      exact win_phaseR pay r0 f fn n ((m, r) :: l)

/-- what the forger can do after n signed runs -/
def CanS (nr : Prop) (T : ℕ) (W : ℝ) (r0 : R0) (f : X → Y) (l : List (M × R)) : Prop :=
  sc.Can nr T W (sc.pk r0 f) (l.map Prod.fst) fun g => ∀ x ∈ sc.Seen r0 f l, g x = f x

include hb in
lemma forges_of_can [Fintype S] (nr : Prop) (T : ℕ) (W : ℝ) {n N : ℕ} (hn : n ≤ N) {T' p : ℝ}
    (hT : ((N * v + T : ℕ) : ℝ) ≤ T')
    (hp : p ≤ W * sc.EE n fun r0 f l => ind (sc.CanS nr T W r0 f l)) :
    sc.Forges sc.verPay N T' p nr := by
  let fn : PK → List M → List (X × Y) → LateR X Y M S := fun pk ms tr =>
    if h : sc.Can nr T W pk ms fun g => ∀ p ∈ tr, g p.1 = p.2 then h.choose else .giveup
  refine ⟨fun pk => sc.phaseR pk (fn pk) n [] [], _, hT, fun k =>
    (sc.phaseR_calls hb k _ T (fun ms tr => ?_) n N [] [] hn).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _),
    fun h k => sc.phaseR_nr k _ (fun ms tr => ?_) n [] [], hp.trans ?_⟩
  · simp only [fn]; split_ifs with h
    · exact h.choose_spec.1
    · trivial
  · simp only [fn]; split_ifs with h'
    · exact h'.choose_spec.2.1 h
    · trivial
  rw [← EE_mul]
  refine sc.EW_mono fun r0 f => ?_
  refine le_trans ?_ (ge_of_eq (sc.win_phaseR _ r0 f (fn (sc.pk r0 f)) n []))
  refine Law.iid_mono _ _ _ fun l => ?_
  by_cases h : sc.CanS nr T W r0 f l
  · have h' : sc.Can nr T W (sc.pk r0 f) (l.map Prod.fst) fun g => ∀ p ∈ sc.Tr r0 f l, g p.1 = p.2 :=
      Can.mono h le_rfl le_rfl fun g hg x hx => hg (x, f x) ((sc.mem_Tr r0 f x _ l).2 ⟨hx, rfl⟩)
    simp only [fn]
    rw [ind_pos h, mul_one, dif_pos h']
    exact h'.choose_spec.2.2 f [] fun p hp => ((sc.mem_Tr r0 f p.1 p.2 l).1 hp).2
  · beta_reduce
    rw [ind_neg h, mul_zero]
    exact sc.winLateR_nonneg _ (fun _ _ _ => ind_nonneg _) _ _ _

lemma winEarlyR_scale' {pay pay' : M → S → (X → Y) → ℝ} {a : ℝ}
    (h : ∀ m s f, a * pay m s f ≤ pay' m s f) (k : SK) (f : X → Y) : ∀ (t : EarlyR X Y M S) ms,
      a * sc.winEarlyR pay k f t ms ≤ sc.winEarlyR pay' k f t ms
  | .late t, ms => sc.winLateR_scale ms h t f []
  | .query x c, _ => winEarlyR_scale' h k f (c (f x)) _
  | .sign _ _, _ => by
      simp only [winEarlyR, ← Law.E_mul]; exact Law.E_mono _ fun _ => winEarlyR_scale' h k f _ _
  | @EarlyR.coin _ _ _ _ _ _ _ _, _ => by
      simp only [winEarlyR, ← Law.E_mul]; exact Law.E_mono _ fun _ => winEarlyR_scale' h k f _ _

theorem coinTransfer [Fintype S] : sc.CoinTransfer := by
  intro pay av ha p0 p1 hV
  constructor
  · rw [sub_le_iff_le_add]
    have : sc.alpha + av = sc.EW fun r0 f => sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f) + av := by
      simp only [alpha, EW, Law.E_add, Law.E_const]
    rw [this]
    refine sc.EW_mono fun r0 f => Law.E_mono _ fun ρ => ?_
    by_cases h : sc.Acc r0 f ρ f
    · rw [ind_pos h]; linarith [p1 (sc.pk r0 f) ρ.1 ((sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run f) f]
    · rw [ind_neg h, zero_add]; exact le_of_not_ge fun h' => h ((hV _ _ _ _).2 h')
  · rintro N T p nr ⟨A, T', h1, h2, h3, h4⟩
    refine ⟨A, T', h1, h2, h3, (mul_le_mul_of_nonneg_left h4 ha).trans ?_⟩
    simp only [advR, EW, ← Law.E_mul]
    refine Law.E_mono _ fun r0 => Law.E_mono _ fun f => sc.winEarlyR_scale' (fun m s g => ?_) _ _ _ _
    unfold verPay
    by_cases h : (sc.Ver (sc.pk r0 f) m s).run g = true
    · rw [ind_pos h, mul_one]; exact (hV _ _ _ _).1 h
    · rw [ind_neg h, mul_zero]; exact p0 ..
end Scheme
end PlainSigFloors
