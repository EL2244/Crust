import StatelessSigner.RankedLayer
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive.DerivedLayers
open QuantumForgery RandomFunctionGame
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd
variable {C : Type} (law : D → C → S0)
local notation "Ω" => ((G.F × (S0 → Sl)) × (D → C)) × (D → Sl) × (Fin r → G.Sd)
noncomputable def a0T (ω : Ω) (_ : Hs Q' A') : Q' → A' :=
  gen G ω.1.1.1 (fun d => law d (ω.1.2 d)) (fun _ => True) ω.1.1.2 ω.2.1
noncomputable def a1T (ω : Ω) (θ : Hs Q' A') : Q' → A' :=
  gen G ω.1.1.1 (fun d => law d (ω.1.2 d)) (fun d => asked θ (.corrupt d)) ω.1.1.2 ω.2.1
def SST (ω : Ω) (θ : Hs Q' A') (q : Q') : Prop :=
  ∃ d, ¬ asked θ (.corrupt d) ∧ q = .ev (.inr (law d (ω.1.2 d)))
noncomputable def ΨT (ω : Ω) : Ω :=
  (((ω.1.1.1, put (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1), ω.1.2), fun d => ω.1.1.2 (law d (ω.1.2 d)), ω.2.2)
noncomputable def ΦT (η : Hs Q' A') (ω : Ω) : Ω :=
  (ω.1, TT G ω.2.1 ω.2.2 (gl η), fun u => match (gl η)[u.1]? with
    | some l => (ω.2.1 l.1).1 l.2
    | none => ω.2.2 u)
theorem ΦT_inj (η : Hs Q' A') : Injective (ΦT G (C := C) (r := r) η) := fun ω ω' h => by
  simp only [ΦT, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  refine Prod.ext a (Prod.ext (funext fun d => Prod.ext ?_ (congrArg (·.2) (congrFun b d) :)) (funext fun u => ?_))
  · have b1 := congrArg (·.1) (congrFun b d)
    simp only [TT] at b1
    refine ovr_bg b1 fun j y k => ?_
    simpa only [k] using congrFun c j
  · cases k : (gl η)[u.1]? with
    | none => simpa only [k] using congrFun c u
    | some y => exact (TT_at G _ _ (gl_nodup η) (d := y.1) (y := y.2) k).symm.trans ((congrArg (fun z => (z y.1).1 y.2) b).trans (TT_at G ω'.2.1 ω'.2.2 (gl_nodup η) k))
theorem ΦT_ans (f m h T) (sd : Fin r → G.Sd) {η θ : Hs Q' A'} {q : Q'}
    (s : (θ <:+ η ∧ q.isEv) ∨ ∃ a, (q, a) :: θ <:+ η) :
    gen G f m (fun d => asked θ (.corrupt d)) h (TT G T sd (gl η)) q = ansT G f m h T sd θ q := by
  have s0 : θ <:+ η := s.elim (·.1) fun ⟨_, k⟩ => suf_tail k
  rcases q with ⟨d, x⟩ | d | y | z
  · obtain ⟨a, s⟩ := s.resolve_left fun k => k.2
    simp only [ansT, gen, TT]; congr 4
    refine ovr_congr (fun i => gidx s ?_ _) (fun _ _ => rfl) rfl
    by_cases c : asked θ (.corrupt d)
    · exact .inr ((asked_cons _ _ _).2 (.inr c))
    · left; simp [gl, st, c, mem_ins]
  · rfl
  · rfl
  · simp only [ansT, gen]; congr 3
    refine ovr_congr (fun _ => Iff.rfl) (fun d k => ?_) rfl
    refine Prod.ext (funext fun y => ?_) rfl
    simp only [TT]
    refine ovr_congr (fun i => ?_) (fun _ _ => rfl) rfl
    exact gidx s0 (y := (d, y)) (.inr k.1) _
variable [Fintype D] [Fintype C] [Nonempty C]
noncomputable def famT (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ) :
    Fam (a1T G (Lab := Lab) (Sib := Sib) (r := r) law) Qy.isEv (SST G law) fun _ q => if q.isEv then crd D * μ else 0 where
  W := C
  ι := D
  l d := ⟨fun ω => ω.1.2 d, fun ω v => ((ω.1.1, update ω.1.2 d v), ω.2), by simp, by simp⟩
  hid _ θ d := ¬ asked θ (.corrupt d)
  tgt _ q d v := q = .ev (.inr (law d v))
  hS _ _ _ h := h
  ha _ _ _ _ := nask_tail
  he _ q _ _ _ e h k := ((asked_cons _ _ _).1 k).elim (fun k => by have k : q = _ := k; rw [k] at e; exact e) h
  hb ω q a θ d v h := by
    rcases q with ⟨d', x⟩ | d' | y | z
    · rfl
    · have : d' ≠ d := fun e => h ((asked_cons _ _ _).2 (.inl (e ▸ rfl)))
      simp [a1T, gen, this]
    · rfl
    · simp only [a1T, gen]; congr 3
      refine ovr_congr (fun d' => and_congr_right fun k => ?_) (fun _ _ => rfl) rfl
      have : d' ≠ d := fun e => nask_tail h (e ▸ k)
      rw [update_of_ne this]
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ h0 (fun _ v h => h.2 ▸ True.intro) (fun _ _ _ _ _ _ e => e)
    fun d v h => le_trans (pr_mono fun x hx => by
      have := hx.2.symm.trans h.2; injection this with this; injection this) (hμ d (law d v))

set_option synthInstance.maxSize 4000 in
/-- One layer of derivation costs one hop. -/
theorem layerT [Nonempty (Fin r)] (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ)
    {a b φ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : 0 ≤ φ) (hG : Sec G (fun (_ : Fin r) s => s) (fun _ => True) a b φ) :
    Sec (G.derive S0 Lab Sib r) law (fun θ => OpenedBefore θ ∧ Few r θ) (√(crd D * μ) + a) (crd D * μ + b) (φ + crd D ^ 2 * μ) := by
  intro R p ψ q c hR hψ hq hc
  let Gd : Ω → Prop := fun ω => Injective fun d => law d (ω.1.2 d)
  let E0 : Ω → _ → Hs Q' A' → Prop := fun ω o θ => Gd ω ∧ EvT G r ω.1.1.1 ω.2.1 o θ
  let lf : Lens Ω ((G.F × (S0 → Sl)) × (D → C)) := ⟨fun ω => ω.1, fun ω v => (v, ω.2), by simp, by simp⟩
  let lc : Lens Ω (D → C) := ⟨fun ω => ω.1.2, fun ω v => ((ω.1.1, v), ω.2), by simp, by simp⟩
  let lb : Lens Ω (G.F × (Fin r → G.Sd)) :=
    ⟨fun ω => (ω.1.1.1, ω.2.2), fun ω v => (((v.1, ω.1.1.2), ω.1.2), ω.2.1, v.2), by simp, by simp⟩
  have w0 : 𝔼 ω : (G.F × (S0 → Sl)) × (D → C),
      prob (fun _ => (G.derive S0 Lab Sib r).ans ω.1 fun u => law u (ω.2 u))
        (fun o θ => Wins (G.derive S0 Lab Sib r) ω.1 (fun u => law u (ω.2 u)) o θ ∧ OpenedBefore θ ∧ Few r θ) p [] ψ ≤
      (𝔼 ω : Ω, prob (a0T G law ω) (E0 ω) p [] ψ) + crd D ^ 2 * μ := by
    rw [← lf.expect_get]
    refine (ex_inj _ (fun ω => (prob_le _ _ _ _).trans (by simp [hψ])) Gd (ΨT G law) ?_).trans
      (add_le_add (expect_le_expect fun ω _ => ?_) ?_)
    · intro ω ω' g g' e
      simp only [ΨT, Prod.mk.injEq] at e
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4, e5⟩ := e
      rw [← e3] at e2 e4
      refine Prod.ext (Prod.ext (Prod.ext e1 (ovr_bg e2 ?_)) e3) (Prod.ext (funext fun d => ?_) e5)
      · rintro d _ rfl; exact congrFun e4 d
      · rw [← put_at g ω.1.1.2 ω.2.1, e2, put_at g]
    · split_ifs with g
      · have pt : ∀ d, put (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1 (law d (ω.1.2 d)) = ω.2.1 d := put_at g _ _
        have : a0T G law ω = fun _ => (G.derive S0 Lab Sib r).ans (lf.get (ΨT G law ω)).1
            fun u => law u ((lf.get (ΨT G law ω)).2 u) := by
          funext θ y
          rcases y with ⟨d, x⟩ | d | y | z
          · simp only [a0T, SeedDerive.gen, Game.ans, lf, ΨT, pt]
          · rfl
          · rfl
          · simp only [a0T, SeedDerive.gen, true_and]; rfl
        rw [this]
        refine prob_mono (fun o θ k => ⟨g, ?_⟩) _ _ _
        simp only [Wins, lf, ΨT, pt] at k
        exact ⟨k.1.1, k.1.2.1, fun d => (k.1.2.2 d).2, k.2⟩
      · exact prob_nonneg _ _ _ _
    · exact (lc.expect_get fun v => ind (¬ Injective fun d => law d (v d))).le.trans
        (birthday' law μ h0 hμ)
  have e0 : 0 ≤ crd D * μ := by positivity
  have hop := hop_small Qy.isEv (a0T G law) (a1T G law) (SST G law) Gd (fun ω _ θ y n => by
      rcases y with ⟨d, x⟩ | d | y | z <;> try rfl
      simp only [a0T, a1T, SeedDerive.gen]; congr 3
      refine ovr_congr (fun d => and_congr_left fun k => ⟨fun _ => ?_, fun _ => trivial⟩) (fun _ _ => rfl) rfl
      by_contra w; exact n ⟨d, w, by rw [k]⟩) E0 (fun _ _ _ k => k.1) p ψ hψ q c hq hc
    (fun _ => crd D * μ) (fun _ => e0) fun x y hx hy => (famT G law μ h0 hμ).bound hR hx hy p ψ
  rw [expect_const univ_nonempty] at hop
  have lw := relabel (a1T G law) (fun ω : Ω => ansT G ω.1.1.1 (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1 ω.2.2)
    (fun ω o θ => E0 ω o θ ∧ clean (SST G law ω) θ)
    (fun ω o η => EvT G r ω.1.1.1 (TT G ω.2.1 ω.2.2 (gl η)) o η) (ΦT G) (ΦT_inj G) (fun _ _ _ k => k.1.2)
    (fun η ω θ x s => ΦT_ans G _ _ _ _ _ (.inl ⟨s, hR x⟩)) (fun η ω θ y z s => ΦT_ans G _ _ _ _ _ (.inr ⟨z, s⟩)) p ψ
  have fin : √(𝔼 ω : Ω, prob (a1T G law ω) (fun o θ => E0 ω o θ ∧ clean (SST G law ω) θ) p [] ψ) ≤
      2 * q * a + √(c * b + φ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, lw.trans ?_⟩
    rw [lb.expect]
    refine expect_le univ_nonempty fun j _ => ?_
    have main := hG (RT G r R j.1.1.2) (simT G (fun d => law d (j.1.2 d)) j.1.1.2 j.2.1 p [] j.2.2) ψ q c
      (fun x => by simp only [RT]; split <;> trivial) hψ (nq_simT _ _ _ _ _ _ _ _ hq) (nc_simT _ _ _ _ _ _ _ _ hc)
    refine le_trans (ex_le' fun w => ?_) (Real.sqrt_le_iff.1 main).2
    exact prob_simT G _ _ _ w.1 w.2 hR p [] [] _ ψ ⟨by simp, by simp, by simp, by simp [OpenedBefore]⟩
  have s1 := sqrt_shift (z := c * (crd D * μ)) (by positivity) (by positivity) (by positivity) fin
  have s2 := sqrt_shift (x := 2 * q * (√(crd D * μ) + a)) (y := c * b + φ + c * (crd D * μ)) (z := crd D ^ 2 * μ)
    (by positivity) (by positivity) (by positivity) (hop.trans (by linarith))
  refine le_trans (Real.sqrt_le_sqrt (le_trans (ex_le' fun _ => le_rfl) w0)) (s2.trans (le_of_eq ?_))
  congr 2; ring
end HashSigs.SeedDerive.DerivedLayers
namespace HashSigs.Par
open QuantumForgery RandomFunctionGame SeedDerive
variable {Γ Out Y κ ν β : Type} {π : Par Γ (ν → β) Out Y} {O M Msg X Wd N : Type}
  (e : π.Enc κ O M Msg X Wd N) (mk : List (ν → β) → Msg) [Inhabited Γ] [Inhabited β] [Nonempty Out]
  [Finite Γ] [Fintype κ] [Fintype ν] [Fintype β] [Fintype O] [Fintype M] [Nonempty M]
  [Fintype Msg] [Fintype Out] [Fintype Y] [Fintype X] [Nonempty X] [Fintype Wd] [Fintype N]
  {U Sk Sib : Type} [Fintype U] [Fintype Sk] [Nonempty Sk] [Fintype Sib] [Nonempty Sib]
local notation "K" => κ → β
/-- At most n devices and at most n accounts in all (so n may bound their sum); no new account
is opened on a corrupted device. The cap n for each device in derive follows from Few. -/
theorem derived_seeds_rf_total (hf : π.Fit mk) (Q n : ℕ) {D C S0 Lab Sib3 : Type} [Fintype D] [Fintype C] [Nonempty C]
    [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab] [Fintype Sib3] [Nonempty Sib3] [Nonempty (Fin n)]
    (hn : Fintype.card D ≤ n) (law : D → C → S0) (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ) :
    let U := Fin n
    let ε0 := crd U * μ
    let ε1 := eps1 U K K O K
    let ε2 := π.eps2 U Q
    SeedDerive.DerivedLayers.Sec (((e.base mk Q).derive K Unit Sib 1).derive S0 Lab Sib3 n) law
      (fun θ => SeedDerive.DerivedLayers.OpenedBefore θ ∧ SeedDerive.DerivedLayers.Few n θ) (√ε0 + √ε1 + √ε2) (ε0 + ε1 + ε2)
      (π.nVf * (ε1 + ε2) + phi Out U K K K + crd U ^ 2 * (μ + 1 / crd K)) := by
  intro U ε0 ε1 ε2
  have e1 : 0 ≤ ε1 := le_trans (by positivity) (le_max_left _ _)
  have e2 : 0 ≤ ε2 := expect_nonneg fun _ _ => le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  have e3 : 0 ≤ phi Out U K K K := by unfold phi; positivity
  have b := base_sec_sk' (U := U) (Sk := K) (Sib := Sib) e mk hf Q
  simp only [max_eq_left (show crd U / crd K ≤ eps1 U K K O K from (le_max_left _ _).trans (le_max_right _ _))] at b
  have hD : crd D ≤ crd U := by exact_mod_cast hn.trans_eq (Fintype.card_fin n).symm
  have h1 : crd D * μ ≤ ε0 := by simp only [ε0]; gcongr
  have h2 : crd D ^ 2 * μ ≤ crd U ^ 2 * μ := by gcongr
  intro R p ψ q c a1 a2 a3 a4
  refine (SeedDerive.DerivedLayers.layerT _ law μ h0 hμ (by positivity) (by positivity) (by positivity) b R p ψ q c a1 a2 a3 a4).trans ?_
  gcongr 2 * q * ?_ + √(c * ?_ + ?_) <;> linarith [Real.sqrt_le_sqrt h1]
end HashSigs.Par
