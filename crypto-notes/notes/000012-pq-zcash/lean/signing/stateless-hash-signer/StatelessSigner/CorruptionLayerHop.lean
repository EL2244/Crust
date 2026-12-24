import StatelessSigner.CorruptionLayer
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive.DerivedLayers
open QuantumForgery RandomFunctionGame
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (D × Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd
variable {C : Type} (law : D → C → S0)
local notation "Ω" => ((G.F × (S0 → Sl)) × (D → C)) × (D → Sl) × (D × Fin r → G.Sd)
variable [Fintype D] [Fintype C] [Nonempty C]
set_option synthInstance.maxSize 4000 in
/-- One layer of derivation costs one hop. -/
theorem layer [Nonempty (D × Fin r)] (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ)
    {a b φ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : 0 ≤ φ) (hG : Sec G (fun (_ : D × Fin r) s => s) (fun _ => True) a b φ) :
    Sec (G.derive S0 Lab Sib r) law OpenedBefore (√(crd D * μ) + a) (crd D * μ + b) (φ + crd D ^ 2 * μ) := by
  intro R p ψ q c hR hψ hq hc
  let Gd : Ω → Prop := fun ω => Injective fun d => law d (ω.1.2 d)
  let E0 : Ω → _ → Hs Q' A' → Prop := fun ω o θ => Gd ω ∧ Evt G r ω.1.1.1 ω.2.1 o θ
  let lf : Lens Ω ((G.F × (S0 → Sl)) × (D → C)) := ⟨fun ω => ω.1, fun ω v => (v, ω.2), by simp, by simp⟩
  let lc : Lens Ω (D → C) := ⟨fun ω => ω.1.2, fun ω v => ((ω.1.1, v), ω.2), by simp, by simp⟩
  let lb : Lens Ω (G.F × (D × Fin r → G.Sd)) :=
    ⟨fun ω => (ω.1.1.1, ω.2.2), fun ω v => (((v.1, ω.1.1.2), ω.1.2), ω.2.1, v.2), by simp, by simp⟩
  have w0 : 𝔼 ω : (G.F × (S0 → Sl)) × (D → C),
      prob (fun _ => (G.derive S0 Lab Sib r).ans ω.1 fun u => law u (ω.2 u))
        (fun o θ => Wins (G.derive S0 Lab Sib r) ω.1 (fun u => law u (ω.2 u)) o θ ∧ OpenedBefore θ) p [] ψ ≤
      (𝔼 ω : Ω, prob (a0 G law ω) (E0 ω) p [] ψ) + crd D ^ 2 * μ := by
    rw [← lf.expect_get]
    refine (ex_inj _ (fun ω => (prob_le _ _ _ _).trans (by simp [hψ])) Gd (Ψ G law) ?_).trans
      (add_le_add (expect_le_expect fun ω _ => ?_) ?_)
    · intro ω ω' g g' e
      simp only [Ψ, Prod.mk.injEq] at e
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4, e5⟩ := e
      rw [← e3] at e2 e4
      refine Prod.ext (Prod.ext (Prod.ext e1 (ovr_bg e2 ?_)) e3) (Prod.ext (funext fun d => ?_) e5)
      · rintro d _ rfl; exact congrFun e4 d
      · rw [← put_at g ω.1.1.2 ω.2.1, e2, put_at g]
    · split_ifs with g
      · have pt : ∀ d, put (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1 (law d (ω.1.2 d)) = ω.2.1 d := put_at g _ _
        have : a0 G law ω = fun _ => (G.derive S0 Lab Sib r).ans (lf.get (Ψ G law ω)).1
            fun u => law u ((lf.get (Ψ G law ω)).2 u) := by
          funext θ y
          rcases y with ⟨d, x⟩ | d | y | z
          · simp only [a0, SeedDerive.gen, Game.ans, lf, Ψ, pt]
          · rfl
          · rfl
          · simp only [a0, SeedDerive.gen, true_and]; rfl
        rw [this]
        refine prob_mono (fun o θ k => ⟨g, ?_⟩) _ _ _
        simp only [Wins, lf, Ψ, pt] at k
        exact ⟨k.1.1, k.1.2.1, k.1.2.2, k.2⟩
      · exact prob_nonneg _ _ _ _
    · exact (lc.expect_get fun v => ind (¬ Injective fun d => law d (v d))).le.trans
        (birthday' law μ h0 hμ)
  have e0 : 0 ≤ crd D * μ := by positivity
  have hop := hop_small Qy.isEv (a0 G law) (a1 G law) (SS G law) Gd (fun ω _ θ y n => by
      rcases y with ⟨d, x⟩ | d | y | z <;> try rfl
      simp only [a0, a1, SeedDerive.gen]; congr 3
      refine ovr_congr (fun d => and_congr_left fun k => ⟨fun _ => ?_, fun _ => trivial⟩) (fun _ _ => rfl) rfl
      by_contra w; exact n ⟨d, w, by rw [k]⟩) E0 (fun _ _ _ k => k.1) p ψ hψ q c hq hc
    (fun _ => crd D * μ) (fun _ => e0) fun x y hx hy => (fam G law μ h0 hμ).bound hR hx hy p ψ
  rw [expect_const univ_nonempty] at hop
  have lw := relabel (a1 G law) (fun ω : Ω => SeedDerive.ansL G ω.1.1.1 (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1 ω.2.2)
    (fun ω o θ => E0 ω o θ ∧ clean (SS G law ω) θ)
    (fun ω o η => Evt G r ω.1.1.1 (TL G ω.2.1 ω.2.2 (lab η)) o η) (Φ G) (Φ_inj G) (fun _ _ _ k => k.1.2)
    (fun η ω θ x s => Φ_ans G _ _ _ _ _ (.inl ⟨s, hR x⟩)) (fun η ω θ y z s => Φ_ans G _ _ _ _ _ (.inr ⟨z, s⟩)) p ψ
  have fin : √(𝔼 ω : Ω, prob (a1 G law ω) (fun o θ => E0 ω o θ ∧ clean (SS G law ω) θ) p [] ψ) ≤
      2 * q * a + √(c * b + φ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, lw.trans ?_⟩
    rw [lb.expect]
    refine expect_le univ_nonempty fun j _ => ?_
    have main := hG (RB G r R j.1.1.2) (sim G (fun d => law d (j.1.2 d)) j.1.1.2 j.2.1 p [] j.2.2) ψ q c
      (fun x => by simp only [RB]; split <;> trivial) hψ (nq_sim _ _ _ _ _ _ _ _ hq) (nc_sim _ _ _ _ _ _ _ _ hc)
    refine le_trans (ex_le' fun w => ?_) (Real.sqrt_le_iff.1 main).2
    exact prob_sim G _ _ _ w.1 w.2 hR p [] [] _ ψ ⟨by simp, by simp, by simp, by simp [OpenedBefore]⟩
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
local notation "t" => π.ty U K K K O M K Msg
local notation "Q'" => Qy U (Unit × Option (O × M)) ((X ⊕ K × Wd) ⊕ Sk)
set_option synthInstance.maxSize 8000 in
set_option maxHeartbeats 800000 in
/-- Seeds derived from words sk: sk is a fourth class of key in world 1. -/
theorem base_sec_sk' (hf : π.Fit mk) (Q : ℕ) : let ε1 := max (eps1 U K K O K) (crd U / crd Sk)
    SeedDerive.DerivedLayers.Sec ((e.base mk Q).derive Sk Unit Sib 1) (fun (_ : U) s => s) (fun _ => True) (√ε1 + √(π.eps2 U Q)) (ε1 + π.eps2 U Q)
      (π.nVf * (ε1 + π.eps2 U Q) + phi Out U K K K + crd U ^ 2 * (1 / crd Sk)) := by
  intro ε1 R p ψ q c hR hψ hq hc
  have n1 : 0 ≤ ε1 := le_trans (by positivity) (le_max_right _ _)
  have n2 : 0 ≤ π.eps2 U Q := expect_nonneg fun _ _ =>
    le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  have n3 : 0 ≤ phi Out U K K K := by unfold phi; positivity
  let Ω := WL U X Wd N κ β Out × Side t Sk Sib
  let lr : Lens Ω (((e.base mk Q).derive Sk Unit Sib 1).F × (U → Sk)) :=
    ⟨fun ω => ((ω.1.2, fun s => (fun _ => (ω.2.2.1 s).1, (ω.2.2.1 s).2)), ω.2.1),
     fun ω v => ((ω.1.1, v.1.1), v.2, fun s => ((v.1.2 s).1 (), (v.1.2 s).2), ω.2.2.2), fun _ _ => rfl, fun _ _ => rfl⟩
  let lk : Lens Ω (U → Sk) := ⟨fun ω => ω.2.1, fun ω v => (ω.1, v, ω.2.2), fun _ _ => rfl, fun _ _ => rfl⟩
  let lt : Lens Ω (World t × Side t Sk Sib) := ⟨fun ω => (e.typ ω.1, ω.2), fun ω v => (e.lens.set ω.1 v.1, v.2),
    fun ω v => Prod.ext (e.lens.gs _ _) rfl, fun ω v => Prod.ext (e.lens.sg _ _) rfl⟩
  let Ψ : Ω → Ω := fun ω => ((fun u => (ω.2.2.1 (ω.2.1 u)).1, ω.1.2), ω.2.1,
    put ω.2.1 ω.2.2.1 (fun u => (ω.1.1 u, ω.2.2.2 u)), fun u => (ω.2.2.1 (ω.2.1 u)).2)
  let f := fun v : ((e.base mk Q).derive Sk Unit Sib 1).F × (U → Sk) =>
    prob (fun _ => ((e.base mk Q).derive Sk Unit Sib 1).ans v.1 fun u => v.2 u)
      (fun o θ => SeedDerive.DerivedLayers.Wins ((e.base mk Q).derive Sk Unit Sib 1) v.1 (fun u => v.2 u) o θ ∧ True) p [] ψ
  have w0 := ex_inj (fun ω => f (lr.get ω)) (fun ω => (prob_le _ _ _ _).trans (by simp [hψ]))
    (fun ω : Ω => Injective ω.2.1) Ψ (by
      intro ω ω' g g' k
      simp only [Ψ, Ω, Prod.mk.injEq] at k
      obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ := k
      rw [← e3] at e1 e4 e5
      have z := fun u => (put_at g _ _ u).symm.trans ((congrFun e4 _).trans (put_at g _ _ u))
      refine Prod.ext (Prod.ext (funext fun u => congrArg Prod.fst (z u)) e2)
        (Prod.ext e3 (Prod.ext (ovr_bg e4 ?_) (funext fun u => congrArg Prod.snd (z u))))
      rintro d _ rfl; exact Prod.ext (congrFun e1 d) (congrFun e5 d))
  rw [lr.expect_get] at w0
  have bd := (lk.expect_get fun v => ind (¬ Injective v)).le.trans
    (birthday' (fun (_ : U) (s : Sk) => s) _ (by positivity) fun _ x => (pr_eq x).le)
  have gev : ∀ y : Q', Ev4 (g4 e y) ↔ y.isEv := by
    rintro (⟨u, _, _ | y⟩ | u | (x | z) | s)
    all_goals first | rfl | exact e.g_ev _ | exact e.g_ev (.corrupt _)
  have fin : √(𝔼 ω : Ω, @ite ℝ (Injective ω.2.1) (propDecidable _) (f (lr.get (Ψ ω))) 0) ≤
      2 * q * (√ε1 + √(π.eps2 U Q)) + √((c + π.nVf : ℕ) * (ε1 + π.eps2 U Q) + phi Out U K K K) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [lt.expect]
    refine expect_le univ_nonempty fun j _ => ?_
    have main := π.random_fn_bound_sk_scheme mk hf (R.map (g4 e) (φ4 e j.1))
      (omap (fun o => (o.1.1, o.1.2.2)) (p.map (g4 e) (φ4 e j.1) [])) ψ q c Q (fun x => (gev _).2 (hR x)) hψ
      ((omap_n _ Ev4 _ _).1.2 (nq_map _ _ _ _ _ hq))
      ((omap_n _ Ev4 _ _).2.2 (nc_map _ _ _ _ _ _ (by simpa only [gev] using hc)))
    refine le_trans (ex_le' fun ⟨w, s⟩ => ?_) (Real.sqrt_le_iff.1 main).2
    split_ifs with g
    swap; · exact prob_nonneg _ _ _ _
    have pt := put_at g s.2.1 (fun u => (w.seed u, s.2.2 u))
    have ge := fun y => (e.game_eq mk j.1 w y).trans (congrArg _ (π.realC_eq mk w _))
    have : ((e.base mk Q).derive Sk Unit Sib 1).ans (lr.get (Ψ (lt.set j (w, s)))).1 (fun u => s.1 u) =
        fun y => φ4 e j.1 y (RandomFunctionGame.up (real π.absF mk w) w.seed (fun _ => True) s (g4 e y)) := by
      funext y
      rcases y with ⟨u, _, _ | y⟩ | u | (x | z) | s'
      · refine congrArg (fun a => Sum.inl (Sum.inl a)) (Prod.ext (Eq.trans ?_ (ge (.key u))) (congrArg Prod.snd (pt u) :))
        exact congrArg (fun k => (e.base mk Q).use (e.lens.set j.1 w).2 k none) (congrArg Prod.fst (pt u))
      · refine congrArg (fun a => Sum.inl (Sum.inl a))
          (Prod.ext (Eq.trans ?_ (ge (.sign u y.1 y.2))) (congrArg Prod.snd (pt u) :))
        exact congrArg (fun k => (e.base mk Q).use (e.lens.set j.1 w).2 k (some y)) (congrArg Prod.fst (pt u))
      · rfl
      · exact congrArg (fun a => Sum.inl (Sum.inr (Sum.inl a))) (ge (.H x))
      · exact congrArg (fun a => Sum.inl (Sum.inr (Sum.inl a))) (ge (.L z.1 z.2))
      · simp only [g4, RandomFunctionGame.up, φ4, true_and]; rfl
    refine le_of_eq_of_le ((congrArg (fun a => prob (fun _ => a) _ p [] ψ) this).trans
      (prob_map (g4 e) (φ4 e j.1) _ _ p [] [] ψ rfl)) ?_
    refine le_trans (prob_mono ?_ _ _ _) (omap_p _ _ _ _ _ _).ge
    rintro ⟨⟨u, _, x⟩, η⟩ θ ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩, -⟩, k⟩
    have inv : ∀ y : Q', ¬ y.isEv → (asked θ (g4 e y) ↔ asked η y) := fun y n => by
      have : asked θ (g4 e y) ↔ ∃ z, asked η z ∧ g4 e z = g4 e y := by
        have := congrArg (g4 e y ∈ ·) k
        simpa [asked] using this
      rw [this]
      refine ⟨?_, fun a => ⟨y, a, rfl⟩⟩
      rintro ⟨z, a, b⟩
      have nz : ¬ z.isEv := fun k => n ((gev y).1 (b ▸ (gev z).2 k))
      rcases z with ⟨_, _, _ | ⟨_, _⟩⟩ | _ | _ <;> rcases y with ⟨_, _, _ | ⟨_, _⟩⟩ | _ | _ <;>
        simp_all [g4, gB, Enc.g, Qy.isEv]
    refine ⟨⟨?_, fun z => h3 ((inv (.corrupt u) id).1 ((asked_pj _ _).1 z)),
      fun o z => h2 o ((inv (.use u ((), some (o, _))) id).1 ((asked_pj _ _).1 z))⟩, fun u' =>
      le_of_eq_of_le (congrArg Set.ncard (Set.ext fun y => (asked_pj _ _).trans
        (inv (.use u' ((), some y)) id))) ((h4 u').2 ())⟩
    have h1 : π.Vf (e.H mk (e.lens.set j.1 w).2.2) (e.H8 (e.lens.set j.1 w).2.2) (e.vk mk (fun _ : Unit =>
      (put s.1 s.2.1 (fun u => (w.seed u, s.2.2 u)) (s.1 u)).1, (e.lens.set j.1 w).2) ()) x.1 x.2 := h1
    rw [show put s.1 s.2.1 (fun u => (w.seed u, s.2.2 u)) (s.1 u) = _ from pt u] at h1
    show π.Vf (π.HW mk w) (π.H8W w) (π.vkW mk w u) x.1 x.2
    rw [← show e.typ (e.lens.set j.1 w) = w from e.lens.gs j.1 w]; exact h1
  have s1 := sqrt_shift (z := crd U ^ 2 * (1 / crd Sk)) (by positivity) (by positivity) (by positivity) fin
  refine le_trans (Real.sqrt_le_sqrt (le_trans (ex_le' fun _ => le_rfl) (w0.trans (add_le_add le_rfl bd))))
    (s1.trans (le_of_eq ?_))
  push_cast; congr 2; ring

/-- Derived seeds: words sk as long as keys, N = devices × accounts, masters of guessing chance μ;
no new account is opened on a corrupted device. -/
theorem derived_seeds_opened (hf : π.Fit mk) (Q r : ℕ) {D C S0 Lab Sib3 : Type} [Fintype D] [Fintype C] [Nonempty C]
    [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab] [Fintype Sib3] [Nonempty Sib3]
    [Nonempty (D × Fin r)] (law : D → C → S0) (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ) :
    let U := D × Fin r
    let ε0 := crd U * μ
    let ε1 := eps1 U K K O K
    let ε2 := π.eps2 U Q
    SeedDerive.DerivedLayers.Sec (((e.base mk Q).derive K Unit Sib 1).derive S0 Lab Sib3 r) law SeedDerive.DerivedLayers.OpenedBefore (√ε0 + √ε1 + √ε2) (ε0 + ε1 + ε2)
      (π.nVf * (ε1 + ε2) + phi Out U K K K + crd U ^ 2 * (μ + 1 / crd K)) := by
  intro U ε0 ε1 ε2
  have e1 : 0 ≤ ε1 := le_trans (by positivity) (le_max_left _ _)
  have e2 : 0 ≤ ε2 := expect_nonneg fun _ _ => le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  have e3 : 0 ≤ phi Out U K K K := by unfold phi; positivity
  have b := base_sec_sk' (U := U) (Sk := K) (Sib := Sib) e mk hf Q
  simp only [max_eq_left (show crd U / crd K ≤ eps1 U K K O K from (le_max_left _ _).trans (le_max_right _ _))] at b
  have hD : crd D ≤ crd U := by
    obtain ⟨_, i⟩ := ‹Nonempty (D × Fin r)›
    exact_mod_cast Fintype.card_le_of_injective (fun d => ((d, i) : U)) fun _ _ k => congrArg Prod.fst k
  have h1 : crd D * μ ≤ ε0 := by simp only [ε0]; gcongr
  have h2 : crd D ^ 2 * μ ≤ crd U ^ 2 * μ := by gcongr
  intro R p ψ q c a1 a2 a3 a4
  refine (SeedDerive.DerivedLayers.layer _ law μ h0 hμ (by positivity) (by positivity) (by positivity) b R p ψ q c a1 a2 a3 a4).trans ?_
  gcongr 2 * q * ?_ + √(c * ?_ + ?_) <;> linarith [Real.sqrt_le_sqrt h1]
end HashSigs.Par
