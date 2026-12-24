import StatelessSigner.LayerSimulation
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive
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
noncomputable def a0 (ω : Ω) (_ : Hs Q' A') : Q' → A' :=
  gen G ω.1.1.1 (fun d => law d (ω.1.2 d)) (fun _ => True) ω.1.1.2 ω.2.1
noncomputable def a1 (ω : Ω) (θ : Hs Q' A') : Q' → A' :=
  gen G ω.1.1.1 (fun d => law d (ω.1.2 d)) (fun d => asked θ (.corrupt d)) ω.1.1.2 ω.2.1
def SS (ω : Ω) (θ : Hs Q' A') (q : Q') : Prop :=
  ∃ d, ¬ asked θ (.corrupt d) ∧ q = .ev (.inr (law d (ω.1.2 d)))
noncomputable def Ψ (ω : Ω) : Ω :=
  (((ω.1.1.1, put (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1), ω.1.2), fun d => ω.1.1.2 (law d (ω.1.2 d)), ω.2.2)
noncomputable def Φ (η : Hs Q' A') (ω : Ω) : Ω :=
  (ω.1, TL G ω.2.1 ω.2.2 (lab η), fun u => match (lab η u.1)[u.2.1]? with
    | some l => (ω.2.1 u.1).1 l
    | none => ω.2.2 u)
theorem Φ_inj (η : Hs Q' A') : Injective (Φ G (C := C) (r := r) η) := fun ω ω' h => by
  simp only [Φ, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  refine Prod.ext a (Prod.ext (funext fun d => Prod.ext ?_ (congrArg (·.2) (congrFun b d) :)) (funext fun u => ?_))
  · have b1 := congrArg (·.1) (congrFun b d)
    simp only [TL] at b1
    refine ovr_bg b1 fun j y k => ?_
    simpa only [k] using congrFun c (d, j)
  · cases k : (lab η u.1)[u.2.1]? with
    | none => simpa only [k] using congrFun c u
    | some y => exact (TL_at G _ _ (lab_nodup η _) k).symm.trans ((congrArg (fun z => (z u.1).1 y) b).trans (TL_at G ω'.2.1 ω'.2.2 (lab_nodup η _) k))
theorem Φ_ans (f m h T) (sd : D × Fin r → G.Sd) {η θ : Hs Q' A'} {q : Q'}
    (s : (θ <:+ η ∧ q.isEv) ∨ ∃ a, (q, a) :: θ <:+ η) :
    gen G f m (fun d => asked θ (.corrupt d)) h (TL G T sd (lab η)) q = ansL G f m h T sd θ q := by
  have s0 : θ <:+ η := s.elim (·.1) fun ⟨_, k⟩ => suf_tail k
  rcases q with ⟨d, x⟩ | d | y | z
  · obtain ⟨a, s⟩ := s.resolve_left fun k => k.2
    simp only [ansL, gen, TL]; congr 4
    refine ovr_congr (fun i => ?_) (fun _ _ => rfl) rfl
    by_cases c : asked θ (.corrupt d)
    · simp [stp, c, (lab_prefix s0 d).2 c]
    · exact same_idx s (by simp [lab, stp, c, mem_ins]) _
  · rfl
  · rfl
  · simp only [ansL, gen]; congr 3
    refine ovr_congr (fun _ => Iff.rfl) (fun d k => ?_) rfl
    simp only [TL, stp, (lab_prefix s0 d).2 k.1]
variable [Fintype D] [Fintype C] [Nonempty C]
noncomputable def fam (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ) :
    Fam (a1 G (Lab := Lab) (Sib := Sib) (r := r) law) Qy.isEv (SS G law) fun _ q => if q.isEv then crd D * μ else 0 where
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
      simp [a1, gen, this]
    · rfl
    · simp only [a1, gen]; congr 3
      refine ovr_congr (fun d' => and_congr_right fun k => ?_) (fun _ _ => rfl) rfl
      have : d' ≠ d := fun e => nask_tail h (e ▸ k)
      rw [update_of_ne this]
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ h0 (fun _ v h => h.2 ▸ True.intro) (fun _ _ _ _ _ _ e => e)
    fun d v h => le_trans (pr_mono fun x hx => by
      have := hx.2.symm.trans h.2; injection this with this; injection this) (hμ d (law d v))

end HashSigs.SeedDerive
