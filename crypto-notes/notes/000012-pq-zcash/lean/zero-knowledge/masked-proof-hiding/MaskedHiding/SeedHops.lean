import MaskedHiding.SeededTools
import Reproof.AttemptDraws
/-! Hops of the seeded bound: replaying repeats and answering some calls inside the adversary -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law Adv

section
variable {Pt Pt' Val Rq Rc Out I In σ : Type}
theorem playS_dv (rd : σ → Pt → Val) {O O' : σ → Rq → Law (Rc × σ)} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ s q, DV (O s q) (O' s q) η) (A : Adv Pt Val Rq Rc Out) :
    ∀ (n : ℕ) s, A.Reqs n → DV (A.playS rd O s) (A.playS rd O' s) (n * η) := by
  induction A with
  | done o => intro n s _; exact (DV.refl _).mono (by positivity)
  | call x k ih => intro n s hn; exact ih _ n s (hn _)
  | req q k ih =>
    intro n s hn
    refine ((h s q).bind (e := fun _ => ((n - 1 : ℕ) : ℝ) * η) fun a _ => ih _ _ _ (hn.2 _)).mono ?_
    rw [E_const, Nat.cast_sub hn.1]; push_cast; linarith

/-- the adversary that replays repeats and answers some calls by itself -/
def strip (hm : Pt → Val) (key : Rq → I) (inp : Rq → In) :
    Adv (Pt ⊕ Pt') Val Rq Rc Out → List (Rq × Rc) → Adv Pt' Val In Rc Out
  | .done o, _ => .done o
  | .call (.inl x) k, l => strip hm key inp (k (hm x)) l
  | .call (.inr x) k, l => .call x fun y => strip hm key inp (k y) l
  | .req q k, l => match look key q l with
    | none => .req (inp q) fun r => strip hm key inp (k r) ((q, r) :: l)
    | some r => strip hm key inp (k r) ((q, r) :: l)

theorem strip_play (hm : Pt → Val) (key : Rq → I) (inp : Rq → In) (rd : σ → Pt' → Val)
    (O : σ → In → Law (Rc × σ)) (A : Adv (Pt ⊕ Pt') Val Rq Rc Out) : ∀ s l,
    A.play (fun t => Sum.elim hm (rd t.1)) (replay key inp O) (s, l)
      = (strip hm key inp A l).play rd O s := by
  induction A with
  | done o => intro s l; exact ext_E fun f => by simp [play, playS, strip]
  | call x k ih => intro s l; cases x <;> exact ih _ s l
  | req q k ih =>
    intro s l
    refine ext_E fun f => ?_
    have ih' := fun r s l => congrArg (fun μ => Law.E μ f) (ih r s l)
    simp only [play, E_map] at ih'
    simp only [play, playS, replay, strip, E_map, E_bind]
    cases look key q l with
    | some r => simp only [Option.elim_some, E_ret, ih']
    | none => simp only [Option.elim_none, E_map, playS, E_bind, ih']

theorem calls_mono (A : Adv Pt Val Rq Rc Out) : ∀ c c', c ≤ c' → A.Calls c → A.Calls c' := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro c c' h hc; exact ⟨by have := hc.1; omega, fun y => ih y _ _ (by omega) (hc.2 y)⟩
  | req q k ih => intro c c' h hc r; exact ih r _ _ h (hc r)
theorem reqs_mono (A : Adv Pt Val Rq Rc Out) : ∀ c c', c ≤ c' → A.Reqs c → A.Reqs c' := by
  induction A with
  | done o => intros; trivial
  | req x k ih => intro c c' h hc; exact ⟨by have := hc.1; omega, fun y => ih y _ _ (by omega) (hc.2 y)⟩
  | call q k ih => intro c c' h hc r; exact ih r _ _ h (hc r)

theorem strip_budget (hm : Pt → Val) (key : Rq → I) (inp : Rq → In) (C : ℕ)
    (A : Adv (Pt ⊕ Pt') Val Rq Rc Out) : ∀ l,
    (∀ c, A.Calls c → (strip hm key inp A l).Calls c) ∧ (∀ n, A.Reqs n → (strip hm key inp A l).Reqs n)
    ∧ ∀ c c', c' ≤ c → A.Early C c → (strip hm key inp A l).Early C c' := by
  induction A with
  | done o => intro l; exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩
  | call x k ih =>
    intro l
    cases x with
    | inl x => exact ⟨fun c h => calls_mono _ _ _ (by omega) ((ih _ l).1 _ (h.2 _)),
        fun n h => (ih _ l).2.1 n (h _), fun c c' e h => (ih _ l).2.2 _ _ (by omega) (h _)⟩
    | inr x => exact ⟨fun c h => ⟨h.1, fun y => (ih _ l).1 _ (h.2 _)⟩,
        fun n h y => (ih _ l).2.1 n (h _), fun c c' e h y => (ih _ l).2.2 _ _ (by omega) (h _)⟩
  | req q k ih =>
    intro l
    simp only [strip]
    cases look key q l with
    | some r => exact ⟨fun c h => (ih _ _).1 c (h _),
        fun n h => reqs_mono _ _ _ (by omega) ((ih _ _).2.1 _ (h.2 _)),
        fun c c' e h => (ih _ _).2.2 _ _ e (h.2 _)⟩
    | none => exact ⟨fun c h r => (ih _ _).1 c (h _), fun n h => ⟨h.1, fun r => (ih _ _).2.1 _ (h.2 _)⟩,
        fun c c' e h => ⟨e.trans h.1, fun r => (ih _ _).2.2 _ _ e (h.2 _)⟩⟩
end

namespace Seeded
variable {Ω Pt Val Rq Rc NS NF Wd In Dg D D₁ Ws Sl : Type}
variable [Finite NS] [Finite NF] [Finite Wd] [Finite Dg] [Finite In]

theorem col_hop [Finite D] [Nonempty D] (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg D) :
    adv ((unif _).bind g.on) g.fresh ≤ g.col := by
  have e1 : (unif _).bind g.on = g.μ.bind fun ω => (unif ((NS ⊕ NF) × Wd × Dg → D)).map fun Φ =>
      (g.A ω).eval (g.h ω) fun q => g.att ω (g.inp q) (Φ (g.name q, g.o q, g.dg ω (g.inp q))) :=
    ext_E fun f => by simp only [on, E_bind, E_map]; exact E_comm _ _ _
  have e2 : g.fresh = g.μ.bind fun ω => (unif ((NS ⊕ NF) × Wd × In → D)).map fun F =>
      (g.A ω).eval (g.h ω) fun q => g.att ω (g.inp q) (F (g.tri q)) :=
    ext_E fun f => by
      simp only [fresh, E_bind, E_map]
      refine E_congr _ fun ω => ?_
      exact (lazy g.tri g.inp (fun q q' e => congrArg (·.2.2) e) (g.att ω) (fun _ : Unit => g.h ω) ()
        _ (fun _ => rfl) f (g.A ω) []).symm
  rw [e1, e2]
  refine (adv_bind' _ _ _).trans (E_mono _ fun ω => ?_)
  refine reindex (fun q => (g.name q, g.o q, g.dg ω (g.inp q))) g.tri (fun q => g.att ω (g.inp q))
    (g.h ω) (g.A ω) (fun q q' => g.name q = g.name q' ∧ g.o q = g.o q' ∧ g.inp q ≠ g.inp q' ∧
      g.dg ω (g.inp q) = g.dg ω (g.inp q')) fun q' q n => ?_
  simp only [tri, Prod.mk.injEq]
  refine ⟨fun ⟨a, b, c⟩ => ⟨a, b, by tauto⟩, fun ⟨a, b, c⟩ => ⟨a, b, by rw [c]⟩⟩

variable [Nonempty Wd] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws] [Finite Sl] [Nonempty Sl]
  (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl)) (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl)

omit [Finite In] in
theorem prf_hop : adv (g.real G st) ((unif _).bind g.on) ≤ g.prfs G st := by
  unfold prfs prf real
  refine (adv_tr _ ((unif (NF → Wd × Dg → D₁ × Ws)).bind fun ΦF =>
      (unif (NS → Wd × Dg → D₁ × Ws)).bind fun ΦS => g.on (tab st ΦS ΦF)) _).trans
    (add_le_add ((adv_tr _ _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))
  · congr 1
    exact ext_E fun f => by simp only [E_bind]; exact E_comm _ _ _
  · congr 1
    · refine ext_E fun f => ?_
      simp only [E_bind]
      let e : (NF → Wd × Dg → D₁ × Ws) × (NS → Wd × Dg → D₁ × Ws) ≃
          ((NS ⊕ NF) × Wd × Dg → Ws) × ((NS ⊕ NF) × Wd × Dg → D₁) :=
        { toFun := fun p => (fun i => (Sum.elim p.2 p.1 i.1 i.2).2, fun i => (Sum.elim p.2 p.1 i.1 i.2).1)
          invFun := fun p => (fun n x => (p.2 (.inr n, x), p.1 (.inr n, x)),
            fun n x => (p.2 (.inl n, x), p.1 (.inl n, x)))
          left_inv := fun p => rfl
          right_inv := fun p => by
            ext ⟨n, x⟩ <;> cases n <;> rfl }
      have := E_unif_equiv e fun p => (g.on fun i => (p.2 i, st (p.1 i))).E f
      rw [E_unif_prod, E_unif_prod] at this
      exact this
    · refine ext_E fun f => ?_
      simp only [E_bind]
      let e : ((NS ⊕ NF) × Wd × Dg → Sl) × ((NS ⊕ NF) × Wd × Dg → D₁) ≃
          ((NS ⊕ NF) × Wd × Dg → D₁ × Sl) :=
        { toFun := fun p i => (p.2 i, p.1 i)
          invFun := fun p => (fun i => (p i).2, fun i => (p i).1)
          left_inv := fun p => rfl
          right_inv := fun p => rfl }
      have := E_unif_equiv e fun p => (g.on p).E f
      rw [E_unif_prod] at this
      exact this.symm

theorem seed_hop : adv (g.real G st) g.fresh ≤ g.prfs G st + g.col :=
  (adv_tr _ _ _).trans (add_le_add (g.prf_hop G st) g.col_hop)

omit [Nonempty Wd] [Finite NS] [Finite NF] [Finite Wd] [Finite Dg] [Finite In] in
theorem fresh_two [Finite D] [Nonempty D] (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg D) (inp' : Rq → In)
    (hp : ∀ ω, (g.A ω).Always (fun q' q => g.tri q' = g.tri q ↔
      ({g with inp := inp'}).tri q' = ({g with inp := inp'}).tri q) [])
    {N : ℕ} (hN : ∀ ω, (g.A ω).Reqs N) {η : ℝ} (h0 : 0 ≤ η)
    (hwi : ∀ ω q, ∃ L, DV ((unif D).map (g.att ω (g.inp q))) L η ∧ DV ((unif D).map (g.att ω (inp' q))) L η) :
    adv g.fresh ({g with inp := inp'}).fresh ≤ √(2 * (N * η)) := by
  choose L hL using hwi
  refine (adv_bind' _ _ _).trans (E_le _ fun ω => ?_)
  simp only [play]
  rw [← pattern g.tri (Seeded.tri {g with inp := inp'}) inp' _ _ (g.A ω) () [] (hp ω)]
  have key : ∀ i : Rq → In, (∀ q, DV ((unif D).map (g.att ω (i q))) (L ω q) η) → ∀ s q,
      DV (replay g.tri i (fun (_ : Unit) i => (unif D).map fun d => (g.att ω i d, ())) s q)
        (replay g.tri id (fun (_ : Unit) q => (L ω q).map fun r => (r, ())) s q) η := by
    intro i hi s q
    unfold replay
    cases look g.tri q s.2 with
    | some r => exact (DV.refl _).mono h0
    | none =>
      have := (hi q).map fun r => (r, (), (q, r) :: s.2)
      simpa only [Reproofs.map_map, Option.elim_none, id] using this
  exact adv_two ((playS_dv _ h0 (key _ fun q => (hL ω q).1) _ N _ (hN ω)).map _)
    ((playS_dv _ h0 (key _ fun q => (hL ω q).2) _ N _ (hN ω)).map _)
end Seeded
end MaskedHiding
