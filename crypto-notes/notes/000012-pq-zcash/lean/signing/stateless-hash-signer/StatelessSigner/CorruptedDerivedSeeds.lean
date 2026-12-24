import StatelessSigner.FourthKeyClass
import StatelessSigner.DerivedSeedBound
/-! Derived seeds on corrupted devices, with three terms. -/
open Finset BigOperators Classical Function
namespace HashSigs.Par
open QuantumForgery RandomFunctionGame
section
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y) {U Seed K P O M R Msg Sk Sib : Type}
  [Inhabited Γ] [Inhabited Val] (mk : List Val → Msg)
local notation "t" => π.ty U Seed K P O M R Msg
variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M]
  [Fintype R] [Fintype Msg] [Fintype Val] [Fintype Out] [Fintype Y] [Nonempty Seed] [Nonempty K]
  [Nonempty P] [Nonempty R] [Nonempty Out] [Fintype Sk] [Nonempty Sk] [Fintype Sib] [Nonempty Sib]
noncomputable def check4 (G : Reg (Qry t ⊕ Sk) (Ans t × X4 t Sk Sib)) (x : U × M × P × R × π.Body) :
    Prog G (U × M × P × R × π.Body) :=
  .ask (.inl (.pub x.1)) fun a => .ask (.inl (.ev8 (x.2.2.1, x.2.2.2.1, π.rdO (a.1, none), x.2.1))) fun d =>
    tp (fun e => .inl (.evH (x.2.2.1, π.code e.1, mk e.2))) (fun a => π.rdO (a.1, none)) x
      (π.cmp_trace x.2.2.2.2.raw (π.rdO (d.1, none))).choose (π.nVf - 1)
set_option synthInstance.maxSize 4000 in
theorem random_fn_bound_sk_scheme (hf : π.Fit mk) (G : Reg (Qry t ⊕ Sk) (Ans t × X4 t Sk Sib))
    (p : Prog G (U × M × P × R × π.Body)) (ψ : G.St) (q c Q : ℕ) (hG : ∀ x, Ev4 (G.pt x))
    (hψ : ‖ψ‖ = 1) (hq : nq p q) (hc : nc Ev4 p c) :
    √(𝔼 w : World t × Side t Sk Sib, prob (fun _ => RandomFunctionGame.up (real π.absF mk w.1) w.1.seed (fun _ => True) w.2)
        (fun x θ => π.Forge mk w.1 (pj θ) x ∧ Within Q (pj θ)) p [] ψ) ≤
      2 * q * (√(max (eps1 U Seed K O R) (crd U / crd Sk)) + √(π.eps2 U Q)) +
        √((c + π.nVf : ℕ) * (max (eps1 U Seed K O R) (crd U / crd Sk) + π.eps2 U Q) + phi Out U Seed K P) := by
  have len : ∀ T : π.AdF, (π.absF.kids T).length = (π.kids T.1).length := fun T =>
    ((congrArg List.length (π.kidsF_val T)).symm.trans (List.length_map _)).symm
  have := random_fn_bound_sk π.absF mk G (p.bind (π.check4 mk G)) ψ q (c + π.nVf) Q (1 / crd Y)
    (fun T x y a b => hf.mk_inj T.1 x y T.2 (len T ▸ a) (len T ▸ b)) hf.tr_bal
    (fun V T _ => π.hit_le mk hf _ _) hG hψ
    (nq_bind (k := π.check4 mk G) (fun x q a d => nq_tp _ _ _ _ _ _) p q hq)
    (nc_bind (k := π.check4 mk G) (fun x c => ⟨c + π.nVf, by simp [Ev4, RandomFunctionGame.Ev, Qry.isEval], fun a =>
      ⟨c + (π.nVf - 1), by simp only [Ev4, RandomFunctionGame.Ev, Sum.elim_inl, Qry.isEval, nVf, if_true]; omega,
        fun d => nc_tp (ev := Ev4) _ _ _ (fun _ => by exact rfl) _ _ _⟩⟩) p c hc)
  simp only [RandomFunctionGame.eps2, cov_eq] at this
  refine le_trans (Real.sqrt_le_sqrt (ex_le' fun ⟨w, s⟩ => ?_)) this
  refine prob_bind ?_ _ _ _
  rintro ⟨u, m, p', r, b⟩ θ ψ ⟨⟨h1, h2, h3⟩, h4⟩
  let F := RandomFunctionGame.up (real π.absF mk w) w.seed (fun _ => True) s
  have e1 : π.rdO ((F (.inl (.pub u))).1, none) = π.vkW mk w u := by
    simp only [F, RandomFunctionGame.up, real, rdO, Abs.view, if_neg (π.absF.top_pub _), Option.getD_some, vk_W]
  have sp := ((π.cmp_trace b.raw (π.H8W w p' r (π.vkW mk w u) m)).choose_spec
    fun e => w.H (p', π.code e.1, mk e.2)).1
  have := prob_tp (R := G) (fun e => .inl (Qry.evH (p', π.code e.1, mk e.2))) (fun a => π.rdO (a.1, none))
    (u, m, p', r, b) F (fun _ θ => Win π.absF mk w (pj θ) ∧ Within Q (pj θ))
    (π.cmp_trace b.raw (π.H8W w p' r (π.vkW mk w u) m)).choose (π.nVf - 1)
    ((.inl (.ev8 (p', r, π.vkW mk w u, m)), F (.inl (.ev8 (p', r, π.vkW mk w u, m)))) ::
      (.inl (.pub u), F (.inl (.pub u))) :: θ) ψ
    (((congrArg List.length sp).trans (trace_length h1)).le.trans (by unfold nVf; omega)) ?_
  · simp only [check4, prob, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
    rw [e1]
    exact this
  · intro η k
    have k' : ∀ q : Qry t, q.isEval = false → q ≠ .pub u → (asked (pj η) q ↔ asked (pj θ) q) := by
      intro q a b
      rw [asked_pj, asked_pj, k, asked_cons, asked_cons]
      constructor
      · rintro ((h | h | h) | ⟨x, _, h⟩)
        · cases h; simp [Qry.isEval] at a
        · cases h; exact absurd rfl b
        · exact h
        · cases h; simp [Qry.isEval] at a
      · exact fun h => .inl (.inr (.inr h))
    refine ⟨π.win_of_forge mk (x := (u, m, p', r, b))
      ⟨h1, fun h => h2 ((k' _ rfl (by simp)).1 h), fun o h => h3 o ((k' _ rfl (by simp)).1 h)⟩
      ⟨(asked_pj _ _).2 ((k _).2 (.inl ((asked_cons _ _ _).2 (.inl rfl)))),
        fun e he => (asked_pj _ _).2 ((k _).2 (.inr ⟨e, ?_, rfl⟩))⟩, fun u' => ?_⟩
    · exact (congrArg (e ∈ ·) sp).mpr he
    · have := h4 u'
      simpa only [fun o m => k' (.sign u' o m) rfl (by simp)] using this
end
open SeedDerive
def omap {Q A O O' : Type} {R : Reg Q A} (f : O → O') : Prog R O → Prog R O'
  | .done o => .done (f o)
  | .meas n K hK nx => .meas n K hK fun i => omap f (nx i)
  | .qry p => .qry (omap f p)
  | .ask q nx => .ask q fun a => omap f (nx a)
theorem omap_n {Q A O O' : Type} {R : Reg Q A} (f : O → O') (ev) (p : Prog R O) (n) :
    (nq (omap f p) n ↔ nq p n) ∧ (nc ev (omap f p) n ↔ nc ev p n) := by
  induction p generalizing n <;> simp_all [omap, nq, nc]
theorem omap_p {Q A O O' : Type} {R : Reg Q A} (f : O → O') (ans E) (p : Prog R O) (θ ψ) :
    prob ans E (omap f p) θ ψ = prob ans (fun o => E (f o)) p θ ψ := by
  unfold prob
  induction p generalizing θ ψ <;> simp_all [omap, tot]
variable {Γ Out Y κ ν β : Type} {π : Par Γ (ν → β) Out Y} {O M Msg X Wd N : Type}
  (e : π.Enc κ O M Msg X Wd N) (mk : List (ν → β) → Msg) [Inhabited Γ] [Inhabited β] [Nonempty Out]
  [Finite Γ] [Fintype κ] [Fintype ν] [Fintype β] [Fintype O] [Fintype M] [Nonempty M]
  [Fintype Msg] [Fintype Out] [Fintype Y] [Fintype X] [Nonempty X] [Fintype Wd] [Fintype N]
  {U Sk Sib : Type} [Fintype U] [Fintype Sk] [Nonempty Sk] [Fintype Sib] [Nonempty Sib]
local notation "K" => κ → β
local notation "t" => π.ty U K K K O M K Msg
local notation "Q'" => Qy U (Unit × Option (O × M)) ((X ⊕ K × Wd) ⊕ Sk)
noncomputable def g4 : Q' → Qry t ⊕ Sk
  | .use u x => .inl (e.g (gB (.use u x.2)))
  | .corrupt u => .inl (.corrupt u)
  | .ev (.inl y) => .inl (e.g (gB (.ev y)))
  | .ev (.inr s) => .inr s
noncomputable def φ4 (j : WL U X Wd N κ β Out) : Q' → Ans t × X4 t Sk Sib →
    ((π.AL κ N × Sib) ⊕ π.AL κ N ⊕ ((Unit → K) × Sib)) ⊕ Sk
  | .use u x, (a, .inl s) => .inl (.inl (e.φ j (gB (.use u x.2)) (a, π.asm a), s))
  | .corrupt _, (_, .inr (.inl s)) => .inr s
  | .ev (.inl y), (a, _) => .inl (.inr (.inl (e.φ j (gB (.ev y)) (a, π.asm a))))
  | .ev (.inr _), (_, .inr (.inr (.inl s))) => .inl (.inr (.inr (fun _ => s.1, s.2)))
  | _, _ => .inr (Classical.arbitrary _)

end HashSigs.Par
