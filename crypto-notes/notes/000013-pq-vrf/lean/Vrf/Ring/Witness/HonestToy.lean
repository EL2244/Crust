import Vrf.Ring.Witness.AnyKeyToy
import Vrf.Ring.Proof.SharedUnique
import Vrf.Ring.Proof.SharedBlinds
/-! # A toy ring VRF with honest members, whose key is a public key and a value side by side -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
open scoped ENNReal

abbrev PairSt := Stm (List Bool) Unit Bool Bool × Unit
/-- A proof holds a tag and the message. With `names` the tag is the member's public key, and the simulator's tag is `σ` of the
statement. With `lax` the verifier accepts all, and with `deaf` it ignores the message. -/
@[reducible] def pair (names lax deaf : Prop) (σ : PairSt → Bool) : Scheme .none (Bool × Bool) Unit Bool Bool where
  F k a := Calc.pure (a.elim k.1 fun _ => k.2)
  T := lists False
  C := Unit
  Wit := Bool × Bool
  inst _ := Calc.pure ()
  rel s k := k.1 ∈ s.1.root ∧ k.2 = s.1.v
  key := id
  path _ := ()
  wit _ k _ := Calc.pure k
  sound _ _ _ h := ⟨.inr h.1, h.2⟩
  complete _ _ _ _ h h' := ⟨⟨h.resolve_left id, h'⟩, rfl⟩
  Z := Unit
  Pf := Bool × Bool
  G := Bool × Bool
  RZ _ := Unit
  ν _ := .pure ()
  Γ := { prove := fun s k => pure (some (if names then k.1 else false, s.1.m))
         verify := fun s π => pure (decide (lax ∨ s.1.root ≠ [] ∧ (deaf ∨ π.2 = s.1.m))), once := False
         σ := Unit, start := (), set := fun _ _ => none, simulate := fun s _ => pure (some (σ s, s.1.m), ()), secret := id
         guess := fun _ _ => [], extract := fun _ s _ => s.1.root.head?.map (·, s.1.v) }
  fresh := id
  apart _ _ h := congrArg _ h
  unset _ := rfl
  keyOf := id
  guessed _ := rfl
variable {names lax deaf : Prop} {σ : PairSt → Bool}
/-- Every list is a ring. -/
def every : (pair names lax deaf σ).Listed := ⟨some, fun _ _ h _ => by cases h; rfl, fun _ _ => Calc.pure (),
  fun _ _ _ _ h h' => by cases h; exact .inr h'⟩
/-- Keys and values are independent uniform bits. -/
theorem pair_prf (U : ℕ) (D : PrfAdv .none U (Option Unit) Bool) : prf (pair names lax deaf σ).F D = 0 := by
  let e : (Fin U → Bool × Bool) ≃ (Fin U × Option Unit → Bool) :=
    ⟨fun k p => p.2.elim (k p.1).1 fun _ => (k p.1).2, fun f i => (f (i, none), f (i, some ())), fun _ => rfl,
      fun f => funext fun | (_, none) => rfl | (_, some ()) => rfl⟩
  rw [prf, abs_eq_zero, sub_eq_zero, prfReal, prfIdeal, world_pr, world_pr]; congr 2; funext ω
  rw [fixed_seq, fixed_seq]; show mean (PMF.bind (PMF.bind _ _) _) _ = mean (PMF.bind (PMF.bind _ _) _) _
  simp only [mean_bind, fixed, mean_pure]
  convert mean_unif_congr e fun f => mean (fixed (Ideal.World.none.g ω) (withValues f D)) ind
  rfl
theorem pair_lawful : (pair names lax deaf σ).Γ.Lawful 0 0 0 0 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ => le_rfl, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
theorem pair_extracts : (pair names False deaf σ).Γ.Extracts (pair names False deaf σ).ν fun _ _ _ => 0 := fun G _ RG E X _ _ _ _ => by
  rw [System.simExt, Env.pr_eq_mean]
  refine le_of_eq ((ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun s _ => ?_))))
  rw [mean_lawWith_map]
  refine le_of_eq ((mean_ind_eq_zero _ _).2 (lawWith_serve_inv (Inv := fun (t : (pair names False deaf σ).Γ.State) _ => ¬ t.failed)
    (fun c t u i r hr => ?_) X id))
  cases c with
  | other g => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact i
  | hash z =>
    obtain ⟨_, -, rfl⟩ := (mem_lawWith_map (f := fun v => (v, { t with asked := ⟨z, v⟩ :: t.asked, log := ⟨z, v⟩ :: t.log }))
      (p := call (R := Two RG _) (Sum.inr z))).1 hr
    exact i
  | simulate s => cases mem_lawWith_pure.1 hr; exact i
  | check s π =>
    cases mem_lawWith_pure.1 hr
    obtain ⟨⟨_ | ⟨a, l⟩, x, m, v⟩, c⟩ := s <;> simpa using i
  | guesses => cases mem_lawWith_pure.1 hr; exact i
theorem slack_le {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
    (unset : ∀ u z, Γ.set u z = none) (π : S → Option P) (pr : ∀ s w, Γ.prove s w = pure (π s))
    (si : ∀ s u, Γ.simulate s u = pure (π s, u)) (E) (B : Asker RG V S W P Prop) : Γ.slack E B ≤ 0 := by
  have h (c) (u : _ × Γ.State) : (fun r => (r.1, r.2.1)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (Γ.forgetHost (RG := RG) c u.1).serve (Γ.idealHost true) u.2) = Γ.realHost c u.1 := by
    cases c with
    | other g => rfl
    | hash z => simp only [System.forgetHost, serve_map, serve_call, System.idealHost, System.query, unset]; rfl
    | prove s w =>
      simp only [System.forgetHost, System.realHost]; split
      · simp only [serve_map, serve_call, System.idealHost, pr, si]; rfl
      · rfl
  have e := serve_abs (h := fun x (u : _ × Γ.State) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (Γ.forgetHost x u.1).serve (Γ.idealHost true) u.2) Prod.fst h B ([], ⟨Γ.start, [], [], [], False, False⟩)
  rw [System.slack, sub_nonpos, System.real, ← e, System.ideal, System.orGuessed, serve_seq, System.forget, serve_serve_pair]
  simp only [Functor.map_map, bind_map_left, map_bind, serve_seq, serve_call, serve_pure, System.idealHost, pure_bind, map_pure,
    bind_pure_comp]
  simp only [map_bind, serve_map, serve_call, System.idealHost, map_pure, bind_pure_comp, Functor.map_map]
  exact Env.pr_mono_map E _ fun r _ => .inl
theorem pair_hides : (pair False lax deaf fun _ => false).Γ.Hides (pair False lax deaf fun _ => false).ν fun _ _ => 0 :=
  fun _ _ E B _ _ _ => slack_le (pair False lax deaf fun _ => false).Γ (fun _ _ => rfl) (fun s => some (false, s.1.m))
    (fun _ _ => congrArg (fun b => pure (some (b, _))) (if_neg id)) (fun _ _ => rfl) _ B
theorem half (c : Bool) : mean (unif Bool) (fun v => ind (c = v)) = 2⁻¹ := by
  simp only [eq_comm (a := c), mean_ind_eq, unif_apply]; simp
end Vrf.Ring.Witness
