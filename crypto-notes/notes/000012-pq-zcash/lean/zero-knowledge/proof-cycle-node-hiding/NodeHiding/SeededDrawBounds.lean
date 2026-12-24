import NodeHiding.LazyDraws
import NodeHiding.SeededHops
import NodeHiding.RetryLaw
/-! Bounds for seeded draws. They hold for any attempt whose point is within δ₁ of an ideal distribution and whose
record, given the point, is within δ₂ of one (Two.Ok). For our step, δ₁ = δ and δ₂ = n₀ δ.
dec recovers the id, root and input from the string that is hashed into the seed.  Q counts attempts. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {Ω P V Rq Rc Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ St In Pt Ob : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm Str Os X cap)

/-- alike requests share the fold draws (so acc) of attempt i, equal ones all bytes -/
theorem seeded_share_alike (att : X → D₁ → D₂ → Rc) (κ : Nm → Wd) (q q' : Rq) (hi : g.idx q = g.idx q') :
    let t := fun q => R.tab (R.sd (g.strs R κ q) (g.inp q))
    (g.alike R q = g.alike R q' → g.inp q = g.inp q' ∧
      (R.draws (t q) (g.inp q) (g.os q) (g.idx q)).1 = (R.draws (t q') (g.inp q') (g.os q') (g.idx q')).1) ∧
    (g.equal R q = g.equal R q' → g.ans R att (t q) q = g.ans R att (t q') q') := by
  simp only [Side.sd_keyed, Side.equal, Side.alike, Prod.mk.injEq, Side.ans, Rows.draws]
  exact ⟨fun ⟨a, b, c⟩ => ⟨c, by rw [a, b, c, hi]⟩, fun ⟨⟨a, b, c⟩, d⟩ => by rw [a, b, c, d, hi]⟩

/-- with s = (hk, cw, os₁) known, the point of attempt i is this function of in, whatever os₂ -/
theorem seeded_point_fn (pt : X → D₁ → Pt) (s : Str × Str × Str) (x : X) (o : Os) (i : Fin cap) :
    pt x (R.draws (R.tab (R.sd s x)) x o i).1 = pt x (R.r3 (R.seed s.2.2 (R.hw s.1 s.2.1) (R.dg x)) i).2 := rfl

/-- A step is a program over attempts: same answers, cap attempts a request, same patterns; on new
draws it has the law of Two.step. -/
theorem seeded_draws_steps {Out D : Type} [Finite D] [Nonempty D] (res : Rq → Rc → Option Ob)
    (A : Adv P V Rq (List Rc × Option Ob) Out) :
    let l := List.finRange cap
    (∀ h a, (steps res l A).eval h a = A.eval h fun q => stepD (res q) (fun i => a (q, i)) l) ∧
    (∀ n, A.Reqs n → (steps res l A).Reqs (n * cap)) ∧
    (∀ p : Rq → Rq → Prop, (∀ q, p q q) → A.Always p [] → (steps res l A).Always (fun a b => p a.1 b.1) []) ∧
    ∀ q (att : D → Rc), (unif (Fin cap → D)).map (fun F => stepD (res q) (fun i => att (F i)) l)
      = retry ((unif D).map att) (res q) cap :=
  ⟨fun h a => steps_eval res _ h a A, fun n h => by simpa using steps_reqs res (List.finRange cap) A n h,
    fun p hp h => steps_always res _ p hp A [] [] (by simp) h,
    fun q att => by simpa using stepD_law (res q) att _ (List.nodup_finRange cap)⟩

variable [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite D₁] [Nonempty D₁]
  [Finite D₂] [Nonempty D₂]

/-- one side: seeded draws against true draws that repeat as the patterns say -/
theorem seeded_draws_side (att : X → D₁ → D₂ → Rc) :
    adv (g.real R att) (g.fresh R att) ≤ g.prfs R att + g.col R att := g.seed_hop R att

/-- not alike, or another attempt: θ reads acc, whose law has mass at most ν -/
theorem seeded_share_points (att : X → D₁ → D₂ → Rc) (pt : X → D₁ → Pt) (θ : Rc → Pt) (q₁ q₂ : Rq) {ν : ℝ}
    (hθ : ∀ x d d', θ (att x d d') = pt x d) (hν : ∀ p, ((unif D₁).Pr fun d => pt (g.inp q₂) d = p) ≤ ν)
    (hA : ∀ ω, g.A ω = .req q₁ fun r₁ => .req q₂ fun r₂ => .done (decide (θ r₂ = θ r₁)))
    (n : (g.alike R q₁, g.idx q₁) ≠ (g.alike R q₂, g.idx q₂)) :
    (g.real R att).w true ≤ ν + g.prfs R att + g.col R att := by
  have a := (le_abs_self _).trans (g.seed_hop R att)
  have : (g.fresh R att).w true ≤ ν := by
    simp only [Side.fresh, hA, eval, hθ, bind_const]
    rw [w_dec, Pr_prod']
    exact E_le _ fun _ => Pr_two n (fun d e => pt (g.inp q₂) d = pt (g.inp q₁) e) fun e => hν _
  linarith

/-- the masses of the sharing bounds: a point within KL 2^-256 of uniform on at least 2^192 values; a uniform key -/
theorem seeded_share_mass [Finite Pt] [Nonempty Pt] (μ : Law Pt) (h : KLle μ (unif Pt) (1 / 2 ^ 256))
    (c : 2 ^ 192 ≤ Nat.card Pt) (p : Pt) : (μ.Pr fun a => a = p) ≤ 1 / 2 ^ 128 := by
  have a := (le_abs_self _).trans (h.dv.pinsker (fun a => if a = p then 1 else 0)
    (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num)
  have b : (unif Pt).E (fun a => if a = p then (1 : ℝ) else 0) ≤ 1 / 2 ^ 192 := by
    rw [← w_eq, one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast c)
  have d : √((1 : ℝ) / 2 ^ 256 / 2) ≤ 3 / 2 ^ 130 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have e : (1 : ℝ) / 2 ^ 192 + 3 / 2 ^ 130 ≤ 1 / 2 ^ 128 := by norm_num
  unfold Pr; linarith

variable (T : Two St In D₁ D₂ Pt Rc Ob) {L₁ L₂} {δ₁ δ₂ : ℝ} (ok : T.Ok L₁ L₂ δ₁ δ₂) (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
  (slot : St → Prop) (hs : ∀ st i d, T.Valid st i → ¬ slot st → L₁ st = ret (T.pt st i d)) (dec : X → St × In)
include ok h₁ h₂ hs

/-- seeded steps against steps on base inputs with true draws, repeated as the patterns say -/
theorem seeded_draws_base (base : St → In) (Q : ℕ) :
    (∀ q, T.Valid (dec (g.inp q)).1 (dec (g.inp q)).2 ∧ T.Valid (dec (g.inp q)).1 (base (dec (g.inp q)).1)) →
    (∀ ω, (g.A ω).Reqs Q) →
    let att := fun x => T.att (dec x).1 (dec x).2
    adv (g.real R att) (g.fresh R fun x => T.att (dec x).1 (base (dec x).1))
      ≤ √(2 * (Q * (δ₁ + δ₂))) + (g.prfs R att + g.col R att) := by
  intro hv hQ att
  have s := fun (i : X → In) (hv : ∀ q, T.Valid (dec (g.inp q)).1 (i (g.inp q))) ω =>
    tab_dv g.h (fun q => slot (dec (g.inp q)).1)
    (fun q => (g.alike R q, g.idx q)) (fun q => (g.equal R q, g.idx q))
    (fun q => T.att (dec (g.inp q)).1 (i (g.inp q))) (fun q => L₁ (dec (g.inp q)).1) (fun q => L₂ (dec (g.inp q)).1)
    (fun q => T.pt (dec (g.inp q)).1 (i (g.inp q))) h₁ h₂
    (fun q q' e => by rw [show g.inp q = g.inp q' from congrArg (·.1.2.2) e])
    (fun q q' e => ⟨congrArg (fun a => (a.1.1, a.2)) e, by rw [show g.inp q = g.inp q' from congrArg (·.1.1.2.2) e]⟩)
    (fun q => (ok.point _ _ (hv q)).dv) (fun q d => (ok.proof _ _ d (hv q)).dv) (fun q d => hs _ _ d (hv q)) _ Q (hQ ω)
  refine (adv_tr _ (g.fresh R att) _).trans ((add_comm _ _).trans_le (add_le_add ?_ (g.seed_hop R att)))
  exact (adv_bind' _ _ _).trans (E_le _ fun ω => adv_two (s (fun x => (dec x).2) (fun q => (hv q).1) ω)
    (s (fun x => base (dec x).1) (fun q => (hv q).2) ω))
end NodeHiding.HidingResults
