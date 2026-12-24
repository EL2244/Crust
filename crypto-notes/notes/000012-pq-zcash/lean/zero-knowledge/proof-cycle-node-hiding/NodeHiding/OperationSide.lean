import NodeHiding.IdealGameTable
import NodeHiding.RetryLaw
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
variable {Ω P V Rq Rq' Rc Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ St In Pt Ob I J : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) {g : Side Ω P V Rq Rc Nm Str Os X cap}
  [Finite Nm] [Finite X] [Finite Str] [Finite Os] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
  [Finite I] [Finite J]
  (T : Two St In D₁ D₂ Pt Rc Ob) {L₁ L₂} {δ₁ δ₂ : ℝ} (ok : T.Ok L₁ L₂ δ₁ δ₂) (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
  (slot : St → Prop) (hs : ∀ st i d, T.Valid st i → ¬ slot st → L₁ st = ret (T.pt st i d)) (dec : X → St × In)
  (hs' : ∀ st, ¬ slot st → ∃ p, L₁ st = ret p)
include ok h₁ h₂ hs hs'

theorem ops_side {σ : I → St} {A : Ω → Adv P V Rq' Rc Bool} {s' : Rq' → I × J}
    (o : Ops g (fun x => T.Valid (dec x).1 (dec x).2) (fun x => (dec x).1) σ A s') {Q : ℕ}
    (hQ : ∀ ω, (o.H ω).Reqs Q) (hA : ∀ ω, ∃ n, (A ω).Reqs n) :
    let att := fun x => T.att (dec x).1 (dec x).2
    adv (g.fresh R att) (g.μ.bind fun ω => lz2 g.h s' (orc (fun q => slot (σ (s' q).1)) (fun q => (s' q).1)
      (fun q => L₁ (σ (s' q).1)) fun q => L₂ (σ (s' q).1)) (A ω) [])
      ≤ √(Q * (δ₁ + δ₂) / 2) + o.fail R att + o.col R att := by
  intro att
  obtain ⟨ν, hν⟩ := ideal_tab (P := P) (V := V) (J := J) (fun i => slot (σ i)) (fun i => L₁ (σ i))
    (fun i => L₂ (σ i)) fun i => hs' _
  unfold Ops.fail Ops.col Side.chance
  rw [← g.μ.E_const √_, ← E_add, ← E_add]
  refine (adv_bind' _ _ _).trans (E_mono _ fun ω => adv_of fun b => ?_)
  obtain ⟨n, hn⟩ := hA ω
  let H' := halt (fun q' q => o.Differ R q'.1 q.1) (fun _ r => r) (o.H ω) []
  have hH := halt_reqs (fun q' q => o.Differ R q'.1 q.1) (fun _ r => r) (o.H ω) [] Q (hQ ω)
  have d := tab_dv g.h (fun q => slot (σ (o.s q.1).1))
    (fun q => (g.alike R q.1, g.idx q.1)) (fun q => (g.equal R q.1, g.idx q.1)) (fun q => att (g.inp q.1))
    (fun q => L₁ (σ (o.s q.1).1)) (fun q => L₂ (σ (o.s q.1).1))
    (fun q => T.pt (dec (g.inp q.1)).1 (dec (g.inp q.1)).2) h₁ h₂
    (fun q q' e => by rw [show g.inp q.1 = g.inp q'.1 from congrArg (·.1.2.2) e])
    (fun q q' e => ⟨congrArg (fun a => (a.1.1, a.2)) e, congrArg (fun a => att a.1.1.2.2) e⟩)
    (fun q => by rw [o.stmt]; exact (ok.point _ _ q.2).dv) (fun q d => by rw [o.stmt]; exact (ok.proof _ _ d q.2).dv)
    (fun q d => by rw [o.stmt]; exact hs _ _ d q.2) H' Q hH
  rw [lz2_pat _ _ _ _ (fun q => (o.s q.1).1) (fun q => o.s q.1) _ _ _ [] [] (by simp)
    (halt_always _ _ _ (fun q' q c => ⟨(not_not.mp c).1, fun _ => (not_not.mp c).2⟩) _ []),
    ← hν _ _ _ _ _ Q hH] at d
  have p := (le_abs_self _).trans (dv_w d (some (some b)))
  rw [w_map, w_map] at p
  rw [← hν _ _ _ _ _ n hn, w_map, w_map]
  have a : (ν.Pr fun F => H'.eval g.h (fun q => F (o.s q.1)) = some (some b))
      ≤ ν.Pr fun F => (A ω).eval g.h (fun q => F (s' q)) = b := Pr_le _ fun F e => by
    rcases halt_eval (fun q' q => o.Differ R q'.1 q.1) (fun _ r => r) g.h (fun q => F (o.s q.1)) (o.H ω) []
      with c | c
    · rcases (o.seen ω).eval g.h (a := fun q => F (o.s q.1)) (a' := fun q => F (s' q))
        (fun _ _ m => congrArg F m) with c' | c' <;> simpa [H', c, c'] using e
    · simp [H', c.1] at e
  refine (Pr_le_or _ (fun F e => ?_) (Pr_le_or _ (fun _ => id) ((sub_le_iff_le_add.mp p).trans (add_le_add le_rfl a))
    le_rfl) le_rfl).trans (le_of_eq (by rw [add_comm √_, add_assoc, add_assoc, add_assoc]))
  rcases halt_eval (fun q' q => o.Differ R q'.1 q.1) (fun _ r => r) g.h (fun q => att (g.inp q.1)
    (F.1 (g.alike R q.1, g.idx q.1)) (F.2 (g.equal R q.1, g.idx q.1))) (o.H ω) [] with c | ⟨-, q, m, q', m', c⟩
  · rcases (o.cut ω).eval g.h (a' := fun q => att (g.inp q) (F.1 (g.alike R q, g.idx q)) (F.2 (g.equal R q, g.idx q)))
      (a := fun q => att (g.inp q.1) (F.1 (g.alike R q.1, g.idx q.1)) (F.2 (g.equal R q.1, g.idx q.1)))
      (fun _ _ m => by rw [m]) with c' | c'
    · exact .inl (.inr c')
    · exact .inl (.inl (by rw [c, c', e]))
  · exact .inr ⟨q, m, q', by simpa using m', c⟩
end NodeHiding
