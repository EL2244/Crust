import NodeHiding.SecretInnerSteps
import NodeHiding.SeededHops
import NodeHiding.HostCut
import NodeHiding.IdealRows
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv
namespace Side
variable {Ω P V Rq Rq' Rc Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ St In Pt Ob I J : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (pub : X → Y) (g : Side Ω P V Rq Rc Nm Str Os X cap)

variable [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Os] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
variable (T : Two St In D₁ D₂ Pt Rc Ob) {L₁ L₂} {δ₁ δ₂ : ℝ} (ok : T.Ok L₁ L₂ δ₁ δ₂) (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
  (slot : St → Prop) (hs : ∀ st i d, T.Valid st i → ¬ slot st → L₁ st = ret (T.pt st i d)) (dec : X → St × In)
  (hp : ∀ x x', pub x = pub x' → T.pt (dec x).1 (dec x).2 = T.pt (dec x').1 (dec x').2)
  (st : Rq → St) (hv : ∀ q, (dec (g.inp q)).1 = st q ∧ T.Valid (dec (g.inp q)).1 (dec (g.inp q)).2)
include ok h₁ h₂ hs hp hv
theorem tabB {Out : Type} (A : Adv P V Rq Rc Out) (n : ℕ) (hn : A.Reqs n) :
    DV ((unif ((_ × Fin cap → D₁) × (_ × Fin cap → D₂))).map fun F => A.eval g.h fun q =>
      T.att (dec (g.inp q)).1 (dec (g.inp q)).2 (F.1 (g.alike' R pub q, g.idx q)) (F.2 (g.equal R q, g.idx q)))
    (lz2 g.h (fun q => (g.equal R q, g.idx q)) (orc (fun q => slot (st q)) (fun q => (g.alike' R pub q, g.idx q))
      (fun q => L₁ (st q)) fun q => L₂ (st q)) A []) (n * (δ₁ + δ₂)) :=
  tab_dv g.h _ _ _ (fun q => T.att (dec (g.inp q)).1 (dec (g.inp q)).2) _ _
    (fun q => T.pt (dec (g.inp q)).1 (dec (g.inp q)).2) h₁ h₂ (fun q q' e => hp _ _ (congrArg (·.1.2.2) e))
    (fun q q' e => ⟨congrArg (fun a => ((a.1.1.1, a.1.1.2.1, pub a.1.1.2.2), a.2)) e,
      congrArg (fun a => T.att (dec a.1.1.2.2).1 (dec a.1.1.2.2).2) e⟩)
    (fun q => (hv q).1 ▸ (ok.point _ _ (hv q).2).dv) (fun q d => (hv q).1 ▸ (ok.proof _ _ d (hv q).2).dv)
    (fun q d => (hv q).1 ▸ hs _ _ d (hv q).2) A n hn

omit hv in
theorem opsB [Finite I] [Finite J] (hs' : ∀ st, ¬ slot st → ∃ p, L₁ st = ret p) (σ : I → St) (s : Rq → I × J)
    (hv : ∀ q, (dec (g.inp q)).1 = σ (s q).1 ∧ T.Valid (dec (g.inp q)).1 (dec (g.inp q)).2)
    (A : Ω → Adv P V Rq' Rc Bool) (s' : Rq' → I × J) (H : Ω → Adv P V Rq Rc (Option Bool))
    (cut : ∀ ω, Runs Eq False (H ω) (g.A ω)) (seen : ∀ ω, Runs (fun q q' => s q = s' q') True (H ω) (A ω))
    (bad : Rq → Rq → Prop) (hb : ∀ q' q, ¬ bad q' q → ((g.equal R q', g.idx q') = (g.equal R q, g.idx q) ↔ s q' = s q) ∧
      ((g.alike' R pub q', g.idx q') = (g.alike' R pub q, g.idx q) ↔ (s q').1 = (s q).1)) {Q : ℕ}
    (hQ : ∀ ω, (g.A ω).Reqs Q) (hA : ∀ ω, ∃ n, (A ω).Reqs n) :
    let att := fun x => T.att (dec x).1 (dec x).2
    adv (g.fresh' R pub att) (g.μ.bind fun ω => lz2 g.h s' (orc (fun q => slot (σ (s' q).1)) (fun q => (s' q).1)
      (fun q => L₁ (σ (s' q).1)) fun q => L₂ (σ (s' q).1)) (A ω) [])
      ≤ √(Q * (δ₁ + δ₂) / 2) + (g.chance' R pub att fun ω a => (H ω).eval g.h a = none)
        + g.chance' R pub att fun ω a => ∃ q ∈ (H ω).asked g.h a, ∃ q' ∈ (H ω).asked g.h a, bad q' q := by
  intro att
  obtain ⟨ν, hν⟩ := ideal_tab (P := P) (V := V) (J := J) (fun i => slot (σ i)) (fun i => L₁ (σ i))
    (fun i => L₂ (σ i)) fun i => hs' _
  unfold chance'
  rw [← g.μ.E_const √_, ← E_add, ← E_add]
  refine (adv_bind' _ _ _).trans (E_mono _ fun ω => adv_of fun b => ?_)
  obtain ⟨n, hn⟩ := hA ω
  let H' := halt bad (fun _ r => r) (H ω) []
  have hH := halt_reqs bad (fun _ r => r) (H ω) [] Q ((cut ω).reqs Q (hQ ω))
  have d := tabB R pub g T ok h₁ h₂ slot hs dec hp _ hv H' Q hH
  rw [lz2_pat _ _ _ _ (fun q => (s q).1) s _ _ _ [] [] (by simp)
    (halt_always _ _ _ (fun q' q c => ⟨(hb _ _ c).1, fun _ => (hb _ _ c).2⟩) _ []), ← hν _ _ _ _ _ Q hH] at d
  have p := (le_abs_self _).trans (dv_w d (some (some b)))
  rw [w_map, w_map] at p
  rw [← hν _ _ _ _ _ n hn, w_map, w_map]
  have a : (ν.Pr fun F => H'.eval g.h (fun q => F (s q)) = some (some b))
      ≤ ν.Pr fun F => (A ω).eval g.h (fun q => F (s' q)) = b := Pr_le _ fun F e => by
    rcases halt_eval bad (fun _ r => r) g.h (fun q => F (s q)) (H ω) [] with c | c
    · rcases (seen ω).eval g.h (a := fun q => F (s q)) (a' := fun q => F (s' q))
        (fun _ _ m => congrArg F m) with c' | c' <;> simpa [H', c, c'] using e
    · simp [H', c.1] at e
  refine (Pr_le_or _ (fun F e => ?_) (Pr_le_or _ (fun _ => id) ((sub_le_iff_le_add.mp p).trans (add_le_add le_rfl a))
    le_rfl) le_rfl).trans (le_of_eq (by rw [add_comm √_, add_assoc, add_assoc, add_assoc]))
  rcases halt_eval bad (fun _ r => r) g.h (fun q => att (g.inp q)
    (F.1 (g.alike' R pub q, g.idx q)) (F.2 (g.equal R q, g.idx q))) (H ω) [] with c | ⟨-, q, m, q', m', c⟩
  · rcases (cut ω).eval g.h (a' := fun q => att (g.inp q) (F.1 (g.alike' R pub q, g.idx q)) (F.2 (g.equal R q, g.idx q)))
      (a := fun q => att (g.inp q) (F.1 (g.alike' R pub q, g.idx q)) (F.2 (g.equal R q, g.idx q)))
      (fun _ _ m => by rw [m]) with c' | c'
    · exact .inl (.inr c')
    · exact .inl (.inl (by rw [c, c', e]))
  · exact .inr ⟨q, m, q', by simpa using m', c⟩
end Side

theorem Made.unique {Tm Sl Ob : Type} {kids : Tm → Sl → Ob ⊕ Tm} {out t bs} (m : Made kids out t bs) :
    ∀ {t' bs'}, kids t = kids t' → Made kids out t' bs' → bs = bs' := by
  induction m with
  | mk t bs cs a _ c ih =>
    rintro t' bs' k ⟨_, _, cs', a', b', c'⟩
    funext l
    cases h : kids t l with
    | inl x => rw [a l x h, a' l x (k ▸ h)]
    | inr u => rw [c l u h, c' l u (k ▸ h), ih l u h rfl (b' l u (k ▸ h))]
end NodeHiding
