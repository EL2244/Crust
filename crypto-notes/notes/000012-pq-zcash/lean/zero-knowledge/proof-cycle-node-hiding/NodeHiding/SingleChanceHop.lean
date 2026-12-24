import NodeHiding.SingleChanceDraws
import NodeHiding.SecretTables
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv

theorem reindex1 {P V Rq Rc I I' D : Type} [Finite I] [Finite I'] [Finite D] [Nonempty D] (key : Rq → I) (key' : Rq → I')
    (att : Rq → D → Rc) (h : P → V) (A : Adv P V Rq Rc Bool) (bad : Rq → Rq → Prop)
    (hb : ∀ q' q, ¬ bad q' q → (key q' = key q ↔ key' q' = key' q)) (b : Bool) :
    ((unif (I' → D)).Pr fun F => (A.eval h fun q => att q (F (key' q))) = b ∧
      ¬ ∃ q ∈ A.asked h fun q => att q (F (key' q)), ∃ q' ∈ A.asked h fun q => att q (F (key' q)), bad q' q)
    ≤ (unif (I → D)).Pr fun F => (A.eval h fun q => att q (F (key q))) = b := by
  have e : ((unif (I → D)).map fun F => (halt bad att A []).eval h fun q => F (key q))
      = (unif (I' → D)).map fun F => (halt bad att A []).eval h fun q => F (key' q) := ext_E fun f => by
    have a := lazy key (fun _ => ()) (fun _ _ _ => rfl) (fun _ (d : D) => d) (fun _ : Unit => h) ()
      (fun _ _ => (unif D).map fun d => (d, ())) (fun _ => rfl) f (halt bad att A []) []
    have b := lazy key' (fun _ => ()) (fun _ _ _ => rfl) (fun _ (d : D) => d) (fun _ : Unit => h) ()
      (fun _ _ => (unif D).map fun d => (d, ())) (fun _ => rfl) f (halt bad att A []) []
    simp only [look, Option.getD_none, play] at a b
    rw [E_map, E_map, a, b, pattern key key' _ _ _ _ () [] (halt_always bad att _ hb A [])]
  have := congrArg (fun l => l.w (some b)) e
  simp only [w_map] at this
  refine (Pr_le _ fun F c => ?_).trans (this.ge.trans (Pr_le _ fun F c => ?_))
  · rcases halt_eval bad att h (fun q => F (key' q)) A [] with e | ⟨-, q, m, q', m', e⟩
    · rw [e, c.1]
    · exact (c.2 ⟨q, m, q', by simpa using m', e⟩).elim
  · rcases halt_eval bad att h (fun q => F (key q)) A [] with e | e
    · simpa [e] using c
    · simp [e.1] at c

theorem adv_low {α : Type} (μ : Law α) (x : α → Bool) (bad : α → Prop) {p q : Law Bool}
    (hp : ∀ b, (μ.Pr fun a => x a = b ∧ ¬ bad a) ≤ p.w b) (hq : ∀ b, (μ.Pr fun a => x a = b ∧ ¬ bad a) ≤ q.w b) :
    adv p q ≤ μ.Pr bad := by
  have t : ∀ p : Law Bool, p.w true + p.w false = 1 := fun p => by simpa using (E_fin p fun _ => 1).symm
  have u := Pr_le_or μ (p := fun a => ¬ bad a) (q := fun a => x a = true ∧ ¬ bad a) (r := fun a => x a = false ∧ ¬ bad a)
    (fun a n => by cases x a <;> simp [n]) le_rfl le_rfl
  rw [Pr_not] at u
  unfold adv; rw [abs_le]
  constructor <;> linarith [t p, t q, hp true, hp false, hq true, hq false]

namespace Side
variable {Ω P V Rq Rc Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) {pub : X → Y} (g : Side Ω P V Rq Rc Nm Str Os X cap)
  (att : X → D₁ → D₂ → Rc) [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg]
  [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
  [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]

theorem seed_hop1 (hs : R.Secret pub) : adv (g.real R att) (g.fresh' R pub att) ≤ g.prfs R att + g.col1 R pub att := by
  refine (adv_tr _ _ _).trans (add_le_add (g.prf_hop R att) ?_)
  have e1 : (unif _).bind (g.on R att) = g.μ.bind fun ω => (unif (_ → Tab Sd Os Tb D₁ D₂ cap)).map fun Φ =>
      (g.A ω).eval g.h fun q => g.ans R att (Φ (g.name q, g.given R q, R.dg (g.inp q))) q :=
    ext_E fun f => by simp only [on, E_bind, E_map]; exact E_comm _ _ _
  rw [e1]
  refine (adv_bind' _ _ _).trans (E_mono _ fun ω => adv_low _
    (fun F => (g.A ω).eval g.h fun q => g.ans R att (F (g.alike' R pub q)) q) _ (fun b => ?_) fun b => ?_) <;> rw [w_map]
  · refine (Pr_le _ fun F c => ⟨c.1, fun ⟨q, m, e⟩ => c.2 ⟨q, m, .inl e⟩⟩).trans
      (reindex1 _ (g.alike' R pub) (fun q t => g.ans R att t q) g.h (g.A ω) (fun q' q => g.name q' = g.name q ∧
        pub (g.inp q') ≠ pub (g.inp q) ∧ R.dg (g.inp q') = R.dg (g.inp q)) (fun q' q n => ?_) b)
    simp only [alike', Prod.mk.injEq]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by tauto⟩, fun ⟨a, b, c⟩ => ⟨a, b, hs.dg _ _ c⟩⟩
  · let ι := fun (F : Nm × (Str × Str) × Y → Fin cap → Sd × D₁) (j : ((Nm × (Str × Str) × X) × Os) × Fin cap) =>
      let a := (j.1.1.1, j.1.1.2.1, pub j.1.1.2.2)
      if Function.Injective fun i => (F a i).1
      then Sum.inl (a, j.1.2, (F a j.2).1, R.tb j.1.1.2.2 (F a j.2).2) else Sum.inr j
    have hι : ∀ F, Function.Injective (ι F) := fun F ⟨⟨⟨n, s, x⟩, o⟩, i⟩ ⟨⟨⟨n', s', x'⟩, o'⟩, i'⟩ e => by
      simp only [ι] at e
      split_ifs at e with c c' c'
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, rfl, p⟩, rfl, e, e'⟩ := e
        rw [← p] at e e'
        obtain rfl := c e
        rw [hs.tb _ _ _ p e']
      · simpa using e
    unfold Pr
    rw [tab_two, E_unif_prod, ← tab_snd (A := Sd) (J := Fin cap)]
    refine E_mono _ fun F => ?_
    rw [← E_inj (hι F), ← E_inj (Sum.inl_injective (β := ((Nm × (Str × Str) × X) × Os) × Fin cap))
        (I := (Nm × (Str × Str) × Y) × Os × Sd × Tb)]
    refine Pr_le _ fun G c => Eq.trans (eval_congr (g.A ω) (fun _ _ => rfl) fun q m => ?_).1 c.1
    have k : Function.Injective fun i => (F (g.name q, g.given R q, pub (g.inp q)) i).1 :=
      by_contra fun k => c.2 ⟨q, m, .inr k⟩
    simp only [ι, equal, alike, if_pos k]; rfl
end Side
end NodeHiding
