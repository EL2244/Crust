import MaskedHiding.ReadQuery
import MaskedHiding.InverseQueryLongCoins
/-! Attacks that win the seeded games, and cases in which the terms on the right of the bounds vanish. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {Wd Val : Type} [Finite Wd] [Nonempty Wd]

/-- Lemma 12: one quantum query finds the marked point of `exampleHidden` with chance 1 / |points|.  Lemma 13: a quantum query, a sample of
mass 1 and a call tell the worlds apart with advantage 1/2. -/
theorem single_query_attacks {Pt : Type} [Finite Pt] (p : Pt) :
    (let A : QAdv Bool Pt Bool Empty Unit Bool := .read false p .done
     let run := fun h : Pt → Bool => A.pr (fun _ : Unit => h) (fun _ _ => ()) (fun s _ => s) (fun s _ _ => s) () (EuclideanSpace.single false 1)
     A.Total 1 1 0 0 ∧ run (fun _ => false) = 0 ∧ ((@unif Pt _ ⟨p⟩).E fun z => run fun x => decide (z = x)) = (Nat.card Pt : ℝ)⁻¹) ∧
    let A : QAdv Bool Unit Bool Unit Unit Bool := .read false () fun y => .req () fun _ => .call () fun y' => .done (y == y')
    let w := world (fun _ => ret ()) (fun _ _ => some ()) (fun o _ => if o then 1 else 0) A (EuclideanSpace.single false 1)
    A.Samp 1 0 1 ∧ w false = 1 ∧ w true = 1 / 2 := by
  have : Nonempty Pt := ⟨p⟩
  refine ⟨⟨QAdv.total_read (d := 0) (T := 0) _ _ fun _ => trivial, by simp [QAdv.pr, QAdv.val_read, QAdv.val], ?_⟩,
    by simp [QAdv.Samp, QAdv.read, swapQry], by simp [world, QAdv.val_read, QAdv.val, resamp], ?_⟩
  · refine (E_congr _ fun z => ?_).trans (Pr_eq p)
    by_cases e : z = p <;> simp [QAdv.pr, QAdv.val_read, QAdv.val, e]
  · simp only [world, QAdv.val_read, QAdv.val, resamp, E_bind, E_ret, E_map]
    rw [← E_const (unif (Unit → Bool)) (1 / 2)]
    refine E_congr _ fun h => ?_
    rw [E_unif]
    cases e : h () <;> simp [e]

/-- The record is the draw and Sim draws it uniformly, so on true randomness nothing tells them apart.  After one request, one late
quantum query at a guessed seed k does, with advantage about 1 / |words|. -/
theorem guessed_seed_leaks [Fintype Val] [Nonempty Val] (b : Val) (k o : Wd) :
    let g : QRom Val Empty Val Unit Val Unit Empty Wd Unit Unit Unit :=
      ⟨.req () fun r => .read b (.inl (k, o, (), ())) fun y => .done (decide (y = r)), EuclideanSpace.single b 1,
        fun _ => .inl (), fun _ => o, id, fun _ _ => (), fun _ _ d => d ()⟩
    let Sim := fun (_ : Empty → Val) (_ _ : Unit) => (unif Val).map fun r => (r, ())
    (∀ d T C T' C' N, TrueCoinQ Val g.att () (fun H _ => H) Sim d T C T' C' N 0) ∧
    ‖g.ψ‖ = 1 ∧ g.A.Total 1 1 0 1 ∧ g.A.Early 0 0 0 0 ∧
      g.real - g.ideal () (fun H _ => H) Sim = (Nat.card Wd : ℝ)⁻¹ * (1 - (Nat.card Val : ℝ)⁻¹) := by
  intro g Sim
  refine ⟨fun _ _ _ _ _ _ A ψ _ _ _ => ?_, by simp [g], ⟨0, by simp, fun _ => QAdv.total_read (d := 0) (T := 0) _ _ fun _ => trivial⟩,
    ⟨le_rfl, le_rfl, fun _ _ => trivial⟩, ?_⟩
  · have : (fun (_ i : Unit) => (unif (Unit → Val)).map fun d => (d (), ())) = fun _ _ => (unif Val).map fun r => (r, ()) :=
      funext₂ fun _ _ => ext_E fun f => by simpa only [E_map] using E_at () fun y => f (y, ())
    simp [g, Sim, this]
  have i : g.ideal () (fun H _ => H) Sim = (Nat.card Val : ℝ)⁻¹ := by
    simp only [g, Sim, QRom.ideal, QAdv.win, QAdv.val, QAdv.val_read, replay, look, Option.elim_none, E_map, Sum.elim_inl]
    refine (E_congr _ fun H => Eq.trans (E_congr _ fun y => ?_) (Pr_eq (H.1 (k, o, (), ())))).trans (E_const _ _)
    simp [eq_comm]
  have r : ∀ κ : Unit ⊕ Empty → Wd, ((unif ((Wd × Wd × Unit × Unit → Val) × (Empty → Val))).E fun H =>
      if H.1 (k, o, (), ()) = H.1 (κ (.inl ()), o, (), ()) then (1 : ℝ) else 0)
      = (Nat.card Val : ℝ)⁻¹ + (1 - (Nat.card Val : ℝ)⁻¹) * if κ (.inl ()) = k then 1 else 0 := fun κ => by
    split_ifs with e
    · simp [e]
    · rw [E_unif_prod, E_updS (k, o, (), ()), E_comm]
      simp only [E_const, Function.update_self, mul_zero, add_zero]
      refine (E_congr _ fun H => Eq.trans (E_congr _ fun y => ?_) (Pr_eq (H (κ (.inl ()), o, (), ())))).trans (E_const _ _)
      rw [@Function.update_of_ne _ _ (_) _ _ (by simpa using e)]
  have : g.real = (Nat.card Val : ℝ)⁻¹ + (1 - (Nat.card Val : ℝ)⁻¹) * (Nat.card Wd : ℝ)⁻¹ := by
    refine (E_congr _ fun κ => Eq.trans (E_congr _ fun H => ?_) (r κ)).trans ?_
    · simp [g, QAdv.win, QAdv.val, QAdv.val_read, QRom.words]
      exact @if_congr _ _ _ (_) (_) _ _ _ _ decide_eq_true_iff rfl rfl
    · rw [E_add, E_const, E_mul, ← Pr_eq k, ← Pr_coord (Sum.inl () : Unit ⊕ Empty), Pr]
  rw [this, i]; ring

/-- If provers read whole values, one inverse query at a draw finds a preimage in Real.  On true randomness it does so with chance at
most |points| / |values|. -/
theorem whole_state_leaks {P0 St W Sn Nn : Type} [Finite Val] [Nonempty Val] [Finite P0] [Finite St] [Finite W] [Finite Sn] [Finite Nn]
    [LinearOrder (Pts ((Wd × Wd × Unit × Unit) ⊕ P0) St W Sn Nn)] [Fintype ((Val × Unit) ⊕ Option (Pts ((Wd × Wd × Unit × Unit) ⊕ P0) St W Sn Nn))] (o : Wd) :
    let g : IRom _ _ _ (Pts P0 St W Sn Nn) Val Unit Unit Val Unit Empty Wd Unit Unit Unit :=
      ⟨.req () fun r => .read (.inr none) (.inr (r, ())) fun y => .done (decide (y ≠ .inr none)), EuclideanSpace.single (.inr none) 1,
        fun H => ext (whole H), fun _ => .inl (), fun _ => o, id, fun _ _ => (), fun _ _ d => d.1 ()⟩
    ‖g.ψ‖ = 1 ∧ g.A.Total 1 1 0 1 ∧ g.A.Early 0 0 0 0 ∧ g.real = 1 ∧
      g.seeded.fresh ≤ Nat.card (Pts ((Wd × Wd × Unit × Unit) ⊕ P0) St W Sn Nn) * (Nat.card Val : ℝ)⁻¹ := by
  intro g
  refine ⟨by simp [g], ⟨0, by simp, fun _ => QAdv.total_read (d := 0) (T := 0) _ _ fun _ => trivial⟩, ⟨le_rfl, le_rfl, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine (E_congr _ fun κ => (E_congr _ fun H => ?_).trans (E_const _ 1)).trans (E_const _ 1)
    have : (first fun p => whole H p = ((H.1 (κ (.inl ()), o, (), ())).1, ())) ≠ none := fun e => by
      have := Finite.to_wellFoundedLT (α := Pts ((Wd × Wd × Unit × Unit) ⊕ P0) St W Sn Nn)
      obtain ⟨m, a, b⟩ := wellFounded_lt.has_min {p | whole H p = ((H.1 (κ (.inl ()), o, (), ())).1, ())} ⟨.inl (.inl (κ (.inl ()), o, (), ())), rfl⟩
      cases e.symm.trans (first_iff.mpr ⟨a, fun ν l m => b ν m l⟩)
    simpa [g, QAdv.win, QAdv.val, QAdv.val_read, IRom.words, ext] using this
  · have := Fintype.ofFinite (Pts ((Wd × Wd × Unit × Unit) ⊕ P0) St W Sn Nn)
    simp only [g, IRom.seeded, QSeeded.fresh, QAdv.win, QAdv.val, QAdv.val_read, replay, look, Option.elim_none, E_map]
    refine E_le _ fun H => ?_
    rw [E_unif_prod, Nat.card_eq_fintype_card]
    refine le_trans (le_of_eq ?_) ((Pr_mono (unif Val) (p := fun r => (first fun p => whole H p = (r, ())) ≠ none) fun r _ h => ?_).trans
      (Pr_mem (unif Val) univ (fun p r => r = (whole H p).1) fun p => (Pr_eq _).le))
    · rw [Pr, ← E_at () (Y := Val)]; exact E_congr _ fun d => by simp [ext]
    · obtain ⟨p, e⟩ := Option.ne_none_iff_exists'.mp h
      exact ⟨p, mem_univ _, by rw [(first_iff.mp e).1]⟩

section
variable {B Ω Pt Rq Rc NS NF In Dg Tag D₁ Ws Sl : Type} [Fintype B] [Finite NS] [Finite NF] [Finite Dg] [Finite In] [Finite Tag]
  [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws] [Finite Sl] [Nonempty Sl]

/-- Theorem 11(b) in the game for quantum adversaries -/
theorem repeated_seed_quantum {Key : Type} (g : QSeeded B Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl)) (inp' : Rq → In)
    (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl) (θ : Rc → Key) (q₁ : Rq) (q₂ : Rc → Rq) {ν : ℝ} (h1 : ‖g.ψ‖ = 1) :
    let g' : QSeeded B Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl) := {g with inp := inp'}
    (g.A = .req q₁ fun r₁ => .req (q₂ r₁) fun r₂ => .done (decide (θ r₂ = θ r₁))) →
    (∀ r, g.tri q₁ = g.tri (q₂ r) ∧ g'.tri q₁ ≠ g'.tri (q₂ r)) → (∀ ω i k, ((unif _).Pr fun d => θ (g.att ω i d) = k) ≤ ν) →
    g.A.Total 0 0 0 2 ∧ 1 - ν - g'.prfs G st - g'.col ≤ g.real G st - g'.real G st := by
  intro g' hA ht hν
  refine ⟨hA ▸ ⟨1, by simp, fun _ => ⟨0, by simp, fun _ => trivial⟩⟩, ?_⟩
  have b := (abs_le.mp (g'.seed_hop G st)).2
  have a : g.real G st = 1 := by
    have := fun r => (ht r).1.symm
    simp only [QSeeded.tri, Prod.mk.injEq] at this
    simp [QSeeded.real, QSeeded.on, hA, QAdv.win, QAdv.val, this, h1]
  have c : g'.fresh ≤ ν := by
    refine E_le _ fun ω => ?_
    simp only [show g'.A = g.A from rfl, show g'.ψ = g.ψ from rfl, hA, QAdv.win, QAdv.val, replay, look, E_map, Option.elim_none, if_neg (ht _).2, h1]
    refine E_le _ fun d => le_trans (le_of_eq (E_congr _ fun d' => ?_)) (hν ω (inp' (q₂ (g.att ω (inp' q₁) d))) (θ (g.att ω (inp' q₁) d)))
    simp [g']
  linarith

/-- col is 0 for an injective digest, and the added chance of Theorem 14(b) is 0 for at most k names -/
theorem collision_terms_zero [Finite Pt] [Finite Val] [Nonempty Val] :
    (∀ g : QSeeded B Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl), (∀ ω, Function.Injective (g.dg ω)) → g.col = 0) ∧
    ∀ g : QRom B Pt Val Rq Rc NS NF Wd In Dg Tag, ((∀ H, Function.Injective (g.dg H)) → g.col = 0) ∧
      ∀ k, Nat.card (NS ⊕ NF) ≤ k → g.chance (fun H q => (g.name q, g.o q, g.dg H (g.inp q))) (g.Many k) = 0 := by
  refine ⟨fun g h => ?_, fun g => ⟨fun h => ?_, fun k h => ?_⟩⟩
  · simp [QSeeded.col, (h _).eq_iff, QAdv.val_one]
  · simp [QRom.col, QRom.chance, (h _).eq_iff, QAdv.val_one]
  · have : ∀ H l, ¬ g.Many k H l := fun H l ⟨d, e⟩ => (e.trans_le ((Set.ncard_le_card _).trans h)).false
    simp [QRom.chance, this, QAdv.val_one]
end

/-- An expansion that returns the seed and ignores the digest.  Against one request its PRF advantage is 0.  Two requests with
different inputs get the same draw, and the advantage is nearly 1. -/
theorem prf_term_cases (o : Wd) :
    let g := fun A : QAdv Unit Empty Unit Bool (Wd × Unit) Bool => (⟨ret (), A, EuclideanSpace.single () 1, fun _ _ => (),
      fun _ => .inl (), fun _ => o, id, fun _ => id, fun _ _ d => d⟩ : QSeeded Unit Unit Empty Unit Bool (Wd × Unit) Unit Empty Wd Bool Bool (Wd × Unit))
    let G := fun (k _ : Wd) (_ : Bool) => (k, ())
    (∀ φ : Wd × Unit → Bool, (g (.req false fun r => .done (φ r))).prfs G id = 0) ∧
    1 - (Nat.card Wd : ℝ)⁻¹ ≤ (g (.req false fun r => .req true fun r' => .done (decide (r' = r)))).prfs G id := by
  intro g G
  refine ⟨fun φ => ?_, ?_⟩; swap
  · generalize hA : (QAdv.req false fun r => .req true fun r' => .done (decide (r' = r)) : QAdv Unit Empty Unit Bool (Wd × Unit) Bool) = A
    have a : (g A).real G id = 1 := by simp [← hA, g, G, QSeeded.real, QSeeded.on, QAdv.win, QAdv.val, Seeded.tab, Seeded.keyS]
    have b : (g A).col = 0 := by simp [QSeeded.col, g, QAdv.val_one]
    have c : (g A).fresh = (Nat.card Wd : ℝ)⁻¹ := by
      simp only [← hA, g, QSeeded.fresh, QAdv.win, QAdv.val, replay, look, QSeeded.tri, E_map, E_ret, Option.elim_none, id]
      refine (E_congr _ fun d => Eq.trans ?_ ((Pr_eq d).trans (by simp))).trans (E_const _ _)
      simp [Pr]
      exact E_congr _ fun a => by congr
    have := (le_abs_self _).trans ((g A).seed_hop G id)
    rwa [a, b, c, add_zero] at this
  simp only [g, G, QSeeded.prfs, prfQ, QSeeded.on, QAdv.win, QAdv.val, Seeded.tab, Seeded.keyS, E_ret, Sum.elim_inl, E_const, sub_self, id]
  let f := fun y : Wd × Unit => if φ y = true then (1 : ℝ) else 0
  have a := E_at () fun k : Wd => f (k, ())
  have b := (E_at () fun Φ : Wd × Bool → Wd × Unit => f (Φ (o, false))).trans ((E_at (o, false) f).trans ((E_unif_prod f).trans (E_congr _ fun k => E_const _ (f (k, ())))))
  simp [f, sub_eq_zero] at a b ⊢
  exact a.trans b.symm
end MaskedHiding.HidingStatements
