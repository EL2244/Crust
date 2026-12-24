import MaskedHiding.TrueCoinLifting
import MaskedHiding.LongCoinTopInstance
/-! Inverse queries in full with long coins; early and late tests; hangs. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
section
variable {B Rq' NS NF Wd' Dg Tag Rd Un : Type} [Fintype B] [Finite NS] [Finite NF] [Finite Wd']
  [Nonempty Wd'] [Finite Dg] [Finite Tag] [Finite Rd] [Nonempty Rd] [Finite Un] [Nonempty Un]
  {X P0 Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
  [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Finite (A x)]
  [∀ x, Finite (Z x)] (R : ∀ x, W x → Prop)
  (I : (P0 → Rd × Un) → ∀ x, Iop (W x) (Ω x) (Msg x) (Rd × Un) Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Rd × Un) → ∀ x, Hsh (Msg x) (Rd × Un) Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite (Σ x, {w // R x w})]
  [LinearOrder (Pts ((Wd' × Wd' × Dg × Tag) ⊕ P0) St Wd Sn Nn)] {m : X → ℝ} {e δ : ℝ} {d T C T' C' N : ℕ}

theorem sim_formats_long_whole {cut} (hc : ∀ H0, Cut (under R I H0) cut) (hH : ∀ H0 x, (under R I H0 x).Hyp (m x))
    (e0 : 0 ≤ e) (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ)
    (hM : ∀ H0 x, Mass (under R I H0 x) (K H0 x) (I H0 x).s δ) (ps : Rd × Un → Prop)
    (hps : ∀ H0 x, (I H0 x).ps = ps) (hd : 0 < d) (Ws : Wd → Prop)
    (hW : ∀ H0 x T d ms o, ms.length = (I H0 x).s + 1 → Ws ((K H0 x).ab T d ms o)) (𝒜 ψ name o inp dg) :
    let g : IRom B _ _ (Pts P0 St Wd Sn Nn) Rd Un Rq' Rc NS NF Wd' (Σ x, {w // R x w}) Dg Tag :=
      ⟨𝒜, ψ, fun H => ext (whole H), name, o, inp, dg, attH R I K cut⟩
    let up : ℝ := Nat.card (NS ⊕ NF) * (Nat.card Wd' : ℝ)⁻¹
    let P : ℝ := up + (N * (Nat.card Tag * (Nat.card Un : ℝ)⁻¹)
      + Nat.card (((NS ⊕ NF) × Wd' × Dg) × Tag) * ((Nat.card Rd : ℝ)⁻¹ * (Nat.card Un : ℝ)⁻¹))
    let ξ : ℝ := Nat.card {x : St × Wd × Sn // Ws x.2.1} * (Nat.card Nn * (Nat.card (Rd × Un) : ℝ)⁻¹)
    let μ : ℝ := (Nat.card {y // ps y} : ℝ)⁻¹
    let ζ : ℝ := Nat.card (Pts ((Wd' × Wd' × Dg × Tag) ⊕ P0) St Wd Sn Nn) * (Nat.card (Rd × Un) : ℝ)⁻¹
    ‖ψ‖ = 1 → 𝒜.Total d T' C' N → 𝒜.Early T C 0 0 →
    |g.real - (unif _).E fun H => 𝒜.win (fun t => rdI H t.1) (replay g.seeded.tri inp
        (simH R (fun H => I fun p => H (.inr p)) (fun H => K fun p => H (.inr p)) H)) (fun _ => none, []) ψ|
      ≤ 2 * √(d * (T' * P)) + (C' * P + N * up) + g.seeded.col + (√(2 * (N * e))
        + 2 * (√(N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C)) + N * ((C + N) * δ))
        + (2 * √(d * (T' * (N * μ))) + C' * (N * μ) + N * (ζ + 2 * N * Nat.card Nn * μ))) := by
  intro g up P ξ μ ζ h1 b e
  have hL : g.Local := by
    rintro H (p | v)
    · refine ⟨p.getLeft?.bind Sum.getLeft?, Classical.arbitrary _, fun G n => ?_⟩
      rcases p with (x | p) | t
      · exact ⟨x, fun c => n (congrArg Sum.inl c), Or.inl rfl⟩
      · exact (n rfl).elim
      · exact (n rfl).elim
    · refine ⟨((first fun p => whole H p = v).bind Sum.getLeft?).bind Sum.getLeft?, v, fun G n => ?_⟩
      obtain ⟨x, hx⟩ := first_change (fun p => whole H p = v) (fun p => whole (G, H.2) p = v)
        fun c => n (congrArg Sum.inr c)
      rcases x with (x | p) | t
      · rcases hx with ⟨f, a, c⟩ | ⟨a, c⟩
        · exact ⟨x, fun z => c (z.trans a), Or.inl (by rw [f]; rfl)⟩
        · exact ⟨x, fun z => c (z.symm.trans a), Or.inr a⟩
      · exact (hx.elim (fun c => c.2.2 c.2.1) fun c => c.2 c.1).elim
      · exact (hx.elim (fun c => c.2.2 c.2.1) fun c => c.2 c.1).elim
  have a := g.mask_hop hL h1 b le_rfl
  rw [abs_sub_comm] at a
  refine (abs_sub_le _ g.seeded.fresh _).trans (add_le_add ((abs_sub_le _ _ _).trans
    (add_le_add a g.seeded.col_hop)) ?_)
  have x := QAdv.rep_bud g.seeded.tri inp T C 𝒜 []
  have := sim_formats_long_sharp R (fun H : (Wd' × Wd' × Dg × Tag) ⊕ P0 → _ => I fun p => H (.inr p))
    (fun H => K fun p => H (.inr p)) (fun _ => hH _) e0 hn h0 (fun _ => hM _) ps (fun _ => hps _) hd _
    (x.1 _ _ _ _ _ le_rfl b) (x.2 _ _ e) h1 Ws fun _ => hW _
  have k := fun H : Pts ((Wd' × Wd' × Dg × Tag) ⊕ P0) St Wd Sn Nn → Rd × Un =>
    seed_real (I := under R (fun H => I fun p => H (.inr p)) fun p => H (.inl p))
      (fun H => K fun p => H (.inr p)) (hc _) H
  simp only [← QAdv.rep_win, ← k] at this
  let w : (Wd' × Wd' × Dg × Tag → Rd × Un) × (Pts P0 St Wd Sn Nn → Rd × Un) ≃
      (Pts ((Wd' × Wd' × Dg × Tag) ⊕ P0) St Wd Sn Nn → Rd × Un) :=
    { toFun := whole
      invFun := fun H => (fun x => H (.inl (.inl x)), Sum.elim (fun p => H (.inl (.inr p))) fun t => H (.inr t))
      left_inv := fun H => by ext x : 2; rfl; cases x <;> rfl
      right_inv := fun H => by funext x; rcases x with (x | p) | t <;> rfl }
  rw [← E_unif_equiv w] at this
  refine le_trans (le_of_eq ?_) this
  congr 2
  exact E_congr _ fun a => QAdv.rep_win _ _ (fun _ : Unit => ext (whole a)) _ 𝒜 () [] ψ

end

/-- Early tests.  If the run without tests does not hang (it makes all k steps), the early run equals it
when all its prefixes pass, and else stops at a failed test. -/
theorem early_late {τ An : Type} (F : τ → List An → τ × Option An) (ok : List An → Prop) :
    ∀ k t as, let r := loop F (fun _ => True) k t as
      r.2.1.length = as.length + k → (∃ l, r.2.1 = l ++ as) ∧
      ((∀ l, l <:+ r.2.1 → as.length < l.length → ok l) → loop F ok k t as = r) ∧
      (¬ (∀ l, l <:+ r.2.1 → as.length < l.length → ok l) → (loop F ok k t as).2.2 ≠ none)
  | 0, t, as => fun _ => ⟨⟨[], rfl⟩, fun _ => rfl,
    fun c => absurd (fun l a b => absurd a.length_le (by simpa [loop] using b)) c⟩
  | k + 1, t, as => by
    simp only [loop, if_true]
    rcases (F t as).2 with _ | a
    · simp
    simp only [Option.elim_some]
    intro h
    obtain ⟨⟨l0, e⟩, ih⟩ := early_late F ok k (F t as).1 (a :: as) (by simp; omega)
    refine ⟨⟨l0 ++ [a], by simp [e]⟩, ?_⟩
    have sf : a :: as <:+ (loop F (fun _ => True) k (F t as).1 (a :: as)).2.1 := ⟨l0, e.symm⟩
    by_cases c2 : ok (a :: as)
    · rw [if_pos c2]
      refine ⟨fun c1 => ih.1 fun l x y => c1 l x (by simp at y; omega), fun c1 => ih.2 fun c => c1 fun l x y => ?_⟩
      by_cases z : l.length = as.length + 1
      · rwa [(List.suffix_of_suffix_length_le x sf (by simp [z])).eq_of_length (by simp [z])]
      · exact c l x (by simp; omega)
    · rw [if_neg c2]
      exact ⟨fun c1 => absurd (c1 _ sf (by simp)) c2, fun _ => by simp⟩

end MaskedHiding.HidingStatements
