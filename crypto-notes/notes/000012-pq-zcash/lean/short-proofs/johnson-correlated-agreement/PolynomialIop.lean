import VerifierRelations
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {F Pos : Type} [Field F] [Fintype F] [CharP F 2] [Fintype Pos] {k0 : ℕ}
variable {C : Type} [AddCommGroup C] [Module F C]

/-- Running claims: (T + <G,B>) in C, and the weight Ag on W. -/
abbrev Cl (F Pos : Type) (k0 : ℕ) (C : Type) := C × (Cube k0 → Pos → F)

namespace Rel
variable (R : Rel F Pos k0) (L : ℕ) (one : C) (pad : ℕ → ℕ → Cl F Pos k0 C)
  (K : (Cube k0 → Pos → F) → C → Game)

def cst (one : C) (h : F) : Cl F Pos k0 C := (h • one, 0)
/-- sent value plus pad number n of phase ph. -/
def msg (one : C) (pad : ℕ → ℕ → Cl F Pos k0 C) (ph n : ℕ) (h : F) : Cl F Pos k0 C := cst one h + pad ph n

/-- The last PIOP step. c already contains the l2 term. -/
noncomputable def finalStep (r : Pt F R.Y) (v1 : F) (wt : Cube k0 → Pos → F) (c : Cl F Pos k0 C) : Game :=
  .round (Cube R.bt → F) (F × F) inferInstance ((2 ^ R.mm * L : ℕ) / Fintype.card F) fun s' σ =>
    K (R.Ars wt σ + c.2) (c.1 + (v1 * mle (phi (phi r)) s' + R.Trs s' σ) • one)

/-- Claim after the alpha round. al, be are the pads times l1; c already contains l1 m1 + l1^2 m2. -/
noncomputable def alphaClaim (μ α : F) (x : Pt F R.X) (c : Cl F Pos k0 C) (al be : Fin (R.Ln + 1) → Cl F Pos k0 C)
    (ah bh : Fin (R.Ln + 1) → F) : Cl F Pos k0 C :=
  c + cst one (∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) * (ah l * bh l))
    + ∑ l : Fin (R.Ln + 1), (α ^ R.pw l 0 • (cst one (ah l) + al l) + α ^ R.pw l 1 • (cst one (bh l) + be l))
    + cst one (α ^ R.pw 0 2 * mle (plo (plo x)) R.xx) + (0, R.Ag μ α x)

/-- The PIOP; zk = false drops the two zero-knowledge steps. -/
noncomputable def piop (zk : Bool) : Game :=
  rnd Unit ((((R.Ln + 1) * 2 ^ (R.nb + R.h) : ℕ) : ℝ) * L) fun _ ρ =>
  rnd (Fin (R.n + 1) → F) (((2 * (R.n + 1) : ℕ) : ℝ) * L) fun Rc zz =>
  eqr L (msg one pad 2) R.X (R.rpt ρ)
    (van R.node zz • ∑ k : Fin (R.n + 1), zz ^ (k : ℕ) • msg one pad 1 k (Rc k)) fun x c =>
  let rest := fun (c : Cl F Pos k0 C) (l1 : F) =>
    rnd ((Fin (R.Ln + 1) → F) × (Fin (R.Ln + 1) → F)) (((3 * R.Ln + 3 : ℕ) : ℝ) * L) fun m α =>
    plain L (msg one pad 5) R.Y
      (R.alphaClaim one (ρ ^ 2 ^ (R.nb + R.h)) α x c (fun l => l1 • pad 4 (2 * l)) (fun l => l1 • pad 4 (2 * l + 1)) m.1 m.2)
      fun r c =>
    if zk then rnd F (((1 : ℕ) : ℝ) * L) fun m3 l2 =>
      R.finalStep L one K r (mle r (R.Mvec zz α x)) (R.wt0 x r + l2 • R.mw x r)
        (c + (mle r (R.Mvec zz α x) * l2) • msg one pad 6 0 m3)
    else R.finalStep L one K r (mle r (R.Mvec zz α x)) (R.wt0 x r) c
  if zk then rnd (F × F) (((2 : ℕ) : ℝ) * L) fun m l1 =>
    rest (c + l1 • msg one pad 3 0 m.1 + l1 ^ 2 • msg one pad 3 1 m.2) l1
  else rest c 0

variable {Ω : Type} (Λ : Finset Ω) (Wf : Ω → Cube k0 → Pos → F) (evC : Ω → C →ₗ[F] F)

def ev (Wf : Ω → Cube k0 → Pos → F) (evC : Ω → C →ₗ[F] F) (ω : Ω) : Cl F Pos k0 C →ₗ[F] F :=
  (evC ω).coprod (ipL (Wf ω))

theorem finalStep_doomed (hR : R.Good) (hL : #Λ ≤ L) (h1 : ∀ ω, evC ω one = 1)
    (hW : ∀ ω ∈ Λ, ∀ r p, ∑ i, R.bits (Wf ω r p) i * R.β i = Wf ω r p)
    (hK : ∀ A c, (∀ ω ∈ Λ, ip (Wf ω) A ≠ evC ω c) → Doomed (K A c)) (r v1 wt c)
    (h : ∀ ω ∈ Λ, v1 * mle (phi (phi r)) (R.sv (Wf ω) wt) ≠ ev Wf evC ω c) :
    Doomed (R.finalStep L one K r v1 wt c) := by
  apply round_doomed
  intro s'
  have hu := union_le Λ (fun ω (σ : F × F) => ip (Wf ω) (R.Ars wt σ + c.2)
    = evC ω (c.1 + (v1 * mle (phi (phi r)) s' + R.Trs s' σ) • one)) (2 ^ R.mm * Fintype.card F) (by
    intro ω hω
    apply R.sigma_roots hR (R.sv (Wf ω) wt) s' (evC ω c.1 + v1 * mle (phi (phi r)) s' - ip (Wf ω) c.2)
    · rintro rfl e
      apply h ω hω
      show _ = evC ω c.1 + ip (Wf ω) c.2
      linear_combination e - evC ω c.1 * (two0 (F := F))
    · intro σ hσ
      simp only [mem_filter] at hσ
      have e := hσ.2
      rw [ip_add, R.ip_Ars hR _ _ (hW ω hω), map_add, map_smul, h1, smul_eq_mul] at e
      linear_combination e)
  refine ⟨_, le_trans (Nat.cast_le.mpr (le_trans hu (Nat.mul_le_mul_right _ hL))) (le_of_eq ?_), ?_⟩
  · have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod]; push_cast; field_simp
  · intro σ hσ
    apply hK
    intro ω hω e
    apply hσ
    simp only [mem_filter]
    exact ⟨mem_univ _, ω, hω, e⟩

theorem alpha_roots (ω : Ω) (h1 : evC ω one = 1) (μ zz : F) (x : Pt F R.X) (c al be ah bh)
    (h : ¬ (ev Wf evC ω c = ∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) *
        ((mle x (R.tab R.MA R.Ma zz (Wf ω) l) + ev Wf evC ω (al l)) *
         (mle x (R.tab R.MB R.Mb zz (Wf ω) l) + ev Wf evC ω (be l)) + mle x (R.tab R.MC R.Mc zz (Wf ω) l)) ∧
      ∀ j, mle x (R.ltab (Wf ω) j) = 0)) (Z : Finset F)
    (hZ : ∀ α ∈ Z, ∑ y, R.zb (Wf ω) x y * R.Mvec zz α x y = ev Wf evC ω (R.alphaClaim one μ α x c al be ah bh)) :
    #Z ≤ 3 * R.Ln + 3 := by
  let co : Option (Fin (R.Ln + 1) × Fin 3) → F := fun j => j.elim
    (ev Wf evC ω c + ∑ l : Fin (R.Ln + 1), μ ^ (l : ℕ) * (ah l * bh l + mle x (R.tab R.MC R.Mc zz (Wf ω) l)))
    fun j => ![ah j.1 + (mle x (R.tab R.MA R.Ma zz (Wf ω) j.1) + ev Wf evC ω (al j.1)),
      bh j.1 + (mle x (R.tab R.MB R.Mb zz (Wf ω) j.1) + ev Wf evC ω (be j.1)), mle x (R.ltab (Wf ω) j.1)] j.2
  have c2 : ∀ a b : F, a + b = 0 → a = b := fun a b e => by linear_combination e - b * (two0 (F := F))
  have : ∃ j, co j ≠ 0 := by
    by_contra hn
    push Not at hn
    refine h ⟨?_, fun j => hn (some (j, 2))⟩
    rw [c2 _ _ (hn none)]
    exact sum_congr rfl fun l _ => by rw [c2 _ _ (hn (some (l, 0))), c2 _ _ (hn (some (l, 1)))]
  obtain ⟨j0, hj0⟩ := this
  apply pow_roots (fun j : Option (Fin (R.Ln + 1) × Fin 3) => j.elim 0 fun j => R.pw j.1 j.2) _ _ _ co j0 hj0
  · intro α hα
    have e := hZ α hα
    have hc : ∀ a, ev Wf evC ω (cst one a) = a := fun a => by
      simp [ev, cst, h1]
    have hA : ∀ A, ev Wf evC ω (0, A) = ip (Wf ω) A := fun A => by
      simp only [ev, LinearMap.coprod_apply, map_zero, zero_add]; rfl
    have g : ∀ M G (l : Fin R.Ln), mle x (R.tab M G zz (Wf ω) l.succ) = ip (Wf ω) (R.gl G x l) :=
      fun M G l => R.mle_gl G _ x l
    have g' : ∀ (l : Fin R.Ln), mle x (R.ltab (Wf ω) l.succ) = ip (Wf ω) (R.glL x l) :=
      fun l => R.mle_glL _ x l
    have eM : ∑ y, R.zb (Wf ω) x y * R.Mvec zz α x y = α * mle x (R.tab R.MA R.Ma zz (Wf ω) 0)
        + α ^ 2 * mle x (R.tab R.MB R.Mb zz (Wf ω) 0) + mle x (R.tab R.MC R.Mc zz (Wf ω) 0) := by
      simp only [mle_bit, Mvec, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [eM] at e
    simp only [alphaClaim, map_add, map_sum, map_smul, hc, hA, Ag, ip_add, ip_sum, ip_smul, smul_eq_mul,
      Fin.sum_univ_succ (n := R.Ln), Fin.val_zero, Fin.val_succ, mul_add (α ^ _), sum_add_distrib, pw_a, pw_b] at e
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, co, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_succ (n := R.Ln), g, g', mle_pub,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, mul_add (α ^ _), mul_add (μ ^ _), sum_add_distrib,
      pw_a, pw_b]
    linear_combination -e + (α * mle x (R.tab R.MA R.Ma zz (Wf ω) 0)
        + α ^ 2 * mle x (R.tab R.MB R.Mb zz (Wf ω) 0) + mle x (R.tab R.MC R.Mc zz (Wf ω) 0)) * (two0 (F := F))
  · rintro (_ | ⟨a, b⟩) (_ | ⟨a', b'⟩) e
    · rfl
    · simp only [Option.elim, pw] at e; split_ifs at e <;> omega
    · simp only [Option.elim, pw] at e; split_ifs at e <;> omega
    · simp only [Option.elim, pw] at e
      have : a = a' := Fin.ext (by split_ifs at e <;> omega)
      have : b = b' := Fin.ext (by split_ifs at e <;> omega)
      simp [*]
  · rintro (_ | ⟨a, b⟩)
    · simp
    · simp only [Option.elim, pw]; split_ifs <;> omega

theorem piop_doomed (hR : R.Good) (zk : Bool) (hL : #Λ ≤ L) (h1 : ∀ ω, evC ω one = 1)
    (hW : ∀ ω ∈ Λ, ∀ r p, ∑ i, R.bits (Wf ω r p) i * R.β i = Wf ω r p)
    (hK : ∀ A c, (∀ ω ∈ Λ, ip (Wf ω) A ≠ evC ω c) → Doomed (K A c))
    (hV : ∀ ω ∈ Λ, ¬ R.Valid (Wf ω)) : Doomed (R.piop L one pad K zk) := by
  apply rnd_list Λ L _ hL (fun _ ω ρ => R.LiveRho (Wf ω) ρ)
    (fun _ ω hω Z hZ => R.rho_roots hR _ (hV ω hω) Z hZ)
  intro _ ρ hρ
  apply rnd_list Λ L _ hL (fun Rc ω zz =>
    ev Wf evC ω (van R.node zz • ∑ k : Fin (R.n + 1), zz ^ (k : ℕ) • msg one pad 1 k (Rc k)) =
      mle (R.rpt ρ) (fun x => ∑ l : Fin (R.Ln + 1), (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ) *
      (R.tab R.MA R.Ma zz (Wf ω) l x * R.tab R.MB R.Mb zz (Wf ω) l x + R.tab R.MC R.Mc zz (Wf ω) l x)) ∧
      ∀ j x, R.ltab (Wf ω) j x = 0)
  · intro Rc ω hω Z hZ
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z0, h0⟩
    · simp
    have := fun e => hρ ω hω ⟨e, R.lin_of_ltab _ (hZ z0 h0).2⟩
    obtain ⟨i0, hi0⟩ := not_forall.mp this
    apply skip_roots R.node hR.node _ _ _ _ _ (fun k => ev Wf evC ω (msg one pad 1 k (Rc k))) i0 hi0 Z
    intro zz hz
    have e := (hZ zz hz).1
    rw [mle_Phi] at e
    simpa only [map_smul, map_sum, smul_eq_mul] using e
  intro Rc zz hz
  apply eqr_doomed Λ L hL (ev Wf evC) _ (fun l : Fin (R.Ln + 1) => (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ)) _ _
    (fun ω => R.tab R.MA R.Ma zz (Wf ω)) (fun ω => R.tab R.MB R.Mb zz (Wf ω))
    (fun ω => R.tab R.MC R.Mc zz (Wf ω)) (fun ω => R.ltab (Wf ω)) _ _ hz
  intro x c hx
  extract_lets rest
  have hrest : ∀ c l1, (∀ ω ∈ Λ, ¬ (ev Wf evC ω c = ∑ l : Fin (R.Ln + 1), (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ) *
        ((mle x (R.tab R.MA R.Ma zz (Wf ω) l) + ev Wf evC ω (l1 • pad 4 (2 * l))) *
         (mle x (R.tab R.MB R.Mb zz (Wf ω) l) + ev Wf evC ω (l1 • pad 4 (2 * l + 1)))
          + mle x (R.tab R.MC R.Mc zz (Wf ω) l)) ∧ ∀ j, mle x (R.ltab (Wf ω) j) = 0)) → Doomed (rest c l1) := by
    intro c l1 h
    apply rnd_list Λ L _ hL _ (fun m ω hω Z hZ => R.alpha_roots one Wf evC ω (h1 ω) _ zz x c
      (fun l => l1 • pad 4 (2 * l)) (fun l => l1 • pad 4 (2 * l + 1)) m.1 m.2 (h ω hω) Z hZ)
    intro m α hα
    apply plain_doomed Λ L hL (ev Wf evC) _ _ (fun ω => R.zb (Wf ω) x) (R.Mvec zz α x) _ _ hα
    intro r c hr
    simp only [mle_zb] at hr
    cases zk
    · exact R.finalStep_doomed L one K Λ Wf evC hR hL h1 hW hK _ _ _ _ fun ω hω => by
        rw [mul_comm]; exact hr ω hω
    · apply rnd_list Λ L 1 hL _ _ (fun m3 l2 h' => R.finalStep_doomed L one K Λ Wf evC hR hL h1 hW hK _ _ _ _ h')
      intro m3 ω hω Z hZ
      apply pow_roots (fun j : Fin 2 => (j : ℕ)) Fin.val_injective 1 (fun j => Nat.lt_succ_iff.mp j.2)
        ![mle (phi (phi r)) (R.sv (Wf ω) (R.wt0 x r)) * mle r (R.Mvec zz α x) - ev Wf evC ω c,
          mle r (R.Mvec zz α x) * (mle (phi (phi r)) (R.sv (Wf ω) (R.mw x r)) - ev Wf evC ω (msg one pad 6 0 m3))]
        0 (sub_ne_zero.mpr (hr ω hω))
      intro l2 hl
      have e := hZ l2 hl
      have e2 : mle (phi (phi r)) (R.sv (Wf ω) (R.wt0 x r + l2 • R.mw x r))
          = mle (phi (phi r)) (R.sv (Wf ω) (R.wt0 x r)) + l2 * mle (phi (phi r)) (R.sv (Wf ω) (R.mw x r)) := by
        simp only [mle, sv, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      simp only [e2, map_add, map_smul, smul_eq_mul] at e
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      linear_combination e
  cases zk
  · exact hrest c 0 (by simpa only [zero_smul, map_zero, add_zero] using hx)
  · apply rnd_list Λ L 2 hL _ _ (fun m l1 h' => hrest _ l1 h')
    intro m ω hω Z hZ
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z0, h0⟩
    · simp
    have hne := fun e => hx ω hω ⟨e, (hZ z0 h0).2⟩
    refine quad_roots _ (ev Wf evC ω (msg one pad 3 0 m.1) - ∑ l : Fin (R.Ln + 1), (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ) *
        (mle x (R.tab R.MA R.Ma zz (Wf ω) l) * ev Wf evC ω (pad 4 (2 * l + 1)) +
         mle x (R.tab R.MB R.Mb zz (Wf ω) l) * ev Wf evC ω (pad 4 (2 * l))))
      (ev Wf evC ω (msg one pad 3 1 m.2) - ∑ l : Fin (R.Ln + 1), (ρ ^ 2 ^ (R.nb + R.h)) ^ (l : ℕ) *
        (ev Wf evC ω (pad 4 (2 * l)) * ev Wf evC ω (pad 4 (2 * l + 1))))
      (fun h => sub_ne_zero.mpr hne h.1) Z ?_
    intro l1 hl
    have e := (hZ l1 hl).1
    simp only [map_add, map_smul, smul_eq_mul] at e
    have e2 : ∀ (μ a b c p q : Fin (R.Ln + 1) → F), ∑ l, μ l * ((a l + l1 * p l) * (b l + l1 * q l) + c l)
        = ∑ l, μ l * (a l * b l + c l) + l1 * ∑ l, μ l * (a l * q l + b l * p l) + l1 ^ 2 * ∑ l, μ l * (p l * q l) := by
      intro μ a b c p q
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e2] at e
    linear_combination e
end Rel
#print axioms Rel.piop_doomed
end LeafProofGame
