import MainLines.Joined
/-! A prover that opens its secret at one challenge and refuses that challenge. It meets (Z1) on the challenges that it answers and on no more,
with 32-byte nonces, 64 first-round tries on average and a cap of 2^32 tries. -/
open Finset BigOperators Classical
set_option exponentiation.threshold 1024
namespace TapeTheorems.Witness.Refusal
open MainResultsModel
/-- One round and two columns. The challenge names the column to open, and the first digest is the nonce. -/
noncomputable abbrev S : Sys where
  Ty := Unit
  Stmt := Unit
  Port := Unit
  Msg := Unit
  Sym := Bool
  Chal := Bool
  Wit := Unit
  Nonce := Fin (2 ^ 256)
  Salt := Unit
  Str := Bool ⊕ Unit
  Hash := Unit
  Dig := Fin (2 ^ 256)
  Link := Unit
  iop _ := { last := 0, ℓ := 2, law := fun _ => Law.uniform _, pos := fun ρ => {ρ.toNat}, pos_ne := fun _ => singleton_nonempty _
             pos_sub := by decide, V := fun _ _ _ _ => True, V_local := fun _ _ _ _ _ _ => id, R := fun _ _ => True, ε := 0
             ε0 := fun _ => le_rfl, B := fun _ _ _ _ => False, B_small := nofun, Dec := fun _ _ _ => (), CK := fun _ _ _ _ _ _ _ _ => trivial }
  h _ := ()
  leaf z := .inl z.2
  leaf_inj _ _ e := Prod.ext rfl (Sum.inl.inj e)
  node _ := .inr ()
  node_inj _ _ _ := Subsingleton.elim _ _
  depth _ := 1
  D _ _ | .first _ _ ν => ν | .next _ _ ν => ν
  b _ _ := 5
  K _ _ := 1
  lab _ := none
instance : Fintype S.Nonce := Fin.fintype _
theorem half : (Law.uniform Bool).P (fun ρ => ¬ ρ = true) = 1 / 2 := by simp [Law.P, Law.E, Law.uniform, ind]
/-- Column 1 holds the secret bit of the request. -/
noncomputable def P : Prover S where
  id := ()
  Gb := Fin 32
  Rc := Bool
  Req := Bool
  zero := 0
  gl _ := Law.uniform _
  nl _ _ := Law.uniform _
  sl := Law.uniform _
  cap := 2 ^ 32
  root _ := ()
  x _ := ()
  y _ := ()
  coins e := (Law.uniform Unit).map fun _ => e
  f r p := p = 1 && r
  msg _ _ _ := ()
  no _ ρ := ρ = true
  answers _ := half.symm ▸ one_half_pos
theorem coins_E (e : Bool) (g : Bool → ℝ) : (P.coins e).E g = g e := (Law.E_map _ (fun _ => e) g).trans (Law.E_const _ _)
noncomputable def z (_ : S.Stmt × S.Port) (ρ : P.Chals) (g : P.View → ℝ) : ℝ := g (P.view false ρ)
theorem z1 (e ρ g) (an : P.Answered ρ) : z (P.x e, P.y e) ρ g = (P.coins e).E fun r => g (P.view r ρ) := by
  refine Eq.trans (b := g (P.view e ρ)) (congrArg g (Prod.ext rfl (funext fun p => ?_))) (coins_E e fun r => g (P.view r ρ)).symm
  have : ρ (Fin.last _) = false := Bool.eq_false_iff.mpr (an _)
  simp only [Prover.view, Prover.cols, this]
  split_ifs with h
  · obtain e0 : p.val = 0 := mem_singleton.mp h
    exact congrArg some (show (decide (p.val = 1) && false) = (decide (p.val = 1) && e) by rw [e0]; rfl)
  · rfl
/-- No simulator covers the refused challenge. -/
theorem not_all : ¬ ∃ z : S.Stmt × S.Port → P.Chals → (P.View → ℝ) → ℝ,
    ∀ e ρ g, z (P.x e, P.y e) ρ g = (P.coins e).E fun r => g (P.view r ρ) := by
  rintro ⟨z, h⟩
  let g : P.View → ℝ := fun v => ind (v.2 ⟨1, one_lt_two⟩ = some true)
  have c : ∀ r : Bool, (P.view r fun _ => true).2 ⟨1, one_lt_two⟩ = some r := fun r =>
    (show P.cols r true ⟨1, one_lt_two⟩ = some (P.f r 1) from if_pos (mem_singleton.mpr rfl)).trans (by simp [P])
  have := ((h true (fun _ => true) g).trans (coins_E _ _)).symm.trans ((h false (fun _ => true) g).trans (coins_E _ _))
  simp only [g, c] at this
  simp [ind] at this
theorem passes : P.Passes 64 := fun x ds lk => by
  have : (P.full ⟨P.id, (0 : Fin ((S.iop P.id).last + 1)), x, ds, lk⟩).P (P.Pass []) =
      (Law.uniform (Fin 32)).E fun g => (Law.uniform Unit).E fun _ => (Law.uniform Bool).E fun ρ => ind (g = 0) * ind (¬ ρ = true) :=
    (Law.E_prod _ _ _).trans (Law.E_congr _ fun g => (Law.E_prod _ _ _).trans (Law.E_congr _ fun _ => Law.E_congr _ fun _ => ind_and _ _))
  rw [this]
  simp only [Law.E_mul, Law.E_const, Law.E_mul']
  rw [show (Law.uniform Bool).E _ = _ from half, show (Law.uniform (Fin 32)).E _ = _ from Law.P_uniform_eq 0]
  norm_num
theorem fresh : P.Fresh (1 / 2 ^ 256) := fun _ _ _ d => (Law.P_uniform_eq d).trans_le (by rw [show Fintype.card S.Nonce = 2 ^ 256 from Fintype.card_fin _]; norm_num)
/-- The hypotheses of simulation_full hold. Against every adversary with at most 2^112 queries and 2^112 / 6400 approvals, simulation errs
by at most 2^-35. -/
theorem refusal_met : (∀ e ρ g, P.Answered ρ → z (P.x e, P.y e) ρ g = (P.coins e).E fun r => g (P.view r ρ)) ∧ P.Passes 64 ∧
    P.Fresh (1 / 2 ^ 256) ∧ ∀ (A : P.Adv) (w nA : ℕ), P.Within A w nA → w ≤ 2 ^ 112 → 6400 * nA ≤ 2 ^ 112 →
      |P.val 1 (P.real none) A (fun _ => none) - P.val 1 (P.sim z) A fun _ => none| ≤ 1 / 2 ^ 35 := by
  refine ⟨z1, passes, fresh, fun A w nA within wT nT => ?_⟩
  have e : P.mid P.hashLeaf = P.mid fun _ => Law.uniform S.Hash := congrArg _ (funext fun c => by
    have := (P.hashLeaf c).total
    rcases hl : P.hashLeaf c with ⟨w, _, t⟩
    simp only [Law.uniform, Law.mk.injEq]
    funext u; simpa using t)
  refine (simulation_full P z z1 A within (by positivity) (by norm_num) passes (γ := 0) (by rw [e, sub_self, abs_zero]) fresh).trans ?_
  refine (add_zero _).trans_le ((stops_112 (T := 2 ^ 112) (by positivity) (by positivity) (by positivity) (by exact_mod_cast wT)
    (by exact_mod_cast nT) (by norm_num)).trans (by norm_num))
end TapeTheorems.Witness.Refusal
#print axioms TapeTheorems.Witness.Refusal.refusal_met
#print axioms TapeTheorems.Witness.Refusal.not_all
