import Frm.RunFor
import Frm.SigDef
import Games.Rational.Keys
/-! The single-party games in which the reductions of note 000010 end: `Frm.cma` and `Frm.Sig.ko`. -/
open Sylvanite Classical Games.Rational
namespace Games.N000010
variable {K Pb In Out HX HY : Type}

/-- The scheme of a key holder's algorithm and a verifier. -/
def scheme (F : Frm.Alg K Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) : Rational.Scheme HX HY In Pb K Out where
  keygen := .coin F.gen fun k => .ret (F.pub k, k)
  sign _ := F.eval
  verify := vf

variable (F : Frm.Alg K Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) (u : List HY)

theorem cma_eq (B) : Frm.cma F vf u B = chance u ((scheme F vf).forge (fresh false) B) := by
  simp only [Frm.cma, chance, Rational.Scheme.forge, scheme, Skel.Prog.out, Skel.Dist.Pr, Skel.Prog.bind, run, E_map, E_bind, E_pure,
    E_run_bind]
  refine E_congr _ fun k => ?_
  rw [show ([] : List In) = List.map Prod.fst ([] : List (In × Out)) from rfl]
  generalize B (F.pub k) = T, ([] : List (In × Out)) = l, ([] : Table HX HY) = τ
  induction T generalizing l τ with
  | ret o =>
    by_cases h : o.1 ∈ l.map Prod.fst <;> simp only [via, run, E_pure, fresh, h] <;> simp [run, Skel.Dist.E_zero]
  | ask q k ih =>
    rcases q with x | m <;>
      simp only [via, Rational.Scheme.signer, Comp.call, E_run_bind, E_run_map, Skel.Prog.bind, run, E_bind, E_pure] <;>
      refine E_congr _ fun r => ?_
    exacts [ih _ l _, ih _ ((m, r.1) :: l) _]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih _ _ _

variable (hu : u ≠ []) (k₀ : Pb × K) (s₀ : Out)

/-- The forger that a reduction gives is a forger with dice in the standard EUF-CMA game, with at least its success. -/
theorem cma_le_euf (o₀ : In × Out) (B) : ENNReal.ofReal (Frm.cma F vf u B : ℚ) ≤
    rom (fun _ => entry u hu) (((scheme F vf).layer k₀ s₀).euf fun pk => dice (toDice tag o₀ (B pk))) true :=
  cma_eq F vf u B ▸ forge_toDice _ k₀ s₀ _ u hu o₀ B

/-- If no algorithm of the scheme stops the run, `Frm.cma` is the standard EUF-CMA game for every forger with dice. -/
theorem cma_eq_euf (h : (scheme F vf).Total) (B : Pb → Dice (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) (In × Out)) :
    ENNReal.ofReal (Frm.cma F vf u fun pk => ofDice untag (B pk) : ℚ) =
      rom (fun _ => entry u hu) (((scheme F vf).layer k₀ s₀).euf fun pk => dice (B pk)) true :=
  cma_eq F vf u _ ▸ forge_ofDice _ k₀ s₀ _ u hu h B

/-- If key generation does not stop the run, the standard game exceeds `Frm.cma` by at most the chance of a key under which the signer
or the verifier can stop it. -/
theorem cma_near_euf (hg : F.gen.mass = 1) (B : Pb → Dice (HX ⊕ In) (SumR (fun _ => HY) fun _ => Out) (In × Out)) :
    let p : ℚ := Frm.cma F vf u fun pk => ofDice untag (B pk)
    rom (fun _ => entry u hu) (((scheme F vf).layer k₀ s₀).euf fun pk => dice (B pk)) true ∈
      Set.Icc (.ofReal p) (.ofReal p + .ofReal ((scheme F vf).stops u : ℚ)) :=
  cma_eq F vf u _ ▸ forge_near (scheme F vf) u k₀ s₀ _ hu (And.intro hg fun _ _ => trivial) B

theorem stops_eq : (scheme F vf).stops u =
    F.gen.Pr fun k => decide ¬((∀ m, Total (F.eval k m)) ∧ ∀ m s, Total (vf (F.pub k) m s)) := by
  simp only [Scheme.stops, chance, scheme, Skel.Dist.Pr, Skel.Prog.bind, run, E_bind, E_pure]
  exact E_congr _ fun k => congrArg ind (decide_eq_decide.2 (not_congr
    ⟨fun h => ⟨h.sign (F.pub k) k, h.verify (F.pub k)⟩, fun h => ⟨trivial, fun _ _ => h.1, fun _ => h.2⟩⟩))

/-- The engine theorem of the note, ending in the standard game: a forgery against the threshold scheme is a forgery of an explicit forger
with dice against the single-party scheme, up to `δ + nε`. -/
theorem engine_euf {Pt Sl X O A C : Type} {δ ε : ℚ} {Γ : Frm.Prg Pt Pb In Sl X O HX HY} {F : Frm.Alg X Pb In Out HX HY} {D mk idx d sim}
    (P : Frm.Pol Pt) (B : Frm.BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) (n : ℕ) (hε : 0 ≤ ε) (hs : Frm.Std.Shape Γ idx d)
    (h : Frm.Std.OutSim Γ F D mk idx d u sim ε) {R : Comp.Res _ _ A C} {σ} (T)
    (hR : Comp.RealizesAt (Frm.toLayer Γ P u (Frm.game P Γ.once vf T)) δ R σ ((Frm.box B).on (Frm.Std.stdSrc F.gen F.pub D mk n)))
    (k₀ : Pb × X) (o₀ : In × Out) :
    let forger := Frm.Ev.toCma (((((σ.left HX HY).right _ Unit).comp (Frm.simRun Γ P B _ _)).comp (Frm.Std.simStd Γ P mk idx n sim)).absorb T)
    ENNReal.ofReal (Frm.forge P Γ.once vf (Frm.scheme Γ P u R) T : ℚ) ≤
      rom (fun _ => entry u hu) (((scheme F vf).layer k₀ s₀).euf fun pk => dice (toDice tag o₀ (forger pk))) true +
        .ofReal (δ + n * ε : ℚ) := by
  have := Frm.Ev.engine_cma_at P B hc hB n hu hε hs h vf T hR
  refine (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 this)).trans ?_
  rw [Rat.cast_add]
  exact ENNReal.ofReal_add_le.trans (add_le_add_left (cma_le_euf F vf u hu k₀ s₀ o₀ _) _)

section
variable {X Y : Type} [Lean.Grind.CommRing K] [Frm.Mod K X] [Frm.Mod K Y] (S : Frm.Sig.Sigma K X Y In HX HY)

/-- The scheme of a sigma protocol, with the image of the secret as its key. -/
noncomputable def sigma : Rational.Scheme HX HY In Y X (Y × X) where
  keygen := .coin S.gen fun x => .ret (S.φ x, x)
  sign _ := (S.alg (Pt := Unit)).eval
  verify y := S.vf (Pt := Unit) (.key y)

theorem ko_eq (B) : Frm.Sig.ko S u B = chance u ((sigma S).nma B) := by
  simp only [Frm.Sig.ko, chance, Rational.Scheme.nma, sigma, Skel.Prog.out, Skel.Dist.Pr, Skel.Prog.bind, run, E_map, E_bind, E_pure, id]

/-- `Frm.Sig.ko` against forgery from the key alone: at most the standard game for the solvers of the note. -/
theorem ko_le_nma (k₀ s₀ o₀) (B) : ENNReal.ofReal (Frm.Sig.ko S u B : ℚ) ≤
    rom (fun _ => entry u hu) (((sigma S).layer k₀ s₀).nma fun y => dice (toDice (fun _ => id) o₀ (B y))) true :=
  ko_eq u S B ▸ nma_toDice _ k₀ s₀ u hu o₀ B

theorem ko_total (hg : S.gen.mass = 1) (hX : S.uX ≠ []) : (sigma S).Total :=
  ⟨And.intro hg fun _ _ => trivial, fun _ _ _ => And.intro (Skel.Dist.mass_unif hX) fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

/-- And equal to it for every forger with dice, if key and nonce are always drawn. -/
theorem ko_eq_nma (hg : S.gen.mass = 1) (hX : S.uX ≠ []) (k₀ s₀) (B : Y → Dice HX (fun _ => HY) (In × Y × X)) :
    ENNReal.ofReal (Frm.Sig.ko S u fun y => ofDice (fun _ => some) (B y) : ℚ) =
      rom (fun _ => entry u hu) (((sigma S).layer k₀ s₀).nma fun y => dice (B y)) true :=
  ko_eq u S _ ▸ nma_ofDice (sigma S) k₀ s₀ u hu (ko_total S hg hX) B

/-- The signer and verifier of a sigma protocol do not stop the run, so `cma_eq_euf` applies to them. -/
theorem sigma_total {Pt : Type} (hg : S.gen.mass = 1) (hX : S.uX ≠ []) : (scheme (S.alg (Pt := Pt)) S.vf).Total :=
  ⟨And.intro hg fun _ _ => trivial, fun _ _ _ => And.intro (Skel.Dist.mass_unif hX) fun _ _ _ => trivial,
    by rintro (_ | _) _ _; exacts [fun _ => trivial, trivial]⟩
end

end Games.N000010
