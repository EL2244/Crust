import FlatLedger.TraceRebasing
import MainLines.Statements
/-! The join to the compiled proof system: a Sys whose types are payment proofs, its honest prover, and the simulation lemma with the reach property discharged. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace FlatLedger.PaymentProof
open TapeTheorems

/-- Payment proofs of finitely many types, a relation that their rows imply, and the hash side of the compiled-proof definition. -/
structure Fam (k B K F : Type) [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
    [Fintype K] [Fintype F] where
  (Ty Stmt Port Wit Nonce Salt Str Hash Dig Link : Type)
  [finTy : Fintype Ty] [finLink : Fintype Link] [neLink : Nonempty Link]
  P : Ty → Par k B K F (Stmt × Port)
  half : ∀ ty, (P ty).Half
  R : Ty → Stmt × Port → Wit → Prop
  read : ∀ ty, Stmt × Port → (P ty).Wit → Wit
  rows : ∀ ty X w, (P ty).Rel X w → R ty X (read ty X w)
  h : Str → Hash
  leaf : Salt × (∀ ty, (P ty).Col) → Str
  leaf_inj : Function.Injective leaf
  node : Hash × Hash → Str
  node_inj : Function.Injective node
  depth : Ty → ℕ
  D : Ty → ℕ → Tau Port Hash Nonce (∀ ty, (P ty).Msg) → Dig
  b : Ty → ℕ → ℕ
attribute [instance] Fam.finTy Fam.finLink Fam.neLink

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)
noncomputable instance : Zero P.Msg := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- The prover's next message, from the challenges so far (newest first). -/
noncomputable def next (X : Inst) (ω : P.Orc) : List P.Chal → P.Msg
  | [ρ1] => ⟨P.gg ρ1.α ω, Lagrange.interpolate univ id (P.T0 X ρ1.u (P.tab ω.1)), 0, 0, 0⟩
  | [ρ2, ρ1] => ⟨0, Lagrange.interpolate univ id (P.T1 X ρ1.u (P.tab ω.1) ρ2.r0), 0, 0, 0⟩
  | [ρ3, ρ2, ρ1] => ⟨0, Lagrange.interpolate univ id (P.T2 X ρ1.u (P.tab ω.1) ρ2.r0 ρ3.r1), 0, 0, 0⟩
  | [ρ4, ρ3, ρ2, _] => ⟨0, 0, P.w (P.tab ω.1) ![ρ2.r0, ρ3.r1, ρ4.r2], P.w0 (P.tab ω.1) ![ρ2.r0, ρ3.r1, ρ4.r2], 0⟩
  | [ρ5, ρ4, ρ3, ρ2, _] => ⟨0, 0, 0, 0, P.zz ![ρ2.r0, ρ3.r1, ρ4.r2] ρ5.θ ρ5.ξ ω.1⟩
  | _ => 0
abbrev Low := {ω : P.Orc // (∀ i, (ω.1 i).degree < P.kk) ∧ ∀ s, (ω.2 s).degree < P.kk}
noncomputable instance [Finite B] : Fintype P.Low := by
  haveI : Finite (degreeLT B P.kk) := Finite.of_equiv _ (degreeLTEquiv B P.kk).toEquiv.symm
  haveI : Finite P.Low := Finite.of_injective (β := (Option P.I → degreeLT B P.kk) × (P.S → degreeLT B P.kk))
    (fun ω => (fun i => ⟨_, mem_degreeLT.2 (ω.2.1 i)⟩, fun s => ⟨_, mem_degreeLT.2 (ω.2.2 s)⟩)) fun a b e =>
      Subtype.ext (Prod.ext (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i))
        (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd e) i)))
  exact Fintype.ofFinite _
/-- The mean of g over the accepted views: the simulator. -/
noncomputable def simMean (X : Inst) (ρ : P.Coins) (g : P.View → ℝ) : ℝ :=
  if h : Finite {V // P.Accept X ρ V} ∧ Nonempty {V // P.Accept X ρ V} then
    haveI := h.1; haveI := h.2; haveI := Fintype.ofFinite {V // P.Accept X ρ V}
    (Law.uniform {V // P.Accept X ρ V}).E fun V => g V
  else 0
end Par

namespace Fam
variable {k B K F : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (A : Fam k B K F)
/-- The error condition is no hypothesis of this Sys: each iop meets it by the IOP theorem. K_i = 1, no labels. -/
@[reducible] noncomputable def sys : Sys where
  Ty := A.Ty
  Stmt := A.Stmt
  Port := A.Port
  Msg := ∀ ty, (A.P ty).Msg
  Sym := ∀ ty, (A.P ty).Col
  Chal := ∀ ty, (A.P ty).Chal
  Wit := A.Wit
  Nonce := A.Nonce
  Salt := A.Salt
  Str := A.Str
  Hash := A.Hash
  Dig := A.Dig
  Link := A.Link
  inhSym := ⟨0⟩
  iop := family A.P A.half A.R A.read A.rows
  h := A.h
  leaf := A.leaf
  leaf_inj := A.leaf_inj
  node := A.node
  node_inj := A.node_inj
  depth := A.depth
  D := A.D
  b := A.b
  K _ _ := 1
  lab _ := none
theorem sys_facts (ty) : (A.sys.iop ty).last = 5 ∧ (A.sys.iop ty).ℓ = (A.P ty).ℓ ∧ (A.sys.iop ty).ε = (A.P ty).ε ∧
    (A.sys.iop ty).R = A.R ty := ⟨rfl, rfl, rfl, rfl⟩

variable [Finite B] [Fintype A.Stmt] [Fintype A.Port] [Fintype A.Nonce] [Fintype A.Salt] [Fintype A.Hash] [Nonempty A.Hash]
  {A} {ty : A.Ty} (H : (A.P ty).Hid) {Gb : Type} [Fintype Gb] (zero : Gb) (gl : A.sys.Query → Law Gb)
  (nl : ℕ → ℕ → Law A.Nonce) (sl : Law A.Salt) (cap : ℕ) (root : (Fin (A.P ty).ℓ → A.Hash) → A.Hash)
/-- The honest prover: a request is an instance with rows that meet it; the oracle is uniform on Hon. -/
@[reducible] noncomputable def prover : Prover A.sys where
  id := ty
  Gb := Gb
  Rc := (A.Stmt × A.Port) × (A.P ty).Low
  Req := {z : (A.Stmt × A.Port) × (A.P ty).Wit // (A.P ty).Rel z.1 z.2}
  zero := zero
  gl := gl
  nl := nl
  sl := sl
  cap := cap
  root := root
  x e := e.1.1.1
  y e := e.1.1.2
  coins e :=
    haveI := H.hon_nonempty e.2; haveI := Fintype.ofFinite {ω // H.Hon e.1.2 ω}
    (Law.uniform {ω // H.Hon e.1.2 ω}).map fun ω => (e.1.1, ⟨ω.1, ω.2.df, ω.2.du⟩)
  f r p := Pi.single ty ((A.P ty).colAt r.2 p)
  msg r c ρ := Pi.single ty ((A.P ty).next r.1 r.2 ((ρ :: c.map Prod.fst).map (· ty)))
  no _ _ := False
  answers _ := by rw [Law.P_not, Law.P_false]; norm_num
noncomputable def coins (ρ : Fin 6 → A.sys.Chal) : (A.P ty).Coins :=
  Par.coinsOf (ρ 0 ty) (ρ 1 ty) (ρ 2 ty) (ρ 3 ty) (ρ 4 ty) (ρ 5 ty)
/-- A view in the form that the simulation lemma asks. -/
noncomputable def wrap (s : Fin (A.P ty).t → Fin (A.P ty).n) (V : (A.P ty).View) :
    (Fin 5 → A.sys.Msg) × (Fin (A.P ty).ℓ → Option A.sys.Sym) :=
  (fun i => Pi.single ty (![⟨V.g, V.p 0, 0, 0, 0⟩, ⟨0, V.p 1, 0, 0, 0⟩, ⟨0, V.p 2, 0, 0, 0⟩, ⟨0, 0, V.v, V.v0, 0⟩,
      ⟨0, 0, 0, 0, V.z⟩] i : (A.P ty).Msg),
    fun p => if h : ∃ q, (A.P ty).pt q (s q) = p then some (Pi.single ty (V.col h.choose)) else none)
noncomputable def sim (X : A.Stmt × A.Port) (ρ : Fin 6 → A.sys.Chal)
    (g : (Fin 5 → A.sys.Msg) × (Fin (A.P ty).ℓ → Option A.sys.Sym) → ℝ) : ℝ :=
  (A.P ty).simMean X (coins ρ) fun V => g (wrap (ρ 5 ty).2.2.2 V)
theorem view_eq (r) (ρ : Fin 6 → A.sys.Chal) : (prover H zero gl nl sl cap root).view r ρ =
    wrap (ρ 5 ty).2.2.2 ((A.P ty).view r.1 (coins ρ) r.2) := by
  refine Prod.ext (funext fun i : Fin 5 => ?_) (funext fun p => ?_)
  · fin_cases i <;> rfl
  · have e : (p : ℕ) ∈ (A.P ty).pos (ρ 5 ty) ↔ ∃ q, (A.P ty).pt q ((ρ 5 ty).2.2.2 q) = p := by simp [Par.pos]
    by_cases h : ∃ q, (A.P ty).pt q ((ρ 5 ty).2.2.2 q) = p
    · refine (if_pos (e.2 h)).trans ?_
      simp only [wrap, dif_pos h]
      exact congrArg (fun n => some (Pi.single ty ((A.P ty).colAt r.2 n) : A.sys.Sym)) h.choose_spec.symm
    · refine (if_neg (mt e.1 h)).trans ?_
      simp only [wrap, dif_neg h]
/-- The reach property in the form that the simulation lemma asks. -/
theorem reach_property (e) (ρ : Fin 6 → A.sys.Chal) (g) : sim (ty := ty) ((prover H zero gl nl sl cap root).x e, (prover H zero gl nl sl cap root).y e) ρ g =
    ((prover H zero gl nl sl cap root).coins e).E fun r => g ((prover H zero gl nl sl cap root).view r ρ) := by
  letI := Fintype.ofFinite {ω // H.Hon e.1.2 ω}
  haveI := H.hon_nonempty e.2
  have ok := H.acc_ok e.2 (coins ρ)
  letI := @Fintype.ofFinite _ ok.1
  haveI := ok.2
  refine (dif_pos ok).trans ((H.uniform_view_form e.2 (coins ρ) fun V => g (wrap (ρ 5 ty).2.2.2 V)).symm.trans (Eq.symm ?_))
  exact (Law.E_map _ _ _).trans (Law.E_congr _ fun ω => congrArg g (view_eq H zero gl nl sl cap root _ ρ))
/-- The simulation lemma for the payment proof: only its two remaining premises are left. -/
theorem simulation (Ad : (prover H zero gl nl sl cap root).Adv) (tb) {γ ζ1 : ℝ} :
    let Q := prover H zero gl nl sl cap root
    |Q.val 1 (Q.mid Q.hashLeaf) Ad tb - Q.val 1 (Q.mid fun _ => Law.uniform A.Hash) Ad tb| ≤ γ →
    Q.val 0 (Q.real (some 1)) Ad tb ≤ ζ1 → |Q.val 1 (Q.real none) Ad tb - Q.val 1 (Q.sim (sim (ty := ty))) Ad tb| ≤ ζ1 + γ :=
  fun h2 h3 => MainResultsModel.simulation_bound (S := A.sys) (prover H zero gl nl sl cap root) (sim (ty := ty))
    (fun e ρ g _ => reach_property H zero gl nl sl cap root e ρ g) Ad tb h2 h3
end Fam
end FlatLedger.PaymentProof
