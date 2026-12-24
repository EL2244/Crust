import Vrf.Vole.Proof.Quantum.Law
import Vrf.Math.Late.Proof.Books
import Vrf.Math.Late.Proof.Engine
import Vrf.Math.Tables
import Vrf.Nizk.Proof.Basic
/-! # The real world as a desk -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G α : Type} {RG : G → Type}
theorem pr_side {Z : Type} [Fintype Z] {V : Z → Type} (ν : (z : Z) → PMF (V z)) (side : Table RG) (q : World RG V Prop) :
    (Env.fixed side).Pr (aside ν q) = (mean (pi ν) fun g => mean (fixed (Math.join side g) q) ind).toReal := by
  rw [Math.fixed_pr, Math.fixed_aside, Env.law_random, Tape.lazy_eq_pi, ← mean_ind_true, mean_bind]
  simp only [Math.fixed_fill]
theorem fixed_own {Z : Type} {V : Z → Type} (side : Table RG) (g : Table V) (p : Prog Z V α) :
    fixed (Math.join side g) (own p : World RG V α) = fixed g p := Math.fixed_via _ _ _ (fun _ => rfl) p
theorem fixed_wit {Z : Type} {V : Z → Type} (side : Table RG) (g : Table V) {p : Prog G RG α} (h : NoDraw p) :
    fixed (Math.join side g) (Core.left p : World RG V α) = .pure (val side p) :=
  (Math.fixed_via _ _ side (fun _ => rfl) p).trans (fixed_eq_val _ h)
theorem fixed_via_law {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (g : Table A') (h : (x : Q) → Prog Q' A' (A x)) (p : Prog Q A α) :
    fixed g (p.via h) = (lawWith (fun x (_ : Unit) => (fixed g (h x)).map (·, ())) p ()).map Prod.fst := by
  induction p with
  | ret a => simp [Prog.via, fixed, lawWith, PMF.pure_map]
  | draw d k ih => simp only [Prog.via, fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    refine (Math.fixed_seq ..).trans ?_
    simp only [lawWith, PMF.map_bind, PMF.bind_map, ih]; rfl
namespace Kit
variable (κ : Kit R X ζ)
abbrev Wit0 (R : Rel S.K S.Wit S.Pad) := R.St → Option (Bits S.Wit × R.Say)
abbrev Note (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) := X.Sent × Bits S.Wit × R.Say
abbrev Out' := Out (Pt.Ans (R := R) (X := X)) (Proof κ.O) X.Salt
def nonce : PMF X.Sent := match κ.co with | .derived r | .keyed r _ => .pure r | .fresh => unif _
def salt (g : Tab X R) (s : R.St) (r : X.Sent) : X.Salt := val g (κ.O.salt s r)
def pick (wit : Wit0 R) (g : Tab X R) (s : R.St) : PMF (Option (X.Salt × Note R X)) :=
  (wit s).elim (.pure none) fun y => κ.nonce.map fun r => some (κ.salt g s r, r, y)
/-- A request picks its salt, and f serves it. -/
def serving (wit : Wit0 R) (f : Tab X R → R.St → X.Salt → Note R X → PMF κ.Out') (g : Tab X R) (s : R.St) : PMF κ.Out' :=
  (κ.pick wit g s).bind fun y => y.elim (.pure ⟨none, none, fun _ => none, False⟩) fun y => f g s y.1 y.2
def given (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) : κ.Out' :=
  ⟨val g (κ.rest (s, r.2.2) r.2.1 r.1 σ k), some σ, fun _ => none, False⟩
/-- The real prover with fresh coins. -/
def fresh (wit : Wit0 R) := κ.serving wit fun g s σ r => (unif κ.Coin).map (κ.given g s σ r)
/-- The law of the coins under the key k. -/
def coinLaw (g : Tab X R) (k : X.Key) (s : R.St) (σ : X.Salt) (w : Bits S.Wit) : PMF κ.Coin :=
  fixed g ((hashed κ.T κ.e κ.C κ.sa (κ.co.rekey k)).coins s σ w)
def keyedBy (wit : Wit0 R) (key : R.St → X.Key) := κ.serving wit fun g s σ r => (κ.coinLaw g (key s) s σ r.2.1).map (κ.given g s σ r)
variable {κ} [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε)
omit [Fintype (Pt R X)] in
theorem search_key (co h reveal l) : ζ.search (hashed κ.T κ.e κ.C κ.sa co) h reveal l = ζ.search κ.O h reveal l := by
  induction l with
  | nil => exact (ζ.search_nil ..).trans (ζ.search_nil κ.O ..).symm
  | cons i l ih => rw [ζ.search_cons, ih]; exact (ζ.search_cons κ.O ..).symm
omit [Fintype (Pt R X)] in
theorem search_co {κ : Kit R X} (co h reveal l) : (hashed κ.T κ.e κ.C κ.sa co).search h reveal l = κ.O.search h reveal l :=
  search_key (κ := κ) co h reveal l
include ok
theorem fixed_rekeyed (g : Tab X R) (k : X.Key) (s y) : fixed g (ζ.rekeyed (T := κ.T) (e := κ.e) (C := κ.C) (sa := κ.sa) (co := κ.co) k (s, y.2) y.1) =
    κ.nonce.bind fun r => (κ.coinLaw g k s (κ.salt g s r) y.1).map fun c => (κ.given g s (κ.salt g s r) (r, y) c).reply := by
  let κ' : Kit R X ζ := { κ with co := κ.co.rekey k, A := ⟨fun _ _ => none, fun _ _ _ => none⟩ }
  have n : fixed g κ'.O.nonce = κ.nonce := by
    unfold nonce; simp only [κ', O, hashed]; cases κ.co <;> first | rfl | exact PMF.bind_pure _
  rw [Ending.rekeyed, fixed_map]
  erw [κ'.prove_eq]
  erw [fixed_bind, n, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  erw [fixed_bind_val _ (κ'.plainO.salt _ _), fixed_bind, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun c => ?_)
  erw [fixed_eq_val _ (noDraw_rest (κ := κ') ok _ _ _ _), PMF.pure_map]
  refine congrArg PMF.pure ?_
  simp only [given, rest, val_bind, val_map, Option.map_map]
  erw [front_val (κ := κ'), front_val (κ := κ), search_key (κ := κ) (κ.co.rekey k)]
  rfl
/-- The real world with the keys key, at a fixed side table. -/
theorem real_desk (side : Table RG) (wit : Wits R RG) (hw : wit.Valid) (key : R.St → X.Key) (g : Tab X R)
    (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) :
    mean (fixed (Math.join side g) (p.via (proving wit fun x => ζ.rekeyed (key x.1) x))) ind =
      mean (lawWith (desk side κ.co.once g (κ.keyedBy (fun s => val side (wit s)) key g)) p []) fun r => ind r.1 := by
  set f := κ.keyedBy (fun s => val side (wit s)) key g
  have rep (s u) : fixed (Math.join side g) (proving wit (fun x => ζ.rekeyed (T := κ.T) (e := κ.e) (C := κ.C) (sa := κ.sa) (co := κ.co)
      (key x.1) x) (.prove s u)) = (f s).map (·.reply) := by
    simp only [proving, f, keyedBy, serving, pick]
    rw [fixed_bind, fixed_wit side g (hw s).1, PMF.pure_bind]
    cases val side (wit s) with
    | none => simp [PMF.pure_map]
    | some y =>
      simp only [Option.elim_some, fixed_own, fixed_rekeyed ok]
      exact ext_mean fun φ => by
        simp only [mean_bind, mean_map, Option.elim_some]
  have det (h : κ.co.once) (s) : ∃ y, f s = .pure y := by
    simp only [f, keyedBy, serving, pick, nonce, coinLaw]
    cases val side (wit s) with
    | none => exact ⟨_, PMF.pure_bind ..⟩
    | some y =>
      revert h
      cases κ.co with
      | fresh => exact False.elim
      | _ =>
        intro _
        simp only [Option.elim_some, PMF.pure_map, PMF.pure_bind]
        erw [fixed_eq_val _ (noDraw_map _ (noDraw_call _)), PMF.pure_map]
        exact ⟨_, rfl⟩
  have empty (s) : ∀ y ∈ (f s).support, y.writes = fun _ => none := fun y hy => by
    obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    cases a with
    | none => rw [(PMF.mem_support_pure_iff ..).1 hy]
    | some a => obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  rw [fixed_via_law, mean_map]
  refine (through (fun _ => ()) (Inv := fun l => ∀ y ∈ l, y.2 ∈ (f y.1).support) (fun x l i r hr => ?_) (fun x l i ψ => ?_) p
    (fun r => ind r.1) [] (by simp)).symm
  · cases x with
    | prove s u =>
      simp only [desk] at hr
      split at hr
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
      · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact List.forall_mem_cons.2 ⟨hb, i⟩
    | _ => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
  · cases x with
    | other x => simp [desk, proving, fixed, call, PMF.pure_map, Math.join]
    | hash z =>
      have : l.findSome? (·.2.writes z) = none := List.findSome?_eq_none_iff.2 fun y hy => by rw [empty _ _ (i y hy)]
      simp [desk, proving, fixed, call, PMF.pure_map, Math.join, view, this]
    | prove s u =>
      rw [rep, desk]
      split
      · next y e =>
        have := List.find?_some e
        replace this := of_decide_eq_true this
        obtain ⟨a, ha⟩ := det this.1 s
        have hy := i y (List.mem_of_find?_eq_some e)
        rw [this.2, ha, PMF.mem_support_pure_iff] at hy
        simp [ha, hy, PMF.pure_map]
      · simp [mean_map]
end Kit
end Vrf.Vole
