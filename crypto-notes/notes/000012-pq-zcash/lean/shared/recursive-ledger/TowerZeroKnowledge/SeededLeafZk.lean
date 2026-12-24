import TowerZeroKnowledge.ClosedZkTheorems
import TowerZeroKnowledge.LeafPrivateCalls
/-! Zero knowledge of the SEEDED leaf with a random function on its private tags (classical), joined to hide and closed at the built tables. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace TowerProofs
open PT CosetLeafHiding
namespace SP
variable {F K Sd Q Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
variable (P : SP F K Sd Q Msg Cell S) (N : NL F K Cell) (mk : ℕ → ℕ → Prop)
/-- the masks that exist: one symbol a mask place, one value of k a coefficient of U0 -/
abbrev Ms := ({p : Fin P.w × Fin N.kd // mk p.1 p.2} → F) × (Fin P.K1 → P.kk)
instance : Nonempty (P.Ms N mk) := ⟨0, 0⟩
noncomputable def emb (a : P.Ms N mk) : P.Mk N := (fun p => if h : mk p.1 p.2 then a.1 ⟨p, h⟩ else 0, a.2)
theorem pr_emb (W) (p : (ℕ → ℕ → F) → (Fin P.K1 → P.kk) → Prop) : (pr fun a => p (N.tab mk W (P.emb N mk a)) a.2) = pr fun ω : P.Mk N => p (N.tab mk W ω) ω.2 := by
  let φ : P.Mk N →+ P.Ms N mk := AddMonoidHom.mk' (fun ω => (fun p => ω.1 p.1, ω.2)) fun _ _ => rfl
  rw [← (unif_hom φ fun a => ⟨P.emb N mk a, Prod.ext (funext fun p => dif_pos p.2) rfl⟩).pr]
  refine congrArg pr (funext fun ω => congrArg (p · ω.2) (funext₂ fun i c => ?_))
  simp only [NL.tab]; split_ifs with h; exacts [congrArg _ (dif_pos h.2.2), rfl]
/-- a request: statement, a table that stays valid under the masks, and all else that the caller knows or picks (the word that is not hidden, code, tape body) -/
abbrev Req (X : Type) := {r : (ℕ → K) × (ℕ → ℕ → F) × X // ∀ ω : P.Mk N, N.Rel (N.bits P.w (N.tab mk r.2.1 ω)) r.1}
variable {D R V IM Dat Ky X : Type} {c b : ℕ} (o : K) (J1 : Finset (ℕ × ℕ)) (J2 : Finset ℕ) (enc : List K → Msg) (dK : Msg → ℕ → K) (eG eF : List K → Msg) (eS : List K → S) (st : Fin P.n → Fin P.t)
  (T : Ky → D × V → P.Col) (sp : P.Req N mk X → Fin (c + 1) → D → D × Dat) (mp : P.Req N mk X → D → D → D × Dat) (dat : Fin (b + 1) → P.Col × D × V → Dat)
  (dec : P.Req N mk X → (IM → D × R) → Ky × P.Ms N mk × (Fin P.n → D × V))
  (St : (ℕ → K) → Ky → (Fin P.n → D) → List (List K) → Cell)
noncomputable def lf : Lf D R V (Fin P.n) IM Dat P.Col Ky (List (List K)) (P.Ms N mk) (N.Th P.w P.t × (Fin P.K1 → P.kk)) (P.Req N mk X) (ℕ → K) c b :=
  ⟨T, sp, mp, dat, dec, (·.1.1), fun r a => P.leaf N mk r.1.2.1 0 (P.emb N mk a), fun r k d a => P.vwR N o J1 J2 eG eF eS mk r.1.1 r.1.2.1 0 (St r.1.1 k d) (P.emb N mk a),
    fun x k d => P.vwS N o J1 J2 enc dK eG eF eS st x (St x k d), fun x k d => P.opn st (P.Gd N o J1 J2 eG eF eS x) (St x k d), fun v x => P.ans v (st x)⟩
variable {P N mk o J1 J2 enc dK st} [Fintype Cell] {ε : ℝ} [Fintype D] [AddCommGroup D] [Fintype R] [AddCommGroup R] [Fintype V] [AddCommGroup V] [Fintype IM] [Fintype Dat] [Fintype Ky] [AddCommGroup Ky]
theorem zk (hP : P.OK ε) (kd : N.kd = 16 * P.H) (z : N.HZ P.w P.t mk J1 J2) (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, dK (enc m) = (m.getD · 0)) (ps : ∀ q j, st (P.ps q j) = j)
    (φ : (IM → D × R) →+ Ky × P.Ms N mk × (Fin P.n → D × V)) (s : Function.Surjective φ) (off : P.Req N mk X → _)
    (inj : ∀ r, (∀ j, Function.Injective (sp r j)) ∧ ((∀ s, Function.Injective (mp r s)) ∨ ∀ y, Function.Injective (mp r · y))) {A q n} (bd : Bd A q n) :
    (P.lf N mk o J1 J2 enc dK eG eF eS st T sp mp dat (fun r g => φ g + off r) St).adv A ≤ n * (2 * q + n * (c + 1 + (Fintype.card IM + P.n * (b + 1)))) / Fintype.card D := by
  have := Lf.zk (L := P.lf N mk o J1 J2 enc dK eG eF eS st T sp mp dat (fun r g => φ g + off r) St) φ off (fun _ _ => rfl) s inj [] (fun r k d v n => (P.pr_emb N mk _ fun f u =>
    cutT (P.Gd N o J1 J2 eG eF eS r.1.1) (St r.1.1 k d) (trace (St r.1.1 k d) (P.prover N o r.1.1 J1 J2 (P.wire eG eF eS) f (0 + ex0 u)) []) = v).trans (law hP kd z h ho hd ps _ _ _ r.2 _ v n)) (fun r k d a x => ans_ok hP h.ni.2.1 _ _ _ _ _ x) bd
  rwa [Fintype.card_fin] at this
end SP
namespace CellTableRel
open TowerField
attribute [local irreducible] instFintypeQ
variable {Cell Msg S D R V IM Dat Ky X : Type} [Fintype Cell] [Fintype D] [AddCommGroup D] [Fintype R] [AddCommGroup R] [Fintype V] [AddCommGroup V] [Fintype IM] [Fintype Dat] [Fintype Ky] [AddCommGroup Ky]
  {c c' : Coin Cell} {cb NI ZN H nr : ℕ} (inst : ℕ → ℕ) {G : ℕ → ℕ → ℕ → Lc} {o t nb r As gq mx j2 xq : ℕ} {mk : ℕ → ℕ → Prop}
  (dK : Msg → ℕ → TowerProofs.Q) (dG : Msg → ℕ → TowerField.K) (dF : Msg → ℕ → F16) (dU : S → ℕ → F16) (d0 : S → fix TowerProofs.Q 64)
/-- the two words (seed, fresh): one is the hidden x, the other is known -/
def two (h : Bool) (y x : D) : D × D := if h then (x, y) else (y, x)
theorem two_inj (h) (y : D) : Function.Injective (two h y) := fun a b e => by cases h <;> simpa [two] using e
/-- THEOREM, classical. q calls on the private tags, n adaptive attempts, each with seed OR fresh uniform and hidden (the request says which, and gives the other), any known tape.
The masks come either from a chain of three calls from (seed; fresh, data), masks f(digest, 0), or as f(seed, fresh, d), d any function of both (one idle name). b + 1 blocks a column. Every valid table is a request. -/
theorem nlK (s : Shp c c' cb NI ZN H nr G o t nb r As gq mx j2 mk) {enc : List TowerProofs.Q → Msg} (hd : ∀ m, dK (enc m) = (m.getD · 0)) (eG eF eS) (hD : Fintype.card D = 2 ^ 256) {b : ℕ} :
    let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := s.P dK dG dF dU d0
    (∀ W px, N.Rel (N.bits P.w W) px → ∀ ω : P.Mk N, N.Rel (N.bits P.w (N.tab mk W ω)) px) ∧
    ∀ (T : Ky → D × V → P.Col) (h : P.Req N mk X → Bool) (y : P.Req N mk X → D) (dat : Fin (b + 1) → P.Col × D × V → D × Dat) (dec : (IM → D × R) →+ Ky × P.Ms N mk × (Fin P.n → D × V)) (off : P.Req N mk X → _) St,
      Function.Surjective dec → let L := fun k sp mp => P.lf (c := k) N mk (Q.of 2) (J1 cb nr) (range j2) enc dK eG eF eS (fun x => (finProdFinEquiv.symm x).1) T sp mp dat (fun r g => dec g + off r) St
      (∀ (u : _ → Dat) (w : _ → Fin 2 → D × Dat) z0 A q n, Bd A q n → (L 2 (fun r => Fin.cases (fun x => ((two (h r) (y r) x).1, (two (h r) (y r) x).2, u r)) fun j x => (x, w r j)) fun _ _ x => (x, z0)).adv A ≤
        n * (2 * q + n * (3 + (Fintype.card IM + t * 2 ^ nb * (b + 1)))) / 2 ^ 256) ∧
      ∀ (d : _ → D → Dat) z0 A q n, Bd A q n → (L 0 (fun _ _ x => (x, z0)) fun r x _ => ((two (h r) (y r) x).1, (two (h r) (y r) x).2, d r x)).adv A ≤
        n * (2 * q + n * (1 + (Fintype.card IM + t * 2 ^ nb * (b + 1)))) / 2 ^ 256 := by
  intro N P
  refine ⟨fun W px R => rel_tab s.z s.hi s.col R, fun T h y dat dec off St ud => ?_⟩
  have k := fun k sp mp inj A q n bd => SP.zk (P := P) (N := N) (st := fun x => (finProdFinEquiv.symm x).1) (c := k) (A := A) (q := q) (n := n) eG eF eS T sp mp dat St (s.sp dK dG dF dU d0) rfl (hz s.z s.j s.lo) (s.nl inst) x01 hd
    (fun _ _ => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)) dec ud off inj bd
  have i : ∀ r (u : D → Dat), Function.Injective fun x => ((two (h r) (y r) x).1, (two (h r) (y r) x).2, u x) := fun r u a b e =>
    two_inj _ _ (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e))
  refine ⟨fun u w z0 A q n bd => (k _ _ _ (fun r => ⟨Fin.cases (i r _) fun _ _ _ e => congrArg Prod.fst e, .inl fun _ _ _ e => congrArg Prod.fst e⟩) A q n bd).trans (le_of_eq ?_),
    fun d z0 A q n bd => (k _ _ _ (fun r => ⟨fun _ _ _ e => congrArg Prod.fst e, .inr fun _ => i r _⟩) A q n bd).trans (le_of_eq ?_)⟩ <;>
  · rw [hD, show P.n = t * 2 ^ nb from rfl]; push_cast; norm_num
/-- 824 + 33,280 mask calls, 6 blocks -/
example : 3 + (824 + 33280 + 26 * 2 ^ 11 * (5 + 1)) = 353595 := by decide
#print axioms nlK
end CellTableRel
end TowerProofs
