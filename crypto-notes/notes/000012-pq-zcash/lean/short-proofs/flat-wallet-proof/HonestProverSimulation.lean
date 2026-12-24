import HonestFrontProver

/-! Zero knowledge of the proof system on the protocol tree: honest prover, acceptance on Good coins, one simulator. -/
open Finset Polynomial
namespace SampledLists.FlatSoundness.HonestLayersModel
open Pt Module MaskedFront BuiltInstances FlatHiding PinProtocolCounts Fold
open UniformProbability (Pr)
variable {K G Row Z Pp I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype G] [DecidableEq G]
  [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype Pp] [DecidableEq Pp] [Fintype I] {l hc f : ℕ}

variable {F R J Ω X Qs U ι S0 : Type} [Field F] [Fintype F] [Algebra F K] [Fintype R] [DecidableEq R] [Fintype J]
  [DecidableEq J] [Fintype Ω] [Fintype Qs] [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] {m n q lh : ℕ}
variable [Algebra Z2 F] [IsScalarTower Z2 F K] {Dt : Type} [Fintype Dt]
/-- Shape, pins, queries, layout.  Rows: Dt (data and pad rows), R, P_0..3; Pd = the pad symbols. -/
structure Lo (S : Shape F K G Row Z I R X U l hc m n) (J Ω Qs ι Dt : Type) [Fintype J] (q lh : ℕ) where
  ξ : Ω → J → K
  φ : Ω → J → R → K
  pos : Qs → Finset F
  pt : Qs → Fin q → F
  ka : Basis (Fin 4) F K
  r4 : R ↪ (Fin lh → Fin 4)
  x : ι → F
  loc : F → ι
  hloc : ∀ Q t, x (loc (pt Q t)) = pt Q t
  ρ : Dt ⊕ Unit ⊕ Fin 4 ≃ R
  rR : ρ (.inr (.inl ())) = S.rR
  φP : ∀ ω j a, φ ω j (ρ (.inr (.inr a))) = ka a
  Pd : Finset (R × Fin (2 ^ m) × Fin n)
  pd : ∀ p ∈ Pd, ∃ i, p.1 = ρ (.inl i)
  cell : ∀ c z a, S.cl c z = some a → a.1 ∉ Pd ∧ ∃ i, a.1.1 = ρ (.inl i)
  pl : ∀ i, LI l (S.τ0.T i).h (S.τ0.T i).n → R × Fin (2 ^ m) × Fin n
  tp : ∀ i < 4, TPads (S.τ0.T i) (pl i)
  inP : ∀ i, Sum.elim (frPl S.τ0 pl) S.yi i ∈ Pd
  dis : Function.Injective (Sum.elim (frPl S.τ0 pl) S.yi)
  m4 : 4 ≤ 2 ^ m
  q1 : 1 ≤ q
  qm : q + 1 ≤ 2 ^ m
  qn : q + 4 ≤ 4 * n
  hp : 2 * Fintype.card J ≤ 4 * 2 ^ m * n + 2

namespace Lo
set_option linter.defProp false
variable {S : Shape F K G Row Z I R X U l hc m n} (L : Lo S J Ω Qs ι Dt q lh)
noncomputable abbrev D := S.fd L.ξ L.φ L.pos
abbrev κ (_ : Lo S J Ω Qs ι Dt q lh) := 4 * 2 ^ m * n + (q + 1) - 1
abbrev Ix (_ : Lo S J Ω Qs ι Dt q lh) := FI S.τ0 ⊕ Fin 7
noncomputable def mid (st : X) : Sg K (FC S.τ0 × (Fin 7 → K)) L.Ix Unit L.D.St := (frSg (S.τ st)).seq (fbSg L.D)
lemma tp' (st) : ∀ i < 4, TPads ((S.τ st).T i) (L.pl i) := fun i e => { L.tp i e with }
lemma fr_t (τ : Tab K G Row Z Pp I l hc) : (frSg τ).t () = τ.fr.run := rfl
lemma mid_t (st ω y) : L.D.xp.mid st ω y = (L.mid st).t () := by
  have a : ∀ D : FD Z2 F R J K Ω X (Out K Row Z (R × Fin (2 ^ m) × Fin n) hc) Qs U (2 ^ m) n 7,
    D.xp.mid st ω y = (D.P0.mid st ω y).bind (fbSg D).t := fun _ => rfl
  rw [a, (S.fmt L.ξ L.φ L.pos).mid]
  exact congrArg (Pt.bind · (fbSg L.D).t) (fr_t (S.τ st)).symm
noncomputable instance : Fintype L.Ix := Fintype.ofFinite _
noncomputable def midHon {st om} (r : (S.τ st).Rel (S.bits om) om) :
    Hon (L.mid st) (Sum.elim (frPl S.τ0 L.pl) S.yi) (fun _ _ => True) fun pad s =>
      s.2.2 = ∑ p, L.D.B.wt s.2.1 (L.D.W s.1 p) * om p + ∑ p, L.D.pw s.1 p * pad p +
        ∑ β, wF L.D β (s.2.1 β) (pad (L.D.yi β)) :=
  ((frHon (L.tp' st) r).imp (fun _ _ => id) fun pad o h => h.trans (by
    have := (S.fmt L.ξ L.φ L.pos).tv o fun i c =>
      aeval L.D.t0 (∑ j, (L.D.br (om (i, c, j))).comp L.D.sg * L.D.Xj j + (0 : F[X]).comp L.D.sg * (0 : R → Fin (2 ^ m) → F[X]) i c)
    unfold FD.tv Out.tv at this
    rw [L.D.sym_honest om (by simp)] at this
    exact (add_zero _).trans (congrArg (· + _) (add_right_cancel (add_right_cancel this)).symm))).seq
    (fbHon L.D le_rfl om)
/-- all coins of a run -/
structure Cn where
  ω : Ω
  cf : FC S.τ0 × (Fin 7 → K)
  ζ : K
  c : (J → K) × Rt L.D.xp.T ζ
  Q : Qs
  gm : K
  e : Fin lh → K
/-- front elements, h, y', opened columns, y, z (as a function on F) -/
abbrev Vw (ζ : K) := (L.Ix → K) × F[X] × Rt L.D.xp.T ζ × (Fin q → R → F) × (J → K) × (F → F)
abbrev Tt (_ : Lo S J Ω Qs ι Dt q lh) := Tb F Dt (Fin 4) (2 ^ m)
def ci (k : Fin 4) : Fin (2 ^ m) := k.castLE L.m4
noncomputable def la : F[X] →+ K := L.D.la0.toAddMonoidHom.comp (aeval L.D.t0).toAddMonoidHom
noncomputable def Ok (_ : Lo S J Ω Qs ι Dt q lh) : Submodule F (Fin (2 ^ m) → F[X]) :=
  Submodule.pi Set.univ fun c => degreeLT F (if (c : ℕ) < q + 1 then 4 * n + 1 else 4 * n)
/-- tails M t_ic (c < ta), R with la0(be R) = 0, P_0..3, all rows of degree < k -/
def Msk := {g : L.Tt // g ∈ (Submodule.pi Set.univ fun _ => L.Ok).prod
    (L.Ok.prod (Submodule.pi Set.univ fun _ => degreeLT F (L.κ + 1))) ∧
  (∀ i c, ∃ t, g.1 i c = (minpoly F S.et).comp (XX F n) * C t ∧ (q + 1 ≤ c → t = 0)) ∧
  L.la (XX F (4 * n - 1) * g.2.1 (L.ci 1) + g.2.1 (L.ci 2) + XX F 4 * g.2.1 (L.ci 3)) = 0}
/-- cells from the witness, pads from μ -/
def arr (om : R × Fin (2 ^ m) × Fin n → K) (μ : L.Pd → K) (p : R × Fin (2 ^ m) × Fin n) : K :=
  if h : p ∈ L.Pd then μ ⟨p, h⟩ else om p
noncomputable def rv (k : K) : Fin (2 ^ m) → F[X] := Pi.single (L.ci 2) ((L.D.br k).comp L.D.sg * Polynomial.X ^ (n - 1))
/-- data and pad rows, one R with del = 0 -/
noncomputable def base (a : R × Fin (2 ^ m) × Fin n → K) : L.Tt :=
  (fun i => cpt L.D a (L.ρ (.inl i)), L.rv (∑ β, wF L.D β 0 (a (S.yi β))), 0)
noncomputable def row (g : L.Tt) (r : R) : F[X] := (L.ρ.symm r).elim (fun i => asmX L.D.xp.T L.D.xp.Xc (g.1 i))
  (Sum.elim (fun _ => asmX L.D.xp.T L.D.xp.Xc g.2.1) g.2.2)
noncomputable def yy (g : L.Tt) (ω : Ω) (j : J) : K := ∑ r, L.φ ω j r * aeval (L.ξ ω j) (L.row g r)
noncomputable def hh (g : L.Tt) (s : L.D.St) : F[X] :=
  ∑ i, ∑ c, L.D.BF s (L.ρ (.inl i)) c * g.1 i c + ∑ c, L.D.BF s S.rR c * g.2.1 c
noncomputable def y' (g : L.Tt) (s : L.D.St) (ζ : K) : Rt L.D.xp.T ζ := ∑ r, L.D.xp.psi s ζ r * aeval (th _ ζ) (L.row g r)
noncomputable def zz (g : L.Tt) (ω : Ω) (s : L.D.St) (ζ : K) (c : (J → K) × Rt L.D.xp.T ζ) (u : F) : F :=
  L.ka.coord 0 (L.D.xp.Tv ω (L.yy g ω) s ζ (L.y' g s ζ) c u fun r => (L.row g r).eval u)
noncomputable def vw (st : X) (c : L.Cn) (ms : L.Ix → K) (g : L.Tt) : L.Vw c.ζ :=
  let s := (L.mid st).out () c.cf ms
  (ms, L.hh g s, L.y' g s c.ζ, fun t r => (L.row g r).eval (L.pt c.Q t), L.yy g c.ω, L.zz g c.ω s c.ζ c.c)
/-- the honest view: witness array om, masks o -/
noncomputable def view {st om} (r : (S.τ st).Rel (S.bits om) om) (c : L.Cn) (o : (L.Pd → K) × L.Msk) : L.Vw c.ζ :=
  L.vw st c ((L.midHon r).hm (L.arr om o.1) () c.cf) (L.base (L.arr om o.1) + o.2.1)
noncomputable def coef (z : F → F) : Fin L.κ → F := Classical.epsilon fun a => ∀ u, ∑ d : Fin L.κ, u ^ (d : ℕ) * a d = z u
/-- V's B side on the whole cube -/
structure Bs where
  f : Ω → (J → K) → L.D.St → ∀ ζ : K, Rt L.D.xp.T ζ → (J → K) × Rt L.D.xp.T ζ → F → (Fin lh → Fin 4) → K
  h : ∀ ω y s ζ y' c x i, f ω y s ζ y' c x (L.r4 i) = L.D.xp.Cv ω y s ζ y' c x (some i)
variable (Bx : L.Bs)
def exHelper (ω y s ζ y' c) (x : Fin q → F) (w gm) := iter_str _ _ (fun _ => w6) (fun _ _ _ _ => rfl) _ _
  (L.D.xp.helperY le_rfl L.r4.injective Bx.h ω y s ζ y' c x w gm).compl
open Classical in
/-- the transcript after the oracle, from statement, coins and view only -/
noncomputable def enc (st : X) (c : L.Cn) (v : L.Vw c.ζ) : List Ev :=
  let s := (L.mid st).out () c.cf v.1
  ⟨_, _, v.2.2.2.2.1, ()⟩ :: ((L.mid st).enc () c.cf v.1 ++ ⟨_, _, v.2.1, c.ζ⟩ :: if c.ζ ∈ L.D.xp.Zs then
    ⟨_, _, v.2.2.1, c.c⟩ :: ⟨_, _, L.coef v.2.2.2.2.2, c.Q⟩ ::
    ⟨_, _, (fun t => L.loc (L.pt c.Q t), fun t => L.D.xp.Tv c.ω v.2.2.2.2.1 s c.ζ v.2.2.1 c.c (L.pt c.Q t) (v.2.2.2.1 t)),
      c.gm⟩ :: (evs c.e ((L.exHelper Bx c.ω v.2.2.2.2.1 s c.ζ v.2.2.1 c.c (L.pt c.Q) v.2.2.2.1 c.gm).choose c.e + 0) ++ []) else [])
/-- coins only -/
structure Good (c : L.Cn) : Prop where
  hx : (frSg S.τ0).gd c.cf.1
  he : ∀ β, c.e β ≠ 0
  hζ : c.ζ ∈ Aset K
  ξi : Function.Injective (L.ξ c.ω)
  ξg : ∀ j, Gen F (L.ξ c.ω j) 2
  xi : Function.Injective fun t => (sb F m).eval (L.pt c.Q t)
  unit : IsUnit (aeval c.ζ (XX F (4 * n - 1)) • aeval (th (sb F m) c.ζ) (Xd F m 1) + aeval (th (sb F m) c.ζ) (Xd F m 2) +
    aeval c.ζ (XX F 4) • aeval (th (sb F m) c.ζ) (Xd F m 3))
  ga : ∃ a, (cmp (L.ka.coord 0 ∘ₗ LinearMap.mulLeft F (L.ka a)) (P (L.ξ c.ω) univ c.c.1)).degree + 1 = Fintype.card J
  gcd : ∃ u : Fin 4 → F[X], ∑ a, cmp (L.ka.coord 0 ∘ₗ LinearMap.mulLeft F (L.ka a)) (P (L.ξ c.ω) univ c.c.1) * u a = 1

variable {L} {c : L.Cn} (g : L.Good c)
noncomputable def Good.H : HP F K Dt (Fin 4) (Fin q) J (2 ^ m) :=
  have : Module.Finite F K := Module.Finite.of_finite
  have sm := spec_M L.D.hsg (et := S.et) (by rw [S.hK]; omega) (S.hK ▸ A_gen S.hF S.hK S.het)
  have := S.hn; have := L.q1
  { T := L.D.xp.T, hT := L.D.xp.hT, Xc := L.D.xp.Xc, hX := L.D.xp.hX, Xs := L.D.xp.Xs, hS := L.D.xp.hS
    E := 4 * n, ta := q + 1, κ := L.κ, hk := by rw [← mul_assoc, mul_comm _ 4]; rfl
    ta_le := L.qm, q_le := by simp, hE2 := by rw [S.hK]; omega, hEq := by simpa [S.hK] using L.qn
    hp := by have := L.hp; simp only [Fintype.card_fin, κ]; omega
    M := (minpoly F S.et).comp (XX F n), hM := S.hK ▸ sm.1, hM0 := sm.2.1, la0 := L.la, la0M := sm.2.2.1
    c0 := L.ci 0, c1 := L.ci 1, c2 := L.ci 2, c3 := L.ci 3, h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl
    ta2 := by omega, be1 := XX F (4 * n - 1), be3 := XX F 4, d1 := by rw [(XX_deg _).2]; omega
    d3 := by rw [(XX_deg _).2, S.hK], D2 := by rw [S.hK]; omega, ka := L.ka, ξ := L.ξ c.ω, ξi := g.ξi, ξg := g.ξg
    φ := fun j r => L.φ c.ω j (L.ρ r), φP := L.φP _, ζ := c.ζ, ζg := S.hK ▸ A_gen S.hF S.hK g.hζ
    γ := c.c.1, δ := c.c.2, pr := L.ka.coord 0, x := L.pt c.Q, xi := g.xi, unit := g.unit
    a0 := g.ga.choose, ga0 := g.ga.choose_spec, gcd := g.gcd }
lemma unplaced_weight_zero (s p) (h : p ∈ L.Pd ∨ ∀ i, p.1 ≠ L.ρ (.inl i)) (x) : L.D.B.wt x (L.D.W s p) = 0 := by
  have : L.D.W s p = 0 := funext fun u => sum_eq_zero fun c _ => sum_eq_zero fun z _ => ite_eq_right fun e =>
    h.elim (L.cell _ _ _ e).1 fun k => let ⟨i, j⟩ := (L.cell _ _ _ e).2; k i j
  simp [this, BitD.wt, BitD.ga]
lemma ok_cpt (k : K) {p : F[X]} (h : p.natDegree < n) : (L.D.br k).comp L.D.sg * p ∈ degreeLT F (4 * n) :=
  lt_nat (natDegree_mul_le.trans_lt (by
    have : _ ≤ 3 * n := Nat.mul_le_mul_right n (L.D.hdb k)
    rw [natDegree_comp, L.D.hsg.deg]; omega))
include g
lemma Good.inv (st ms) : ((L.mid st).out () c.cf ms).1.ok ∧ ∀ p ∉ L.Pd, ((L.mid st).out () c.cf ms).1.pw p = 0 :=
  fr_inv (L.tp' st) (Pd := (· ∈ L.Pd)) (fun i => L.inP (.inl i)) () c.cf.1 _ g.hx trivial
lemma Good.gd (st) : (L.mid st).gd c.cf := ⟨g.hx, trivial⟩
attribute [local irreducible] mid midHon
lemma Good.Bw (st ms r d j) : L.D.Bw ((L.mid st).out () c.cf ms) (L.ρ (.inr r), d, j) = 0 := by
  have n : (L.ρ (.inr r), d, j) ∉ L.Pd := fun e => by simpa using L.pd _ e
  rw [FD.Bw, unplaced_weight_zero _ _ (.inr (by simp)), show L.D.pw ((L.mid st).out () c.cf ms).1 _ = 0 from (g.inv st ms).2 _ n,
    sum_eq_zero fun β _ => ite_eq_right fun (e : L.D.yi β = (L.ρ (.inr r), d, j)) => n (e ▸ show L.D.yi β ∈ _ from L.inP (.inr β))]
  simp
lemma Good.BF (st ms r d) : L.D.BF ((L.mid st).out () c.cf ms) (L.ρ (.inr r)) d = L.D.be (L.ρ (.inr r)) d := by
  have : L.D.br 0 = 0 := by_contra fun z => (A_gen S.hF S.hK S.het _ z (Nat.lt_succ_of_le (L.D.hdb 0))).ne_zero (L.D.hbr 0)
  simp [FD.BF, g.Bw, this]
omit g in
lemma be_sum {V : Type} [AddCommMonoid V] (t : F[X] → Fin (2 ^ m) → V) (h : ∀ d, t 0 d = 0) :
    ∑ d, t (L.D.be S.rR d) d = t (XX F (4 * n - 1)) (L.ci 1) + t 1 (L.ci 2) + t (XX F 4) (L.ci 3) := by
  rw [← Fintype.sum_ite_eq' (L.ci 1) (t _), ← Fintype.sum_ite_eq' (L.ci 2) (t _), ← Fintype.sum_ite_eq' (L.ci 3) (t _),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  show t (if S.rR = S.rR then (if d.1 = 1 then _ else if d.1 = 2 then 1 else if d.1 = 3 then _ else 0) else 0) d = _
  simp only [Fin.ext_iff, ci, Fin.val_castLE, ite_true]
  split_ifs <;> simp_all
omit g in
lemma be0 (r d) (h : r ≠ .inr (.inl ())) : L.D.be (L.ρ r) d = 0 := ite_eq_right fun e => h (L.ρ.injective (e.trans L.rR.symm))
noncomputable def B (L : Lo S J Ω Qs ι Dt q lh) (st) (c : L.Cn) (ms) (i : Dt) := L.D.BF ((L.mid st).out () c.cf ms) (L.ρ (.inl i))
omit g in
lemma B_deg (st ms i d) : (L.B st c ms i d).natDegree < 4 * n :=
  (L.D.BF_deg ..).trans_lt (show 4 * n - 1 < _ by have := S.hn; omega)
lemma Good.vw (st ms t) : L.vw st c ms t = (ms, g.H.h (L.B st c ms) t, g.H.y' (L.B st c ms) t,
    fun s r => g.H.col t s (L.ρ.symm r), g.H.y t, g.H.z (L.B st c ms) t) := by
  have r0 : ∀ r, L.row t r = g.H.row t (L.ρ.symm r) := fun r => by
    unfold row; rcases L.ρ.symm r with _ | _ | _ <;> rfl
  have r1 : ∀ r, L.row t (L.ρ r) = g.H.row t r := by simp [r0]
  have ps : ∀ r, L.D.xp.psi ((L.mid st).out () c.cf ms) c.ζ (L.ρ r) = g.H.ψ (L.B st c ms) r := fun r => by
    show ∑ d, ((L.D.BF _ _ d).map _).eval _ • _ = _
    simp only [eval_map_algebraMap]
    rcases r with i | ⟨⟨⟩⟩ | a
    · rfl
    · simp only [L.rR ▸ g.BF st ms (.inl ()), L.rR]
      rw [be_sum (fun p d => aeval c.ζ p • aeval (th L.D.xp.T c.ζ) (L.D.xp.Xs d)) (by simp), map_one, one_smul]; rfl
    · simp only [g.BF, be0 (L := L) (.inr (.inr a)) _ (by simp), map_zero, zero_smul, sum_const_zero]; rfl
  have e1 : L.yy t c.ω = g.H.y t := funext fun j => by
    rw [yy, ← L.ρ.sum_comp]; simp only [r1]; rfl
  have e2 : L.y' t ((L.mid st).out () c.cf ms) c.ζ = g.H.y' (L.B st c ms) t := by
    rw [y', ← L.ρ.sum_comp]; simp only [r1, ps]; rfl
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext e2 (Prod.ext (funext₂ fun s r => congrArg _ (r0 r)) (Prod.ext e1
    (funext fun u => ?_)))))
  · show L.hh _ _ = _
    simp only [hh, L.rR ▸ g.BF st ms (.inl ())]
    rw [be_sum (fun p d => p * t.2.1 d) (by simp), one_mul]; rfl
  · show L.zz _ _ _ _ _ _ = HP.z _ _ _ _
    rw [HP.z, res_quo _ _ ((gen_th _ g.H.ζg).unit g.H.D2 u), zz, e1, e2]
    simp only [XP.Tv, ← L.ρ.sum_comp, r1, ps, quo, Ring.inverse_eq_inv', ← div_eq_mul_inv]
    rfl
lemma Good.rv (k) : L.rv k ∈ g.H.Ok ∧ g.H.la0 (g.H.hR (L.rv k)) = k := by
  obtain ⟨-, -, -, n1, -, n3⟩ := g.H.cne
  have := S.hn
  refine ⟨g.H.ok_of fun d => ?_, ?_⟩
  · rw [Lo.rv, Pi.single_apply]
    split_ifs; exacts [ok_cpt _ (by simp; omega), zero_mem _]
  · rw [HP.hR, Lo.rv, Pi.single_eq_of_ne (show g.H.c1 ≠ L.ci 2 from n1), Pi.single_eq_of_ne (show g.H.c3 ≠ L.ci 2 from n3.symm),
      mul_zero, mul_zero, zero_add, add_zero, show g.H.c2 = L.ci 2 from rfl, Pi.single_eq_same]
    show L.D.la0 (aeval L.D.t0 _) = _
    rw [map_mul, aeval_cmp, L.D.hbr, ← Algebra.smul_def, map_smul, map_pow, aeval_X, FD.la0, Fold.co_pow _ _ _ _ (by omega)]
    simp
lemma Good.chk {st om} (r : (S.τ st).Rel (S.bits om) om) (μ) {ms} (h : (L.midHon r).hm (L.arr om μ) () c.cf = ms) :
    g.H.la0 (g.H.h (L.B st c ms) (L.base (L.arr om μ))) = ((L.mid st).out () c.cf ms).2.2 := by
    subst h
    refine Eq.trans ?_ ((L.midHon r).val (L.arr om μ) () c.cf (g.gd st) trivial).symm
    have z := g.Bw st ((L.midHon r).hm (L.arr om μ) () c.cf)
    rw [HP.h, map_add, show g.H.la0 (g.H.hR (L.base _).2.1) = _ from (g.rv _).2]
    simp only [map_sum, B, base]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun d _ => show g.H.la0 _ = _ from la_cpt L.D _ _ _ d (be0 _ _ (by simp))]
    generalize (L.mid st).out _ _ _ = s at z ⊢
    have e : ∑ p, L.D.Bw s p * L.arr om μ p = ∑ p, L.D.B.wt s.2.1 (L.D.W s.1 p) * om p +
        ∑ p, L.D.pw s.1 p * L.arr om μ p + ∑ β, s.2.1 β * L.arr om μ (L.D.yi β) := by
      simp only [FD.Bw, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true]
      congr 2
      refine sum_congr rfl fun p _ => ?_
      unfold arr
      split_ifs with k
      · rw [unplaced_weight_zero _ _ (.inl k), zero_mul, zero_mul]
      · rfl
    rw [Fintype.sum_prod_type, ← L.ρ.sum_comp, Fintype.sum_sum_type] at e
    simp only [Fintype.sum_prod_type (α₁ := Fin (2 ^ m)), z, zero_mul, sum_const_zero, add_zero] at e
    simp only [wF, zero_mul, sum_sub_distrib, sum_const_zero]
    rw [e]
    exact (add_assoc _ _ _).trans (congrArg _ (by rw [zero_sub, ← sub_eq_add_neg]; rfl))

noncomputable def Good.pv {st om} (r : (S.τ st).Rel (S.bits om) om) :
    g.H.Pv (L.B st c) (fun ms => ((L.mid st).out () c.cf ms).2.2) (L.Pd → K) where
  msg μ := (L.midHon r).hm (L.arr om μ) () c.cf
  base μ := L.base (L.arr om μ)
  ok μ := ⟨fun i _ => g.H.ok_of fun d => show cpt _ _ _ d ∈ degreeLT F (4 * n) from Submodule.sum_mem _ fun (j : Fin n) _ => ok_cpt (L := L) _ ((XX_deg j).2.trans_lt j.2),
    (g.rv _).1, zero_mem _⟩
  chk μ := g.chk r μ rfl

omit g in
lemma Pr_drop {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B] (p : A × C → Prop) :
    Pr (fun o : (A × B) × C => p (o.1.1, o.2)) = Pr p := by
  have k : ∀ f : A × C → ℚ, Ex (fun o : (A × B) × C => f (o.1.1, o.2)) = Ex f := fun f => by
    have : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Ex, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.card_prod, Nat.cast_mul]
    rw [mul_comm (Fintype.card A : ℚ), mul_assoc, mul_div_mul_left _ _ this]
  rw [Pr_eq_Ex, Pr_eq_Ex, ← k]
omit g in
variable (L c) in
/-- The simulator reads the statement and the coins. It draws the padded elements uniformly, takes zero data and pad
rows and a row R that passes the check on h, adds masks as the honest prover does, and computes the rest of the view. -/
noncomputable def sim (st : X) (o : (L.Ix → K) × L.Msk) : L.Vw c.ζ :=
  L.vw st c o.1 ((0, L.rv ((L.mid st).out () c.cf o.1).2.2, 0) + o.2.1)
/-- **Zero knowledge on the tree**: for Good coins the simulator has the law of every honest view -/
theorem simulates (st : X) [Fintype L.Msk] (om) (r : (S.τ st).Rel (S.bits om) om) (p : L.Vw c.ζ → Prop) :
    Pr (fun o => p (L.view r c o)) = Pr fun o => p (L.sim c st o) := by
  classical
  let pl : L.Ix → L.Pd := fun i => ⟨_, L.inP i⟩
  have pi : Function.Injective pl := fun a b e => L.dis (congrArg Subtype.val e)
  let Fl := {p // p ∉ Set.range pl} → K
  have : Fintype Fl := Fintype.ofFinite _
  let sm : g.H.Pv (L.B st c) (fun ms => ((L.mid st).out () c.cf ms).2.2) ((L.Ix → K) × Fl) :=
    ⟨Prod.fst, fun m => (0, L.rv ((L.mid st).out () c.cf m.1).2.2, 0), fun m => ⟨zero_mem _, (g.rv _).1, zero_mem _⟩,
      fun m => Eq.trans (by simp [HP.h]) (g.rv _).2⟩
  rw [← Pr_drop (B := Fl) fun o => p (L.sim c st o)]
  have bj : Function.Bijective fun μ : L.Pd → K => (((g.pv r).msg μ, fun a => μ a.1) : _ × Fl) :=
    (Function.Injective.bijective_of_finite (f := ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range pl) _).trans
      (.prodCongr ((Equiv.ofInjective pl pi).arrowCongr (.refl K)).symm (.refl _))).symm ∘ _)
      ((Equiv.injective _).comp fun μ μ' e => funext fun a => by
        by_cases k : a ∈ Set.range pl
        · obtain ⟨i, rfl⟩ := k
          exact (dite_eq_left (L.inP i)).symm.trans (((L.midHon r).inj _ _ () c.cf (g.gd st) (congrArg Prod.fst e) i).trans
            (dite_eq_left (L.inP i)))
        · exact congrFun (congrArg Prod.snd e) ⟨a, k⟩)).of_comp_left (Equiv.injective _)
  have := HP.law (B_deg st) (g.pv r) sm (.ofBijective _ bj) (fun _ => rfl) fun v =>
    p (v.1, v.2.1, v.2.2.1, fun s r => v.2.2.2.1 s (L.ρ.symm r), v.2.2.2.2)
  let e : L.Msk ≃ g.H.Mask := ⟨fun a => ⟨a.1, a.2⟩, fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Pr_equiv ((Equiv.refl _).prodCongr e), ← Pr_equiv ((Equiv.refl ((L.Ix → K) × Fl)).prodCongr e)] at this
  simp only [view, sim, g.vw]
  simp only [HP.Pv.view, HP.view, Good.pv, sm] at this ⊢
  exact this
lemma Good.acc {st om} (r : (S.τ st).Rel (S.bits om) om) (o : (L.Pd → K) × L.Msk) {ms t s}
    (hM : (L.midHon r).hm (L.arr om o.1) () c.cf = ms) (ht : L.base (L.arr om o.1) + o.2.1 = t)
    (hs : (L.mid st).out () c.cf ms = s) :
    ((L.hh t s).map (algebraMap F K)).natDegree ≤ 8 * n - 1 ∧ s.1.ok ∧ L.D.la0 (aeval L.D.t0 (L.hh t s)) = s.2.2 ∧
    L.D.xp.la c.ζ (L.y' t s c.ζ) = ((L.hh t s).map (algebraMap F K)).eval c.ζ ∧
    ∀ u, ∑ d : Fin L.κ, u ^ (d : ℕ) * L.coef (L.zz t c.ω s c.ζ c.c) d = L.zz t c.ω s c.ζ c.c u := by
  have v := g.vw st ms t
  have ck := g.chk r o.1 hM
  have iv := (g.inv st ms).1
  have v1 : L.hh t _ = g.H.h _ t := congrArg (·.2.1) v
  have v2 : L.y' t _ c.ζ = g.H.y' _ t := congrArg (·.2.2.1) v
  have v3 : L.zz t _ _ _ _ = g.H.z _ t := congrArg (·.2.2.2.2.2) v
  rw [hs] at v1 v2 v3 ck iv
  have tk : t ∈ g.H.TOk := ht ▸ add_mem ((g.pv r).ok o.1) o.2.2.1
  have ok : ∀ G ∈ g.H.Ok, ∀ c, G c ∈ degreeLT F (4 * n + 1) := fun G a c =>
    lt_mono (a c trivial) (by show ite _ (4 * n + 1) (4 * n) ≤ _; split_ifs <;> omega)
  have bd : ∀ i d, (L.D.BF s i d).natDegree ≤ 4 * n - 1 := L.D.BF_deg s
  have := S.hn
  refine ⟨natDegree_map_le.trans (nat_le (n := 8 * n) ?_), iv, ?_, ?_, ?_⟩
  · unfold hh
    exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun d _ => lt_mul (bd _ _)
      (ok _ (tk.1 i trivial) d) (by omega)) (Submodule.sum_mem _ fun d _ => lt_mul (bd _ _) (ok _ tk.2.1 d) (by omega))
  · show g.H.la0 (L.hh t s) = _
    rw [v1, ← ht, HP.h_add, map_add, ck, HP.h, map_add, show g.H.la0 (g.H.hR o.2.1.2.1) = 0 from o.2.2.2.2]
    choose τ h1 _ using o.2.2.2.1
    simp only [map_sum, h1, mul_left_comm _ ((minpoly F S.et).comp (XX F n)),
      show ∀ f, g.H.la0 ((minpoly F S.et).comp (XX F n) * f) = 0 from g.H.la0M, sum_const_zero, add_zero]
  · rw [v1, v2, eval_map_algebraMap]; exact g.H.top_y' _ t
  · obtain ⟨w, w1, w2⟩ := g.H.z_poly (L.B st c ms) t tk
    rw [← v3] at w2
    generalize L.zz t c.ω s c.ζ c.c = z at w2 ⊢
    refine Classical.epsilon_spec (p := fun a : Fin L.κ → F => ∀ u, ∑ d : Fin L.κ, u ^ (d : ℕ) * a d = z u)
      ⟨degreeLTEquiv F _ ⟨w, w1⟩, fun u => ?_⟩
    rw [w2, eval_eq_sum_degreeLTEquiv w1]
    exact sum_congr rfl fun _ _ => mul_comm _ _
lemma Good.fin : Finite L.Msk := Finite.of_fintype g.H.Mask
omit g

set_option maxHeartbeats 800000 in
/-- **The honest prover plays the tree**: its transcript is the oracle, then enc(coins, view); V accepts on Good coins -/
theorem plays [Nonempty Qs] {st om} (r : (S.τ st).Rel (S.bits om) om) (o : (L.Pd → K) × L.Msk) (a : ℕ) (εp εζ εg εQ εm : ℚ) :
    Plays (fun tr acc => ∃ c : L.Cn, tr = ⟨_, _, (st, L.x, fun i r => (L.row (L.base (L.arr om o.1) + o.2.1) r).eval (L.x i),
        fun _ : ι => True), c.ω⟩ :: L.enc Bx st c (L.view r c o) ∧ (L.Good c → acc))
      (L.D.xp.ytree ι (L.ka.coord 0) L.pt L.r4 Bx.f (fun _ => True) L.κ a εp εζ εg εQ εm (6 / Fintype.card K)
        fun _ good acc _ => good ∧ acc) := by
  have pl := (L.midHon r).plays (L.arr om o.1) ()
  unfold view
  generalize ht : L.base (L.arr om o.1) + o.2.1 = t
  generalize hM : (L.midHon r).hm (L.arr om o.1) () = M at pl ⊢
  refine .round (st, L.x, fun i r => (L.row t r).eval (L.x i), fun _ => True) fun ω => .round (L.yy t ω) fun _ =>
    (L.mid_t st ω _ ▸ pl).bind ?_
  rintro _ s ⟨cf, rfl, hs⟩
  refine .round (L.hh t s) fun ζ => ?_
  split_ifs with hζ
  swap
  · refine .ret ⟨⟨ω, cf, ζ, 0, Classical.arbitrary _, 0, 0⟩, ?_, fun g => absurd g.hζ hζ⟩
    subst hs
    simp only [enc, vw, hζ, ite_false]
  refine .round (L.y' t s ζ) fun c => .round (L.coef (L.zz t ω s ζ c)) fun Q => .round (fun i => L.loc (L.pt Q i),
    fun i => L.D.xp.Tv ω (L.yy t ω) s ζ (L.y' t s ζ) c (L.pt Q i) fun r => (L.row t r).eval (L.pt Q i)) fun gm =>
    ((L.exHelper Bx ω (L.yy t ω) s ζ (L.y' t s ζ) c (L.pt Q) (fun i r => (L.row t r).eval (L.pt Q i)) gm).choose_spec.2 0 _).bind ?_
  rintro _ e ⟨rfl, he⟩
  refine .ret ⟨⟨ω, cf, ζ, c, Q, gm, e.1⟩, ?_, fun g => ⟨⟨trivial, g.he⟩, ?_⟩⟩
  · subst hs
    simp only [enc, vw, hζ, ite_true]
  obtain ⟨a1, a2, a3, a4, a5⟩ := g.acc r o (congrFun hM cf) ht hs.symm
  refine ⟨⟨a1, a2, a3⟩, a4, fun i => ⟨L.hloc Q i, trivial, a5 _⟩, ?_⟩
  · simp only [L.hloc]
    rw [he, add_zero]
    exact (L.exHelper Bx ω (L.yy t ω) s ζ (L.y' t s ζ) c (L.pt Q) (fun i r => (L.row t r).eval (L.pt Q i)) gm).choose_spec.1 e.1 g.he

/-- any two witnesses of one statement: views and transcripts have one law -/
theorem wi (g : L.Good c) [Fintype L.Msk] {st om om'} (r : (S.τ st).Rel (S.bits om) om)
    (r' : (S.τ st).Rel (S.bits om') om') (p : L.Vw c.ζ → List Ev → Prop) :
    Pr (fun o => p (L.view r c o) (L.enc Bx st c (L.view r c o))) =
      Pr fun o => p (L.view r' c o) (L.enc Bx st c (L.view r' c o)) :=
  (simulates g st om r fun v => p v (L.enc Bx st c v)).trans (simulates g st om' r' fun v => p v (L.enc Bx st c v)).symm
end Lo
open Classical in
/-- the tree of plays is fl, up to the sentence at the leaf -/
theorem fl_eq {r : ℕ} {S : Shape F K G Row Z I (Fin r) X U l hc m n} {A : Fin q → Finset F}
    (L : Lo S J Ω (∀ s, A s) ι Dt q lh) (a : Ω → J → K)
    (h1 : L.φ = fun ω j i => a ω j ^ (i.1 / 4) * L.ka ⟨i.1 % 4, by omega⟩) (h2 : L.pt = fun Q s => (Q s).1)
    (h3 : L.pos = fun Q => univ.image fun s => (Q s).1) (N : Rows4 r lh) (h4 : L.r4 = N.dig) (a0 εp εg εQ) :
    ∃ (Bx : L.Bs) (cl : _), fl ι S L.ka A N L.ξ a a0 εp εg εQ =
    L.D.xp.ytree ι (L.ka.coord 0) L.pt L.r4 Bx.f (fun _ => True) L.κ a0 εp ((8 * n + 2 : ℕ) / Fintype.card K) εg εQ (q / Fintype.card K)
      (6 / Fintype.card K) cl := by
  refine ⟨⟨N.Bx L.D.xp fun ω j i => a ω j ^ (i / 4) * L.ka ⟨i % 4, by omega⟩, h4 ▸ N.hB _ fun ω j i =>
    congrFun (congrFun (congrFun h1 ω) j) i⟩, ?_⟩
  unfold Lo.D fl; dsimp only; rw [h1, h2, h3, h4]; exact ⟨_, by convert rfl⟩
end SampledLists.FlatSoundness.HonestLayersModel
#print axioms SampledLists.FlatSoundness.HonestLayersModel.Lo.simulates
#print axioms SampledLists.FlatSoundness.HonestLayersModel.Lo.plays
#print axioms SampledLists.FlatSoundness.HonestLayersModel.Lo.wi
#print axioms SampledLists.FlatSoundness.HonestLayersModel.fl_eq
