import ProofWarden.Zerocheck

/-! The warden's IOP end to end (kappa = 2^a, nu = n+1): completeness, and soundness
for a fixed committed pair (f,m). -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace WardenIop
open Classical
noncomputable section

/-- coordinates of the word f -/
inductive Ix (X : Type) (n a b : ℕ)
  | wire (x : X) | al | be | pad (s : Fin n) (d : Fin 2) | pad4 (d : Fin 4)
  | pi (s : Fin a) | pi' (s : Fin a) | top (i : Fin b)
instance {X n a b} [Fintype X] : Fintype (Ix X n a b) := derive_fintype% _

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]

/-- R1CS over the bits of the wire words (entries in F, so binary is a special case),
affine constants c0, and ng further F-linear constraints on the wires (glue); the page has ng = 0 -/
structure Circ (F : Type) [Field F] [Algebra (ZMod 2) F] (X : Type) (a ng : ℕ) where
  bs : Module.Basis (Fin (2^a)) (ZMod 2) F
  M : Fin 3 → X → Fin (2^a) → ℕ → F
  c0 : Fin 3 → ℕ → F
  glue : Fin ng → (X → F) →ₗ[F] F
  gv : Fin ng → F
structure Ch (F : Type) where
  r : List F
  zs : List F
  zl : F
  η : F
  es : List F
  lam : F
structure Msg (F : Type) where
  g : ℕ → Fin 2 → F
  g4 : Fin 4 → F
  A : F
  B : F
  y : ℕ → F
  σ : F

variable {X : Type} [Fintype X] {n a b ng : ℕ} (K : Circ F X a ng)
local notation "W" => Ix X n a b → F

def wires : W →ₗ[F] (X → F) := LinearMap.funLeft F F Ix.wire
def padL : W →ₗ[F] (ℕ → Fin 2 → F) :=
  LinearMap.pi fun s => if h : s < n then LinearMap.funLeft F F (Ix.pad ⟨s, h⟩) else 0
def pad4L : W →ₗ[F] (Fin 4 → F) := LinearMap.funLeft F F Ix.pad4
def piL (s : ℕ) : W →ₗ[F] F := if h : s < a then LinearMap.proj (Ix.pi ⟨s, h⟩) else 0
def piL' (s : ℕ) : W →ₗ[F] F := if h : s < a then LinearMap.proj (Ix.pi' ⟨s, h⟩) else 0

/-- gate tables a, b, c -/
def Circ.tab (t : Fin 3) (u : X → F) : ℕ → F :=
  ∑ x, ∑ i, algebraMap (ZMod 2) F (K.bs.repr (u x) i) • K.M t x i + K.c0 t
def Circ.Sat (n : ℕ) (u : X → F) : Prop :=
  (∀ g < 2^(n+1), K.tab 0 u g * K.tab 1 u g = K.tab 2 u g) ∧ ∀ j, K.glue j u = K.gv j
def Pairs (f : W) : Prop := ∀ s : Fin a, f (.pi' s) = f (.pi s) ^ (2 ^ (2 ^ s.val))
/-- f is valid: its wires satisfy the relation and its offsets vanish -/
def Circ.Valid (f : W) : Prop := K.Sat n (wires f) ∧ Pairs f

def ez (zs : List F) (zl : F) : (ℕ → F) →ₗ[F] F := mle [zl] ∘ₗ foldL zs
def lin (r zs : List F) (zl : F) (g : ℕ → Fin 2 → F) (g4 : Fin 4 → F) : F :=
  lin2 r zs g + linR (r.getD zs.length 0) zl g4
def Circ.w0 (r zs : List F) (zl η : F) (j : ℕ) : W →ₗ[F] F :=
  ∑ x, (∑ i, ((frob : RingAut F)^j).symm (η * ez zs zl (K.M 0 x i) + η^2 * ez zs zl (K.M 1 x i)
      + η^3 * ez zs zl (K.M 2 x i)) * K.bs.traceDual i) • LinearMap.proj (Ix.wire x)
  + if j = 0 then (η * (zl * (zl+1))) • LinearMap.proj Ix.al
      + (η^2 * (zl * (zl+1))) • LinearMap.proj Ix.be
      + η^3 • (lin2 r zs ∘ₗ padL + linR (r.getD zs.length 0) zl ∘ₗ pad4L)
      + ∑ i : Fin ng, η^(i.val+4) • K.glue i ∘ₗ wires else 0
def Circ.v0 (r zs : List F) (zl η : F) (g : ℕ → Fin 2 → F) (g4 : Fin 4 → F) (A B : F) : F :=
  η * (A + ez zs zl (K.c0 0)) + η^2 * (B + ez zs zl (K.c0 1))
    + η^3 * (A * B + lin r zs zl g g4 + ez zs zl (K.c0 2)) + ∑ i : Fin ng, η^(i.val+4) * K.gv i
def Circ.Om (c : Ch F) : W →ₗ[F] F := Omega frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es
def Circ.vfin (c : Ch F) (μ : Msg F) : F :=
  val frob (K.v0 c.r c.zs c.zl c.η μ.g μ.g4 μ.A μ.B) μ.y c.es
/-- the verifier's check on the open word -/
def Circ.Final (c : Ch F) (μ : Msg F) (q : W) : Prop := K.Om c q = μ.σ + c.lam * K.vfin c μ

def Circ.H (r zs : List F) (u : X → F) := hraw r zs (K.tab 0 u) (K.tab 1 u) (K.tab 2 u)
def Circ.H4 (zs : List F) (u : X → F) (α β : F) :=
  h4 (foldL zs (K.tab 0 u)) (foldL zs (K.tab 1 u)) (foldL zs (K.tab 2 u)) α β
def Circ.aa (zs : List F) (zl : F) (f : W) := ez zs zl (K.tab 0 (wires f)) + zl * (zl+1) * f .al
def Circ.bb (zs : List F) (zl : F) (f : W) := ez zs zl (K.tab 1 (wires f)) + zl * (zl+1) * f .be
/-- messages before σ (v_m on the page) are those of the honest prover on f -/
def Circ.Canon0 (c : Ch F) (μ : Msg F) (f : W) : Prop :=
  (∀ s < n, μ.g s = K.H c.r c.zs (wires f) s + padL f s) ∧
  μ.g4 = K.H4 c.zs (wires f) (f .al) (f .be) + pad4L f ∧
  μ.A = K.aa c.zs c.zl f ∧ μ.B = K.bb c.zs c.zl f ∧
  ∀ s < a, μ.y s = raw f frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s + piL s f
def Circ.Canon (c : Ch F) (μ : Msg F) (f m : W) : Prop := K.Canon0 c μ f ∧ μ.σ = K.Om c m
def Ch.Len (c : Ch F) (n a : ℕ) : Prop := c.r.length = n+1 ∧ c.zs.length = n ∧ c.es.length = a

/-- the batched bit claim is phi -/
theorem phi_w0 (r zs : List F) (zl η : F) (g g4 A B) (f : W) :
    phi frob a (K.w0 r zs zl η) f + K.v0 r zs zl η g g4 A B
      = η * (K.aa zs zl f + A) + η^2 * (K.bb zs zl f + B)
        + η^3 * (ez zs zl (K.tab 2 (wires f)) + lin r zs zl (padL f) (pad4L f) + A * B
          + lin r zs zl g g4) + ∑ i : Fin ng, η^(i.val+4) * (K.glue i (wires f) + K.gv i) := by
  have h1 : ∀ L : W →ₗ[F] F, ∑ j ∈ range (2^a),
      ((frob : RingAut F)^j) ((if j = 0 then L else 0 : W →ₗ[F] F) f) = L f := by
    intro L
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb; rw [if_neg hb, LinearMap.zero_apply, map_zero]
    · simp
  have h2 : ∀ u : X → Fin (2^a) → F, ∑ j ∈ range (2^a), ((frob : RingAut F)^j)
      ((∑ x, (∑ i, ((frob : RingAut F)^j).symm (u x i) * K.bs.traceDual i)
        • LinearMap.proj (Ix.wire x) : W →ₗ[F] F) f)
      = ∑ x, ∑ i, algebraMap (ZMod 2) F (K.bs.repr (wires f x) i) * u x i := by
    intro u
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      sum_mul, map_sum, map_mul, RingEquiv.apply_symm_apply, bit_eq]
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : wires f x = f (.wire x) := rfl
    rw [this]; ring
  have h3 : ∀ w w' : ℕ → W →ₗ[F] F, phi frob a (fun j => w j + w' j) f
      = ∑ j ∈ range (2^a), ((frob : RingAut F)^j) (w j f)
        + ∑ j ∈ range (2^a), ((frob : RingAut F)^j) (w' j f) := by
    intro w w'; simp only [phi, LinearMap.add_apply, map_add, sum_add_distrib]
  unfold Circ.w0
  rw [h3, h1, h2]
  simp only [Circ.v0, Circ.aa, Circ.bb, Circ.tab, lin, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.comp_apply, smul_eq_mul, map_add,
    map_sum, map_smul, mul_add, sum_add_distrib, mul_sum, mul_left_comm _ η, mul_left_comm _ (η^2),
    mul_left_comm _ (η^3)]
  ring

/-- the error of the product claim (weight eta^3) is the zerocheck error once A, B are canonical -/
lemma err_product_claim {r zs : List F} (h : r.length = zs.length + 1) (zl : F) (g g4) (f : W) :
    ez zs zl (K.tab 2 (wires f)) + lin r zs zl (padL f) (pad4L f) + K.aa zs zl f * K.bb zs zl f
      + lin r zs zl g g4
    = mle r (K.tab 0 (wires f) * K.tab 1 (wires f) + K.tab 2 (wires f))
      + lin2 r zs (fun s => g s - (K.H r zs (wires f) s + padL f s))
      + linR (r.getD zs.length 0) zl (g4 - (K.H4 zs (wires f) (f .al) (f .be) + pad4L f)) := by
  have e1 := zc_id zs r (K.tab 0 (wires f)) (K.tab 1 (wires f)) (K.tab 2 (wires f)) h
  have e2 := last_id (foldL zs (K.tab 0 (wires f))) (foldL zs (K.tab 1 (wires f)))
    (foldL zs (K.tab 2 (wires f))) (f .al) (f .be) (r.getD zs.length 0) zl
  have e3 : (fun s => g s - (K.H r zs (wires f) s + padL f s))
      = g - (K.H r zs (wires f) + padL f) := rfl
  rw [e3, map_sub, map_sub, map_add (lin2 r zs), map_add (linR _ zl)]
  simp only [lin, Circ.aa, Circ.bb, ez, LinearMap.comp_apply, Circ.H, Circ.H4]
  linear_combination - e1 - e2 + (lin2 r zs (padL f) + linR (r.getD zs.length 0) zl (pad4L f)
    + lin2 r zs (hraw r zs (K.tab 0 (wires f)) (K.tab 1 (wires f)) (K.tab 2 (wires f)))
    + linR (r.getD zs.length 0) zl (h4 (foldL zs (K.tab 0 (wires f))) (foldL zs (K.tab 1 (wires f)))
    (foldL zs (K.tab 2 (wires f))) (f .al) (f .be))) * two0 (F := F)

lemma pairs_iff (f : W) :
    Pairs f ↔ ∀ s < a, piL' s f = ((frob : RingAut F)^(2^s)) (piL s f) := by
  simp only [frob_pow]
  exact ⟨fun h s hs => by simpa [piL, piL', hs] using h ⟨s, hs⟩,
    fun h s => by simpa [piL, piL'] using h s s.2⟩

lemma mle_sat {u : X → F} {r : List F} (hr : r.length = n+1)
    (h : ∀ g < 2^(n+1), K.tab 0 u g * K.tab 1 u g = K.tab 2 u g) :
    mle r (K.tab 0 u * K.tab 1 u + K.tab 2 u) = 0 :=
  mle_zero _ _ fun g hg => by
    rw [Pi.add_apply, Pi.mul_apply, h g (hr ▸ hg), CharTwo.add_self_eq_zero]

theorem complete0 {c : Ch F} (hc : c.Len n a) {μ : Msg F} {f : W} (hv : K.Valid f)
    (h : K.Canon0 c μ f) : K.Om c f = K.vfin c μ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨l1, l2, l3⟩ := hc
  refine switch_complete f _ _ _ _ _ _ _
    ⟨?_, fun s hs => ⟨h5 s (l3 ▸ hs), (pairs_iff f).1 hv.2 s (l3 ▸ hs)⟩⟩
  rw [l3, ← CharTwo.add_eq_zero, phi_w0, h3, h4, err_product_claim K (by omega), mle_sat K l1 hv.1.1,
    lin2_congr _ _ _ 0 (fun s hs => by rw [h1 s (l2 ▸ hs)]; simp), h2]
  simp [hv.1.2, CharTwo.add_self_eq_zero]

/-- adaptive deterministic prover: each message reads only earlier challenges -/
structure Strat (F : Type) where
  G : List F → List F → Fin 2 → F
  G4 : List F → List F → Fin 4 → F
  A : List F → List F → F → F
  B : List F → List F → F → F
  Y : List F → List F → F → F → List F → F
  S : List F → List F → F → F → List F → F
def Strat.msg (P : Strat F) (c : Ch F) : Msg F :=
  ⟨fun s => P.G c.r (c.zs.take s), P.G4 c.r c.zs, P.A c.r c.zs c.zl, P.B c.r c.zs c.zl,
    fun s => P.Y c.r c.zs c.zl c.η (c.es.take s), P.S c.r c.zs c.zl c.η c.es⟩
def prob (n a : ℕ) (E : Ch F → Prop) : ℝ :=
  avgL (n+1) fun r => avgL n fun zs => avg fun zl => avg fun η => avgL a fun es => avg fun lam =>
    ind (E ⟨r, zs, zl, η, es, lam⟩)

/-- switch and lambda rounds -/
lemma tail_sound (P : Strat F) (f m : W) (r zs : List F) (zl η : F) (Q : List F → F → Prop)
    (h : phi frob a (K.w0 r zs zl η) f + K.v0 r zs zl η (fun s => P.G r (zs.take s)) (P.G4 r zs)
        (P.A r zs zl) (P.B r zs zl) ≠ off1 f frob piL piL' a ∨
      phi frob a (K.w0 r zs zl η) f = K.v0 r zs zl η (fun s => P.G r (zs.take s)) (P.G4 r zs)
        (P.A r zs zl) (P.B r zs zl))
    (hQ : ∀ es lam, es.length = a → Clean f frob (K.w0 r zs zl η) piL piL'
      (K.v0 r zs zl η (fun s => P.G r (zs.take s)) (P.G4 r zs) (P.A r zs zl) (P.B r zs zl))
      (fun s => P.Y r zs zl η (es.take s)) es →
      P.S r zs zl η es = K.Om ⟨r, zs, zl, η, es, lam⟩ m → Q es lam) :
    avgL a (fun es => avg fun lam => ind (K.Final ⟨r, zs, zl, η, es, lam⟩
      (P.msg ⟨r, zs, zl, η, es, lam⟩) (m + lam • f) ∧ ¬ Q es lam))
      ≤ 2 * a / Fintype.card F + 1 / Fintype.card F := by
  refine le_trans (avgL_le_add a fun es hes => ?_)
    (add_le_add_left (switch_sound f a _ _ _ _ _ (P.Y r zs zl η) h) _)
  refine le_ind_add (by positivity) (avg_le fun _ => ind_le _) fun hn => ?_
  set c0 := K.Om ⟨r, zs, zl, η, es, 0⟩ m - P.S r zs zl η es with hc0
  set E := K.Om ⟨r, zs, zl, η, es, 0⟩ f
    - K.vfin ⟨r, zs, zl, η, es, 0⟩ (P.msg ⟨r, zs, zl, η, es, 0⟩) with hE
  by_cases hz : c0 ≠ 0 ∨ (![E] : Fin 1 → F) ≠ 0
  · refine (round_le c0 ![E] hz le_rfl (fun _ => ind_le _) fun x hx =>
      (ind_false fun h' => hx ?_).le).trans (by simp)
    have h1 : K.Om ⟨r, zs, zl, η, es, 0⟩ (m + x • f) = P.S r zs zl η es
      + x * K.vfin ⟨r, zs, zl, η, es, 0⟩ (P.msg ⟨r, zs, zl, η, es, 0⟩) := h'.1
    rw [map_add, map_smul, smul_eq_mul] at h1
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.val_zero]
    linear_combination h1 + hc0 + x * hE
  · push Not at hz
    have h1 : E = 0 := congrFun hz.2 0
    refine avg_le fun lam => (ind_false fun h' => h'.2 (hQ es lam hes ?_ ?_)).le.trans
      (by positivity)
    · by_contra hc; exact hn ⟨sub_eq_zero.1 h1, hc⟩
    · exact (sub_eq_zero.1 hz.1).symm

/-- Soundness for a fixed pair (f,m). In units of 1/|F| the errors are nu for r, 2 for each of the first n zerocheck rounds, 4 for the last, 3+ng for eta, 2 for each of the a ring-switch rounds, and 1 for lambda. -/
theorem sound_form (P : Strat F) (f m : W) :
    prob n a (fun c => K.Final c (P.msg c) (m + c.lam • f) ∧
      ¬ (K.Valid f ∧ K.Canon c (P.msg c) f m))
    ≤ ((n+1) + 2*n + 4 + (ng+3) + 2*a + 1) / Fintype.card F := by
  have e1 : (((n:ℝ)+1) + 2*n + 4 + (ng+3) + 2*a + 1) / Fintype.card F
      = (n+1:ℕ) / Fintype.card F + (2 * n / Fintype.card F + ((4:ℕ) / Fintype.card F
        + ((ng+3:ℕ) / Fintype.card F + (2 * a / Fintype.card F + 1 / Fintype.card F)))) := by
    push_cast; ring
  rw [e1]
  set T := K.tab 0 (wires f) * K.tab 1 (wires f) + K.tab 2 (wires f) with hT
  set Gates := ∀ g < 2^(n+1), K.tab 0 (wires f) g * K.tab 1 (wires f) g = K.tab 2 (wires f) g
    with hG
  have s1 : avgL (n+1) (fun r => ind (mle r T = 0 ∧ ¬ Gates)) ≤ (n+1:ℕ) / Fintype.card F := by
    by_cases h : Gates
    · exact avgL_le _ fun _ _ => (ind_false fun h' => h'.2 h).le.trans (by positivity)
    · refine le_trans ((avgL_le_add (c := 0) _ fun l _ => ?_).trans (add_zero _).le)
        (r_sound (n+1) T ?_)
      · rw [add_zero]; exact ind_mono And.left
      · by_contra hc
        push Not at hc
        exact h fun g hg => CharTwo.add_eq_zero.1 (hc g hg)
  refine le_trans (avgL_le_add _ fun r hr => ?_) (add_le_add_left s1 _)
  refine le_ind_add (by positivity) (avgL_le _ fun _ _ => avg_le fun _ => avg_le fun _ =>
    avgL_le _ fun _ _ => avg_le fun _ => ind_le _) fun n1 => ?_
  refine le_trans (avgL_le_add _ fun zs hz => ?_) (add_le_add_left (zc_sound n r
    (K.tab 0 (wires f)) (K.tab 1 (wires f)) (K.tab 2 (wires f)) (padL f) (mle r T) (P.G r)) _)
  refine le_ind_add (by positivity) (avg_le fun _ => avg_le fun _ =>
    avgL_le _ fun _ _ => avg_le fun _ => ind_le _) fun n2 => ?_
  set Δ := mle r T + lin2 r zs (fun s => P.G r (zs.take s) - (K.H r zs (wires f) s + padL f s))
    with hΔ
  set δ := P.G4 r zs - (K.H4 zs (wires f) (f .al) (f .be) + pad4L f) with hδ
  -- eta round and after, given the state after the last zerocheck round
  have s3 : ∀ zl, (Δ + linR (r.getD zs.length 0) zl δ ≠ 0 ∨ (Δ = 0 ∧ δ = 0)) →
      (avg fun η => avgL a fun es => avg fun lam => ind (K.Final ⟨r, zs, zl, η, es, lam⟩
        (P.msg ⟨r, zs, zl, η, es, lam⟩) (m + lam • f) ∧ ¬ (K.Valid f ∧
          K.Canon ⟨r, zs, zl, η, es, lam⟩ (P.msg ⟨r, zs, zl, η, es, lam⟩) f m)))
      ≤ (ng+3:ℕ) / Fintype.card F + (2 * a / Fintype.card F + 1 / Fintype.card F) := by
    intro zl hs
    set ε : Fin (ng+3) → F := Fin.cons (K.aa zs zl f + P.A r zs zl)
      (Fin.cons (K.bb zs zl f + P.B r zs zl) (Fin.cons (ez zs zl (K.tab 2 (wires f))
        + lin r zs zl (padL f) (pad4L f) + P.A r zs zl * P.B r zs zl
        + lin r zs zl (fun s => P.G r (zs.take s)) (P.G4 r zs))
        fun i => K.glue i (wires f) + K.gv i)) with hε
    have hE : ∀ η, phi frob a (K.w0 r zs zl η) f + K.v0 r zs zl η (fun s => P.G r (zs.take s))
        (P.G4 r zs) (P.A r zs zl) (P.B r zs zl) = ∑ i, ε i * η^(i.val+1) := by
      intro η
      rw [phi_w0]
      simp only [hε, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero,
        mul_comm (η^(_+4))]
      ring
    by_cases h0 : ε = 0
    · have a0 : K.aa zs zl f = P.A r zs zl := CharTwo.add_eq_zero.1 (congrFun h0 0)
      have a1 : K.bb zs zl f = P.B r zs zl := CharTwo.add_eq_zero.1 (congrFun h0 (Fin.succ 0))
      have a2 := congrFun h0 (Fin.succ (Fin.succ 0))
      have a3 : ∀ i, K.glue i (wires f) = K.gv i := fun i =>
        CharTwo.add_eq_zero.1 (congrFun h0 (Fin.succ (Fin.succ (Fin.succ i))))
      simp only [hε, Fin.cons_zero, Fin.cons_succ] at a2
      rw [← a0, ← a1, err_product_claim K (by omega)] at a2
      obtain ⟨b1, b2⟩ := hs.resolve_left (not_not.2 a2)
      have b3 := not_not.1 (fun h => n2 ⟨b1, h⟩)
      have b4 : Gates := not_not.1 (fun h => n1 ⟨b3.1, h⟩)
      refine (avg_le fun η => tail_sound K P f m r zs zl η _ (Or.inr ?_) ?_).trans
        (le_add_of_nonneg_left (by positivity))
      · rw [← CharTwo.add_eq_zero, hE, h0]; simp
      · intro es lam hes hcl hS
        exact ⟨⟨⟨b4, a3⟩, (pairs_iff f).2 fun s hs => (hcl.2 s (hes ▸ hs)).2⟩,
          ⟨b3.2, sub_eq_zero.1 b2, a0.symm, a1.symm, fun s hs => (hcl.2 s (hes ▸ hs)).1⟩, hS⟩
    · refine round_le (off1 f frob piL piL' a) ε (Or.inr h0) (by positivity)
        (fun _ => avgL_le _ fun _ _ => avg_le fun _ => ind_le _) fun η hη => ?_
      have hne := fun h => hη (CharTwo.add_eq_zero.2 (Eq.trans (Eq.symm h) (hE η)))
      refine tail_sound K P f m r zs zl η _ (Or.inl hne) fun es lam hes hcl _ => (hne ?_).elim
      have h4 := hcl.1
      rw [hes] at h4
      rw [h4, CharTwo.add_self_eq_zero, off1]
      split_ifs with hn
      · rfl
      · have := (hcl.2 0 (by omega)).2
        simp only [pow_zero, pow_one] at this
        rw [this, CharTwo.add_self_eq_zero]
  by_cases h : Δ = 0 ∧ δ = 0
  · exact (avg_le fun zl => s3 zl (Or.inr h)).trans (le_add_of_nonneg_left (by positivity))
  · exact linR_round Δ (r.getD zs.length 0) δ h (by positivity) (fun _ => avg_le fun _ =>
      avgL_le _ fun _ _ => avg_le fun _ => ind_le _) fun zl hzl => s3 zl (Or.inl hzl)

lemma le_avg {g : F → ℝ} {c : ℝ} (H : ∀ x, c ≤ g x) : c ≤ avg g := by
  unfold avg
  rw [le_div_iff₀ cpos]
  simpa [mul_comm] using card_nsmul_le_sum univ g c fun x _ => H x
lemma le_avgL {c : ℝ} : ∀ (n : ℕ) {g : List F → ℝ}, (∀ l, c ≤ g l) → c ≤ avgL n g
  | 0, _, H => H []
  | n+1, _, H => le_avg fun x => le_avgL n fun l => H (x :: l)

/-- The error is not zero: an invalid word passes when lambda is 0, with probability 1/|F|. -/
theorem invalid_passes (f m : W) (hf : ¬ K.Valid f) : ∃ P : Strat F,
    1 / (Fintype.card F : ℝ) ≤ prob n a (fun c => K.Final c (P.msg c) (m + c.lam • f) ∧
      ¬ (K.Valid f ∧ K.Canon c (P.msg c) f m)) := by
  refine ⟨⟨0, 0, 0, 0, 0, fun r zs zl η es => K.Om ⟨r, zs, zl, η, es, 0⟩ m⟩, le_avgL _ fun r => le_avgL _ fun zs =>
    le_avg fun zl => le_avg fun η => le_avgL _ fun es => div_le_div_of_nonneg_right ?_ cpos.le⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (a := 0) (fun _ _ => ?_) (mem_univ _))
  · exact (if_pos ⟨by simp [Circ.Final, Strat.msg], fun h => hf h.1⟩).symm
  · unfold ind; split_ifs <;> norm_num
end
end WardenIop
#print axioms WardenIop.phi_w0
#print axioms WardenIop.complete0
#print axioms WardenIop.sound_form
#print axioms WardenIop.invalid_passes
