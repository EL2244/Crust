import TowerZeroKnowledge.SeededLevel
/-! Abstractly: three block levels of tree salts over one sealed tree with coset leaves. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
theorem av_swap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) : (av fun x => av fun y => f x y) = av fun y => av fun x => f x y := by simp only [av, ← sum_div]; rw [sum_comm, div_right_comm]
theorem tape {K Ω Y Ξ : Type} [Fintype K] [Fintype Ω] [Fintype Y] [Fintype Ξ] [AddGroup K] [AddGroup Ξ] (Hs : K × Ω × Y → Ξ) (ok : Ξ → K) (F : K → Ξ × Ω → Y → ℝ) :
    (av fun b : K × Ω × Y => av fun t => F (b.1 + ok (t + Hs b)) (t + Hs b, b.2.1) b.2.2) = av fun k => av fun u => av (F k u) := by
  refine (congrArg av (funext fun b => av_equiv (Equiv.addRight (Hs b)) fun x => F (b.1 + ok x) (x, b.2.1) b.2.2)).trans ((av_swap _).trans ?_)
  simp only [av_prod]
  exact (congrArg av (funext fun x => av_equiv (Equiv.addRight (ok x)) fun k => av fun ω => av (F k (x, ω)))).trans (av_swap _)
theorem pr_av {X : Type} [Fintype X] (p : X → Prop) : pr p = av fun x => if p x then 1 else 0 := by simp [pr, av]
theorem pr_mix {Ξ Ω : Type} [Fintype Ξ] [Nonempty Ξ] [Fintype Ω] {p : Ξ × Ω → Prop} {c : ℝ} (h : ∀ x, pr (fun ω => p (x, ω)) = c) : pr p = c := by
  simp only [pr_av] at h ⊢; rw [av_prod]; exact (congrArg av (funext h)).trans (av_const c)
theorem unif_mix {Ξ Ω U : Type} [Fintype Ξ] [Fintype Ω] [Fintype U] {φ : Ξ × Ω → U} (h : ∀ x, Unif fun ω => φ (x, ω)) : Unif φ := fun u => by
  have := fun x => h x u
  simp only [card_filter] at this ⊢
  rw [Fintype.sum_prod_type, sum_mul, sum_congr rfl fun x _ => this x]; simp
theorem du_snd {X K V M : Type} [Fintype X] [Fintype K] [AddCommGroup M] [Fintype M] {T : K → V → M} (h : DU T) : DU fun k : X × K => T k.2 := fun s s' n =>
  unif_mix (φ := fun k : X × K => T k.2 s - T k.2 s') fun _ => h s s' n
/-- a block of a tree: its digest N of the children's digests, the siblings S shown for child p, and the recomputation n -/
structure Blk (P Z Z' R : Type) where
  N : (P → Z) → Z'
  S : P → (P → Z) → R
  n : P → Z → R → Z'
  sp : ∀ p d, n p (d p) (S p d) = N d
section
variable {G P P' A X K Pl Z Z' Z'' R R' O I : Type}
/-- one node, any function f; nb p lists the siblings of p -/
noncomputable def Blk.node (nb : P → I → P) (ix : P → P → I) (h : ∀ p q, q ≠ p → nb p (ix p q) = q) (f : (P → Z) → Z') : Blk P Z Z' (I → Z) :=
  ⟨f, fun p d i => d (nb p i), fun p z r => f fun q => if q = p then z else r (ix p q), fun p d => congrArg f (funext fun q => by split_ifs with e; exacts [e ▸ rfl, congrArg d (h p q e)])⟩
def Blk.comp (b : Blk P Z' Z'' R') (c : P → Blk P' Z Z' R) : Blk (P × P') Z Z'' (R' × R) :=
  ⟨fun d => b.N fun p => (c p).N fun q => d (p, q), fun x d => (b.S x.1 fun p => (c p).N fun q => d (p, q), (c x.1).S x.2 fun q => d (x.1, q)), fun x z r => b.n x.1 ((c x.1).n x.2 z r.2) r.1,
    fun x d => (congrArg (b.n x.1 · _) ((c x.1).sp x.2 fun q => d (x.1, q))).trans (b.sp x.1 fun p => (c p).N fun q => d (p, q))⟩
def comb (b : Blk P Z Z' R') (C : P → Seal A Pl Z R) : Seal (P → A) (P × Pl) Z' (R' × R) :=
  ⟨fun w => b.N fun p => (C p).D (w p), fun x w => (b.S x.1 fun p => (C p).D (w p), (C x.1).O x.2 (w x.1)), fun x r => b.n x.1 ((C x.1).rc x.2 r.2) r.1,
    fun x w => (congrArg (b.n x.1 · _) ((C x.1).sp x.2 _)).trans (b.sp x.1 fun p => (C p).D (w p))⟩
/-- the children's seeds are shift + key times seed -/
def gen [Add A] (B : K → X → P → A) (κ : K × (P → A)) (b : G → Blk P Z Z' R') (C : G × P → Seal A Pl Z R) (g : G) : Seal X (P × Pl) Z' (R' × R) :=
  let S := comb (b g) fun p => C (g, p); ⟨fun z => S.D (κ.2 + B κ.1 z), fun p z => S.O p (κ.2 + B κ.1 z), S.rc, fun _ _ => S.sp _ _⟩
def up (b : G → Blk P Z Z' R') (d : G × P → Z) (g : G) : Z' := (b g).N fun p => d (g, p)
noncomputable def Test.down (τ : Test G (P × Pl) Z' (R' × R) O) (b : G → Blk P Z Z' R') : Test (G × P) Pl Z R O :=
  ⟨fun d x => (τ.sel (up b d) x.1).bind fun y => if y.1 = x.2 then some y.2 else none,
   fun y => τ.post fun g => (up b (fun x => (y x).1) g, (τ.sel (up b fun x => (y x).1) g).bind fun x => (y (g, x.1)).2.map fun r => ((b g).S x.1 fun p => (y (g, p)).1, r))⟩
theorem run_down (τ : Test G (P × Pl) Z' (R' × R) O) (b : G → Blk P Z Z' R') (C : G × P → Seal A Pl Z R) (w : G × P → A) :
    run τ (fun g => comb (b g) fun p => C (g, p)) (fun g p => w (g, p)) = run (τ.down b) C w := congrArg τ.post (funext fun g => Prod.ext rfl (by
  simp only [cut, Test.down, comb]
  rw [show (fun g => (b g).N fun p => (C (g, p)).D (w (g, p))) = up b fun x => (C x).D (w x) from rfl]
  cases τ.sel (up b fun x => (C x).D (w x)) g <;> simp))
/-- independent uniform seeds -/
noncomputable def Ex [Fintype G] [Fintype A] (τ : Test G Pl Z R O) (S : G → Seal A Pl Z R) (ψ : O → ℝ) : ℝ := av fun w => ψ (run τ S w)
theorem Ex_ex [Fintype G] [Fintype A] [Nonempty A] (τ : Test G Pl Z R O) (S : G → Seal A Pl Z R) : IsEx (Ex τ S) := ex_av fun _ => isEx_pt _
theorem Ex_shift [Fintype G] [Fintype A] [AddGroup A] {τ : Test G Pl Z R O} {S : G → Seal A Pl Z R} {ψ} (o : G → A) {F : (G → A) → ℝ} (e : ∀ s, ψ (run τ S s) = F (s + o)) : Ex τ S ψ = av F :=
  (congrArg av (funext e)).trans (av_equiv (Equiv.addRight o) F)
theorem step [Fintype G] [Fintype P] [AddCommGroup A] [Fintype A] [Fintype X] [Nonempty X] [Fintype K] [Nonempty K] [Fintype Pl] [Fintype Z'] [Fintype R] [Fintype R'] {B : K → X → P → A} (hB : DU B)
    (τ : Test G (P × Pl) Z' (R' × R) O) (b : G → Blk P Z Z' R') (C : G × P → Seal A Pl Z R) :
    DV (Fintype.card G * ((Fintype.card Z' + Fintype.card (P × Pl) * Fintype.card (R' × R)) / Fintype.card X)) (fun ψ => av fun κ => Ex τ (gen B κ b C) ψ) (Ex (τ.down b) C) := fun ψ => by
  have := level B hB (fun _ _ => τ) (fun g => comb (b g) fun p => C (g, p)) ψ
  simp only [av_const] at this
  refine le_trans (le_of_eq (av_prod _)) (this.trans (le_of_eq (congrArg _ (congrArg Real.log ?_))))
  exact (@av_equiv _ _ (_) (_) (Equiv.curry G P A) _).symm.trans (congrArg (@av _ (_)) (funext fun w => congrArg (fun o => Real.exp (ψ o)) (run_down τ b C w)))
end
variable {G P1 P2 P3 M V X1 X2 X3 K K1 K2 K3 Z Z3 R1 R2 R3 W Ω Θ : Type} [Fintype G] [Fintype P1] [Fintype P2] [Fintype P3] [AddCommGroup M] [Fintype M] [AddCommGroup V] [Fintype V]
  [AddCommGroup X1] [Fintype X1] [AddCommGroup X2] [Fintype X2] [Fintype X3] [Nonempty X3] [Fintype K] [Nonempty K] [Fintype K1] [Nonempty K1] [Fintype K2] [Nonempty K2] [Fintype K3] [Nonempty K3]
  [Fintype Z] [Fintype Z3] [Fintype R1] [Fintype R2] [Fintype R3] [Fintype Ω] [Nonempty Ω] [Fintype Θ] [Nonempty Θ]
/-- the hashes of one attempt: leaves, three levels of blocks, and the place opened in each stratum -/
structure Tree (G P1 P2 P3 M V K Z Z3 R1 R2 R3 W : Type) where
  h : ((G × P3) × P2) × P1 → M × V → Z
  b1 : (G × P3) × P2 → Blk P1 Z Z R1
  b2 : G × P3 → Blk P2 Z Z R2
  b3 : G → Blk P3 Z Z3 R3
  plc : K → (G → Z3) → W → G → Option (P3 × P2 × P1 × Unit)
/-- released: key, view, and for each stratum its tops and one path with its salt -/
abbrev Rel (G V K Z3 R1 R2 R3 W : Type) := K × W × (G → Z3 × Option (R3 × R2 × R1 × V))
namespace Tree
variable (t : Tree G P1 P2 P3 M V K Z Z3 R1 R2 R3 W) (T : K → V → M) (B1 : K1 → X1 → P1 → V) (B2 : K2 → X2 → P2 → X1) (B3 : K3 → X3 → P3 → X2)
  (leaf : Ω → ((G × P3) × P2) × P1 → M) (off : K → Ω → ((G × P3) × P2) × P1 → V) (vw : K → (G → Z3) → Ω → W) (an : W → ((G × P3) × P2) × P1 → M) (sv : K → (G → Z3) → Θ → W)
def lf (k : K) (ω : Ω) (x : ((G × P3) × P2) × P1) : Seal V Unit Z V :=
  ⟨fun s => t.h x (leaf ω x + T k (s + off k ω x), s + off k ω x), fun _ s => s + off k ω x, fun _ s => t.h x (leaf ω x + T k s, s), fun _ _ => rfl⟩
def rd (k : K) (v : (G → Z3) → W) : Test G (P3 × P2 × P1 × Unit) Z3 (R3 × R2 × R1 × V) (Rel G V K Z3 R1 R2 R3 W) := ⟨fun d => t.plc k d (v d), fun y => (k, v fun g => (y g).1, y)⟩
/-- the prover with tree salts: true coins are k, the masks, three keys with shifts and one seed a stratum; off = anything xored on the salts -/
noncomputable def H3 (ψ : Rel G V K Z3 R1 R2 R3 W → ℝ) : ℝ := av fun k => av fun ω => av fun κ1 => av fun κ2 => av fun κ3 =>
  Ex (t.rd k (vw k · ω)) (gen B3 κ3 t.b3 (gen B2 κ2 t.b2 (gen B1 κ1 t.b1 (t.lf T leaf off k ω)))) ψ
/-- the tape rule: body = (key, masks, three keys, seeds), x = tail + Hs body feeds the seed, and what the seed gives is added everywhere -/
noncomputable def HT {Ξ : Type} [Fintype Ξ] [AddGroup Ξ] [AddGroup K] (Hs : K × Ω × (K1 × (P1 → V)) × (K2 × (P2 → X1)) × (K3 × (P3 → X2)) × (G → X3) → Ξ) (ok : Ξ → K)
    (leaf : Ξ × Ω → ((G × P3) × P2) × P1 → M) (off : K → Ξ × Ω → ((G × P3) × P2) × P1 → V) (vw : K → (G → Z3) → Ξ × Ω → W) (ψ : Rel G V K Z3 R1 R2 R3 W → ℝ) : ℝ :=
  av fun b => av fun tail => let x := tail + Hs b; let k := b.1 + ok x
    ψ (run (t.rd k (vw k · (x, b.2.1))) (gen B3 b.2.2.2.2.1 t.b3 (gen B2 b.2.2.2.1 t.b2 (gen B1 b.2.2.1 t.b1 (t.lf T leaf off k (x, b.2.1))))) b.2.2.2.2.2)
theorem HT_eq {Ξ : Type} [Fintype Ξ] [AddGroup Ξ] [AddGroup K] (Hs) (ok : Ξ → K) (leaf : Ξ × Ω → _) (off vw) : t.HT T B1 B2 B3 Hs ok leaf off vw = t.H3 T B1 B2 B3 leaf off vw := funext fun ψ =>
  (tape Hs ok fun k u y => ψ (run (t.rd k (vw k · u)) (gen B3 y.2.2.1 t.b3 (gen B2 y.2.1 t.b2 (gen B1 y.1 t.b1 (t.lf T leaf off k u)))) y.2.2.2)).trans (congrArg av (funext fun _ => congrArg av (funext fun _ =>
    (av_prod _).trans (congrArg av (funext fun _ => (av_prod _).trans (congrArg av (funext fun _ => av_prod _)))))))
def top (d : ((G × P3) × P2) × P1 → Z) : G → Z3 := up t.b3 (up t.b2 (up t.b1 d))
noncomputable def low (k : K) (v : (G → Z3) → W) := (((t.rd k v).down t.b3).down t.b2).down t.b1
noncomputable def op (k : K) (d : ((G × P3) × P2) × P1 → Z) (v : W) (x : ((G × P3) × P2) × P1) : Bool := ((t.low k fun _ => v).sel d x).isSome
noncomputable def pp (o : Out (((G × P3) × P2) × P1) V K Z W) := (t.low o.1 fun _ => o.2.2.1).post fun x => (o.2.1 x, o.2.2.2 x)
/-- the law that names no table -/
noncomputable def Id (ψ : Rel G V K Z3 R1 R2 R3 W → ℝ) : ℝ := ideal T t.h t.op (fun _ _ => an) (fun k d => sv k (t.top d)) fun o => ψ (t.pp o)
theorem h0 (ψ) : (av fun k => av fun ω => Ex (t.low k (vw k · ω)) (t.lf T leaf off k ω) ψ) = real T t.h t.op leaf (fun k d => vw k (t.top d)) fun o => ψ (t.pp o) := by
  refine congrArg av (funext fun k => congrArg av (funext fun ω => ?_))
  refine Ex_shift (off k ω) fun s => congrArg ψ ?_
  have : ∀ (σ : Option Unit) (a : V), σ.map (fun _ => a) = if σ.isSome then some a else none := fun σ a => by cases σ <;> rfl
  unfold run cut
  simp only [lf, this]; rfl
end Tree
variable {T : K → V → M} {B1 : K1 → X1 → P1 → V} {B2 : K2 → X2 → P2 → X1} {B3 : K3 → X3 → P3 → X2}
/-- m adaptive attempts; everything of an attempt reads the earlier releases. -/
theorem tree_many (hT : DU T) (d1 : DU B1) (d2 : DU B2) (d3 : DU B3) (t : List (Rel G V K Z3 R1 R2 R3 W) → Tree G P1 P2 P3 M V K Z Z3 R1 R2 R3 W) (leaf : List _ → Ω → ((G × P3) × P2) × P1 → M)
    (off : List _ → K → Ω → ((G × P3) × P2) × P1 → V) (vw : List _ → K → (G → Z3) → Ω → W) (an : List _ → W → ((G × P3) × P2) × P1 → M) (sv : List _ → K → (G → Z3) → Θ → W) (u : ∀ l x, Unif (leaf l · x)) (o : W) (law : ∀ l k d, ∀ v ≠ o, pr (vw l k d · = v) = pr (sv l k d · = v))
    (ha : ∀ l k d ω (x : ((G × P3) × P2) × P1), (t l).plc k d (vw l k d ω) x.1.1.1 = some (x.1.1.2, x.1.2, x.2, ()) → an l (vw l k d ω) x = leaf l ω x) (m : ℕ) (φ) (a0 : ∀ l, 0 ≤ φ l) (a1 : ∀ l, φ l ≤ 1) :
    |seq (fun l => (t l).H3 T B1 B2 B3 (leaf l) (off l) (vw l)) m [] φ - seq (fun l => (t l).Id T (an l) (sv l)) m [] φ| ≤
      √(m * (Fintype.card G * ((Fintype.card Z3 + Fintype.card (P3 × P2 × P1 × Unit) * Fintype.card (R3 × R2 × R1 × V)) / Fintype.card X3)) / 2) +
      (√(m * (Fintype.card (G × P3) * ((Fintype.card Z + Fintype.card (P2 × P1 × Unit) * Fintype.card (R2 × R1 × V)) / Fintype.card X2)) / 2) +
      (√(m * (Fintype.card ((G × P3) × P2) * ((Fintype.card Z + Fintype.card (P1 × Unit) * Fintype.card (R1 × V)) / Fintype.card X1)) / 2) +
      √(m * (Fintype.card (((G × P3) × P2) × P1) * (Fintype.card Z / Fintype.card V)) / 2))) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (many (fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) (fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _)
    (fun l => dv_av (fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) fun k => dv_av (fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) fun ω => dv_av (fun _ => ex_av fun _ => Ex_ex _ _) fun κ1 =>
      dv_av (fun _ => Ex_ex _ _) fun κ2 => step d3 _ _ _) m φ a0 a1) ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add (many (fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) (fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _)
    (fun l => dv_av (fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) fun k => dv_av (fun _ => ex_av fun _ => Ex_ex _ _) fun ω => dv_av (fun _ => Ex_ex _ _) fun κ1 => step d2 _ _ _) m φ a0 a1) ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add (many (fun _ => ex_av fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) (fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _)
    (fun l => dv_av (fun _ => ex_av fun _ => Ex_ex _ _) fun k => dv_av (fun _ => Ex_ex _ _) fun ω => step d1 _ _ _) m φ a0 a1) ?_)
  refine many (fun _ => ex_av fun _ => ex_av fun _ => Ex_ex _ _) (fun _ => ex_map (ideal_ex ..) _) (fun l ψ => ?_) m φ a0 a1
  refine ((t l).h0 T (leaf l) (off l) (vw l) ψ).le.trans (one_tree hT (u l) o (fun k d => law l k _) (fun k d ω x e => ha l k _ ω x ?_) fun y => ψ ((t l).pp y))
  simp only [Tree.op, Tree.low, Test.down, Tree.rd, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨_, _, ⟨_, ⟨_, e, a, rfl⟩, b, rfl⟩, c, -⟩ := e
  rw [← a, ← b, ← c]; exact e
#print axioms tree_many
end TowerProofs.CosetLeafHiding
