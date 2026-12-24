import TerminalNodeLayer
import TerminalGroupedLayers
import StaggeredPinClosed

/-! Layers closed: raw pin coins, q distinct positions, the grinding thresholds, state restoration. -/
open Polynomial Finset Module
namespace SampledLists.TerminalLayers
open Pt BuiltInstances PinProtocolCounts Fold
open UniformProbability (Pr Pr_false)
/-- t' reads messages by e and coins by d (none = refusal; d may read the message, and raises no density) -/
inductive Rd {α} (rej : α) : Pt α → Pt α → Prop
  | ret {a} : Rd rej (ret a) (ret a)
  | round {ε M M' C C' fin fin' k k'} (e : M' → M) (d : M' → C' → Option C) :
      (∀ m p, @Pr C' fin' (fun c' => ∃ c, d m c' = some c ∧ p c) ≤ @Pr C fin p) → (∀ m c' c, d m c' = some c → Rd rej (k (e m) c) (k' m c')) →
      (∀ m c', d m c' = none → k' m c' = ret rej) → Rd rej (round ε M C fin k) (round ε M' C' fin' k')
theorem Rd.of {α} {rej : α} {t t'} (w : Wid rej t t') : Rd rej t t' := by
  induction w with
  | ret => exact .ret
  | round d h1 _ h3 ih => exact .round id (fun _ => d) (fun _ => h1) ih h3
theorem Rd.ok {α} {P : α → Prop} {rej : α} (hr : P rej) {S} {t t' : Pt α} (w : Rd rej t t') (h : Holds P t ∧ LabS S t) : Holds P t' ∧ LabS S t' := by
  refine h.imp ?_ ?_ <;> clear h
  · induction w with
    | ret => exact id
    | round e d h1 _ h3 ih =>
      rintro (_ | ⟨bad, a, b⟩)
      refine .round _ (fun m => (h1 m (bad (e m))).trans (a _)) fun m c' n => ?_
      rcases y : d m c' with _ | c
      · rw [h3 m c' y]; exact .ret hr
      · exact ih m c' c y (b _ c fun z => n ⟨c, y, z⟩)
  · induction w with
    | ret => exact id
    | round e d h1 _ h3 ih =>
      rintro (_ | ⟨a, b⟩)
      refine .round a fun m c' => ?_
      rcases y : d m c' with _ | c
      · rw [h3 m c' y]; exact .ret
      · exact ih m c' c y (b _ c)
/-- round-by-round sound, every label ground to 2^-132 -/
def Gr (thr : ℚ → ℕ) (t : Pt Prop) : Prop := ∃ S, (Holds id t ∧ LabS S t) ∧ ∀ ε ∈ S, ε * thr ε / 2 ^ 64 ≤ 1 / 2 ^ 132
/-- then m moves of state restoration win with chance ≤ m 2^-132 -/
theorem Gr.sr {thr t Nn t' m v} (w : Rd True t t') (hv : SRVal id [grindT Nn True thr t'] m v) (h : Gr thr t) : v ≤ m * (1 / 2 ^ 132) :=
  h.elim fun _ h => sr_grindT Nn (P := id) trivial (by positivity) h.2 (w.ok trivial h.1) hv
/-- a layer line: k = b D j + zk (q + 1); s0 = certified norm, sg = the norm at which the threshold of the ζ round is set; e0, e1, e2 = certified errors (pin, γ1 if staggered, γ) -/
structure Sh where
  (n k a L D b j t q zk s0 sg tp tg tq : ℕ)
  (e0 e1 e2 : ℚ)
namespace Sh
variable (s : Sh)
def dz := 2 * (s.D * s.j - 1) + s.zk + s.s0
def eq : ℚ := ((s.a - 1).descFactorial s.q / s.q.factorial : ℕ) / (s.n.descFactorial s.q / s.q.factorial : ℕ)
/-- (label, threshold out of 2^64); z = number of ζ of degree D -/
def tab (z : ℕ) : List (ℚ × ℕ) := [(s.dz / z, 15 * 2 ^ (s.L * s.D - 72) / (s.dz + s.sg - s.s0)), (0, 2 ^ 64), (s.e0 + 1 / 2 ^ 200, s.tp), (s.e1, s.tp),
  (s.e2, s.tg), (s.eq, s.tq)]
def ok : Prop := (s.k = s.b * (s.D * s.j) + s.zk * (s.q + 1) ∧ s.n ≤ 2 ^ s.L ∧ 0 < s.tp * s.tg * s.tq) ∧ s.s0 < s.D ∧ (s.k - 1) / s.b ≤ s.D * s.j - 1 + s.zk ∧
  2 ^ (s.L * s.t - 1) ≤ xiB (2 ^ s.L) s.t ∧ 1 - (xiB (2 ^ s.L) s.t : ℚ) / ((2 ^ s.L) ^ s.t : ℕ) ≤ 1 / 2 ^ 200 ∧ 0 < xiB (2 ^ s.L) s.D ∧
  ∀ z ∈ s.tab (xiB (2 ^ s.L) s.D), 0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132
instance : Decidable s.ok := by unfold ok; infer_instance
section
variable {F Kp K0 R X U : Type} (ι : Type) [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp] [Fintype U]
  [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Field K0] [Algebra F K0] [Fintype K0]
variable (K0) in
open Classical in
/-- the layer: pin, front mid, fold, γ, queries; leaf: accepted ⟹ the extracted symbols have Wit -/
noncomputable def tree (st : Bool) (S : TS F Kp (Fin s.j) U s.b s.D) (Dom : Finset F) (mid : X → Pt (Out (R × Fin s.b × Fin s.j) Kp))
    (Wit : X → (R × Fin s.b × Fin s.j → Kp) → Prop) : Pt Prop :=
  let B := fun η => back K0 (K0 × (R → K0)) S s.zk (fun Q : powersetCard s.q Dom => Q.1) mid η (s.k - 1)
  let cl := fun x (acc : Prop) (good : (PG F R → Prop) → Prop) => acc → good fun π => Wit x fun p => Om S.T S.Xc S.zt π p.1 p.2.1 p.2.2
  if st then (B 1).treeS ι (fun ω _ => ω.1) (fun ω _ => ω.2) (fun _ _ _ _ _ => 0) s.a (s.e0 + 1 / 2 ^ 200) s.e1
    (s.dz / (Xi F Kp s.D).card) s.e2 s.eq cl
  else (B 2).tree ι (fun ω _ => ω.1) (fun ω _ => ω.2) s.a (s.e0 + 1 / 2 ^ 200) (s.dz / (Xi F Kp s.D).card) s.e2 s.eq cl
end
/-- with ANY sound front, below ANY rounds pre (a level above; ret () if none), all ground to 2^-132 -/
def Closed (st : Bool) : Prop := ∀ (F Kp K0 R X U ι : Type) [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp]
    [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Field K0] [Algebra F K0] [Fintype K0]
    (S : TS F Kp (Fin s.j) U s.b s.D) (Dom : Finset F) (O : Type) (pre : Pt O) (mid : O → X → Pt (Out (R × Fin s.b × Fin s.j) Kp))
    (Wit : O → X → _ → Prop) (A : List ℚ) (thr : ℚ → ℕ),
    Fintype.card F = 2 ^ s.L → finrank F K0 = s.t → Fintype.card ι = s.n → Dom.card = s.n →
    (∀ z ∈ s.tab (Xi F Kp s.D).card, thr z.1 ≤ z.2) → Holds (fun o => ∀ x Om, ¬ Wit o x Om → Holds (Out.no Om) (mid o x)) pre →
    (LabS A pre ∧ ∀ o x, LabS A (mid o x)) →
    (∀ ε ∈ A, 0 ≤ ε ∧ ε * thr ε / 2 ^ 64 ≤ 1 / 2 ^ 132) →
    Gr thr (pre.bind fun o => s.tree K0 ι st S Dom (mid o) (Wit o))
lemma lab_mono {α A A'} {t : Pt α} (h : LabS A t) (k : A ⊆ A') : LabS A' t := by
  induction h with
  | ret => exact .ret
  | round a _ ih => exact .round (k a) ih
variable {s}
theorem closed {st : Bool} {l0 l1} (h : s.ok) (C : if st then CertST s.n s.k s.a s.L s.t s.D s.s0 (s.D * s.b) s.e0 s.e1 s.e2 else
    CertT s.n s.k s.a s.L s.t 2 l0 l1 s.D s.s0 ∧ 1 / 2 ^ l0 ≤ s.e0 ∧ 1 / 2 ^ l1 ≤ s.e2) : s.Closed st := by
  intro F Kp K0 R X U ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S Dom O pre mid Wit A thr hF hK hι hD hg H hl hA
  classical
  obtain ⟨-, h1, h2, h3, h4, h5, ht⟩ := h
  have c := xi_card S.hK
  rw [hF] at c
  refine ⟨(s.tab (Xi F Kp s.D).card).map (·.1) ++ A, And.symm ⟨
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun z e => ?_, fun ε e => (hA ε e).2⟩), H.bind fun o H => ?_,
      (lab_mono hl.1 (List.subset_append_right ..)).bind fun o => ?_⟩⟩
  · have k : 0 ≤ z.1 ∧ z.1 * z.2 / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
      revert z
      rw [tab, List.forall_mem_cons] at ht ⊢
      exact ⟨⟨by positivity, le_trans (by dsimp only; gcongr) ht.1.2⟩, ht.2⟩
    exact le_trans (by have := k.1; have := hg z e; gcongr) k.2
  · have := fun η e1 e2 e3 => back_sound (ι := ι) (ξ := fun (ω : K0 × (R → K0)) _ => ω.1) (φ := fun ω _ => ω.2) (a := s.a) (e1 := e1)
      (e2 := e2) (e3 := e3) (εQ := s.eq) (Wit := Wit o) S s.zk (fun Q : powersetCard s.q Dom => Q.1) η (s.k - 1) h1 (by simpa using h2)
      (fun x Om => if r : Wit o x Om then (lab_triv (hl.2 o x) fun ε e => (hA ε e).1).mono fun _ _ n => absurd r n
        else (H x Om r).mono fun _ y _ => y)
      (fun T hT => by simpa only [eq, hD, Nat.choose_eq_descFactorial_div_factorial] using query_distinct Dom s.q T hT)
      (by unfold eq; positivity)
    simp only [Fintype.card_fin] at this
    cases st
    · exact (this 2 _ _ 0).1 fun x v => (C.1.raw hF hK hι h3 h4 x v).mono (add_le_add C.2.1 le_rfl) C.2.2
    · exact (this 1 _ _ _).2 (CertST.raw C hF hK hι h3 h4)
  · have a := fun x => lab_mono (hl.2 o x) (List.subset_append_right ((s.tab (Xi F Kp s.D).card).map (·.1)) A)
    cases st
    · simp only [tree, Bool.false_eq_true, ite_false]
      refine (back_lab (e5 := 0) (sh := fun _ _ _ _ _ => 0) S _ _ _ _ a ?_).1; simp [tab]
    · simp only [tree, ite_true]
      refine (back_lab S _ _ _ _ a ?_).2 ?_ <;> simp [tab]
end Sh

lemma thr_ok {ε : ℚ} {n s t : ℕ} (hs : 72 ≤ s) (e : ε ≤ n / 2 ^ s) (h : t ≤ 15 * 2 ^ (s - 72) / n) : ε * t / 2 ^ 64 ≤ 1 / 2 ^ 132 := by
  have a : (n * t : ℚ) ≤ 15 * 2 ^ (s - 72) := by exact_mod_cast (Nat.mul_le_mul_left n h).trans (Nat.mul_div_le _ _)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left] at a
  calc ε * t / 2 ^ 64 ≤ (n : ℚ) / 2 ^ (72 + u) * t / 2 ^ 64 := by gcongr
    _ = (n : ℚ) * t / 2 ^ (72 + u) / 2 ^ 64 := by ring
    _ ≤ (15 : ℚ) * 2 ^ u / 2 ^ (72 + u) / 2 ^ 64 := by gcongr
    _ ≤ _ := by rw [pow_add]; field_simp; norm_num

variable {F Kp K0 R X U ι K G I : Type} [Field F] [Fintype F] [Field Kp] [Fintype Kp] [Algebra F Kp] [Algebra Z2 Kp]
  [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] [Field K0] [Algebra F K0] [Fintype K0]
  [Field K] [Fintype K] [Algebra Z2 K] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {s : Sh} {st : Bool} (C : s.Closed st)
  (S : TS F Kp (Fin s.j) U s.b s.D) (Dom : Finset F) {thr : ℚ → ℕ} (hF : Fintype.card F = 2 ^ s.L) (h0 : finrank F K0 = s.t)
  (hι : Fintype.card ι = s.n) (hD : Dom.card = s.n) (hg : ∀ z ∈ s.tab (Xi F Kp s.D).card, thr z.1 ≤ z.2) (B : FB Kp U)
  {w : ℕ} (hK : Fintype.card K = 2 ^ w) (hw : 72 ≤ w ∧ 72 ≤ s.L * s.D) {ns : List ℕ}
  (h1 : ∀ n ∈ ns, thr ((n : ℚ) / 2 ^ w) ≤ 15 * 2 ^ (w - 72) / n) (h2 : thr (1 / 2 ^ (s.L * s.D)) ≤ 15 * 2 ^ (s.L * s.D - 72))
include S hF in
lemma cardp : (Fintype.card Kp : ℚ) = 2 ^ (s.L * s.D) := by
  have : Module.Finite F Kp := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := F), S.hK, hF, pow_mul]; simp
include C hF h0 hι hD hg hK hw h1 h2
/-- **the node layer**, masked or not, any program, grid and descent; ns lists deg, 62 and 2a - 2 -/
theorem K_top (L : X → KL K (R × Fin s.b × Fin s.j) U G I) (Gx) (hn : ∀ x, (L x).deg :: 62 :: ((L x).ai ++ (L x).ab).map (2 * ·) ⊆ ns)
    (hk : s.L * s.D ≤ w) (h3 : thr (1 / 2 ^ w + 1 / 2 ^ (s.L * s.D)) ≤ 15 * 2 ^ (s.L * s.D - 72) / 2) {Nn t' m v}
    (W : Rd True (s.tree K0 ι st S Dom (fun x => (L x).front B Gx) fun x Om => (L x).Rel fun p => B.e.repr (Om p)) t')
    (hv : SRVal id [grindT Nn True thr t'] m v) : v ≤ m * (1 / 2 ^ 132) := by
  refine Gr.sr W hv <| C F Kp K0 R X U ι S Dom Unit (ret ()) (fun _ x => (L x).front B Gx) (fun _ x Om => (L x).Rel fun p => B.e.repr (Om p)) ((1 / 2 ^ w + 1 / 2 ^ (s.L * s.D)) :: 1 / 2 ^ (s.L * s.D) :: ns.map fun n : ℕ => (n : ℚ) / 2 ^ w) thr
    hF h0 hι hD hg (.ret fun x Om => ((L x).descent_rbr_sound B Gx Om).1) ⟨.ret, fun _ x => (L x).lab B Gx (fun n e => ?_) ?_ ?_⟩ ?_
  · rw [hK]; push_cast; exact .tail _ (.tail _ (List.mem_map_of_mem (f := fun n : ℕ => (n : ℚ) / 2 ^ w) (hn x e)))
  · simp [hK, cardp S hF]
  · simp [cardp S hF]
  simp only [List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨by positivity, thr_ok hw.2 ?_ h3⟩, ⟨by positivity, thr_ok (n := 1) hw.2 (by simp) (by simpa using h2)⟩,
    fun n e => ⟨by positivity, thr_ok hw.1 le_rfl (h1 n e)⟩⟩
  have : (1 : ℚ) / 2 ^ w ≤ 1 / 2 ^ (s.L * s.D) := by gcongr; norm_num
  push_cast; rw [show (2 : ℚ) / 2 ^ (s.L * s.D) = 1 / 2 ^ (s.L * s.D) + 1 / 2 ^ (s.L * s.D) by ring]; linarith
/-- the other layers under FG.layers_sound; Θ = all F2-linear maps (Pr_map) or one injective map; ns lists 1, 2(a-1), 3(a-1), 2A - 2 -/
theorem G_top {V E Cm : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Cm] {ua : List ℕ} (hu : ua = [] → IsEmpty I)
    (Γ : X → FG K (R × Fin s.b × Fin s.j) V U G E I ua) (B' : FB K V) {pt : ℕ → K} {N} (hp : Set.InjOn pt (Set.Iic N))
    (hN : ∀ a ∈ ua, 1 ≤ a ∧ 3 * a ≤ N) {εm : ℚ} (hm : εm = 0 ∨ εm = 1 / 2 ^ (s.L * s.D)) {Θ : Cm → K →ₗ[Z2] Kp}
    (hΘ : ∀ e ≠ 0, Pr (fun c => Θ c e = 0) ≤ εm) (n1 : 1 ∈ ns) (n2 : ∀ a ∈ ua, [2 * a, 3 * a] ⊆ ns)
    (n3 : ∀ x, ∀ i < (Γ x).J, ∀ p ∈ ((Γ x).Ls i).ps, 2 * p.1 ∈ ns) {Nn t' m v}
    (W : Rd True (s.tree K0 ι st S Dom (fun x => (Γ x).front B' pt B εm Θ) fun x Om => (Γ x).Rel fun p => B.e.repr (Om p)) t')
    (hv : SRVal id [grindT Nn True thr t'] m v) : v ≤ m * (1 / 2 ^ 132) := by
  have k : ∀ n ∈ ns, (n : ℚ) / Fintype.card K ∈ 0 :: 1 / 2 ^ (s.L * s.D) :: ns.map fun n : ℕ => (n : ℚ) / 2 ^ w := fun n e => by
    rw [hK]; push_cast; exact .tail _ (.tail _ (List.mem_map_of_mem (f := fun n : ℕ => (n : ℚ) / 2 ^ w) e))
  refine Gr.sr W hv <| C F Kp K0 R X U ι S Dom Unit (ret ()) (fun _ x => (Γ x).front B' pt B εm Θ) (fun _ x Om => (Γ x).Rel fun p => B.e.repr (Om p)) _ thr hF h0 hι hD hg (.ret fun x Om => ((Γ x).layers_sound B' hp hN B hu hΘ Om).1)
    ⟨.ret, fun _ x => (Γ x).lab B' pt B εm Θ ?_ (fun a e n y => k n (n2 a e y)) fun i y p e => k _ (n3 x i y p e)⟩ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨by simpa using k 1 n1, by rcases hm with rfl | rfl <;> simp, by simp [cardp S hF], by simp⟩
  simp only [List.forall_mem_cons, List.forall_mem_map]
  exact ⟨by simp, ⟨by positivity, thr_ok (n := 1) hw.2 (by simp) (by simpa using h2)⟩,
    fun n e => ⟨by positivity, thr_ok hw.1 le_rfl (h1 n e)⟩⟩
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.Sh.closed
#print axioms SampledLists.TerminalLayers.K_top
#print axioms SampledLists.TerminalLayers.G_top
