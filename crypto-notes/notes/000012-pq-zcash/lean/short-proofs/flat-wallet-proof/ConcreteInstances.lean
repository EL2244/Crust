import RefusalsAndControls
import KeccakCircuitInhabited
import SelectedRowShapeTheorems
import StaggeredShapeThresholds
import InnerWrap

/-! Data for the flat proof and Wrap over GF(2^32) ⊂ GF(2^128), and for Compress over GF(2^23), at small circuits. -/
open Polynomial Finset Module
namespace SampledLists.BuiltInstances.Concrete
open Pt MaskedFront Fold PinProtocolCounts
open UniformProbability (Pr Pr_mono)

abbrev F32 := GaloisField 2 32
abbrev K128 := FiniteField.Extension F32 2 4
noncomputable instance : Fintype F32 := Fintype.ofFinite _
noncomputable instance : Fintype K128 := Fintype.ofFinite _
lemma hF : finrank Z2 F32 = 32 := GaloisField.finrank 2 (by norm_num)
lemma hK : finrank F32 K128 = 4 := FiniteField.finrank_extension _ _ _
abbrev I128 := Fin (finrank Z2 K128)

/-! ### The flat proof at the sizes of the test circuit -/
section Flat
open FlatSoundness HonestLayersModel

noncomputable def cellAt : Cube 10 × Fin 3 ↪ Fin 174 × Fin (2 ^ 5) × Fin 9 :=
  (Function.Embedding.nonempty_of_card_le (by simp)).some
def wireAt : Fin 3 → Cube 2 := ![![false, false], ![true, false], ![false, true]]
/-- one gate: the first layer computes x₀ x₁ + x₂, the others copy it, the closing rows ask for 0, and x₂ is public -/
noncomputable def andShape : Shape F32 K128 (Fin 3) (Fin 3) Unit I128 (Fin 174) Bool I128 11 10 5 9 :=
  let S := (shape_ex (G := Fin 3) (Row := Fin 3) (Z := Unit) (X := Bool) (l := 11) (hc := 10) (m := 5) (n := 9) hF hK
    (by norm_num) (4 : Fin 174)).some
  { S with
    τ0 := { S.τ0 with
      hu := 2, u0 := 1, wp := fun g => some (wireAt g, ()), th := 1, kap := 0, k0 := fun _ => rfl
      rf := fun _ u s => if s.1 = 0 ∧ u = wireAt s.2 then 1 else 0
      r0 := fun _ => funext fun s => if_neg fun h => (by decide : ∀ g, 1 ≠ wireAt g) _ h.2
      je := fun _ _ => .proj 0, pa := fun _ => (S.yi 0, S.yi 0)
      T := fun i => ⟨0, 1, fun _ _ => i = 0, fun _ _ => .proj 0, fun _ _ => .proj 1, 1,
        fun _ => .proj (if i = 0 then 2 else 0), 0, by simp, 0, 0, 0, 0, 0, 0, 0,
        fun _ => .proj (0, 2) ∘ₗ .fst _ _ _, 0⟩ }
    pub := fun st _ _ => if st then 1 else 0
    cl := fun c _ => some (cellAt c, ⟨0, by norm_num [rankK hF hK]⟩) }
theorem and_rel (st om) : let x := fun i => andShape.bits om (0, i) ()
    (andShape.τ st).Rel (andShape.bits om) om ↔ x 0 * x 1 = x 2 ∧ x 2 = if st then 1 else 0 := by
  intro x
  have b0 : ∀ c g, (andShape.τ st).bw (andShape.bits om) 0 c g = x g := fun c g => by
    show 0 + ∑ s : Cube 10 × Fin 3, (if s.1 = 0 ∧ wireAt g = wireAt s.2 then 1 else 0) * andShape.bits om s () = _
    rw [zero_add, sum_eq_single (0, g) (fun s _ n => by
      rw [if_neg fun h => n (Prod.ext h.1 ((by decide : ∀ a b, wireAt a = wireAt b → b = a) _ _ h.2)), zero_mul]) (by simp)]
    simp [x]
  have b4 : ∀ c, (andShape.τ st).bw (andShape.bits om) 4 c 0 = x 0 * x 1 + x 2 := fun c => by
    rw [← b0 c, ← b0 c, ← b0 c]; simp [Tab.bw, TL.ev, Shape.τ, andShape]
  have pb : upb K128 (andShape.bits om (0, 2)) ⬝ᵥ 1 = (if st then 1 else 0) ↔ x 2 = if st then 1 else 0 := by
    rw [← (algebraMap Z2 K128).injective.eq_iff]; cases st <;> simp [upb, dotProduct, x]
  refine ⟨fun h => ⟨CharTwo.add_eq_zero.1 ((b4 0).symm.trans (h.1.1 0 default ⟨0, by norm_num [rankK hF hK]⟩)),
    pb.1 ((h.2 0 (by norm_num)).2 0)⟩, fun h => ⟨⟨fun c _ _ => (b4 c).trans (CharTwo.add_eq_zero.2 h.1),
      fun c j => gl0 (andShape.τ st) (fun _ => ⟨rfl, rfl, rfl⟩) _ om c j 4 ▸ dvd_zero _⟩, fun _ _ => ⟨fun _ _ => rfl, fun _ => pb.2 h.2⟩⟩⟩
/-- each statement has an array that is a witness and one that is not -/
theorem and_witness (st) : ∃ om om', (andShape.τ st).Rel (andShape.bits om) om ∧
    ¬ (andShape.τ st).Rel (andShape.bits om') om' := by
  have h : ∀ (a : Z2) c z, andShape.bits (fun _ => andShape.e.equivFun.symm fun _ => a) c z = a := fun a c z =>
    congrFun (andShape.e.equivFun.apply_symm_apply _) _
  refine ⟨fun _ => andShape.e.equivFun.symm fun _ => if st then 1 else 0,
    fun _ => andShape.e.equivFun.symm fun _ => if st then 0 else 1, ?_, ?_⟩ <;>
  simp only [and_rel, h] <;> cases st <;> decide

/-- flat_j9_q12_p201 at andShape -/
theorem flat_closed : ∃ (ka : Basis (Fin 4) F32 K128) (A : Fin 12 → Finset F32) (r4 : Rows4 174 4), (∀ s, (A s).Nonempty) ∧
    ∀ Nn t v, SRVal id [grindL Nn True gb (widen True (Fin 201 → K128 × K128) (fl (Fin 1507328) andShape ka A r4
      (fun (ω : Fin 201 → Aset K128 × K128) j => (ω j).1.1) (fun ω j => (ω j).2) 2582 (1 / 2 ^ 132) (1 / 2 ^ 125)
      (1 / 2 ^ 110)) fun (ω : Fin 201 → Aset K128 × K128) j => ((ω j).1.1, (ω j).2))] t v → v ≤ t * (1 / 2 ^ 132) := by
  obtain ⟨-, -, -, -, A, ka, r4, -, a, b, -⟩ := running_example hF hK
  exact ⟨ka, A, r4, fun s => card_pos.1 (by rw [b]; split_ifs <;> norm_num), fun Nn _ _ h =>
    (flat_j9_q12_p201 _ ka A r4 (by norm_num) (Fintype.card_fin _) a b Nn h).1⟩

/-- the hypotheses of walletSound_parts hold together at andShape: k = 1,165, agreement 2,582, 201 samples, 12 columns -/
theorem walletSound_hyps : ∃ (Qs : Type) (_ : Fintype Qs) (_ : Nonempty Qs)
    (D : FD Z2 F32 (Fin 174) (Fin 201) K128 (Fin 201 → Aset K128 × K128) Bool
      (Out K128 (Fin 3) Unit (Fin 174 × Fin (2 ^ 5) × Fin 9) 10) Qs I128 (2 ^ 5) 9 7)
    (W : Type) (_ : AddCommGroup W) (_ : Module K128 W) (Φ : FlatSoundness.Fmt D W 11)
    (pr : K128 →ₗ[F32] F32) (pt : Qs → Fin 12 → F32) (r4 : Fin 174 → Fin 4 → Fin 4)
    (Bx : _ → (Fin 201 → K128) → D.St → ∀ ζ : K128, Rt D.xp.T ζ → (Fin 201 → K128) × Rt D.xp.T ζ → F32 → (Fin 4 → Fin 4) → K128),
    (∀ ω y0 s ζ y' c x i, Bx ω y0 s ζ y' c x (r4 i) = D.xp.Cv ω y0 s ζ y' c x (some i)) ∧ pr ≠ 0 ∧
    Function.Injective r4 ∧ (∀ Q u, u ∈ D.P0.pos Q ↔ ∃ t, pt Q t = u) ∧ 1 / (Fintype.card K128 : ℚ) ≤ D.ε1 ∧
    Gen F32 D.et 4 ∧ (∀ (x : Fin 1507328 → F32) v, SampledLists.PinOK (Fin 1 → F32) D.P0.ξ D.P0.φ x v 1164 2582 4 3
      (1 / 2 ^ 132) (1 / 2 ^ 125)) ∧ D.P0.Zs.Nonempty ∧ (∀ ζ ∈ D.P0.Zs, Gen F32 (th D.P0.T ζ) 4) ∧
    (∀ T : Finset F32, T.card < 2582 → Pr (fun Q => D.P0.pos Q ⊆ T) ≤ 1 / 2 ^ 110) ∧
    ∀ st, ∃ om om', Φ.Rel st om ∧ ¬ Φ.Rel st om' := by
  classical
  obtain ⟨-, -, -, -, A, ka, r4, -, a, b, -⟩ := running_example hF hK
  let S := andShape
  have n : ∀ s, Nonempty (A s) := fun s => (card_pos.1 (by rw [b]; split_ifs <;> norm_num)).to_subtype
  refine ⟨∀ s, A s, inferInstance, inferInstance, _, _, _, _,
    S.fmt (fun (ω : Fin 201 → Aset K128 × K128) j => (ω j).1.1)
      (fun ω j i => (ω j).2 ^ (i.1 / 4) * ka ⟨i.1 % 4, by omega⟩) fun Q : ∀ s, A s => univ.image fun s => (Q s).1,
    ka.coord 0, fun Q s => (Q s).1, r4.dig,
    r4.Bx _ fun (ω : Fin 201 → Aset K128 × K128) j i => (ω j).2 ^ (i / 4) * ka ⟨i % 4, by omega⟩, ?_, fun e => by simpa using LinearMap.congr_fun e (ka 0), r4.inj,
    fun Q u => mem_image.trans (by simp), le_rfl, A_gen hF hK S.het, ?_, ⟨_, S.het⟩,
    fun _ h => gen_th _ (A_gen hF hK h), fun T hT => ?_, fun st => ?_⟩
  · exact r4.hB _ fun _ _ _ => rfl
  · exact FlatShapeNineteen.row F32 (Fin 1507328) (Fin 174) K128 (fun i => i.1 / 4) (fun i => ka ⟨i.1 % 4, by omega⟩)
      (Aset K128) (cardF hF) hK (Fintype.card_fin _) (fun i => by omega) (pack_ind ka) (fun _ => A_deg hF hK)
      (A_card hF hK)
  · refine (Pr_mono fun Q h s => h (mem_image_of_mem _ (mem_univ s))).trans ((query_strat A a (by simp) T hT).trans ?_)
    simp only [b, Fintype.card_fin]; decide +kernel
  · obtain ⟨om, om', h, h'⟩ := and_witness st
    exact ⟨om, om', (S.rel ..).2 h, fun z => h' ((S.rel ..).1 z)⟩

section
variable {K G Row Z I F R J Ω X Qs U ι Dt : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype G]
  [DecidableEq G] [Fintype Row] [DecidableEq Row] [Fintype Z] [DecidableEq Z] [Fintype I] [Field F] [Fintype F]
  [Algebra F K] [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype Qs] [Fintype U]
  [DecidableEq U] [Algebra Z2 F] [IsScalarTower Z2 F K] {l hc m n q lh : ℕ} {S : Shape F K G Row Z I R X U l hc m n}
  (L : Lo S J Ω Qs ι Dt q lh)
/-- V's B side exists for every layout -/
noncomputable def bsOf : L.Bs :=
  ⟨fun ω y s ζ y' c x => Function.extend L.r4 (fun i => L.D.xp.Cv ω y s ζ y' c x (some i)) 0,
    fun _ _ _ _ _ _ _ _ => L.r4.injective.extend_apply _ _ _⟩
open Classical in
/-- the same layout with weights w on the data rows, and with the opened columns as positions -/
noncomputable def reweigh (w : J → Dt → K) : Lo S J Ω Qs ι Dt q lh :=
  { L with φ := fun _ j i => (L.ρ.symm i).elim (w j) (Sum.elim 1 L.ka), φP := fun _ _ _ => by simp
           pos := fun Q => univ.image (L.pt Q) }
lemma good_reweigh (w) {c : L.Cn} (g : L.Good c) : ∃ c', (reweigh L w).Good c' :=
  ⟨⟨c.ω, c.cf, c.ζ, c.c, c.Q, c.gm, c.e⟩, g.hx, g.he, g.hζ, g.ξi, g.ξg, g.xi, g.unit, g.ga, g.gcd⟩
end

section
variable {R J Dt : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J] {l m n q lh : ℕ}
  (S : Shape F32 K128 Unit Unit Unit I128 R Unit I128 l 10 m n) (p : R × Fin (2 ^ m) × Fin n) (u v : I128)
/-- the same pads; the only check is that bits u and v of symbol p agree -/
noncomputable def eqShape : Shape F32 K128 Unit Unit Unit I128 R Unit I128 l 10 m n :=
  { S with
    τ0 := { S.τ0 with
      th := 1, je := 0
      T := fun i => { S.τ0.T i with
        ow := 0, how := by simp, gr := 0, gc := 0, ck := 0
        Fm := fun _ => (.proj (0, ()) + .proj (1, ()) : Dual K128 (Cube 10 × Unit → K128)) ∘ₗ .fst _ _ _ } }
    pub := 0
    cl := fun c _ => some (p, if c.1 = 0 then u else v) }
theorem eq_rel (om) : ((eqShape S p u v).τ ()).Rel ((eqShape S p u v).bits om) om ↔
    S.e.repr (om p) u = S.e.repr (om p) v := by
  have pb : upb K128 ((eqShape S p u v).bits om (0, ())) ⬝ᵥ 1 + upb K128 ((eqShape S p u v).bits om (1, ())) ⬝ᵥ 1 = 0 ↔
      S.e.repr (om p) u = S.e.repr (om p) v := by
    have n : (1 : Cube 10) ≠ 0 := by decide
    rw [← CharTwo.add_eq_zero (a := S.e.repr (om p) u), ← map_eq_zero (algebraMap Z2 K128), map_add]
    simp [upb, dotProduct, Shape.bits, eqShape, n]
  exact ⟨fun h => pb.1 ((h.2 0 (by norm_num)).2 0), fun h => ⟨⟨fun _ _ _ => rfl,
    fun c j => gl0 ((eqShape S p u v).τ ()) (fun _ => ⟨rfl, rfl, rfl⟩) _ om c j 4 ▸ dvd_zero _⟩,
    fun _ _ => ⟨fun _ _ => rfl, fun _ => pb.2 h⟩⟩⟩
variable {S p} (L : Lo S J Unit Unit F32 Dt q lh) (hp : p ∉ L.Pd ∧ ∃ i, p.1 = L.ρ (.inl i))
noncomputable def eqLo : Lo (eqShape S p u v) J Unit Unit F32 Dt q lh :=
  { L with
    cell := fun _ _ _ h => Option.some.inj h ▸ hp
    tp := fun i e => { L.tp i e with C := fun _ _ _ _ => rfl, F := fun _ _ => add_zero (0 : K128) } }
lemma good_eqLo {c : L.Cn} (g : L.Good c) : ∃ c', (eqLo u v L hp).Good c' :=
  ⟨⟨c.ω, c.cf, c.ζ, (c.c.1, 0), c.Q, c.gm, c.e⟩, g.hx, g.he, g.hζ, g.ξi, g.ξg, g.xi, g.unit, g.ga, g.gcd⟩
end

/-- the hypotheses of simulates, wi and plays hold together, for any weights w of the samples on the data rows;
there is more than one mask, two witnesses differ in a bit, and some array is not a witness -/
theorem simulates_hyps (w : Fin 201 → Fin 169 → K128) :
    ∃ (S : Shape F32 K128 Unit Unit Unit I128 (Fin 169 ⊕ Unit ⊕ Fin 4) Unit I128 11 10 5 9)
      (L : Lo S (Fin 201) Unit Unit F32 (Fin 169) 12 4) (c : L.Cn) (_ : L.Bs) (_ : Fintype L.Msk),
      L.Good c ∧ (∀ j i, L.φ () j (L.ρ (.inl i)) = w j i) ∧ (∀ u, u ∈ L.pos () ↔ ∃ t, L.pt () t = u) ∧
      L.Pd.card = 221 ∧ Nontrivial L.Msk ∧ ∃ a b d, (S.τ ()).Rel (S.bits a) a ∧ (S.τ ()).Rel (S.bits b) b ∧
        S.bits a ≠ S.bits b ∧ ¬ (S.τ ()).Rel (S.bits d) d := by
  classical
  obtain ⟨S, L, c, g, p, -⟩ := good_exists hF hK
  obtain ⟨x, hx⟩ : ∃ x, x ∉ L.Pd ∧ ∃ i, x.1 = L.ρ (.inl i) := by
    obtain ⟨x, h, h'⟩ := exists_mem_notMem_of_card_lt_card (s := L.Pd)
      (t := univ.image fun y : Fin (2 ^ 5) × Fin 9 => (L.ρ (.inl 0), y))
      (by rw [p, card_image_of_injective _ (Prod.mk_right_injective _)]; simp)
    obtain ⟨y, -, rfl⟩ := mem_image.1 h
    exact ⟨_, h', 0, rfl⟩
  let u : I128 := ⟨0, by norm_num [rankK hF hK]⟩
  let v : I128 := ⟨1, by norm_num [rankK hF hK]⟩
  obtain ⟨c₁, g₁⟩ := good_eqLo u v L hx g
  obtain ⟨c', g'⟩ := good_reweigh _ w g₁
  have := g'.fin
  refine ⟨_, _, c', bsOf _, Fintype.ofFinite _, g', fun _ _ => by simp [reweigh], fun _ => by simp [reweigh], p,
    ⟨⟨⟨0, zero_mem _, fun _ _ => ⟨0, by rw [C_0, mul_zero]; rfl, fun _ => rfl⟩, by simp⟩,
      ⟨(0, 0, 1), ⟨zero_mem _, zero_mem _, fun _ _ => mem_degreeLT.2 (degree_one_le.trans_lt (by exact_mod_cast Nat.succ_pos _))⟩,
      fun _ _ => ⟨0, by rw [C_0, mul_zero]; rfl, fun _ => rfl⟩, by simp⟩,
      fun e => zero_ne_one (congrArg (fun a => a.1.2.2 0) e)⟩⟩,
    0, fun _ => S.e.equivFun.symm 1, fun _ => S.e u, (eq_rel ..).2 (by simp), (eq_rel ..).2 ?_, fun e => ?_,
    fun h => ?_⟩
  · exact (congrFun (S.e.equivFun.apply_symm_apply 1) u).trans (congrFun (S.e.equivFun.apply_symm_apply 1) v).symm
  · have : S.e.repr 0 _ = S.e.equivFun (S.e.equivFun.symm 1) _ := congrFun (congrFun e (0, ())) ()
    rw [LinearEquiv.apply_symm_apply] at this
    simp at this
  · have := (eq_rel ..).1 h
    simp [u, v, Finsupp.single_apply, Fin.ext_iff] at this
end Flat

/-! ### 2^l calls of a permutation of Keccak's form -/
abbrev Rk := Fin 320
abbrev Gk := GK Rk Unit
abbrev Pk (l : ℕ) := Cube l × Fin 3 × Rk × Fin 5
variable (L : Sta Rk ≃ₗ[Z2] Sta Rk) (rc : ℕ → Sta Rk)
section
variable {l : ℕ} (M : Fin 3 → Cube l → Dual K128 (Gk → K128))

noncomputable def junIx : Bool × Rk × Fin 5 ↪ Cube 5 × I128 :=
  (Function.Embedding.nonempty_of_card_le (by simp [rankK hF hK])).some
noncomputable def place (i : ℕ) := (PK_place (Rw := Rk) (Fintype.card_fin _) i).some
open Classical in
/-- six layers, all 3,200 junction bits, and the row k + z₀ z₁ for two linear forms z₀, z₁ of the inputs -/
noncomputable def kecCirc (k : K128) : Circ K128 Gk (Fin 3) Unit I128 l 5 where
  Γ i := kec L rc i _ _ (Function.Embedding.inl.trans (place i))
  live := 1
  c0 _ := Sum.elim (fun g => padL g.2.1 g.2.2 (![0, 0, 0, rc 8, rc 17] g.1)) 0
  p := { k := fun _ => k, co := 0, ct := fun w _ => if w = 2 then 1 else 0, lf := fun _ => 0, rt := fun _ => 1 }
  sum w := w = 2
  M := M
  rk w := w
  dp w := if w = 2 then 6 else 0
  sg := 1
  hco := by simp
  hct := by simp
  hdp := by decide
  hsg := by simp
  pl i _ := (fun _ => false, place i (.inr 0))
  uc i _ a j := if 0 < i ∧ (a, j) = place i (.inr 0) then some 0 else none
  huc i c a j u h := by
    split_ifs at h with z
    obtain rfl := Option.some.inj h
    exact ⟨z.1, fun q w => Sum.inl_ne_inr ((place i).injective (w.trans z.2))⟩
  hpl _ := ite_eq_left ⟨one_pos, rfl⟩
  g := 0
  f := 5
  row _ := some 2
  bX := _
  ind := powers_ex.choose_spec
  je j i := (Function.partialInv junIx (j, i)).elim 0 fun a => jun L a.1 a.2

variable {P : Type} (e : Pk l ↪ P)
/-- segments 0, 1, 2 read the three states; segments 3, 4 read states 1, 2 again -/
def kecCell (c : Cube l) : Gk → Option P :=
  Sum.elim (fun g => if h : g.2.2.1 < 5 then some (e (c, ![0, 1, 2, 1, 2] g.1, g.2.1, ⟨_, h⟩)) else none) fun _ => none
noncomputable def kecRow (B : P → Z2) (c : Cube l) (g : Gk) : Z2 := (kecCirc L rc M 0).c0 c g + (kecCell e c g).elim 0 B
lemma st_row (B : P → Z2) (c s) : st s (kecRow L rc M e B c) =
    (fun q => B (e (c, ![0, 1, 2, 1, 2] s, q))) + ![0, 0, 0, rc 8, rc 17] s := by
  funext q
  show padL q.1 (c5 q.2) _ + (dite _ _ _ : Option P).elim 0 B = _
  rw [padL_c5, dif_pos (show (c5 q.2).1 < 5 from q.2.2), add_comm]; rfl
/-- the relation: the row vanishes, and at every call the second and third states are those after 9 and 18 rounds -/
theorem kec_rel (k : K128) (B : P → Z2) : (kecCirc L rc M k).Rel (kecRow L rc M e B) ↔
    k + (∑ c, M 0 c (upb K128 (kecRow L rc M e B c))) * (∑ c, M 1 c (upb K128 (kecRow L rc M e B c))) = 0 ∧
    ∀ c, (fun q => B (e (c, 1, q))) = rnds L rc 0 9 (fun q => B (e (c, 0, q))) ∧
      (fun q => B (e (c, 2, q))) = rnds L rc 0 18 fun q => B (e (c, 0, q)) := by
  classical
  have s := st_row L rc M e B
  generalize kecRow L rc M e B = b at s
  refine and_congr ?_ (forall_congr' fun c => ?_)
  · have v := congrFun (((kecCirc L rc M k).val_iff b _).2 rfl)
    have v0 := v 0
    have v1 := v 1
    have v2 := v 2
    generalize (kecCirc L rc M k).val b = u at *
    have : u 2 = k + u 0 * u 1 := v2.symm.trans (by simp [Circ.stepv, kecCirc])
    rw [show ∑ c, M 0 c (upb K128 (b c)) = u 0 from v0, show ∑ c, M 1 c (upb K128 (b c)) = u 1 from v1, ← this]
    exact ⟨fun h => h default 2 rfl, fun h _ _ z => Option.some.inj z ▸ h⟩
  · have h3 : st 3 (b c) = st 1 (b c) + rc 8 := by simp [s]
    have h4 : st 4 (b c) = st 2 (b c) + rc 17 := by simp [s]
    rw [circ_kec L rc (kecCirc L rc M k) (fun _ => rfl) (fun j i => Function.partialInv junIx (j, i))
      (fun a => ⟨_, _, Function.partialInv_left junIx.injective a⟩) (fun _ _ => rfl) b c rfl h3 h4]
    refine (and_congr_right' (and_iff_left_of_imp (back_segment_rounds L rc
      (w := fun i => (kecCirc L rc M k).bw b i c) (fun _ => rfl) h3 h4).2)).trans ?_
    show _ ∧ st 2 (b c) = rnds L rc 0 18 (st 0 (b c)) ↔ _
    simp [s]
lemma kec_calls (k : K128) (B : P → Z2) : let b := kecRow L rc M e B
    (kecCirc L rc M k).Rel b → ∀ c, st 1 (b c) = rnds L rc 0 9 (st 0 (b c)) ∧ st 2 (b c) = rnds L rc 0 18 (st 0 (b c)) ∧
      st 2 ((kecCirc L rc M k).bw b 6 c) = rnds L rc 0 24 (st 0 (b c)) := fun h c =>
  (circ_kec L rc (kecCirc L rc M k) (fun _ => rfl) (fun j i => Function.partialInv junIx (j, i))
    (fun a => ⟨_, _, Function.partialInv_left junIx.injective a⟩) (fun _ _ => rfl) _ c rfl
    (by simp [st_row]) (by simp [st_row])).1 (h.2 c)
/-- for all inputs there are committed bits that satisfy one statement and fail another -/
theorem kec_witness (s : Cube l → Sta Rk) : ∃ (B : P → Z2) (k : K128), (∀ c q, B (e (c, 0, q)) = s c q) ∧
    (kecCirc L rc M k).Rel (kecRow L rc M e B) ∧ ¬ (kecCirc L rc M (k + 1)).Rel (kecRow L rc M e B) := by
  let B : P → Z2 := Function.extend e (fun a => rnds L rc 0 (9 * a.2.1) (s a.1) a.2.2) 0
  have h : ∀ a, B (e a) = _ := e.injective.extend_apply _ _
  refine ⟨B, -_, fun c q => h _, (kec_rel L rc M e _ B).2 ⟨neg_add_cancel _, fun c => ?_⟩,
    fun z => one_ne_zero (α := K128) (by linear_combination ((kec_rel L rc M e _ B).1 z).1)⟩
  simp only [h]; exact ⟨rfl, rfl⟩
lemma rowT_kec {Q V : Type} (e : Pk l ↪ Q × V) (k : K128) (B : Q → V → Z2) :
    rowT (kecCirc L rc M k).c0 (kecCell e) B = kecRow L rc M e fun a => B a.1 a.2 := rfl
end

/-! ### Wrap, with 512 calls of three committed states each -/
section
variable (M : Fin 3 → Cube 9 → Dual K128 (Gk → K128))
noncomputable def bas : Basis (Fin 32) Z2 F32 := finBasisOfFinrankEq Z2 F32 hF
noncomputable def u1 : K128 := (Algebra.trace_surjective F32 K128 1).choose
lemma hu1 : Algebra.trace F32 K128 u1 = 1 := (Algebra.trace_surjective F32 K128 1).choose_spec
noncomputable def ptN (c : ℕ) : F32 :=
  if h : c < 2 ^ 32 then (Fintype.equivFinOfCardEq (cardF hF)).symm ⟨c, h⟩ else 0
noncomputable def into (P : Type) [Fintype P] (h : 2457600 ≤ Fintype.card P) : Pk 9 ↪ P :=
  (Function.Embedding.nonempty_of_card_le (by simpa using h)).some
noncomputable def wrapOf (r m n : ℕ) (hr : r ≤ 2 ^ 8) (hc : 4800 ≤ r * (m + 1)) (hn : n ≤ 2 ^ 32) :
    WrapData F32 K128 Gk (Fin 3) Unit I128 K128 (Fin 32) 9 5 r 8 m n 15 where
  hF := hF
  hK := hK
  e := bas
  ka := finBasisOfFinrankEq F32 K128 hK
  hr := hr
  C := kecCirc L rc M
  hd _ := rfl
  cell := kecCell (into _ (by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith))
  τ := (Zk_ok hF hK).2.2.choose
  hτ := (Zk_ok hF hK).2.2.choose_spec
  pt := ptN
  hpt a x b y z := by
    rw [ptN, ptN, dif_pos (lt_of_lt_of_le x hn), dif_pos (lt_of_lt_of_le y hn)] at z
    exact congrArg Fin.val ((Equiv.injective _) z)
noncomputable def wrap448 : WrapData F32 K128 Gk (Fin 3) Unit I128 K128 (Fin 32) 9 5 184 8 27 20971520 15 :=
  wrapOf L rc M _ _ _ (by norm_num) (by norm_num) (by norm_num)
noncomputable def wrap480 : WrapData F32 K128 Gk (Fin 3) Unit I128 K128 (Fin 32) 9 5 172 8 29 10485760 15 :=
  wrapOf L rc M _ _ _ (by norm_num) (by norm_num) (by norm_num)
noncomputable def wrap528 : WrapData F32 K128 Gk (Fin 3) Unit I128 K128 (Fin 32) 9 5 156 8 32 5242880 15 :=
  wrapOf L rc M _ _ _ (by norm_num) (by norm_num) (by norm_num)
noncomputable abbrev bs : F32 ≃+ (Fin 32 → Z2) := bas.equivFun.toAddEquiv
noncomputable abbrev xi448 (ω : Fin 121 → K128 × K128) (j : Fin 121) : K128 :=
  (ω j).1 - (low bs (wj 121 7 (j + 1)) (Algebra.trace F32 K128 (ω j).1) - omj bs (j + 1)) • u1
noncomputable abbrev xiOne {p : ℕ} (ω : Fin p → K128 × K128) (j : Fin p) : K128 :=
  (ω j).1 - (low bs 1 (Algebra.trace F32 K128 (ω j).1) - omj bs 1) • u1

/-- the three Wrap theorems at these data, every round ground by 22 bits -/
theorem wrap_closed (Nn : Type) (t : ℕ) (v : ℚ) :
    (SRVal id [grindL Nn True (fun _ => 22) ((wrap448 L rc M).tree (Fin 20971520) xi448 (fun ω j => (ω j).2)
      2 625 1 7 25 (1 / 2 ^ 123) (1 / 2 ^ 118))] t v → v ≤ t * (1 / 2 ^ 132)) ∧
    (SRVal id [grindL Nn True (fun _ => 22) ((wrap480 L rc M).tree (Fin 10485760) (xiOne (p := 168)) (fun ω j => (ω j).2)
      1 1218 3 8 24 (1 / 2 ^ 123) (1 / 2 ^ 120))] t v → v ≤ t * (1 / 2 ^ 132)) ∧
    (SRVal id [grindL Nn True (fun _ => 22) ((wrap528 L rc M).tree (Fin 5242880) (xiOne (p := 150)) (fun ω j => (ω j).2)
      1 1291 3 9 23 (1 / 2 ^ 123) (1 / 2 ^ 120))] t v → v ≤ t * (1 / 2 ^ 132)) :=
  ⟨wrap448_top (by norm_num) Nn bs hu1 _ (Fintype.card_fin _) (by simp [wrapTab]) (.refl _ _),
    wrap480_top (by norm_num) Nn bs hu1 _ (Fintype.card_fin _) (by simp [wrapTab]) (.refl _ _),
    wrap528_top (by norm_num) Nn bs hu1 _ (Fintype.card_fin _) (by simp [wrapTab]) (.refl _ _)⟩

open Classical in
/-- the back end of wrap448, with 7 distinct columns among the first 20,971,520 points -/
noncomputable def kd448 : KD Z2 F32 (Fin 184) (Fin 121) K128 (Fin 0) (Fin 121 → K128 × K128) K128
    (St K128 (Gk → K128) (Fin 3) Unit 9) (powersetCard 7 ((range 20971520).image ptN)) (Fin 32) (2 ^ 4) 27 5 8 4 :=
  let A := wrap448 L rc M
  kd hF bas A.hr A.C A.cell xi448 (fun ω j i => (ω j).2 ^ (i.1 / 4) * A.ka ⟨i.1 % 4, by omega⟩) (Zk A.τ) Fin.elim0 (·.1)
/-- the hypotheses of layered_front_k hold together at k = 448 -/
theorem kd448_hyps : let D := kd448 L rc M
    1 / (Fintype.card K128 : ℚ) ≤ D.ε1 ∧ 2 / (Fintype.card K128 : ℚ) ≤ D.ε2 ∧
    (∀ (x : Fin 20971520 → F32) v, SampledLists.PinOK (Fin 2 → F32) D.P0.ξ D.P0.φ x v 447 625 4 1
      (1 / 2 ^ 123) (1 / 2 ^ 118)) ∧ D.P0.Zs.card = 2 ^ 127 ∧ (∀ ζ ∈ D.P0.Zs, Gen F32 ζ 4) ∧
    (∀ T : Finset F32, T.card < 625 →
      Pr (fun q => D.P0.pos q ⊆ T) ≤ ((624).choose 7 : ℚ) / (20971520).choose 7) ∧
    ∃ (Φ : MaskedFront.Fmt D 5) (e : Pk 9 ↪ Fin 184 × Fin (2 ^ 4) × Fin 28 × Fin 32), ∀ k B,
      Φ.Rel k B ↔ (kecCirc L rc M k).Rel (kecRow L rc M e fun a => B a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  classical
  let A := wrap448 L rc M
  refine ⟨le_rfl, le_rfl, A.pin_cls (w := 46) le_rfl (Fintype.card_fin _) bs hu1 Layered448.rawCoins,
    (Zk_ok hF hK).2.1 _ A.hτ, (Zk_ok hF hK).1 _, fun T h => ?_, fmt .., _, fun _ _ => fmt_rel ..⟩
  have := query_distinct ((range 20971520).image ptN) 7 T h
  rwa [card_image_of_injOn (by rw [coe_range]; exact A.hpt), card_range] at this

/-! ### Compress, over GF(2^23) -/
abbrev F23 := GaloisField 2 23
abbrev Ext23 (d : ℕ) [NeZero d] := FiniteField.Extension F23 2 d
noncomputable instance : Fintype F23 := Fintype.ofFinite _
noncomputable instance (d : ℕ) [NeZero d] : Fintype (Ext23 d) := Fintype.ofFinite _
lemma card23 : Fintype.card F23 = 2 ^ 23 := by rw [Fintype.card_eq_nat_card, GaloisField.card 2 23 (by norm_num)]
lemma rank115 : finrank Z2 (Ext23 5) = 115 := by
  rw [← Module.finrank_mul_finrank Z2 F23, GaloisField.finrank 2 (by norm_num), FiniteField.finrank_extension]
abbrev V115 := Fin (finrank Z2 (Ext23 5))
noncomputable def ts6 : TS F23 (Ext23 5) (Fin 6) V115 16 5 := (TS.ex (by norm_num) (by norm_num)
  (FiniteField.finrank_extension ..) (by norm_num [rank115]) (by rw [card23]; decide +kernel)).some
noncomputable def ts7 : TS F23 (Ext23 5) (Fin 7) V115 15 5 := (TS.ex (by norm_num) (by norm_num)
  (FiniteField.finrank_extension ..) (by norm_num [rank115]) (by rw [card23]; decide +kernel)).some
noncomputable def cell6 := kecCell (into ((Fin 223 × Fin 16 × Fin 6) × V115) (by simp [rank115]))
noncomputable def cell7 := kecCell (into ((Fin 204 × Fin 15 × Fin 7) × V115) (by simp [rank115]))

open Classical in
/-- the two Compress theorems at these data, each with one positive threshold for all rounds -/
theorem compress_closed (Nn : Type) (t : ℕ) (v : ℚ) : let C := kecCirc L rc M
    (SRVal id [grindT Nn True (fun _ => 1133154177358) (ts6.tree F23 (fun k => front (C k).p (C k).top (C k).lay 6)
      (fun k c => upb K128 ((C k).c0 c)) (embT K128 cell6) (fun Q : powersetCard 8 (univ : Finset F23) => Q.1)
      (fun (ω : Ext23 603 × (Fin 223 → Ext23 603)) _ => ω.1) (fun ω _ => ω.2) (fun k B => (C k).Rel (rowT (C k).c0 cell6 B))
      2 720 2 (1 / 2 ^ 116 + 1 / 2 ^ 200) (1 / 2 ^ 116)
      (((720 - 1).choose 8 : ℚ) / (univ : Finset F23).card.choose 8))] t v → v ≤ t * (1 / 2 ^ 132)) ∧
    (SRVal id [grindT Nn True (fun _ => 343782383921) (ts7.treeS F23 (fun k => front (C k).p (C k).top (C k).lay 6)
      (fun k c => upb K128 ((C k).c0 c)) (embT K128 cell7) (fun Q : powersetCard 8 (univ : Finset F23) => Q.1)
      (fun (ω : Ext23 390 × (Fin 204 → Ext23 390)) _ => ω.1) (fun ω _ => ω.2) (fun k B => (C k).Rel (rowT (C k).c0 cell7 B))
      835 4 (1001836546 / 2 ^ 145 + 1 / 2 ^ 200) (1001836546 / 2 ^ 145) (728321402 / 2 ^ 142)
      (((835 - 1).choose 8 : ℚ) / (univ : Finset F23).card.choose 8))] t v → v ≤ t * (1 / 2 ^ 132)) :=
  have h := cardK hF hK
  have c : Fintype.card F23 = 8388608 := card23
  ⟨oneSample_top (d0 := 15) (by norm_num) Nn ts6 _ (fun _ => rfl) cell6 card23 h (FiniteField.finrank_extension ..) c univ c
      (by simp only [compressTab, List.forall_mem_cons]; decide +kernel) (.refl _ _),
    staggered_top (d0 := 15) (by norm_num) Nn ts7 _ (fun _ => rfl) cell7 card23 h (FiniteField.finrank_extension ..) c univ c
      (by simp only [compressTab, List.forall_mem_cons]; decide +kernel) (.refl _ _)⟩
end

/-! ### The inner wrap at k = 448, with 256 calls of three committed states each -/
abbrev Sy := Fin 184 × Fin (2 ^ 4) × Fin 28
noncomputable def symAt : Cube 8 × Cube 8 ↪ Sy := (Function.Embedding.nonempty_of_card_le (by simp)).some
noncomputable def bitAt : Fin 3 × Rk × Fin 5 ↪ Cube 8 × Fin 32 := (Function.Embedding.nonempty_of_card_le (by simp)).some
/-- the bit of a call's three states that a gate reads -/
def src : Gk → Option (Fin 3 × Rk × Fin 5) :=
  Sum.elim (fun g => if h : g.2.2.1 < 5 then some (![0, 1, 2, 1, 2] g.1, g.2.1, ⟨_, h⟩) else none) fun _ => none
lemma cell_src {l P} (e : Pk l ↪ P) (c g) : kecCell e c g = (src g).map fun q => e (c, q) := by
  rcases g with g | _
  · show dite _ _ _ = Option.map _ (dite _ _ _)
    split_ifs <;> rfl
  · rfl
noncomputable def inCall (i : Fin 184) (a : Fin (2 ^ 4)) (j : Fin 28) : Option (Cube 8) :=
  (Function.partialInv symAt (i, a, j)).map (·.1)
noncomputable def inHalf (i : Fin 184) (a : Fin (2 ^ 4)) (j : Fin 28) : Cube 8 :=
  (Function.partialInv symAt (i, a, j)).elim 0 (·.2)
noncomputable def inGate (p : Cube 8) (u : Fin 32) : Finset Gk := univ.filter fun g => (src g).map bitAt = some (p, u)
noncomputable def inAt : Pk 8 ↪ Sy × Fin 32 := ⟨fun a => (symAt (a.1, (bitAt a.2).1), (bitAt a.2).2), fun a b h => by
  have h1 := symAt.injective (congrArg Prod.fst h)
  exact Prod.ext (Prod.ext_iff.1 h1).1 (bitAt.injective (Prod.ext (Prod.ext_iff.1 h1).2 (Prod.ext_iff.1 h).2))⟩
lemma in_iff (i a j u c g) : inCall i a j = some c ∧ g ∈ inGate (inHalf i a j) u ↔
    kecCell inAt c g = some ((i, a, j), u) := by
  rw [cell_src, inGate, mem_filter, and_iff_right (mem_univ _), Option.map_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨h1, q, hq, a2⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
    rw [inHalf, hx] at a2
    have a1 := (symAt.injective.isPartialInv _ _).1 hx
    refine ⟨q, hq, ?_⟩
    show (symAt (x.1, (bitAt q).1), (bitAt q).2) = _
    rw [a2]; exact Prod.ext a1 rfl
  · rintro ⟨q, hq, h⟩
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    have a1 := (symAt.injective.isPartialInv _ _).2 h1
    rw [inCall, inHalf, a1]
    exact ⟨rfl, q, hq, rfl⟩
variable (M : Fin 3 → Cube 8 → Dual K128 (Gk → K128))
/-- the rows of the inner wrap are those of kecRow -/
lemma rowL_kec (k B) : rowL (kecCirc L rc M) inCall inHalf inGate k B =
    kecRow L rc M inAt fun a => B a.1.1 a.1.2.1 a.1.2.2 a.2 := by
  refine funext₂ fun c g => congrArg (_ + ·) ?_
  simp only [in_iff]
  rcases kecCell inAt c g with _ | ⟨⟨i, a, j⟩, u⟩ <;> simp [ite_and]
lemma h3 : 2 < Fintype.card K128 := by rw [cardK hF hK]; norm_num
open Classical in
/-- inner_wrap at these data; the relation forces the two later states of every call, and for all inputs some committed
bits satisfy one statement and fail another -/
theorem inner_closed :
    let τ := (Zk_ok hF hK).2.2.choose
    let φ := fun (ω : Fin 121 → K128 × K128) j (i : Fin 184) =>
      (ω j).2 ^ (i.1 / 4) * finBasisOfFinrankEq F32 K128 hK ⟨i.1 % 4, by omega⟩
    let pos := fun Q : powersetCard 7 ((range 20971520).image ptN) => Q.1
    let C := kecCirc L rc M
    let D := kdL (m := 27) (lc := 4) (lr := 8) hF bas (by norm_num) h3 C xi448 φ (Zk τ) (Fin.elim0 : Fin 0 → _) pos
    Holds id ((ldL (lr := 8) hF bas (by norm_num) h3 C inCall inHalf inGate xi448 φ (Zk τ) Fin.elim0 pos).form.xtree
      (Fin 20971520) 2 447 625 (1 / 2 ^ 123) (((27 + 1 : ℕ) : ℚ) / (2 ^ 127 : ℕ)) (1 / 2 ^ 118)
      (((624).choose 7 : ℚ) / (20971520).choose 7)
      fun st acc π => acc → ∃ x, π = (1, fun i => asmX D.P0.T D.P0.Xc (D.comp x i)) ∧
        (∀ i, (π.2 i).natDegree ≤ 447) ∧ (C st).Rel (rowL C inCall inHalf inGate st (D.bits x))) ∧
    (∀ k B, let b := rowL C inCall inHalf inGate k B
      (C k).Rel b → ∀ c, st 1 (b c) = rnds L rc 0 9 (st 0 (b c)) ∧ st 2 (b c) = rnds L rc 0 18 (st 0 (b c)) ∧
        st 2 ((C k).bw b 6 c) = rnds L rc 0 24 (st 0 (b c))) ∧
    ∀ s : Cube 8 → Sta Rk, ∃ k B, (∀ c, st 0 (rowL C inCall inHalf inGate k B c) = s c) ∧
      (C k).Rel (rowL C inCall inHalf inGate k B) ∧ ¬ (C (k + 1)).Rel (rowL C inCall inHalf inGate (k + 1) B) := by
  intro τ φ pos C D
  obtain ⟨-, -, a, -, -, b, -⟩ := kd448_hyps L rc 0
  refine ⟨inner_wrap hF bas _ h3 C _ _ _ _ _ _ _ hK τ (Zk_ok hF hK).2.2.choose_spec (by norm_num) a b (by positivity),
    fun k B => ?_, fun s => ?_⟩
  · rw [rowL_kec]; exact kec_calls L rc M _ k _
  · obtain ⟨B, k, z, x, y⟩ := kec_witness L rc M inAt s
    refine ⟨k, fun i a j u => B ((i, a, j), u), ?_⟩
    rw [rowL_kec, rowL_kec]
    exact ⟨fun c => (st_row L rc M inAt B c 0).trans (funext fun q => (add_zero _).trans (z c q)), x, y⟩
end SampledLists.BuiltInstances.Concrete
#print axioms SampledLists.BuiltInstances.Concrete.flat_closed
#print axioms SampledLists.BuiltInstances.Concrete.and_rel
#print axioms SampledLists.BuiltInstances.Concrete.and_witness
#print axioms SampledLists.BuiltInstances.Concrete.walletSound_hyps
#print axioms SampledLists.BuiltInstances.Concrete.simulates_hyps
#print axioms SampledLists.BuiltInstances.Concrete.kec_rel
#print axioms SampledLists.BuiltInstances.Concrete.kec_witness
#print axioms SampledLists.BuiltInstances.Concrete.wrap_closed
#print axioms SampledLists.BuiltInstances.Concrete.kd448_hyps
#print axioms SampledLists.BuiltInstances.Concrete.compress_closed
#print axioms SampledLists.BuiltInstances.Concrete.inner_closed
