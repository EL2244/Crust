import ProofWarden.IopEndToEnd
/-! Perfect zero knowledge of the warden's IOP. Adding an element of Coin preserves validity. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace WardenIop
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
variable {X : Type} [Fintype X] {n a b ng : ℕ} (K : Circ F X a ng)
local notation "W" => Ix X n a b → F

/-- f-part of Coin: zero on the wires, pairs (pi_s, pi_s^(2^(2^s))) -/
def Coin (g : W) : Prop := wires g = 0 ∧ Pairs g
lemma Pairs.add {f g : W} (hf : Pairs f) (hg : Pairs g) : Pairs (f + g) := fun s => by
  rw [Pi.add_apply, Pi.add_apply, hf s, hg s, add_pow_char_pow]
/-- a valid word plus a coin is valid -/
theorem valid_add_coin {f g : W} (hf : K.Valid f) (hg : Coin g) : K.Valid (f + g) :=
  ⟨by rw [map_add, hg.1, add_zero]; exact hf.1, hf.2.add hg.2⟩
theorem coset_iff {c : W} (hc : Pairs c) (f : W) :
    (∃ g, Coin g ∧ f = c + g) ↔ wires f = wires c ∧ Pairs f := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨by rw [map_add, hg.1, add_zero], hc.add hg.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨c + f, ⟨?_, hc.add h2⟩, ?_⟩
    · rw [map_add, h1]; funext x; exact CharTwo.add_self_eq_zero _
    · funext i; simp [← add_assoc, CharTwo.add_self_eq_zero]

/-- RS evaluation in the monomial basis -/
def ev (deg : Ix X n a b → ℕ) (x : F) : W →ₗ[F] F := ∑ i, x ^ deg i • LinearMap.proj i

structure View (F X : Type) (n a b t : ℕ) where
  μ : Msg F
  q : Ix X n a b → F
  of : Fin t → F
  om : Fin t → F
variable {t : ℕ} (deg : Ix X n a b → ℕ)
def Circ.Accept (c : Ch F) (J : Fin t → F) (v : View F X n a b t) : Prop :=
  K.Final c v.μ v.q ∧ ∀ j, ev deg (J j) v.q = v.om j + c.lam * v.of j
/-- the honest prover with word pair (f,m) produces v under challenges (c,J) -/
def Circ.Prod (c : Ch F) (J : Fin t → F) (v : View F X n a b t) (f m : W) : Prop :=
  K.Canon c v.μ f m ∧ v.q = m + c.lam • f ∧ ∀ j, v.of j = ev deg (J j) f ∧ v.om j = ev deg (J j) m

theorem complete {c : Ch F} (hc : c.Len n a) {J : Fin t → F} {v} {f m : W} (hv : K.Valid f)
    (h : K.Prod deg c J v f m) : K.Accept deg c J v := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun j => ?_⟩
  · rw [Circ.Final, h2, map_add, map_smul, h1.2, complete0 K hc hv h1.1]; rfl
  · rw [h2, map_add, map_smul, (h3 j).1, (h3 j).2]; rfl

def base (u : X → F) : W
  | .wire x => u x
  | _ => 0
lemma raw_base (c : Ch F) (f : W) (s : ℕ) :
    raw f frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s
      = raw (base (wires f) : W) frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s :=
  raw_congr _ _ _ _ _ _ _ _ fun i hi => by
    simp only [Circ.w0, if_neg hi, add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply]
    rfl
/-- the coins solved from the messages -/
def Circ.sol (c : Ch F) (μ : Msg F) (u : X → F) (tp : Fin b → F) : W
  | .wire x => u x
  | .al => (μ.A - ez c.zs c.zl (K.tab 0 u)) / (c.zl * (c.zl+1))
  | .be => (μ.B - ez c.zs c.zl (K.tab 1 u)) / (c.zl * (c.zl+1))
  | .pad s d => μ.g s d - K.H c.r c.zs u s d
  | .pad4 d => μ.g4 d - K.H4 c.zs u ((μ.A - ez c.zs c.zl (K.tab 0 u)) / (c.zl * (c.zl+1)))
      ((μ.B - ez c.zs c.zl (K.tab 1 u)) / (c.zl * (c.zl+1))) d
  | .pi s => μ.y s - raw (base u : W) frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s
  | .pi' s => (μ.y s - raw (base u : W) frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s)
      ^ (2 ^ (2 ^ s.val))
  | .top i => tp i

lemma sol_iff {c : Ch F} (hz : c.zl * (c.zl+1) ≠ 0) (μ : Msg F) (u : X → F) (f : W) :
    (wires f = u ∧ Pairs f) ∧ K.Canon0 c μ f ↔ f = K.sol c μ u (fun i => f (.top i)) := by
  constructor
  · rintro ⟨⟨rfl, hp⟩, h1, h2, h3, h4, h5⟩
    have ha : f .al = (μ.A - ez c.zs c.zl (K.tab 0 (wires f))) / (c.zl * (c.zl+1)) := by
      rw [eq_div_iff hz, h3, Circ.aa]; ring
    have hb : f .be = (μ.B - ez c.zs c.zl (K.tab 1 (wires f))) / (c.zl * (c.zl+1)) := by
      rw [eq_div_iff hz, h4, Circ.bb]; ring
    have hπ : ∀ s : Fin a, f (.pi s) = μ.y s
        - raw (base (wires f) : W) frob (K.w0 c.r c.zs c.zl c.η) piL piL' c.es s := by
      intro s; rw [h5 s s.2, raw_base]; simp [piL]
    funext i
    cases i with
    | wire x => rfl
    | al => exact ha
    | be => exact hb
    | pad s d => simp [Circ.sol, h1 s s.2, padL]
    | pad4 d => simp [Circ.sol, ← ha, ← hb, h2, pad4L]
    | pi s => exact hπ s
    | pi' s => rw [hp s, hπ s]; rfl
    | top i => rfl
  · intro h
    generalize (fun i => f (.top i)) = tp at h
    subst h
    have hw : wires (K.sol c μ u tp : W) = u := rfl
    refine ⟨⟨rfl, fun s => rfl⟩, fun s hs => ?_, ?_, ?_, ?_, fun s hs => ?_⟩
    · funext d; simp [hw, padL, hs, Circ.sol]
    · funext d; simp [hw, pad4L, Circ.sol]
    · rw [Circ.aa, hw, Circ.sol, mul_div_cancel₀ _ hz]; ring
    · rw [Circ.bb, hw, Circ.sol, mul_div_cancel₀ _ hz]; ring
    · rw [raw_base, hw]; simp [piL, hs, Circ.sol]

lemma ev_sol {k : ℕ} (hdeg : ∀ i, deg (.top i) = k + i.val) (c : Ch F) (μ u tp x) :
    ev deg x (K.sol c μ u tp) = ev deg x (K.sol c μ u 0) + ∑ i, x ^ (k + i.val) * tp i := by
  have : (K.sol c μ u tp : W) = K.sol c μ u 0 + ∑ i, Pi.single (Ix.top i) (tp i) := by
    funext j; cases j <;> simp [Circ.sol, Pi.single_apply]
  rw [this, map_add, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [ev, Pi.single_apply, hdeg]

/-- the pairs behind an accepting view correspond to the top coefficients that give the opened values -/
lemma fiber {k : ℕ} (hdeg : ∀ i, deg (.top i) = k + i.val) {c : Ch F} (hc : c.Len n a)
    (hz : c.zl * (c.zl+1) ≠ 0) {J : Fin t → F} {c0 : W} (hv : K.Valid c0) (v : View F X n a b t)
    (hA : K.Accept deg c J v) :
    Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ K.Prod deg c J v p.1 p.2}
      = Nat.card {u : Fin b → F // ∀ j, ∑ i, J j ^ (k + i.val) * u i
          = v.of j - ev deg (J j) (K.sol c v.μ (wires c0) 0)} := by
  simp only [coset_iff hv.2]
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨fun i => p.1.1 (.top i), fun j => ?_⟩)
    ⟨?_, ?_⟩)
  · have h := (sol_iff K hz v.μ _ _).1 ⟨p.2.1, p.2.2.1.1⟩
    rw [(p.2.2.2.2 j).1]
    conv_rhs => rw [h, ev_sol K deg hdeg]
    ring
  · rintro ⟨⟨f, m⟩, h⟩ ⟨⟨f', m'⟩, h'⟩ e
    have e1 : (fun i => f (.top i)) = fun i => f' (.top i) := congrArg Subtype.val e
    have e2 : f = f' := by
      rw [(sol_iff K hz v.μ _ f).1 ⟨h.1, h.2.1.1⟩, (sol_iff K hz v.μ _ f').1 ⟨h'.1, h'.2.1.1⟩, e1]
    subst e2
    have e3 : m = m' := add_right_cancel (h.2.2.1.symm.trans h'.2.2.1)
    subst e3; rfl
  · rintro ⟨tp, h⟩
    set f : W := K.sol c v.μ (wires c0) tp with hf
    obtain ⟨h1, h2⟩ := (sol_iff K hz v.μ (wires c0) f).2 rfl
    have hV : K.Valid f := ⟨h1.1 ▸ hv.1, h1.2⟩
    have ho : ∀ j, v.of j = ev deg (J j) f := fun j => by
      rw [hf, ev_sol K deg hdeg, h j]; ring
    refine ⟨⟨(f, v.q - c.lam • f), h1, ⟨h2, ?_⟩, by simp, fun j => ⟨ho j, ?_⟩⟩, rfl⟩
    · rw [map_sub, map_smul, complete0 K hc hV h2, hA.1]; simp
    · rw [map_sub, map_smul, hA.2 j, ho j]; simp

lemma fiber_empty {c : Ch F} (hc : c.Len n a) {J : Fin t → F} {c0 : W} (hv : K.Valid c0)
    (v : View F X n a b t) (hA : ¬ K.Accept deg c J v) :
    Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ K.Prod deg c J v p.1 p.2} = 0 := by
  rw [Nat.card_eq_zero]; left
  refine ⟨fun ⟨p, ⟨g, hg, e⟩, h⟩ => hA (complete K deg hc ?_ h)⟩
  rw [e]; exact valid_add_coin K hv hg

/-- Perfect zero knowledge: for every valid c0, challenges with zl not 0 or 1, and t <= b distinct nonzero points,
every accepting view has exactly |F|^(b-t) preimages (f,m) with f in c0 + Coin; other views have none. -/
theorem pzk {k : ℕ} (hdeg : ∀ i, deg (.top i) = k + i.val) {c : Ch F} (hc : c.Len n a)
    (g0 : c.zl ≠ 0) (g1 : c.zl ≠ 1) {J : Fin t → F} (htb : t ≤ b) (hJ : Function.Injective J)
    (hJ0 : ∀ j, J j ≠ 0) {c0 : W} (hv : K.Valid c0) (v : View F X n a b t) :
    Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ K.Prod deg c J v p.1 p.2}
      = if K.Accept deg c J v then Fintype.card F ^ (b - t) else 0 := by
  have hz : c.zl * (c.zl+1) ≠ 0 := mul_ne_zero g0 fun h => g1 (CharTwo.add_eq_zero.1 h)
  split_ifs with hA
  · rw [fiber K deg hdeg hc hz hv v hA, top_count (k := k) htb J hJ hJ0]
  · exact fiber_empty K deg hc hv v hA

/-- the b top coefficients can take any function of the point as value at t ≤ b nonzero points, repeated or not -/
lemma top_solve {k : ℕ} (htb : t ≤ b) (x : Fin t → F) (h0 : ∀ j, x j ≠ 0) (φ : F → F) :
    ∃ u : Fin b → F, ∀ j, ∑ i, x j ^ (k + i.val) * u i = φ (x j) := by
  set p := Lagrange.interpolate (univ.image x) id (fun y => φ y / y ^ k) with hp
  have hd : p.degree < b := (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans_le (by
    exact_mod_cast card_image_le.trans (by simpa using htb))
  refine ⟨fun i => p.coeff i, fun j => ?_⟩
  have e1 : p.eval (x j) = φ (x j) / x j ^ k :=
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (mem_image_of_mem x (mem_univ j))
  have e2 := Polynomial.sum_fin (fun i c => c * x j ^ i) (by simp) hd
  rw [Polynomial.eval_eq_sum, ← e2, eq_div_iff (pow_ne_zero _ (h0 j)), sum_mul] at e1
  rw [← e1]
  exact sum_congr rfl fun _ _ => by ring

/-- With repeated points allowed, every view has as many preimages under one valid word as under another. -/
theorem pwi {k : ℕ} (hdeg : ∀ i, deg (.top i) = k + i.val) {c : Ch F} (hc : c.Len n a)
    (g0 : c.zl ≠ 0) (g1 : c.zl ≠ 1) {J : Fin t → F} (htb : t ≤ b) (hJ0 : ∀ j, J j ≠ 0)
    {c0 c1 : W} (h0 : K.Valid c0) (h1 : K.Valid c1) (v : View F X n a b t) :
    Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c0 + g) ∧ K.Prod deg c J v p.1 p.2}
      = Nat.card {p : W × W // (∃ g, Coin g ∧ p.1 = c1 + g) ∧ K.Prod deg c J v p.1 p.2} := by
  have hz : c.zl * (c.zl+1) ≠ 0 := mul_ne_zero g0 fun h => g1 (CharTwo.add_eq_zero.1 h)
  by_cases hA : K.Accept deg c J v
  · rw [fiber K deg hdeg hc hz h0 v hA, fiber K deg hdeg hc hz h1 v hA]
    obtain ⟨δ, hδ⟩ := top_solve (k := k) htb J hJ0 fun y =>
      ev deg y (K.sol c v.μ (wires c0) 0 : W) - ev deg y (K.sol c v.μ (wires c1) 0 : W)
    refine Nat.card_congr ((Equiv.addRight δ).subtypeEquiv fun u => forall_congr' fun j => ?_)
    simp only [Equiv.coe_addRight, Pi.add_apply, mul_add, sum_add_distrib, hδ]
    constructor <;> intro h <;> linear_combination h
  · rw [fiber_empty K deg hc h0 v hA, fiber_empty K deg hc h1 v hA]
end
end WardenIop
#print axioms WardenIop.valid_add_coin
#print axioms WardenIop.complete
#print axioms WardenIop.pzk
#print axioms WardenIop.pwi
