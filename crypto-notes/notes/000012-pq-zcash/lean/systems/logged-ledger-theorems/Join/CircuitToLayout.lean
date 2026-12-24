import Join.LaidSystem
import Join.InverseGate
/-! From an abstract byte circuit to a laid system whose relation is the circuit's; forward evaluation. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
/-- Gate u reads an affine form of the wire bytes and writes Lin(x⁻¹) on the wire out u; claims are affine over E. -/
structure Circ (E L V Gc : Type) (m : ℕ) [Field E] where
  out : Gc ↪ V
  x0 : Gc → E
  xa : Gc → V → E
  Lin : E ≃+ E
  c0 : Fin m → L
  ca : Fin m → V → L
namespace Circ
variable {E L V Gc : Type} {m : ℕ} [Field E] [Field L] [Algebra E L] [Fintype V] [Fintype Gc] (Z : Circ E L V Gc m)
def x (u : Gc) (v : V → E) : E := Z.x0 u + ∑ a, Z.xa u a * v a
def Gate (v : V → E) (u : Gc) : Prop := v (Z.out u) = Z.Lin (Z.x u v)⁻¹
def Holds (v : V → E) : Prop := (∀ u, Z.Gate v u) ∧ ∀ i, Z.c0 i + ∑ a, v a • Z.ca i a = 0
/-- A gate reads free wires and earlier gates only. -/
def Ord (rk : Gc → ℕ) : Prop := ∀ u u', Z.xa u (Z.out u') ≠ 0 → rk u' < rk u
theorem x_congr {u v v'} (h : ∀ a, Z.xa u a ≠ 0 → v a = v' a) : Z.x u v = Z.x u v' :=
  congrArg (Z.x0 u + ·) (sum_congr rfl fun a _ => by
    by_cases e : Z.xa u a = 0
    · simp [e]
    · rw [h a e])
/-- The forward evaluation from the free wires of s. -/
noncomputable def ev (s : V → E) : V → E :=
  Classical.epsilon fun v => (∀ a ∉ Set.range Z.out, v a = s a) ∧ ∀ u, Z.Gate v u
variable {Z} {rk : Gc → ℕ} (o : Z.Ord rk)
include o
theorem ev_spec (s : V → E) : (∀ a ∉ Set.range Z.out, Z.ev s a = s a) ∧ ∀ u, Z.Gate (Z.ev s) u := by
  suffices ∀ n, ∃ v : V → E, (∀ a ∉ Set.range Z.out, v a = s a) ∧ ∀ u, rk u < n → Z.Gate v u by
    obtain ⟨v, a, b⟩ := this (univ.sup rk + 1)
    exact Classical.epsilon_spec (p := fun v => (∀ a ∉ Set.range Z.out, v a = s a) ∧ ∀ u, Z.Gate v u)
      ⟨v, a, fun u => b u (Nat.lt_succ_of_le (le_sup (mem_univ u)))⟩
  intro n
  induction n with
  | zero => exact ⟨s, fun _ _ => rfl, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨v, a, b⟩ := ih
    let v' := Function.extend Z.out (fun u => Z.Lin (Z.x u v)⁻¹) v
    have e1 : ∀ u, v' (Z.out u) = Z.Lin (Z.x u v)⁻¹ := fun u => Z.out.injective.extend_apply _ _ u
    have e2 : ∀ c ∉ Set.range Z.out, v' c = v c := fun c h => Function.extend_apply' _ _ c h
    refine ⟨v', fun c h => (e2 c h).trans (a c h), fun u hu => (e1 u).trans (congrArg (Z.Lin ·⁻¹) (Z.x_congr fun c hc => ?_))⟩
    by_cases h : c ∈ Set.range Z.out
    · obtain ⟨u', rfl⟩ := h
      exact (b u' (by have := o u u' hc; omega)).trans (e1 u').symm
    · exact (e2 c h).symm
/-- On a block of wires closed under reading, solutions of the gates are fixed by the block's free wires. -/
theorem block {A : Set V} (cl : ∀ u, Z.out u ∈ A → ∀ a, Z.xa u a ≠ 0 → a ∈ A) {v v' : V → E} (g : ∀ u, Z.Gate v u)
    (g' : ∀ u, Z.Gate v' u) (e : ∀ a ∈ A, a ∉ Set.range Z.out → v a = v' a) : ∀ a ∈ A, v a = v' a := by
  have k : ∀ n u, rk u < n → Z.out u ∈ A → v (Z.out u) = v' (Z.out u) := fun n => by
    induction n with
    | zero => exact fun _ h => by omega
    | succ n ih =>
      refine fun u hu hA => (g u).trans ((congrArg (Z.Lin ·⁻¹) (Z.x_congr fun c hc => ?_)).trans (g' u).symm)
      by_cases h : c ∈ Set.range Z.out
      · obtain ⟨u', rfl⟩ := h
        exact ih u' (by have := o u u' hc; omega) (cl u hA _ hc)
      · exact e c (cl u hA c hc) h
  intro a ha
  by_cases h : a ∈ Set.range Z.out
  · obtain ⟨u, rfl⟩ := h
    exact k _ u (Nat.lt_succ_self _) ha
  · exact e a ha h
end Circ

section lay
variable {E B L D I S Gc Gs Gp V Wc Qc : Type} {m : ℕ} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B]
  [Algebra (ZMod 2) L] [Algebra B L] [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP E 2] [Fintype E]
  [Fintype B] [Fintype L] [Fintype D] [Fintype I] [Fintype S] [Fintype Gc] [Fintype Gs] [Fintype Gp] [Fintype V]
  [Fintype Wc] [Fintype Qc]
/-- The byte on wire a: β of the lift mu a · cell. -/
def bytes (β : B →ₗ[E] E) (cel : V → Wc) (mu : V → B) (w : Wc → B) (a : V) : E := β (mu a * w (cel a))
/-- Gates Gc of the circuit, spare gates Gs (0 · 0 = 0), pad gates Gp; e has the classes je 0, je 1, whose sum times c
is the byte. Y0 gives classes, cells, points, qb, Rs. -/
theorem lay_of_circ (hE : Fintype.card E = 256) {θ : B} (hθ : θ ∉ Set.range (algebraMap E B)) (Z : Circ E L V Gc m)
    (Y0 : Lay B L D I S (Fin (finrank (ZMod 2) B)) (Fin 2) (Gc ⊕ Gs) Gp Wc Qc m) (hτ : Y0.τ = frob (ZMod 2) B L)
    (β : B →ₗ[E] E) (c : B) (hβ : ∀ t, algebraMap E B (β t) = ∑ j, c * Y0.τ.φ (Y0.je j) t) (cel : V → Wc) (mu : V → B) :
    ∃ co kx kc cc, let Y := { Y0 with co := co, kx := Sum.elim kx 0, kb := 0, kc := Sum.elim kc 0, cc := cc, c0 := Z.c0 }
      ∀ w, Y.Rel w ↔ Z.Holds (bytes β cel mu w) := by
  have ad : ∀ w w' a, bytes β cel mu (w + w') a = bytes β cel mu w a + bytes β cel mu w' a := fun w w' a => by
    simp [bytes, mul_add]
  have p7 : ∀ a b : E, (a + b) ^ 128 = a ^ 128 + b ^ 128 := fun a b => add_pow_char_pow a b 2 7
  have p1 : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => add_pow_char a b 2
  let y : Gc → (Wc → B) → E := fun u w => Z.Lin.symm (bytes β cel mu w (Z.out u))
  let b : Gc → (Wc → B) →+ B := fun u => .mk' (fun w => algebraMap E B (y u w ^ 128) + θ * algebraMap E B (y u w ^ 2))
    fun w w' => by simp only [y, ad, map_add, p7, p1]; ring
  let f : Gc → (Wc → B) →+ B := fun u => .mk' (fun w => algebraMap E B ((∑ a, Z.xa u a * bytes β cel mu w a) ^ 128) +
    θ * algebraMap E B (y u w)) fun w w' => by simp only [y, ad, mul_add, sum_add_distrib, map_add, p7]; ring
  let cl : Fin m → (Wc → B) →+ L := fun i => .mk' (fun w => ∑ a, bytes β cel mu w a • Z.ca i a)
    fun w w' => by simp only [ad, add_smul, sum_add_distrib]
  let kx : Gc ⊕ Gs → B := Sum.elim (fun u => algebraMap E B (Z.x0 u)) 0
  let kc : Gc ⊕ Gs → B := Sum.elim (fun u => algebraMap E B (Z.x0 u ^ 128)) 0
  let Y1 := { Y0 with
    co := fun q => Sum.elim (fun u a => c * Y0.τ.φ (Y0.tw q) (∑ v with cel v = a, algebraMap E B (Z.xa u v) * mu v)) 0
    kx := Sum.elim kx 0, kb := 0, kc := Sum.elim kc 0, c0 := Z.c0 }
  obtain ⟨co, cc, h⟩ := lay_of_linear Y1 hτ (Sum.elim (fun u => (b u).toZModLinearMap 2) 0)
    (Sum.elim (fun u => (f u).toZModLinearMap 2) 0) fun i => (cl i).toZModLinearMap 2
  refine ⟨co, kx, kc, cc, fun w => ?_⟩
  obtain ⟨hx, hb, hc, hl⟩ := h w 0
  have gx : ∀ u, Y1.gx w 0 (.inl (.inl u)) = algebraMap E B (Z.x u (bytes β cel mu w)) := fun u => by
    have t : ∑ a, Z.xa u a * bytes β cel mu w a = β (∑ a, (∑ v with cel v = a, algebraMap E B (Z.xa u v) * mu v) * w a) := by
      rw [← sum_fiberwise univ cel fun v => Z.xa u v * bytes β cel mu w v, map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul, map_sum]
      exact sum_congr rfl fun v hv => by rw [mul_assoc, ← Algebra.smul_def, map_smul, ← (mem_filter.1 hv).2]; rfl
    rw [Circ.x, map_add, t, hβ]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun a _ => by rw [map_mul, ← mul_assoc]; rfl
  refine and_congr ?_ (forall_congr' fun i => Eq.congr_left (hl i))
  rw [Sum.forall, and_iff_left fun g => ((congrArg _ (hb _)).trans (by simp [Y1, kc])).trans (hc _).symm]
  refine forall_congr' fun u => ?_
  refine (Eq.congr (congrArg₂ _ ((hx _).trans (gx u)) ((hb _).trans (zero_add _))) ((hc _).trans ?_)).trans
    ((formZ hE hθ _ (y u w)).trans Z.Lin.symm_apply_eq)
  rw [Circ.x, p7, map_add, add_assoc]; rfl
omit [CharP E 2] in
/-- Two bytes a cell: every assignment of bytes is laid (lifts 1 and θ + a; spare cells Sp are free). -/
theorem bytes_onto [CharP B 2] {Cs Sp : Type} (φ : B ≃+* B) (fix : ∀ e, φ (algebraMap E B e) = algebraMap E B e) {θ : B}
    {a c : E} (cj : φ θ = θ + algebraMap E B a) (ca : c * a = 1) (β : B →ₗ[E] E)
    (hβ : ∀ t, algebraMap E B (β t) = algebraMap E B c * (t + φ t)) (v : Cs × Bool → E) (sp : Sp → B) :
    bytes β (fun z => Sum.inl z.1) (fun z => if z.2 then 1 else θ + algebraMap E B a)
      (Sum.elim (fun i => algebraMap E B (v (i, false)) + algebraMap E B (v (i, true)) * θ) sp) = v :=
  _root_.funext fun ⟨i, s⟩ => (algebraMap E B).injective (by
    have := byte_lift φ fix cj ca (v (i, false)) (v (i, true))
    rw [bytes, hβ]
    cases s
    exacts [this.2, by simpa using this.1])
end lay
end LoggedLedger.ApprovalProof
