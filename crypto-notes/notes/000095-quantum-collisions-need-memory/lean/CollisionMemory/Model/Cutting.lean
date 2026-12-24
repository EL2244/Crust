import CollisionMemory.Model.QueryStates

/-! # Cutting a computation in two -/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset
variable {X Y E E' : Type} [Fintype X] [Fintype E] [Fintype E']

/-- Both states are images of one state under fixed isometries. -/
def SameUpToIsometry {I : Type} (G : I → Ket E) (G' : I → Ket E') : Prop :=
  ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (G₀ : I → Ket F) (V : Matrix E F ℂ) (V' : Matrix E' F ℂ),
    IsIsometry V ∧ IsIsometry V' ∧ (G = fun f => V *ᵥ G₀ f) ∧ G' = fun f => V' *ᵥ G₀ f

/-- A unit vector that contains the amplitudes of another unit vector contains nothing else. -/
theorem eq_basisMap_mulVec [DecidableEq E] [DecidableEq E'] {σ : E → E'} (injective : σ.Injective) {φ : Ket E}
    {ψ : Ket E'} (hφ : IsState φ) (hψ : IsState ψ) (contains : ∀ i, ψ (σ i) = φ i) : ψ = basisMap σ *ᵥ φ := by
  have adjoint : (basisMap σ)ᴴ *ᵥ ψ = φ := by
    ext i
    rw [← contains, mulVec, dotProduct, sum_eq_single (σ i)]
    · simp [basisMap]
    · intro k _ ne
      simp [basisMap, ne]
    · simp
  refine sub_eq_zero.1 (normSq_eq_zero.1 ?_)
  rw [normSq_sub, braket_mulVec_right, adjoint, ← normSq_eq_re, (isIsometry_basisMap injective).normSq_mulVec,
    hφ.normSq_eq, hψ.normSq_eq]
  norm_num

theorem isState_extend {I L O : Type} [Fintype L] [DecidableEq L] [Fintype O] {U : I → Matrix O L ℂ}
    {G : I → Ket (L × E)} {f : I} (hU : IsIsometry (U f)) (hG : IsState (G f)) : IsState (extend U G f) := by
  rw [IsState, ← hG.normSq_eq, normSq_eq_sum_snd, normSq_eq_sum_snd]
  exact sum_congr rfl fun e _ => hU.normSq_mulVec fun a => G f (a, e)

namespace Computation
variable (A : Computation X Y) (d : ℕ) (blank : A.Entry)

/-- What the `t` queries after the first `d` do to the memory. Their record starts with a blank entry. -/
def segment : (t : ℕ) → (X → Y) → Matrix (A.Memory × (Fin (t + 1) → A.Entry)) A.Memory ℂ
  | 0, _ => basisMap fun a => (a, fun _ => blank)
  | t + 1, f => of fun o a =>
    ((A.step (d + t) * (A.query (d + t)).op f) *ᵥ fun m => segment t f (m, Fin.init o.2) a) (o.1, o.2 (Fin.last _))

theorem segment_succ (t : ℕ) (f : X → Y) (ψ : Ket A.Memory) (m : A.Memory) (record : Fin (t + 1) → A.Entry)
    (e : A.Entry) : (A.segment d blank (t + 1) f *ᵥ ψ) (m, Fin.snoc record e) =
      ((A.step (d + t) * (A.query (d + t)).op f) *ᵥ fun m' => (A.segment d blank t f *ᵥ ψ) (m', record)) (m, e) := by
  simp only [segment, mulVec, dotProduct, of_apply, Fin.init_snoc, Fin.snoc_last, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact sum_comm

theorem isIsometry_segment (t : ℕ) (f : X → Y) : IsIsometry (A.segment d blank t f) := by
  induction t with
  | zero => exact isIsometry_basisMap fun _ _ h => congrArg Prod.fst h
  | succ t ih =>
    refine isIsometry_of_normSq fun ψ => ?_
    rw [← ih.normSq_mulVec ψ, normSq_eq_sum_snd (A.segment d blank t f *ᵥ ψ), normSq, sum_succ]
    simp only [segment_succ]
    exact sum_congr rfl fun record _ => ((A.step_isIsometry _).mul ((A.query _).isUnitary_op f)).normSq_mulVec _

/-- The rest of the computation, started from the basis state `a` of the memory. -/
@[reducible] def restart (a : A.Memory) : Computation X Y where
  Memory := A.Memory
  Entry := A.Entry
  start := ket (a, blank)
  start_isState := isState_ket _
  query t := A.query (d + t)
  step t := A.step (d + t)
  step_isIsometry _ := A.step_isIsometry _

theorem state_restart (a : A.Memory) (t : ℕ) (f : X → Y) :
    (A.restart d blank a).state t f = fun o => A.segment d blank t f o a := by
  induction t with
  | zero =>
    ext ⟨m, record⟩
    have one_entry : (record = fun _ => blank) ↔ record 0 = blank :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rwa [show i = 0 from Fin.ext (by omega)]⟩
    simp [state, segment, basisMap, ket_def, one_entry]
  | succ t ih =>
    ext ⟨m, record⟩
    simp only [state, segment, ih, of_apply]

/-- A record, cut into the part that the segment writes and the part before it. -/
def split : (t : ℕ) → (Fin (d + t + 1) → A.Entry) → (Fin (t + 1) → A.Entry) × (Fin (d + 1) → A.Entry)
  | 0, record => (fun _ => blank, record)
  | t + 1, record => (Fin.snoc (split t (Fin.init record)).1 (record (Fin.last _)), (split t (Fin.init record)).2)

theorem split_injective (t : ℕ) : (A.split d blank t).Injective := by
  induction t with
  | zero => exact fun _ _ h => congrArg Prod.snd h
  | succ t ih =>
    intro r r' h
    obtain ⟨new, old⟩ := Prod.mk.inj h
    have init : Fin.init r = Fin.init r' := ih (Prod.ext (by simpa only [Fin.init_snoc] using congrArg Fin.init new) old)
    have last : r (Fin.last _) = r' (Fin.last _) := by simpa only [Fin.snoc_last] using congrFun new (Fin.last _)
    exact funext (Fin.lastCases last (congrFun init))

theorem extend_split (t : ℕ) (f : X → Y) (m : A.Memory) (record : Fin (d + t + 1) → A.Entry) :
    (A.segment d blank t f *ᵥ fun a => A.state d f (a, (A.split d blank t record).2)) (m, (A.split d blank t record).1) =
      A.state (d + t) f (m, record) := by
  induction t generalizing m with
  | zero => simp [segment, split, basisMap, mulVec, dotProduct]
  | succ t ih =>
    simp only [split, segment_succ, ih]
    rfl

/-- The past followed by the segment is the whole computation, with its record rearranged. -/
theorem exists_extend_eq (t : ℕ) : ∃ V : Matrix _ (A.Memory × (Fin (d + t + 1) → A.Entry)) ℂ,
    IsIsometry V ∧ extend (A.segment d blank t) (A.state d) = fun f => V *ᵥ A.state (d + t) f := by
  have injective : Function.Injective fun z : A.Memory × (Fin (d + t + 1) → A.Entry) =>
      ((z.1, (A.split d blank t z.2).1), (A.split d blank t z.2).2) := fun z z' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (A.split_injective d blank t (Prod.ext h.1.2 h.2))
  exact ⟨_, isIsometry_basisMap injective, funext fun f => eq_basisMap_mulVec injective (A.isState_state _ f)
    (isState_extend (A.isIsometry_segment d blank t f) (A.isState_state d f)) fun z => A.extend_split d blank t f z.1 z.2⟩

theorem queryState {t d D : ℕ} (ht : t ≤ d) (hD : Fintype.card A.Memory ≤ D) : QueryState d D (A.state t) :=
  ⟨A, t, 1, ht, hD, isUnitary_one, by simp only [one_mulVec]⟩

end Computation

/-- A computation with `d + t` queries consists of a past `G` with `d` queries and a segment `U` with `t` queries. Only the
memory `L` passes from one to the other. Started from a basis state of the memory, the segment is itself a computation. -/
theorem QueryState.cut {d t D : ℕ} {G' : (X → Y) → Ket E'} (h : QueryState (d + t) D G') :
    ∃ (L O E : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Fintype O) (_ : DecidableEq O) (_ : Fintype E)
      (_ : DecidableEq E) (G : (X → Y) → Ket (L × E)) (U : (X → Y) → Matrix O L ℂ),
      Fintype.card L ≤ D ∧ QueryState d D G ∧ (∀ f, IsIsometry (U f)) ∧ (∀ a, QueryState t D fun f o => U f o a) ∧
      QueryState (d + t) D (extend U G) ∧ SameUpToIsometry G' (extend U G) := by
  obtain ⟨A, s, V, hs, space, hV, rfl⟩ := h
  obtain ⟨d', t', hd, ht, rfl⟩ : ∃ d' t', d' ≤ d ∧ t' ≤ t ∧ s = d' + t' :=
    ⟨min s d, s - min s d, by omega, by omega, by omega⟩
  obtain ⟨-, blank⟩ := A.start_isState.nonempty
  obtain ⟨V', hV', whole⟩ := A.exists_extend_eq d' blank t'
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    A.state d', A.segment d' blank t', space, A.queryState hd space, A.isIsometry_segment d' blank t', fun a => ?_,
    ⟨A, d' + t', V', hs, space, hV', whole⟩, _, inferInstance, inferInstance, A.state (d' + t'), V, V', hV, hV', rfl, whole⟩
  have restarted := (A.restart d' blank a).queryState ht space
  rwa [funext (A.state_restart d' blank a t')] at restarted

end CollisionMemory
