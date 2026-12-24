import FlatWalletOracleProof
import TableMasks

/-! Transcripts on Pt trees, padded stages, and the honest front prover. -/
open Finset Polynomial
namespace SampledLists.FlatSoundness.HonestLayersModel
open Pt Module MaskedFront
/-- one round of a transcript: message and coin -/
abbrev Ev := Σ M C : Type, M × C
/-- some strategy (messages read earlier coins only) has P(transcript, leaf) on every path -/
inductive Plays {α : Type} : (List Ev → α → Prop) → Pt α → Prop
  | ret {P a} : P [] a → Plays P (ret a)
  | round {P ε M C fin k} (m : M) : (∀ c, Plays (fun l a => P (⟨M, C, m, c⟩ :: l) a) (k m c)) →
      Plays P (round ε M C fin k)
variable {α β S : Type}
lemma Plays.bind {P} {t : Pt α} {f : α → Pt β} (h : Plays P t) : ∀ {Q : List Ev → β → Prop},
    (∀ l a, P l a → Plays (fun l' b => Q (l ++ l') b) (f a)) → Plays Q (t.bind f) := by
  induction h with
  | ret h => exact fun e => e _ _ h
  | round m _ ih => exact fun e => .round m fun c => ih c fun l a p => e _ a p
lemma Plays.mono {P} {t : Pt α} (h : Plays P t) : ∀ {Q}, (∀ l a, P l a → Q l a) → Plays Q t := by
  induction h with
  | ret h => exact fun e => .ret (e _ _ h)
  | round m _ ih => exact fun e => .round m fun c => ih c fun l a p => e _ a p
lemma unbind {Q} {f : α → Pt β} {t : Pt α} (h : Wins Q (t.bind f)) : Wins (fun a => Wins Q (f a)) t := by
  induction t with
  | ret a => exact .ret h
  | round ε M C fin k ih => cases h with | round m b => exact .round m fun c => ih m c (b c)

variable {K M : Type} [Field K] [Fintype K] [Add M] {l : ℕ}
local notation "q" => (Fintype.card K : ℚ)
def evs {M C : Type} (x : Fin l → C) (m : Fin l → M) : List Ev := List.ofFn fun b => ⟨M, C, m b, x b⟩
/-- σ + pad can be played, for any pads -/
def Caus (ε : ℚ) (u : Fin l → K → M → K → K) (w : Fin l → K → M → K) (σ : (Fin l → K) → Fin l → M) : Prop :=
  ∀ pad v, Plays (fun tr o => tr = evs o.1 (σ o.1 + pad) ∧ o.2 = v + ∑ b, w b (o.1 b) ((σ o.1 + pad) b))
    (iter ε M l u v)
lemma iter_str {ε : ℚ} : ∀ l (u : Fin l → K → M → K → K) (w : Fin l → K → M → K),
    (∀ b x m v, u b x m v = v + w b x m) → ∀ P v0, Wins P (iter ε M l u v0) →
    ∃ σ : (Fin l → K) → Fin l → M, (∀ x, P (x, v0 + ∑ b, w b (x b) (σ x b))) ∧ Caus ε u w σ
  | 0, _, _, _, P, v0, h => by
    cases h with | ret h => ?_
    exact ⟨fun _ => Fin.elim0, fun x => by simpa [Subsingleton.elim x Fin.elim0] using h,
      fun _ _ => .ret ⟨rfl, by simp⟩⟩
  | l + 1, u, w, hu, P, v0, h => by
    cases h with | round m h => ?_
    choose σ a b using fun x => iter_str l (Fin.tail u) (Fin.tail w) (fun _ => hu _) _ _ (unbind (h x))
    refine ⟨fun x => Fin.cons m (σ (x 0) (Fin.tail x)), fun x => ?_, fun pad v => .round (m + pad 0) fun x =>
      (b x (Fin.tail pad) _).bind ?_⟩
    · cases a (x 0) (Fin.tail x) with | ret k => ?_
      rw [Fin.cons_self_tail, hu, add_assoc] at k
      rw [Fin.sum_univ_succ]; exact k
    · rintro _ o ⟨rfl, e⟩
      refine .ret ⟨by simp [evs, List.ofFn_succ, Fin.tail], ?_⟩
      rw [Fin.sum_univ_succ, ← add_assoc, ← hu]; exact e

section
variable {V : Type} [AddCommGroup V] [Module K V]
lemma exE {P : V → K} (hP : Deg P 2) (τ : Fin l → K) (T : Cube l → V) : ∃ σ : (Fin l → K) → Fin l → Fin 2 → K,
    (∀ x, tfold eqw τ (fun c => P (T c)) + ∑ b, wP (fun _ => τ b) (x b) (σ x b) = P (tfold eqw x T)) ∧
    Caus (2 / q) (fun b x m v => v + wP (fun _ => τ b) x m) (fun b x m => wP (fun _ => τ b) x m) σ := by
  obtain ⟨σ, a, b⟩ := iter_str _ _ _ (fun _ _ _ _ => rfl) _ _
    (eq_rounds (ε := 2 / q) hP (by norm_num) l τ T 0 0).compl
  exact ⟨σ, fun x => by simpa [wP] using a x fun _ => trivial, b⟩
lemma exH {Z : Type} [Fintype Z] (A B : Cube l → Z → K) : ∃ σ : (Fin l → K) → Fin l → K × K,
    (∀ x, (∀ b, x b ≠ 0) → ∑ c, A c ⬝ᵥ B c + ∑ b, ((x b)⁻¹ * (σ x b).1 + x b * (σ x b).2) =
      tfold tw x A ⬝ᵥ tfold twi x B) ∧
    Caus (2 / q) (fun _ x m v => 1 * v + (x⁻¹ * m.1 + x * m.2)) (fun _ x m => x⁻¹ * m.1 + x * m.2) σ := by
  obtain ⟨σ, a, b⟩ := iter_str _ _ (fun _ x (m : K × K) => x⁻¹ * m.1 + x * m.2) (fun _ _ _ _ => by rw [one_mul]) _ _
    (H_rounds (dotProductBilin K K) (le_refl (2 / q)) A B 0 0).compl
  exact ⟨σ, fun x h => by simpa using a x h, b⟩
end

/-- V's side of a stage: coins C, one element of K for each index in Ix -/
structure Sg (K C Ix S α : Type) where
  t : S → Pt α
  enc : S → C → (Ix → K) → List Ev
  out : S → C → (Ix → K) → α
  gd : C → Prop
variable {C C' Ix Ix' Pp : Type}
def Sg.seq (A : Sg K C Ix S α) (B : Sg K C' Ix' α β) : Sg K (C × C') (Ix ⊕ Ix') S β where
  t s := (A.t s).bind B.t
  enc s c m := A.enc s c.1 (m ∘ .inl) ++ B.enc (A.out s c.1 (m ∘ .inl)) c.2 (m ∘ .inr)
  out s c m := B.out (A.out s c.1 (m ∘ .inl)) c.2 (m ∘ .inr)
  gd c := A.gd c.1 ∧ B.gd c.2
def Sg.nil : Sg K Unit Empty S S := ⟨ret, fun _ _ _ => [], fun s _ _ => s, fun _ => True⟩
def Sg.dep {T : Type} (A : T → Sg K C Ix S α) : Sg K C Ix (T × S) α :=
  ⟨fun s => (A s.1).t s.2, fun s => (A s.1).enc s.2, fun s => (A s.1).out s.2, fun c => ∀ t, (A t).gd c⟩
/-- an honest prover hm: playable, keeps the claim true, and its messages determine the pads at pl -/
structure Hon (A : Sg K C Ix S α) (pl : Ix → Pp) (pre : (Pp → K) → S → Prop) (post : (Pp → K) → α → Prop) where
  hm : (Pp → K) → S → C → Ix → K
  plays : ∀ pad s, Plays (fun l a => ∃ c, l = A.enc s c (hm pad s c) ∧ a = A.out s c (hm pad s c)) (A.t s)
  val : ∀ pad s c, A.gd c → pre pad s → post pad (A.out s c (hm pad s c))
  inj : ∀ pad pad' s c, A.gd c → hm pad s c = hm pad' s c → ∀ i, pad (pl i) = pad' (pl i)
def Hon.seq {A : Sg K C Ix S α} {B : Sg K C' Ix' α β} {pl pl'} {p1 p2} {p3 : (Pp → K) → β → Prop}
    (a : Hon A pl p1 p2) (b : Hon B pl' p2 p3) : Hon (A.seq B) (Sum.elim pl pl') p1 p3 where
  hm pad s c := Sum.elim (a.hm pad s c.1) (b.hm pad (A.out s c.1 (a.hm pad s c.1)) c.2)
  plays pad s := (a.plays pad s).bind (by
    rintro _ _ ⟨c, rfl, rfl⟩
    exact (b.plays pad _).mono (by rintro _ _ ⟨c', rfl, rfl⟩; exact ⟨(c, c'), rfl, rfl⟩))
  val pad s c g h := b.val pad _ c.2 g.2 (a.val pad s c.1 g.1 h)
  inj pad pad' s c g e := by
    have e1 : a.hm pad s c.1 = a.hm pad' s c.1 := congrArg (· ∘ Sum.inl) e
    rw [e1] at e
    rintro (i | i)
    exacts [a.inj _ _ s c.1 g.1 e1 i, b.inj _ _ _ c.2 g.2 (congrArg (· ∘ Sum.inr) e) i]
def Hon.nil {p : (Pp → K) → S → Prop} : Hon .nil Empty.elim p p :=
  ⟨fun _ _ _ => Empty.elim, fun _ _ => .ret ⟨(), rfl, rfl⟩, fun _ _ _ _ => id, fun _ _ _ _ _ _ i => i.elim⟩
def Hon.dep {T : Type} {A : T → Sg K C Ix S α} {pl} {p1 : T → _} {p2 : (Pp → K) → α → Prop}
    (a : ∀ t, Hon (A t) pl (p1 t) p2) : Hon (.dep A) pl (fun pad s => p1 s.1 pad s.2) p2 :=
  ⟨fun pad s => (a s.1).hm pad s.2, fun pad s => (a s.1).plays pad s.2, fun pad s c g => (a s.1).val pad s.2 c (g _),
    fun _ _ s c g => (a s.1).inj _ _ s.2 c (g _)⟩
/-- an invariant of V's state, for all messages -/
def Inv (A : Sg K C Ix S α) (J : S → Prop) (J' : α → Prop) : Prop := ∀ s c m, A.gd c → J s → J' (A.out s c m)
lemma Inv.seq {A : Sg K C Ix S α} {B : Sg K C' Ix' α β} {J J' J''} (a : Inv A J J') (b : Inv B J' J'') :
    Inv (A.seq B) J J'' := fun s c _ g h => b _ _ _ g.2 (a s c.1 _ g.1 h)

variable {W Row Z : Type} [AddCommGroup W] [Module K W] [Fintype Row] [DecidableEq Row] [Fintype Z]
  [DecidableEq Z] [Fintype Pp] [DecidableEq Pp] {hc : ℕ}
abbrev LI (l h n : ℕ) := (Fin l × Fin 2) ⊕ (Fin h ⊕ Fin h) ⊕ Fin n
abbrev LC (K : Type) (l h n f : ℕ) := (Fin l → K) × (Fin h → K) × ((Fin n → K) × K) × ((Fin f → K) × K)
def pr2 {h : ℕ} (m : Fin h ⊕ Fin h → K) (b : Fin h) : K × K := (m (.inl b), m (.inr b))
def un2 {h : ℕ} {A : Type} (m : Fin h → A × A) : Fin h ⊕ Fin h → A := Sum.elim (fun b => (m b).1) fun b => (m b).2
noncomputable def hw {h : ℕ} (x : Fin h → K) (m : Fin h ⊕ Fin h → K) : K :=
  ∑ b, ((x b)⁻¹ * m (.inl b) + x b * m (.inr b))
lemma hw_add {h : ℕ} (x : Fin h → K) (a b) : hw x (a + b) = hw x a + hw x b := by
  simp only [hw, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

variable (L : Lay K W (Hd K Row Pp hc) l)
noncomputable def laySg : Sg K (LC K l L.h L.n L.f) (LI l L.h L.n) (St K W (Hd K Row Pp hc) l) (St K W (Hd K Row Pp hc) l) where
  t := L.run
  enc _ c m := evs c.1 (fun b j => m (.inl (b, j))) ++ (evs c.2.1 (pr2 fun i => m (.inr (.inl i))) ++
    [⟨_, _, fun i => m (.inr (.inr i)), c.2.2⟩])
  out s c m := L.next s c.1 c.2.1 (fun i => m (.inr (.inr i))) c.2.2
    (s.v + ∑ b, wP (fun _ => s.τ b) (c.1 b) (fun j => m (.inl (b, j))) + hw c.2.1 fun i => m (.inr (.inl i)))
  gd c := ∀ b, c.2.1 b ≠ 0
/-- how a layer reads the pads: own pad a message, one tail pad a slice (A side, every instance), nothing else -/
structure Pads (pl : LI l L.h L.n → Pp) : Prop where
  E : ∀ b j ω, L.pE b j ω = ω.2.1 (pl (.inl (b, j)))
  H1 : ∀ b ω, (L.pH b).1 ω = ω.2.1 (pl (.inr (.inl (.inl b))))
  H2 : ∀ b ω, (L.pH b).2 ω = ω.2.1 (pl (.inr (.inl (.inr b))))
  A : ∀ i, ∃ a0, ∀ I a pd, L.gA I a i (0, pd, 0) = if a = a0 then pd (pl (.inr (.inr i))) else 0
  B : ∀ I a i pd, L.gB I a i (0, pd, 0) = 0
  C : ∀ I pd, L.gC I (0, pd, 0) = 0
  F : ∀ j pd, L.Fm j (0, pd, 0) = 0
/-- ok, and no weight on symbols outside Pd -/
def Jv (Pd : Pp → Prop) (s : St K W (Hd K Row Pp hc) l) : Prop :=
  s.ok ∧ ∀ pd, (∀ p, Pd p → pd p = 0) → s.Γ (0, pd, 0) = 0
variable {L}
lemma lay_inv {pl} (h : Pads L pl) {Pd} (hp : ∀ i, Pd (pl i)) : Inv (laySg L) (Jv Pd) (Jv Pd) :=
  fun s c m g j => ⟨⟨j.1, g⟩, fun pd e => by
    choose a0 ha using h.A
    simp [laySg, Lay.next, j.2 pd e, ha, h.E, h.H1, h.H2, h.B, h.C, h.F, tfold, e _ (hp _)]⟩

abbrev LV (L : Lay K W (Hd K Row Pp hc) l) := ((Cube L.h → Fin L.n → K) × (Cube L.h → Fin L.n → K)) × K
def LT (s : St K W (Hd K Row Pp hc) l) (y : Cube l → W) (ω : Hd K Row Pp hc) (c : Cube l) : LV L :=
  ((fun a i => L.A a i (y c) + L.gA c a i ω, fun a i => s.U (L.ep a i) * (L.B a i (y c) + L.gB c a i ω)),
    s.U (L.C (y c) + L.gC c ω))
lemma degP : Deg (fun t : LV L => ∑ a, t.1.1 a ⬝ᵥ t.1.2 a + t.2) 2 := by
  have := (Deg.sum univ fun a => Deg.sum univ fun i => (Deg.lin
    (.proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .fst _ _ _ ∘ₗ .fst _ _ _ : LV L →ₗ[K] K)).mul
    (Deg.lin (.proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .snd _ _ _ ∘ₗ .fst _ _ _ : LV L →ₗ[K] K))).add
    ((Deg.lin (.snd _ _ _ : LV L →ₗ[K] K)).mono one_le_two)
  exact this
/-- true values: functions of the table T and the coins -/
noncomputable def tru (τ : Fin l → K) (T : Cube l → LV L) (c : LC K l L.h L.n L.f) : LI l L.h L.n → K :=
  Sum.elim (fun b => (exE degP τ T).choose c.1 b.1 b.2)
    (Sum.elim (un2 ((exH (tfold eqw c.1 T).1.1 (tfold eqw c.1 T).1.2).choose c.2.1))
      (tfold tw c.2.1 (tfold eqw c.1 T).1.1))
def own {h n : ℕ} (p : LI l h n → K) : LI l h n → K := Sum.elim (p ∘ .inl) (Sum.elim (p ∘ .inr ∘ .inl) 0)

lemma sum_eqw (r : Fin l → K) : ∑ c, ten eqw r c = 1 := by
  refine (Fintype.prod_sum fun b c => eqw (r b) c).symm.trans ?_
  simp [eqw]

lemma lay_val {pl} (h : Pads L pl) {ω : Hd K Row Pp hc} {del : K} {x y : Cube l → W} (H : L.Gate ω x y)
    (g : L.Good ω y) (s : St K W (Hd K Row Pp hc) l) (c) (k : (laySg L).gd c) (hv : s.v = TV ω del x s) :
    ((laySg L).out s c (tru s.τ (LT s y ω) c + own (ω.2.1 ∘ pl))).v =
      TV ω del y ((laySg L).out s c (tru s.τ (LT s y ω) c + own (ω.2.1 ∘ pl))) := by
  let Sl := Cube L.h → Fin L.n → K
  let T : Cube l → (Sl × Sl) × K := fun c => ((fun a i => L.A a i (y c) + L.gA c a i ω,
    fun a i => s.U (L.ep a i) * (L.B a i (y c) + L.gB c a i ω)), s.U (L.C (y c) + L.gC c ω))
  let pa : ∀ a i, (Sl × Sl) × K →ₗ[K] K := fun a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .fst _ _ _ ∘ₗ .fst _ _ _
  let pb : ∀ a i, (Sl × Sl) × K →ₗ[K] K := fun a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .snd _ _ _ ∘ₗ .fst _ _ _
  let pc : (Sl × Sl) × K →ₗ[K] K := .snd _ _ _
  have pre : tfold eqw s.τ (fun c => ∑ a, ∑ i, pa a i (T c) * pb a i (T c) + pc (T c)) + (s.Γ ω + del) =
      TV ω del x s := by
    unfold TV tfold
    congr 1
    refine sum_congr rfl fun c _ => congrArg _ ?_
    rw [H c, map_add _ (∑ _, _)]
    simp only [map_sum, map_smul, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    exact (mul_left_comm _ _ _).trans (mul_comm _ _)
  let ρ := fun r => pc (tfold eqw r T) + (s.Γ ω + del + ∑ b, wP (fun _ => s.τ b) (r b) fun j => L.pE b j ω)
  let E : Cube l → Cube L.h → K := fun c a => L.Ck a (y c)
  let e : Cube L.f → K := fun i => L.Fm i ω - L.pub i
  have post : ∀ r x m (c : L.Co) v, (L.next s r x m c v).v = TV ω del y (L.next s r x m c v) ↔
      v + ∑ i, c.1.1 i * m i = ∑ i, m i * tfold twi x (fun a i => pb a i (tfold eqw r T)) i +
        ∑ i, c.1.1 i * tfold tw x (fun a i => pa a i (tfold eqw r T)) i +
        (ρ r + ∑ b, ((x b)⁻¹ * (L.pH b).1 ω + x b * (L.pH b).2 ω)) + c.1.2 * tfold tw x (tfold eqw r E) +
        c.2.2 * tfold tw c.2.1 e := by
    intro r x m c v
    have k : ∀ (w : K → Bool → K) (m : Fin L.n → K) (p : Cube L.h → Fin L.n → (Sl × Sl) × K →ₗ[K] K),
        ∑ i, m i * tfold w x (fun a i => p a i (tfold eqw r T)) i =
        ∑ I, ten eqw r I * ∑ a, ∑ i, m i * ten w x a * p a i (T I) := fun w m p => by
      simp only [tfold, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ten]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have k2 : tfold tw x (tfold eqw r E) = ∑ I, ten eqw r I * tfold tw x L.Ck (y I) := by
      simp only [tfold, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_sum, ten, E]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have k3 : tfold tw c.2.1 e = tfold tw c.2.1 L.Fm ω - tfold tw c.2.1 L.pub := by
      simp [tfold, e, mul_sub]
    have k4 : pc (tfold eqw r T) = ∑ I, ten eqw r I * s.U (L.C (y I) + L.gC I ω) := tfold_map pc _ _ _
    have k5 : ∀ a i I, pa a i (T I) = L.A a i (y I) + L.gA I a i ω := fun _ _ _ => rfl
    have k6 : ∀ a i I, pb a i (T I) = s.U (L.ep a i) * (L.B a i (y I) + L.gB I a i ω) := fun _ _ _ => rfl
    simp only [ρ, k, k2, k3, k4, k5, k6, wP_two, TV, Lay.next, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, map_add, mul_add, sum_add_distrib, mul_assoc,
      mul_left_comm _ c.1.2, ← mul_sum _ _ c.1.2]
    constructor <;> intro z <;> linear_combination z
  refine (post ..).2 ?_
  have a1 := (exE degP s.τ T).choose_spec.1 c.1
  have a2 := (exH (tfold eqw c.1 T).1.1 (tfold eqw c.1 T).1.2).choose_spec.1 c.2.1 k
  have z1 : tfold tw c.2.1 (tfold eqw c.1 E) = 0 := by rw [show E = 0 from funext₂ g.1]; simp [tfold]
  have z2 : tfold tw c.2.2.2.1 e = 0 := by
    rw [show e = 0 from funext fun i => sub_eq_zero.2 (g.2 i)]; simp [tfold]
  rw [z1, z2, hv, ← pre]
  have b1 : ∀ b, (fun j => (tru s.τ (LT s y ω) c + own (ω.2.1 ∘ pl)) (.inl (b, j))) =
      (exE degP s.τ T).choose c.1 b + fun j => L.pE b j ω := fun b => funext fun j => by rw [Pi.add_apply _ _ j, h.E]; rfl
  have b2 : (fun i => (tru s.τ (LT s y ω) c + own (ω.2.1 ∘ pl)) (.inr (.inl i))) =
      un2 ((exH (tfold eqw c.1 T).1.1 (tfold eqw c.1 T).1.2).choose c.2.1) + fun i => ω.2.1 (pl (.inr (.inl i))) := rfl
  have b3 : ∀ i, (tru s.τ (LT s y ω) c + own (ω.2.1 ∘ pl)) (.inr (.inr i)) =
      tfold tw c.2.1 (tfold eqw c.1 T).1.1 i := fun i => add_zero _
  simp only [b1, b2, b3, wP_add, hw_add, sum_add_distrib (f := fun b => wP _ (c.1 b) _), h.H1, h.H2, ρ]
  exact (fun (A1 A2 A3 A4 A5 A6 A7 A8 A9 A0 B1 B2 : K) (a1 : A1 + A2 = A3 + A4) (a2 : A3 + A5 = A6) =>
    (by linear_combination a1 + a2 : A1 + A7 + (A2 + A8) + (A5 + A9) + A0 =
      A6 + A0 + (A4 + (A7 + A8) + A9) + B1 * 0 + B2 * 0)) _ _ _ _ _ _ _ _ _ _ _ _ a1 a2

noncomputable def layHon {pl} (h : Pads L pl) (cv : Cube hc × Row → K) {x y : Cube l → W}
    (H : ∀ pad, L.Gate (cv, pad, 1) x y) (g : ∀ pad, L.Good (cv, pad, 1) y) :
    Hon (laySg L) pl (fun pad s => s.v = TV (cv, pad, 1) 0 x s) fun pad s => s.v = TV (cv, pad, 1) 0 y s where
  hm pad s c := tru s.τ (LT s y (cv, pad, 1)) c + own (pad ∘ pl)
  plays pad s := ((exE degP s.τ (LT (L := L) s y (cv, pad, 1))).choose_spec.2 (fun b j => pad (pl (.inl (b, j)))) _).bind (by
    rintro _ ⟨r, _⟩ ⟨rfl, e⟩; dsimp only at e; subst e
    refine ((exH (tfold eqw r (LT (L := L) s y (cv, pad, 1))).1.1 (tfold eqw r (LT (L := L) s y (cv, pad, 1))).1.2).choose_spec.2
      (pr2 fun i => pad (pl (.inr (.inl i)))) _).bind ?_
    rintro _ ⟨x, _⟩ ⟨rfl, e⟩; dsimp only at e; subst e
    exact .round (tfold tw x (tfold eqw r (LT (L := L) s y (cv, pad, 1))).1.1 + 0) fun c => .ret ⟨(r, x, c), rfl, rfl⟩)
  val pad s c k := lay_val h (H pad) (g pad) s c k
  inj pad pad' s c k e := by
    choose a0 ha using h.A
    have sp : ∀ pad, ((cv, pad, 1) : Hd K Row Pp hc) = (cv, 0, 1) + (0, pad, 0) := by simp
    have t : ∀ pad i, tfold tw c.2.1 (tfold eqw c.1 (LT (L := L) s y (cv, pad, 1))).1.1 i =
        tfold tw c.2.1 (tfold eqw c.1 (LT (L := L) s y (cv, 0, 1))).1.1 i +
          ten tw c.2.1 (a0 i) * pad (pl (.inr (.inr i))) := fun pad i => by
      rw [sp pad, ← one_mul (pad _), ← sum_eqw c.1]
      simp only [tfold, LT, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, map_add, ha,
        ← add_assoc, mul_add _ _ (ite _ _ _), sum_add_distrib, ← sum_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ,
        ite_true, ten, sum_ite_irrel, sum_const_zero]
    have tl : ∀ i, pad (pl (.inr (.inr i))) = pad' (pl (.inr (.inr i))) := fun i => by
      have := add_right_cancel (congrFun e (.inr (.inr i)))
      refine mul_left_cancel₀ (prod_ne_zero_iff.2 fun b _ => ?_) (add_left_cancel ((t pad i).symm.trans
        (this.trans (t pad' i))))
      have := k b
      cases a0 i b <;> simp [tw, this]
    have : LT (L := L) s y (cv, pad, 1) = LT s y (cv, pad', 1) := by
      rw [sp pad, sp pad']; funext c
      simp only [LT, map_add, ha, h.B, h.C, tl]
    rw [this] at e
    rintro (i | i | i)
    exacts [add_left_cancel (congrFun e (.inl i)), add_left_cancel (congrFun e (.inr (.inl i))), tl i]

variable (P : Fr K W Row Z Pp l hc)
noncomputable def sSimSg : Sg K ((Fin P.hu → K) × (Fin hc → K)) ((Fin P.hu ⊕ Fin P.hu) ⊕ Fin hc ⊕ Fin hc)
    (St K W (Hd K Row Pp hc) l) (Out K Row Z Pp hc) where
  t := P.step3
  enc _ c m := evs c.1 (pr2 (m ∘ .inl)) ++ (evs c.2 (pr2 (m ∘ .inr)) ++ [])
  out s c m :=
    { v := s.v - s.Γ (0, 0, 1) + hw c.1 (m ∘ .inl) -
        ∑ I, ∑ u, ten eqw s.τ I * ten tw c.1 u * (P.kap I u ⬝ᵥ P.ee s c.1) + hw c.2 (m ∘ .inr)
      Wt := fun d z => P.ee s c.1 z * tfold twi c.2 (P.B2 s c.1) d.2 * ten tw c.2 d.1
      pw := (fun p => s.Γ (0, Pi.single p 1, 0)) + padw P.pa c.1 + padw P.pb c.2
      ok := s.ok ∧ (∀ b, c.1 b ≠ 0) ∧ ∀ b, c.2 b ≠ 0 }
  gd c := (∀ b, c.1 b ≠ 0) ∧ ∀ b, c.2 b ≠ 0
lemma sSim_inv {Pd : Pp → Prop} (hp : ∀ i, Pd (Sum.elim (un2 P.pa) (un2 P.pb) i)) :
    Inv (sSimSg P) (Jv Pd) fun o => o.ok ∧ ∀ p, ¬ Pd p → o.pw p = 0 := fun s c m g j => ⟨⟨j.1, g⟩, fun p n => by
  have z : ∀ {h} (pa : Fin h → Pp × Pp) (x : Fin h → K), (∀ i, Pd (un2 pa i)) → padw pa x p = 0 := fun pa x e => by
    rw [padw, Finset.sum_apply]
    exact sum_eq_zero fun b _ => by
      rw [Pi.add_apply, Pi.single_eq_of_ne fun (k : p = (pa b).1) => n (k ▸ e (.inl b)),
        Pi.single_eq_of_ne fun (k : p = (pa b).2) => n (k ▸ e (.inr b)), add_zero]
  show s.Γ _ + padw _ _ p + padw _ _ p = 0
  rw [z _ _ fun i => hp (.inl i), z _ _ fun i => hp (.inr i), j.2 _ fun p' e => Pi.single_eq_of_ne
    (fun (k : p' = p) => n (k ▸ e)) _]
  simp⟩
variable (bit : Cube hc × Row → Z → K)
noncomputable def A3 (s : St K W (Hd K Row Pp hc) l) (u : Cube P.hu) : Z → K :=
  (if u = P.u0 then ∑ c, s.Γ (Pi.single c 1, 0, 0) • bit c else 0) + ∑ I, ten eqw s.τ I • P.wd bit I u
noncomputable def B3 (s : St K W (Hd K Row Pp hc) l) (u : Cube P.hu) : Z → K :=
  if u = P.u0 then P.th else fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))
noncomputable def sSimHon (k0 : ∀ I, P.kap I P.u0 = 0) (r0 : ∀ I, P.rf I P.u0 = 0) :
    Hon (sSimSg P) (Sum.elim (un2 P.pa) (un2 P.pb))
      (fun pad s => s.v = TV (P.om bit pad) 0 (fun I => P.emb (P.wd bit I)) s) fun pad o => o.v = o.tv bit pad 0 where
  hm pad s c := Sum.elim (un2 ((exH (A3 P bit s) (B3 P s)).choose c.1) + pad ∘ un2 P.pa)
    (un2 ((exH (fun col row => bit (col, row) ⬝ᵥ P.ee s c.1) (P.B2 s c.1)).choose c.2) + pad ∘ un2 P.pb)
  plays pad s := ((exH (A3 P bit s) (B3 P s)).choose_spec.2 (pr2 (pad ∘ un2 P.pa)) _).bind (by
    rintro _ ⟨x, _⟩ ⟨rfl, e⟩; dsimp only at e; subst e
    refine ((exH (fun col row => bit (col, row) ⬝ᵥ P.ee s x) (P.B2 s x)).choose_spec.2 (pr2 (pad ∘ un2 P.pb)) _).bind ?_
    rintro _ ⟨x', _⟩ ⟨rfl, e⟩; dsimp only at e; subst e
    exact .ret ⟨(x, x'), rfl, rfl⟩)
  inj pad pad' s c _ e := by
    rintro (i | i)
    exacts [add_left_cancel (congrFun e (.inl i)), add_left_cancel (congrFun e (.inr i))]
  val pad s c k hv := by
    let del : K := 0
    change _ = TV _ del _ _ at hv
    change _ = Out.tv _ _ del _
    let G : Cube hc × Row → K := fun c => s.Γ (Pi.single c 1, 0, 0)
    let pw : Pp → K := fun p => s.Γ (0, Pi.single p 1, 0)
    let A : Cube P.hu → Z → K := fun u => (if u = P.u0 then ∑ c, G c • bit c else 0) +
      ∑ I, ten eqw s.τ I • P.wd bit I u
    have w0 : ∀ I, P.wd bit I P.u0 = 0 := fun I => by simp [Fr.wd, k0, r0]
    have pre : ∑ u, A u ⬝ᵥ (if u = P.u0 then P.th else fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))) +
        (pw ⬝ᵥ pad + del) = TV (P.om bit pad) del (fun I => P.emb (P.wd bit I)) s - s.Γ (0, 0, 1) := by
      have e1 : s.Γ (P.om bit pad) = ∑ c, G c * (bit c ⬝ᵥ P.th) + pw ⬝ᵥ pad + s.Γ (0, 0, 1) := by
        rw [show P.om bit pad = (fun c => bit c ⬝ᵥ P.th, 0, 0) + (0, pad, 0) + (0, 0, 1) by simp [Fr.om],
          map_add, map_add]
        congr 2
        · exact (lin_pi (s.Γ ∘ₗ .inl _ _ _) _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
        · exact (lin_pi (s.Γ ∘ₗ .inr _ _ _ ∘ₗ .inl _ _ _) _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
      have e2 : ∀ I, s.U (P.emb (P.wd bit I)) = ∑ u, P.wd bit I u ⬝ᵥ (if u = P.u0 then P.th else
          fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))) := fun I => by
        conv_lhs => rw [← univ_sum_single (P.wd bit I), map_sum, map_sum]
        refine sum_congr rfl fun u _ => ?_
        split_ifs with c
        · simp [c, w0]
        · exact lin_pi (s.U ∘ₗ P.emb ∘ₗ .single K (fun _ => Z → K) u) _
      have e3 : ∀ (u) (a b : Z → K), (if u = P.u0 then a else 0) ⬝ᵥ (if u = P.u0 then P.th else b) =
          if u = P.u0 then a ⬝ᵥ P.th else 0 := fun u a b => by split_ifs <;> simp
      simp only [TV, e1, e2, A, add_dotProduct, e3, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
        sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_sum]
      rw [sum_comm]
      ring
    have mid : ∀ x, tfold tw x A ⬝ᵥ P.ee s x - ∑ I, ∑ u, ten eqw s.τ I * ten tw x u * (P.kap I u ⬝ᵥ P.ee s x) =
        ∑ col, (fun row => bit (col, row) ⬝ᵥ P.ee s x) ⬝ᵥ P.B2 s x col := fun x => by
      generalize P.ee s x = ee
      have : ∑ col, (fun row => bit (col, row) ⬝ᵥ ee) ⬝ᵥ P.B2 s x col = ∑ c, bit c ⬝ᵥ ee *
        (ten tw x P.u0 * G c + ∑ I, ∑ u, ten eqw s.τ I * ten tw x u * P.rf I u c) :=
        by rw [Fintype.sum_prod_type]; rfl
      rw [this, sub_eq_iff_eq_add]
      show (∑ u, ten tw x u • A u) ⬝ᵥ ee = _
      simp only [A, Fr.wd, smul_add, sum_add_distrib, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true,
        add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, mul_sum, add_assoc]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      rw [add_comm]
      congr 1
      · rw [sum_comm]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have post : ∀ x x' v ok, Out.tv bit pad del ⟨v, fun c z => P.ee s x z * tfold twi x' (P.B2 s x) c.2 *
        ten tw x' c.1, pw + padw P.pa x + padw P.pb x', ok⟩ =
        tfold tw x' (fun col row => bit (col, row) ⬝ᵥ P.ee s x) ⬝ᵥ tfold twi x' (P.B2 s x) +
          (pw ⬝ᵥ pad + del + padw P.pa x ⬝ᵥ pad + padw P.pb x' ⬝ᵥ pad) := fun x x' v ok => by
      generalize tfold twi x' (P.B2 s x) = A'
      show _ + (pw + _ + _) ⬝ᵥ pad + _ = _
      rw [add_assoc, add_dotProduct, add_dotProduct]
      congr 1
      · rw [tfold, sum_dotProduct, Fintype.sum_prod_type]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, ten]
        exact sum_congr rfl fun _ _ => by ring
      · ring
    refine Eq.trans ?_ (post ..).symm
    have a1 : ∑ u, A u ⬝ᵥ (if u = P.u0 then P.th else fun z => s.U (P.emb (Pi.single u (Pi.single z 1)))) +
      hw c.1 (un2 _) = tfold tw c.1 A ⬝ᵥ P.ee s c.1 := (exH (A3 P bit s) (B3 P s)).choose_spec.1 c.1 k.1
    have a2 : _ + hw c.2 (un2 _) = _ :=
      (exH (fun col row => bit (col, row) ⬝ᵥ P.ee s c.1) (P.B2 s c.1)).choose_spec.1 c.2 k.2
    have b1 : hw c.1 (pad ∘ un2 P.pa) = padw P.pa c.1 ⬝ᵥ pad := (padw_dot ..).symm
    have b2 : hw c.2 (pad ∘ un2 P.pb) = padw P.pb c.2 ⬝ᵥ pad := (padw_dot ..).symm
    simp only [sSimSg, Sum.elim_comp_inl, Sum.elim_comp_inr, hw_add]
    linear_combination hv - pre + a1 + a2 + b1 + b2 + mid c.1

noncomputable def drSg : Sg K (Fin P.ns → Fin P.g → K) Empty Unit (Fin P.ns → Fin P.g → K) :=
  ⟨fun _ => draws K P.ε0 P.g P.ns, fun _ c _ => evs c fun _ => (), fun _ c _ => c, fun _ => True⟩
lemma draws_pl (ε g) : ∀ n, Plays (fun l a => l = evs a fun _ => ()) (draws K ε g n)
  | 0 => .ret rfl
  | n + 1 => .round () fun c => (draws_pl ε g n).bind (by
      rintro _ o rfl; exact .ret (by simp [evs, List.ofFn_succ]))
def drHon : Hon (Pp := Pp) (drSg P) Empty.elim (fun _ _ => True) fun _ _ => True :=
  ⟨fun _ _ _ => Empty.elim, fun _ _ => (draws_pl ..).mono fun _ a e => ⟨a, e, rfl⟩, fun _ _ _ _ => id,
    fun _ _ _ _ _ _ i => i.elim⟩
noncomputable def qSg : Sg K K (Fin P.dq) (Fin P.ns → Fin P.g → K) (K × St K W (Hd K Row Pp hc) l) where
  t c := round P.ε1 (Fin P.dq → K) K inferInstance fun Q η => ret (η, P.init (fun i => c (P.nm i).1 (P.nm i).2) Q η)
  enc _ η Q := [⟨_, _, Q, η⟩]
  out c η Q := (η, P.init (fun i => c (P.nm i).1 (P.nm i).2) Q η)
  gd _ := True
lemma q_inv {Pd : Pp → Prop} (hp : ∀ i, Pd (P.pQ i)) : Inv (qSg P) (fun _ => True) fun s => Jv Pd s.2 :=
  fun s c m _ _ => ⟨trivial, fun pd e => by simp [qSg, Fr.init, padF, e _ (hp _)]⟩
variable {P bit}
noncomputable def qHon (O : P.OK) {x E Gl} (H : ∀ pad, P.Wires bit pad x E Gl) (h0 : E = 0) (h1 : ∀ I j, P.m ∣ Gl I j) :
    Hon (qSg P) P.pQ (fun _ _ => True) fun pad s => s.2.v = TV (P.om bit pad) 0 (x s.1 P.N) s.2 where
  hm pad c _ j := (phi (fun I h => Polynomial.C (E I h)) Gl (Polynomial.C 0) (fun i => c (P.nm i).1 (P.nm i).2) /ₘ P.m).coeff j +
    pad (P.pQ j)
  plays _ _ := .round _ fun η => .ret ⟨η, rfl, rfl⟩
  inj _ _ _ _ _ e i := add_left_cancel (congrFun e i)
  val pad c η _ _ := by
    replace H := H pad
    let S : (Nm l P.f → K) → K[X] := phi (fun I h => Polynomial.C (E I h)) Gl (Polynomial.C 0)
    have dS : ∀ c, (S c).natDegree ≤ P.dS := fun c => by
      simp only [S, phi, tfold, natDegree_add_C, Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
      iterate 2 refine natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_smul_le _ _).trans ?_
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (by simp))
        ((natDegree_smul_le _ _).trans (H.dG _ _)))
    let pl : (Fin P.dq → K) → K[X] := fun Q => ∑ j : Fin P.dq, monomial j (Q j - pad (P.pQ j))
    have key : ∀ c Q η, (P.init c Q η).v = TV (P.om bit pad) 0 (x η P.N) (P.init c Q η) ↔
        (S c - P.m * pl Q).eval η = 0 := fun c Q η => by
      have a : (S c).eval η = ∑ I, ten eqw (P.init c Q η).τ I * (P.init c Q η).U (x η P.N I) + 0 := by
        simp only [S, phi, tfold, Fr.init, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, eval_add, eval_C,
          eval_finsetSum, eval_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.add_apply, H.hE, H.hG, mul_sum, ten]
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have b : (P.m * pl Q).eval η = (P.init c Q η).v - (P.init c Q η).Γ (P.om bit pad) := by
        simp only [pl, Fr.init, eval_mul, eval_finsetSum, eval_monomial, mul_sum, LinearMap.sum_apply,
          LinearMap.smul_apply, ← sum_sub_distrib, smul_eq_mul]
        refine sum_congr rfl fun j _ => ?_
        show _ = _ - _ * pad (P.pQ j)
        ring
      rw [eval_sub, a, b, TV]
      constructor <;> intro z <;> linear_combination -z
    have md : ∀ p : K[X], modByMonicHom P.m p = 0 ↔ P.m ∣ p := fun p => modByMonic_eq_zero_iff_dvd O.mon
    refine (key ..).2 ?_
    obtain ⟨R, hR⟩ : P.m ∣ S fun i => c (P.nm i).1 (P.nm i).2 := (md _).1 (by
      simp only [S]
      rw [phi_map]
      simp only [fun I j => (md _).2 (h1 I j)]
      simp [phi, tfold, h0])
    show eval _ (_ - _ * pl fun j => (S _ /ₘ _).coeff j + _) = 0
    have : pl (fun j => R.coeff j + pad (P.pQ j)) = R := by
      simp only [pl, add_sub_cancel_right]
      by_cases r0 : R = 0
      · simp [r0]
      have d := dS fun i => c (P.nm i).1 (P.nm i).2
      rw [hR, natDegree_mul O.mon.ne_zero r0] at d
      have := O.deg
      rw [← Finset.sum_range fun j => monomial j (R.coeff j), ← as_sum_range' R _ (by omega)]
    rw [hR, mul_divByMonic_cancel_left _ O.mon, this, sub_self, eval_zero]
end SampledLists.FlatSoundness.HonestLayersModel
#print axioms SampledLists.FlatSoundness.HonestLayersModel.layHon
#print axioms SampledLists.FlatSoundness.HonestLayersModel.sSimHon
#print axioms SampledLists.FlatSoundness.HonestLayersModel.qHon
