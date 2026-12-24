import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.HintProblem.LabelsFromNeighboringPositions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! Sorted samples give an instance of the hint problem for the hidden bits of the sample system. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke

theorem lk_b1 : ∀ p q : F2, q = p + (1 + 1 + 1 * (p + q)) * (1 * 1) := by decide
theorem lk_b2 : ∀ x : F2, 0 + 1 + 0 * x = 1 := by decide
theorem lk_b3 : ∀ p q : F2, p ≠ q → 1 + 1 + 1 * (p + q) = 1 := by decide

open KeySearch SampleTests Finset Classical Pke.Keys
open AnyPredicate (LkIx LkCn lkS lkT lkY lkF lk_plant lk_mix)
variable {Ky X T J I H : Type} {u w n g G m : ℕ}

def lkb (o : Option (Fin w)) (v : V w) : F2 := o.elim 0 v
theorem lk_lb (o : Option (Fin w)) : IsProj (lkb o) := by
  cases o with
  | none => exact IsProj.const (0 : F2)
  | some b => exact IsProj.apply (δ := fun _ : Fin w => F2) b
theorem lk_pt [Fintype I] (π : I × I) (e : E2 u) : IsProj (pt π e) :=
  IsProj.pi fun i => IsProj.ite _ (IsProj.const _) (IsProj.ite _ (IsProj.const _) (IsProj.apply (δ := fun _ : I => V u) i))

section
variable (ε : Fin n ≃ Sw J u) (β : Fin g → Option (Fin w)) (φ : J → E2 u → (I → V u) → V w)
def lkp (a : LkIx (Fin n) H g → I → V u) : LkIx (Fin n) H g → F2 := fun r => lkb (β r.2.2.2) (φ (ε r.1).1 (ε r.1).2.1 (a r))
def lkq (a : LkIx (Fin n) H g → I → V u) : LkIx (Fin n) H g → F2 := fun r => lkb (β r.2.2.2) (φ (ε r.1).1 (ε r.1).2.2 (a r))
def lkr (c : V n) (a : LkIx (Fin n) H g → I → V u) : LkIx (Fin n) H g → F2 := fun r => c r.1 + 1 + c r.1 * (lkp ε β φ a r + lkq ε β φ a r)
end
abbrev LkD (n : ℕ) (H : Type) (g : ℕ) (I : Type) (u m : ℕ) (T : Type) : Type :=
  (LkIx (Fin n) H g → I → V u) × (Fin n × H × Fin g → F2) × (Fin m → T)
abbrev LkV (J : Type) (G : ℕ) (I : Type) (u w m : ℕ) (T : Type) : Type :=
  ((J × E2 u × Fin G → I → V u) × (J × E2 u × Fin G → V w)) × (Fin m → T)
section
variable (F : SampleSystem Ky X T J I u w) (ε : Fin n ≃ Sw J u) (β : Fin g → Option (Fin w))
def lkz (k : Ky) : V n := fun i => F.c k (ε i)
def lkφ (R : ((Sw J u → F2) × (Fin m → T)) × (I → V u) → J → V w) (c : V n) (t : Fin m → T) : J → E2 u → (I → V u) → V w :=
  fun j e p => R ((fun ι => c (ε.symm ι), t), pt (F.pos j) e p) j
def lkDec (R : ((Sw J u → F2) × (Fin m → T)) × (I → V u) → J → V w) (y : LkD n H g I u m T × V n) : Fin n → H → F2 :=
  lkF (lkp ε β (lkφ F ε R y.2 y.1.2.2) y.1.1) (lkr ε β (lkφ F ε R y.2 y.1.2.2) y.2 y.1.1) y.1.2.1 y.2
def lky (k : Ky) (a : LkIx (Fin n) H g → I → V u) (ρ : LkIx (Fin n) H g → F2) : LkIx (Fin n) H g → F2 :=
  lkY (lkp ε β (F.at k) a) (lkr ε β (F.at k) (lkz F ε k) a) (lkz F ε k) ρ
def lkPos (ι : LkIx (Fin n) H g ↪ Fin G) (ρ : LkIx (Fin n) H g → F2) (r : LkIx (Fin n) H g) : J × E2 u × Fin G :=
  ((ε r.1).1, if ρ r = 0 then (ε r.1).2.1 else (ε r.1).2.2, ι r)
theorem lk_lab (ι : LkIx (Fin n) H g ↪ Fin G) (ρ : LkIx (Fin n) H g → F2) (k : Ky) (a : LkIx (Fin n) H g → I → V u) :
    (fun r => lkb (β r.2.2.2) (F.at k (lkPos ε ι ρ r).1 (lkPos ε ι ρ r).2.1 (a r))) = lky F ε β k a ρ := funext fun r => by
  show lkb (β r.2.2.2) (F.at k (ε r.1).1 (if ρ r = 0 then (ε r.1).2.1 else (ε r.1).2.2) (a r)) = lkp ε β (F.at k) a r +
    (F.c k (ε r.1) + 1 + F.c k (ε r.1) * (lkp ε β (F.at k) a r + lkq ε β (F.at k) a r)) * (ρ r * F.c k (ε r.1))
  by_cases z : ρ r = 0
  · rw [ite_eq_left z, z, zero_mul, mul_zero, add_zero]; rfl
  · rw [ite_eq_right z, F2.eq_one_of_ne_zero z]
    by_cases h : ∀ p, F.at k (ε r.1).1 (ε r.1).2.1 p = F.at k (ε r.1).1 (ε r.1).2.2 p
    · have c0 : F.c k (ε r.1) = 0 := ite_eq_left h
      rw [c0, mul_zero, mul_zero, add_zero, ← h]; rfl
    · have c1 : F.c k (ε r.1) = 1 := ite_eq_right h
      rw [c1]; exact lk_b1 _ _

variable [Bits T] [Fintype J] [Fintype I] [Fintype H]
theorem lk_dec {R : ((Sw J u → F2) × (Fin m → T)) × (I → V u) → J → V w} {Z : ℕ} (hR : HasCirc R Z) :
    HasCirc (lkDec (H := H) F ε β R) (n * (Fintype.card H * (g * (4 * Z + 6) + 3))) := by
  have rs (r : LkIx (Fin n) H g) (e : E2 u) : HasCirc (fun y : LkD n H g I u m T × V n =>
      lkb (β r.2.2.2) (lkφ F ε R y.2 y.1.2.2 (ε r.1).1 e (y.1.1 r))) Z := by
    have p1 : IsProj fun y : LkD n H g I u m T × V n => ((fun ι => y.2 (ε.symm ι), y.1.2.2) : (Sw J u → F2) × (Fin m → T)) := by fun_prop
    have p2 : IsProj fun y : LkD n H g I u m T × V n => y.1.1 r := by fun_prop
    exact ((lk_lb _).comp (IsProj.apply (δ := fun _ : J => V w) (ε r.1).1)).comp_circ
      (hR.comp_proj (p1.prodMk ((lk_pt (F.pos (ε r.1).1) e).comp p2)))
  have pc (i : Fin n) : IsProj fun y : LkD n H g I u m T × V n => y.2 i := by fun_prop
  have cP (r : LkIx (Fin n) H g) : HasCirc (β := F2) (fun y : LkD n H g I u m T × V n => lkp ε β (lkφ F ε R y.2 y.1.2.2) y.1.1 r) Z := rs r _
  have cR (r : LkIx (Fin n) H g) : HasCirc (β := F2) (fun y : LkD n H g I u m T × V n => lkr ε β (lkφ F ε R y.2 y.1.2.2) y.2 y.1.1 r) (2 * Z + 2) :=
    ((HasCirc.op (fun c x => c + 1 + c * x) ((pc r.1).hasCirc (s := 0)) (HasCirc.op (· + ·) (cP r) (rs r (ε r.1).2.2))).mono (by omega)).congr
      fun y => rfl
  have bit (i : Fin n) (j : H) : HasCirc (β := F2) (fun y => lkDec (H := H) F ε β R y i j) (g * (4 * Z + 6) + 3) := by
    have ps (t : Fin g) : IsProj fun y : LkD n H g I u m T × V n => y.1.2.1 (i, j, t) := by fun_prop
    have sm := HasCirc.sum (β := F2) (univ : Finset (Fin g)) fun t _ => cP (i, j, 0, t)
    have pr := HasCirc.prod (univ : Finset (Fin g)) fun t _ => HasCirc.op (fun a b => 1 + a * b) (cR (i, j, 1, t))
      (HasCirc.op (· + ·) ((ps t).hasCirc (s := 0)) (cP (i, j, 1, t)))
    rw [card_univ, Fintype.card_fin, len_F2] at sm
    rw [card_univ, Fintype.card_fin] at pr
    exact ((HasCirc.op (· + ·) (HasCirc.op (fun a b => (a + 1) * b) ((pc i).hasCirc (s := 0)) sm)
      (HasCirc.op (fun a b => a * (1 + b)) ((pc i).hasCirc (s := 0)) pr)).mono (le_of_eq (by ring))).congr fun y => rfl
  have c2 := HasCirc.pi_const (δ := fun _ : Fin n => H → F2) (f := lkDec (H := H) F ε β R) fun i =>
    HasCirc.pi_const (δ := fun _ : H => F2) fun j => bit i j
  rwa [Fintype.card_fin] at c2

def lkOut (co : LkCn (Fin n) H g) (a : LkIx (Fin n) H g → I → V u) (y : LkIx (Fin n) H g → F2) (t : Fin m → T) :
    LkD n H g I u m T × (Fin n → F2 → H → F2) := ((a, lkS y co, t), lkT y co)
theorem lk_sim (co : LkCn (Fin n) H g) (S : LkIx (Fin n) H g → J × E2 u × Fin G) :
    HasCirc (fun o : LkV J G I u w m T => lkOut co (fun r => o.1.1 (S r)) (fun r => lkb (β r.2.2.2) (o.1.2 (S r))) o.2)
      (n * (Fintype.card H * g) + n * (2 * (Fintype.card H * (g + 1)))) := by
  have py (r : LkIx (Fin n) H g) : IsProj fun o : LkV J G I u w m T => lkb (β r.2.2.2) (o.1.2 (S r)) := (lk_lb _).comp (by fun_prop)
  have pa : IsProj fun (o : LkV J G I u w m T) (r : LkIx (Fin n) H g) => o.1.1 (S r) := by fun_prop
  have pb : IsProj fun o : LkV J G I u w m T => o.2 := by fun_prop
  have cS := HasCirc.pi_const (δ := fun _ : Fin n × H × Fin g => F2)
    (f := fun o : LkV J G I u w m T => lkS (fun r => lkb (β r.2.2.2) (o.1.2 (S r))) co) fun q =>
    IsProj.op (fun y _ => co.2 (q.1, q.2.1) + y + co.1 (q.1, q.2.1, 1, q.2.2)) (py (q.1, q.2.1, 1, q.2.2)) (py (q.1, q.2.1, 1, q.2.2))
  have bit (i : Fin n) (b' : F2) (j : H) : HasCirc (β := F2) (fun o : LkV J G I u w m T => lkT (fun r => lkb (β r.2.2.2) (o.1.2 (S r))) co i b' j) (g + 1) := by
    have sm := HasCirc.sum (β := F2) (s := 0) (univ : Finset (Fin g)) fun t _ => (py (i, j, 0, t)).hasCirc
    rw [card_univ, Fintype.card_fin, len_F2] at sm
    exact ((HasCirc.op (fun a w => (b' + 1) * a + b' * w) sm ((IsProj.const (co.2 (i, j))).hasCirc (s := 0))).mono (by omega)).congr fun o => rfl
  have cT := HasCirc.pi_const (δ := fun _ : Fin n => F2 → H → F2)
    (f := fun o : LkV J G I u w m T => lkT (fun r => lkb (β r.2.2.2) (o.1.2 (S r))) co) fun i =>
    HasCirc.pi_const (δ := fun _ : F2 => H → F2) fun b' => HasCirc.pi_const (δ := fun _ : H => F2) fun j => bit i b' j
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_one] at cS cT
  exact ((((pa.hasCirc (s := 0)).prodMk (cS.prodMk (pb.hasCirc (s := 0)))).prodMk cT).mono (by omega)).congr fun o => rfl

variable [Fintype Ky] [Finite X] [Nonempty X] {Ω : Type} [Finite Ω] [Nonempty Ω] {κ : Ω → Ky}
theorem lk_real (ι : LkIx (Fin n) H g ↪ Fin G) {s S : ℕ} (hF : F.BitsAreHiddenWhenSorted κ G m S)
    (hS : s + (n * (Fintype.card H * g) + n * (2 * (Fintype.card H * (g + 1)))) ≤ S)
    {A : LkD n H g I u m T × (Fin n → F2 → H → F2) → V n} (hA : HasCirc A s) (co : LkCn (Fin n) H g) :
    ((unif (Ω × (LkIx (Fin n) H g → I → V u) × (Fin m → X))).pr fun ω =>
      A (lkOut co ω.2.1 (lky F ε β (κ ω.1) ω.2.1 co.1) fun i => F.txt (κ ω.1) (ω.2.2 i)) = lkz F ε (κ ω.1)) ≤ 21 / 32 := by
  have pj : IsProj fun (c : V n) (i : Sw J u) => c (ε.symm i) := by fun_prop
  have w := hF _ ((pj.comp_circ (hA.comp (lk_sim β co (lkPos ε ι co.1)))).mono hS)
  have inj : Function.Injective (lkPos ε ι co.1) := fun r r' h => ι.injective (congrArg (fun x => x.2.2) h)
  have l := so_pair (law_id (Ω := Ω)) (so_pair (so_restrict (Ω := I → V u) inj) (law_id (Ω := Fin m → X)))
  rw [← l, pr_law]
  refine le_trans (Law.pr_mono _ fun ω h => ?_) w
  have y := lk_lab F ε β ι co.1 (κ ω.1) fun r => ω.2.1 (lkPos ε ι co.1 r)
  have e := (congrArg (fun Y => A (lkOut co (fun r => ω.2.1 (lkPos ε ι co.1 r)) Y fun i => F.txt (κ ω.1) (ω.2.2 i))) y).trans h
  exact funext fun i => (congrFun e (ε.symm i)).trans (congrArg (F.c (κ ω.1)) (ε.apply_symm_apply i))

theorem lk_bit {K z : ℕ} (ok : F.Valid K z) (k : Ky) (i : Sw J u) (h : F.c k i = 1) :
    ∃ b, 1 / ((2 ^ (2 * z + 1) : ℕ) : ℝ) ≤ (unif (I → V u)).pr fun p => F.at k i.1 i.2.1 p b ≠ F.at k i.1 i.2.2 p b := by
  by_contra no
  have un := Law.pr_exists_le_card_mul_const (unif (I → V u)) (E := fun b p => F.at k i.1 i.2.1 p b ≠ F.at k i.1 i.2.2 p b)
    fun b => (not_le.1 fun l => no ⟨b, l⟩).le
  have lo := (ok.gap k i h).trans ((Law.pr_mono _ fun p hp => by
    by_contra n2
    exact hp (funext fun b => by
      by_contra n3
      exact n2 ⟨b, n3⟩)).trans un)
  have p1 : (0 : ℝ) < ((2 ^ z : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos z
  have p2 : (0 : ℝ) < ((2 ^ (2 * z + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos _
  rw [Fintype.card_fin, mul_one_div, div_le_div_iff₀ p1 p2] at lo
  have l2 : 1 * 2 ^ (2 * z + 1) ≤ w * 2 ^ z := by exact_mod_cast lo
  have l3 := pbm ok.cw (le_refl (2 ^ z))
  have l4 := Nat.two_pow_pos (z + z)
  rw [two_mul, pow_succ] at l2
  omega

theorem lk_bad {K z B : ℕ} (ok : F.Valid K z) (σ : Fin g ≃ Option (Fin w) × Fin (2 ^ (2 * z + 1) * B)) (B0 : 0 < B) (hb : 64 * (n * Fintype.card H) ≤ 2 ^ B) (k : Ky) :
    ((unif (LkIx (Fin n) H g → I → V u)).pr fun a => ¬∀ i j b, ∃ t, lkr ε (fun t => (σ t).1) (F.at k) (lkz F ε k) a (i, j, b, t) = 1) ≤ 1 / 32 := by
  have each (q : Fin n × H × F2) : ((unif (LkIx (Fin n) H g → I → V u)).pr fun a =>
      ¬∃ t, lkr ε (fun t => (σ t).1) (F.at k) (lkz F ε k) a (q.1, q.2.1, q.2.2, t) = 1) ≤ (1 / 2) ^ B := by
    rcases F2.eq_zero_or_one (F.c k (ε q.1)) with c0 | c1
    · have zero : ((unif (LkIx (Fin n) H g → I → V u)).pr fun _ => False) = 0 := by simp [Law.pr_eq]
      refine le_trans (Law.pr_mono _ fun a ha => ha ⟨σ.symm (none, ⟨0, Nat.mul_pos (Nat.two_pow_pos _) B0⟩), ?_⟩) (zero.le.trans (by positivity))
      show F.c k (ε q.1) + 1 + F.c k (ε q.1) * _ = 1
      rw [c0]; exact lk_b2 _
    · obtain ⟨b, lo⟩ := lk_bit F ok k _ c1
      have inj : Function.Injective fun t : Fin (2 ^ (2 * z + 1) * B) => ((q.1, q.2.1, q.2.2, σ.symm (some b, t)) : LkIx (Fin n) H g) :=
        fun _ _ h => congrArg Prod.snd (σ.symm.injective (congrArg (fun r => r.2.2.2) h))
      have bad : ((unif (Fin (2 ^ (2 * z + 1) * B) → I → V u)).pr fun a => ∀ t,
          ¬F.at k (ε q.1).1 (ε q.1).2.1 (a t) b ≠ F.at k (ε q.1).1 (ε q.1).2.2 (a t) b) ≤ (1 / 2) ^ B := by
        rw [pr_unif_forall (fun p : I → V u => ¬F.at k (ε q.1).1 (ε q.1).2.1 p b ≠ F.at k (ε q.1).1 (ε q.1).2.2 p b), Law.pr_not, Fintype.card_fin]
        refine Prediction.vt_pow (Law.pr_le_one _ _) ?_
        have p2 : (0 : ℝ) < ((2 ^ (2 * z + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos _
        rw [Nat.cast_mul]
        generalize ((2 ^ (2 * z + 1) : ℕ) : ℝ) = N at lo p2 ⊢
        calc (B : ℝ) = N * B * (1 / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
      rw [← so_restrict (Ω := I → V u) inj, pr_law] at bad
      refine le_trans (Law.pr_mono _ fun a ha t e => ha ⟨σ.symm (some b, t), ?_⟩) bad
      show F.c k (ε q.1) + 1 + F.c k (ε q.1) * (lkb (σ (σ.symm (some b, t))).1 _ + lkb (σ (σ.symm (some b, t))).1 _) = 1
      rw [c1, σ.apply_symm_apply]
      exact lk_b3 _ _ e
  have un := Law.pr_exists_le_card_mul_const _ each
  have cd : Fintype.card (Fin n × H × F2) = n * (Fintype.card H * 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [cd] at un
  have sm : ((n * (Fintype.card H * 2) : ℕ) : ℝ) * (1 / 2) ^ B ≤ 1 / 32 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : n * (Fintype.card H * 2) * 32 ≤ 1 * 2 ^ B := le_trans (le_of_eq (by ring)) (hb.trans (le_of_eq (one_mul _).symm))
    exact_mod_cast this
  refine le_trans (Law.pr_mono _ fun a ha => ?_) (un.trans sm)
  by_contra no
  refine ha fun i j b => ?_
  by_contra no2
  exact no ⟨(i, j, b), no2⟩
end

theorem hintInstanceStep : HintInstanceStep := ⟨20, fun Ky X T J I Ω H _ _ _ _ _ _ _ _ _ _ u w F κ K z s τ ok hz hH hF => by
  obtain ⟨m, hm, R, hR, rec⟩ := ok.rcv
  obtain ⟨n, hn, ⟨ε⟩⟩ : ∃ n ≤ 2 ^ (5 * z), Nonempty (Fin n ≃ Sw J u) := by
    refine ⟨_, ?_, ⟨(Fintype.equivFin _).symm⟩⟩
    have c : Fintype.card (V u) ≤ 2 ^ z := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact pbp ok.cu
    simp only [Fintype.card_prod]
    exact pbu _ (pbm ok.cJ (pbm (pbm c c) (pbm c c)))
  have p0 := Nat.two_pow_pos τ
  have zt := pbp hz
  obtain ⟨g, hg, ⟨σ⟩⟩ : ∃ g ≤ 2 ^ (4 * τ + 6), Nonempty (Fin g ≃ Option (Fin w) × Fin (2 ^ (2 * z + 1) * (6 * τ + 6))) := by
    refine ⟨_, ?_, ⟨(Fintype.equivFin _).symm⟩⟩
    have a : w + 1 ≤ 2 ^ (1 + τ) := pbs 1 (c := 2) (by have := ok.cw; omega)
    have b : 6 * τ + 6 ≤ 2 ^ (4 + τ) := pbs 4 (c := 16) (by have := pbl (le_refl τ); omega)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    exact pbu _ (pbm a (pbm (le_refl _) b))
  have X2 := pbu (6 * τ) (pbm hn hH)
  have X1 := pbu (10 * τ + 6) (pbm hn (pbm hH hg))
  have a4 : 4 * 2 ^ z + 6 ≤ 2 ^ (4 + τ) := pbs 4 (c := 16) (by omega)
  have a5 := pbu (12 * τ + 10) (pbm X1 a4)
  have a8 := pbu (12 * τ + 10) X1
  have a9 := pbu (12 * τ + 10) X2
  have a10 := pbu (12 * τ + 10) (pbm X1 (pbm ok.cI (pbl ok.cu)))
  have a11 := pbu (12 * τ + 10) (pbm hm ok.cT)
  have top : 16 * 2 ^ (12 * τ + 10) ≤ 2 ^ (20 * τ + 20) := pbu _ (pbs (x := 12 * τ + 10) 4 (c := 16) le_rfl)
  obtain ⟨ι⟩ : Nonempty (LkIx (Fin n) H g ↪ Fin (2 ^ (20 * τ + 20))) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have : n * (Fintype.card H * (2 * g)) = 2 * (n * (Fintype.card H * g)) := by ring
    omega)
  refine ⟨n, hn, (Ω × (LkIx (Fin n) H g → I → V u) × (Fin m → X)) × LkCn (Fin n) H g, LkD n H g I u m T, inferInstance, inferInstance, inferInstance, inferInstance,
    fun ω => (ω.1.2.1, lkS (lky F ε (fun t => (σ t).1) (κ ω.1.1) ω.1.2.1 ω.2.1) ω.2, fun i => F.txt (κ ω.1.1) (ω.1.2.2 i)), fun ω => lkz F ε (κ ω.1.1),
    lkDec F ε (fun t => (σ t).1) R, ?_, (lk_dec F ε _ hR).mono ?_, fun A hA => ?_⟩
  · have l : len (LkD n H g I u m T) = 2 * (n * (Fintype.card H * g) * (Fintype.card I * u)) + (n * (Fintype.card H * g) + m * len T) := by
      simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring
    rw [l]; omega
  · generalize 4 * 2 ^ z + 6 = Z at a5 ⊢
    have : n * (Fintype.card H * (g * Z + 3)) = n * (Fintype.card H * g) * Z + 3 * (n * Fintype.card H) := by ring
    omega
  · have real := lk_real F ε (fun t => (σ t).1) ι (hF m hm) (by
      have : n * (2 * (Fintype.card H * (g + 1))) = 2 * (n * (Fintype.card H * g)) + 2 * (n * Fintype.card H) := by ring
      omega) hA
    have bad : ((unif (Ω × (LkIx (Fin n) H g → I → V u) × (Fin m → X))).pr fun ω =>
        (¬∀ i j b, ∃ t, lkr ε (fun t => (σ t).1) (F.at (κ ω.1)) (lkz F ε (κ ω.1)) ω.2.1 (i, j, b, t) = 1) ∨
        ¬∀ p j, R ((F.c (κ ω.1), fun i => F.txt (κ ω.1) (ω.2.2 i)), p) j = F.ψ (κ ω.1) j p) ≤ 3 / 32 := by
      rw [pr_unif_prod]
      refine Law.ex_le_const _ fun o => (Law.pr_or_le _ _ _).trans ?_
      have b1 := lk_bad (H := H) F ε ok σ (by omega) (pbu _ (pbs (x := 6 * τ) 6 (c := 64) (by omega))) (κ o)
      have b2 := rec (κ o)
      have b3 := Law.pr_not (unif (Fin m → X)) fun x => ∀ p j, R ((F.c (κ o), fun i => F.txt (κ o) (x i)), p) j = F.ψ (κ o) j p
      rw [← pr_unif_fst (Ξ := Fin m → X)] at b1
      rw [← pr_unif_snd (Ξ := LkIx (Fin n) H g → I → V u)] at b3
      exact (add_le_add b1 b3.le).trans (by linarith)
    refine le_trans (lk_mix _ (fun ω : (Ω × (LkIx (Fin n) H g → I → V u) × (Fin m → X)) × LkCn (Fin n) H g =>
      A (lkOut ω.2 ω.1.2.1 (lky F ε (fun t => (σ t).1) (κ ω.1.1) ω.1.2.1 ω.2.1) fun i => F.txt (κ ω.1.1) (ω.1.2.2 i)) = lkz F ε (κ ω.1.1))
      _ (fun ω good => ?_) real) ((add_le_add le_rfl bad).trans (by norm_num))
    obtain ⟨g1, g2⟩ := not_or.1 good
    have pl := congrArg (·.pr fun y => A ((ω.2.1, y.1, fun i => F.txt (κ ω.1) (ω.2.2 i)), y.2) = lkz F ε (κ ω.1))
      (lk_plant (p := lkp ε (fun t => (σ t).1) (F.at (κ ω.1)) ω.2.1) (c := lkz F ε (κ ω.1)) (not_not.1 g1))
    refine Eq.trans (congrArg _ (funext fun q => ?_)) pl.symm
    have cz : (fun i => lkz F ε (κ ω.1) (ε.symm i)) = F.c (κ ω.1) := funext fun i => congrArg (F.c (κ ω.1)) (ε.apply_symm_apply i)
    have eφ : lkφ F ε R (lkz F ε (κ ω.1)) (fun i => F.txt (κ ω.1) (ω.2.2 i)) = F.at (κ ω.1) := funext fun j => funext fun e => funext fun p => by
      unfold lkφ; rw [cz]; exact not_not.1 g2 _ j
    exact congrArg (fun φ => A ((ω.2.1, lkS (lky F ε (fun t => (σ t).1) (κ ω.1) ω.2.1 q.1.1) q.1, fun i => F.txt (κ ω.1) (ω.2.2 i)),
      plant₂ (lkF (lkp ε (fun t => (σ t).1) φ ω.2.1) (lkr ε (fun t => (σ t).1) φ (lkz F ε (κ ω.1)) ω.2.1)
        (lkS (lky F ε (fun t => (σ t).1) (κ ω.1) ω.2.1 q.1.1) q.1) (lkz F ε (κ ω.1))) (lkz F ε (κ ω.1)) q.2) = lkz F ε (κ ω.1)) eφ⟩

end BlockCiphers.SecretSBoxes
