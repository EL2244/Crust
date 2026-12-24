import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.AnyPredicate.NoisyParities.DecryptionByMajority
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! Sorted equations give an instance of the hint problem whose hidden bits are those of S(e) + S(0), for all words
e. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke

theorem lo_a1 : ∀ x t : F2, x + t + t = x := by decide
theorem lo_a2 : ∀ p a : F2, p + a + p = a := by decide
theorem lo_a3 : ∀ y0 y1 z : F2, y0 + y1 = 0 → y0 = y0 + (y0 + y1) * z := by decide
theorem lo_a4 (q : F2) : ∀ y0 y1 x t : F2, ¬y0 + y1 = 0 → x + q + y0 = t + q + (y0 + (y0 + y1) * (x + t)) := by
  rcases F2.eq_zero_or_one q with rfl | rfl <;> decide

open KeySearch SampleTests Finset Classical Pke.Keys
variable {u n G : ℕ} {J A Ω : Type}

def loZ (e : Fin n ≃ V u × Fin u) (T : SBox u) : V n := fun i => T (e i).1 (e i).2 + T 0 (e i).2
def loT (e : Fin n ≃ V u × Fin u) (t : V u) (c : V n) : SBox u := fun x b => c (e.symm (x, b)) + t b
theorem lo_TZ (e : Fin n ≃ V u × Fin u) (T : SBox u) : loT e (T 0) (loZ e T) = T := funext fun x => funext fun b => by
  show T (e (e.symm (x, b))).1 (e (e.symm (x, b))).2 + T 0 (e (e.symm (x, b))).2 + T 0 b = T x b
  rw [e.apply_symm_apply]; exact lo_a1 _ _
theorem lo_card : Fintype.card (V u) = 2 ^ u := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem lo_key {α : Type} [Bits α] (e : Fin n ≃ V u × Fin u) {t : α → V u} {c : α → V n} (ht : IsProj t) (hc : IsProj c) :
    HasCirc (fun y => loT e (t y) (c y)) (2 ^ u * u) := by
  have all := HasCirc.pi_const (δ := fun _ : V u => V u) (f := fun y => loT e (t y) (c y)) fun x =>
    HasCirc.pi_const (δ := fun _ : Fin u => F2) (f := fun y => loT e (t y) (c y) x) fun b =>
      IsProj.op (· + ·) (f := fun y => c y (e.symm (x, b))) (g := fun y => t y b) (by fun_prop) (by fun_prop)
  rwa [lo_card, Fintype.card_fin, mul_one] at all

abbrev LoD (u n : ℕ) (J A : Type) : Type := (Fin n × J → A) × (Fin n × J → F2) × V u
def loC (Q : SBox u × A → V u) (e : Fin n ≃ V u × Fin u) (T : SBox u) (a : Fin n × J → A) (act : Fin n → J → F2) : LoD u n J A :=
  (a, fun r => T 0 (e r.1).2 + Q (T, a r) (e r.1).2 + act r.1 r.2, T 0)
def loDec (Q : SBox u × A → V u) (e : Fin n ≃ V u × Fin u) (y : LoD u n J A × V n) : Fin n → J → F2 :=
  fun i j => y.1.2.1 (i, j) + (y.1.2.2 (e i).2 + Q (loT e y.1.2.2 y.2, y.1.1 (i, j)) (e i).2)
theorem lo_ok (Q : SBox u × A → V u) (e : Fin n ≃ V u × Fin u) (T : SBox u) (a : Fin n × J → A) (act : Fin n → J → F2) :
    loDec Q e (loC Q e T a act, loZ e T) = act := funext fun i => funext fun j => by
  show T 0 (e i).2 + Q (T, a (i, j)) (e i).2 + act i j + (T 0 (e i).2 + Q (loT e (T 0) (loZ e T), a (i, j)) (e i).2) = act i j
  rw [lo_TZ]; exact lo_a2 _ _
theorem lo_dec [Fintype J] [Bits A] {Q : SBox u × A → V u} (e : Fin n ≃ V u × Fin u) {m : ℕ} (hQ : HasCirc Q m) :
    HasCirc (loDec (J := J) Q e) (n * (Fintype.card J * (m + 2 ^ u * u + 2))) := by
  have c1 := lo_key e (α := LoD u n J A × V n) (t := fun y => y.1.2.2) (c := fun y => y.2) (by fun_prop) (by fun_prop)
  have bit (i : Fin n) (j : J) : HasCirc (β := F2) (fun y => loDec (J := J) Q e y i j) (m + 2 ^ u * u + 2) := by
    have p1 : IsProj fun y : LoD u n J A × V n => y.1.2.1 (i, j) := by fun_prop
    have p2 : IsProj fun y : LoD u n J A × V n => y.1.2.2 (e i).2 := by fun_prop
    have p3 : IsProj fun y : LoD u n J A × V n => y.1.1 (i, j) := by fun_prop
    have q := (IsProj.apply (δ := fun _ : Fin u => F2) (e i).2).comp_circ (hQ.comp (c1.prodMk (p3.hasCirc (s := 0))))
    exact (HasCirc.op (· + ·) (p1.hasCirc (s := 0)) (HasCirc.op (· + ·) (p2.hasCirc (s := 0)) q)).mono (by omega)
  have c2 := HasCirc.pi_const (δ := fun _ : Fin n => J → F2) (f := loDec (J := J) Q e) fun i =>
    HasCirc.pi_const (δ := fun _ : J => F2) fun j => bit i j
  rwa [Fintype.card_fin] at c2

abbrev LoView (u G : ℕ) (A : Type) : Type := (V u × Fin G → A) × (V u × Fin G → V u)
def loPos (e : Fin n ≃ V u × Fin u) (ι : Fin n × J ↪ Fin G) (Y : Fin n → F2 → J → F2) (r : Fin n × J) : V u × Fin G :=
  (if Y r.1 0 r.2 + Y r.1 1 r.2 = 0 then 0 else (e r.1).1, ι r)
def loOut (e : Fin n ≃ V u × Fin u) (Y : Fin n → F2 → J → F2) (S : Fin n × J → V u × Fin G) (t : V u) (o : LoView u G A) :
    LoD u n J A × (Fin n → F2 → J → F2) := ((fun r => o.1 (S r), fun r => o.2 (S r) (e r.1).2 + Y r.1 0 r.2, t), Y)
theorem lo_sim [Fintype J] [Bits A] (e : Fin n ≃ V u × Fin u) (Y : Fin n → F2 → J → F2) (S : Fin n × J → V u × Fin G) (t : V u) :
    HasCirc (loOut (A := A) e Y S t) (n * Fintype.card J) := by
  have py (r : Fin n × J) : IsProj fun o : LoView u G A => o.2 (S r) (e r.1).2 := by fun_prop
  have pa : IsProj fun (o : LoView u G A) (r : Fin n × J) => o.1 (S r) := by fun_prop
  have cS := HasCirc.pi_const (δ := fun _ : Fin n × J => F2) (f := fun (o : LoView u G A) r => o.2 (S r) (e r.1).2 + Y r.1 0 r.2) fun r =>
    IsProj.op (fun y _ => y + Y r.1 0 r.2) (py r) (py r)
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at cS
  exact ((((pa.hasCirc (s := 0)).prodMk (cS.prodMk ((IsProj.const t).hasCirc (s := 0)))).prodMk
    ((IsProj.const Y).hasCirc (s := 0))).mono (by omega)).congr fun o => rfl
theorem lo_lab (e : Fin n ≃ V u × Fin u) (ι : Fin n × J ↪ Fin G) (Y : Fin n → F2 → J → F2) (T : SBox u) (r : Fin n × J) (q : F2) :
    T (loPos e ι Y r).1 (e r.1).2 + q + Y r.1 0 r.2 = T 0 (e r.1).2 + q + Y r.1 (loZ e T r.1) r.2 := by
  have w : Y r.1 (loZ e T r.1) r.2 = Y r.1 0 r.2 + (Y r.1 0 r.2 + Y r.1 1 r.2) * (T (e r.1).1 (e r.1).2 + T 0 (e r.1).2) :=
    AnyPredicate.lk_q1 (fun c => Y r.1 c r.2) _
  rw [w]
  show T (if Y r.1 0 r.2 + Y r.1 1 r.2 = 0 then 0 else (e r.1).1) (e r.1).2 + q + _ = _
  by_cases z : Y r.1 0 r.2 + Y r.1 1 r.2 = 0
  · rw [ite_eq_left z, ← lo_a3 _ _ _ z]
  · rw [ite_eq_right z]
    exact lo_a4 _ _ _ _ _ z

theorem lo_real [Fintype J] [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] {κ : Ω → SBox u} {Q : SBox u × A → V u}
    (e : Fin n ≃ V u × Fin u) (ι : Fin n × J ↪ Fin G) {s S : ℕ} (H : KeyIsHidden κ Q G S) (hS : 2 ^ u * (2 ^ u * u + (s + n * Fintype.card J)) ≤ S)
    {B : LoD u n J A × (Fin n → F2 → J → F2) → V n} (hB : HasCirc B s) (Y : Fin n → F2 → J → F2) :
    ((unif (Ω × (Fin n × J → A))).pr fun w => B (loC Q e (κ w.1) w.2 fun i => Y i (loZ e (κ w.1) i), Y) = loZ e (κ w.1)) ≤ 3 / 4 := by
  have circ := HasCirc.pi_const (δ := fun _ : V u => SBox u)
    (f := fun (o : LoView u G A) (t : V u) => loT e t (B (loOut e Y (loPos e ι Y) t o))) fun t =>
      (lo_key e (α := V n) (t := fun _ => t) (c := fun c => c) (IsProj.const _) IsProj.id).comp (hB.comp (lo_sim e Y (loPos e ι Y) t))
  rw [lo_card] at circ
  have w := H (V u) _ lo_card.le (circ.mono hS)
  have inj : Function.Injective (loPos e ι Y) := fun r r' h => ι.injective (congrArg Prod.snd h)
  have l := so_pair (law_id (Ω := Ω)) (so_restrict (Ω := A) inj)
  rw [← l, pr_law]
  refine le_trans (Law.pr_mono _ fun ω h => ⟨κ ω.1 0, ?_⟩) w
  refine Eq.trans (congrArg (loT e (κ ω.1 0)) ?_) (lo_TZ e (κ ω.1))
  have y := funext fun r => lo_lab e ι Y (κ ω.1) r (Q (κ ω.1, ω.2 (loPos e ι Y r)) (e r.1).2)
  exact (congrArg (fun T => B ((fun r => ω.2 (loPos e ι Y r), T, κ ω.1 0), Y)) y).trans h

theorem hintInstanceStep : HintInstanceStep := ⟨8, fun u Ω A J _ _ _ _ _ _ κ Q G s τ hu hA hQ hJ hG H => by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ u * u) ≃ V u × Fin u) := ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, lo_card, Fintype.card_fin, Fintype.card_fin])⟩
  obtain ⟨ι⟩ : Nonempty (Fin (2 ^ u * u) × J ↪ Fin G) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega)
  have n1 := pbm (pbp hu) (pbl hu)
  have dec := lo_dec (J := J) e hQ
  have real := fun (hS : _) (B : _) (hB : HasCirc B s) => lo_real e ι H hS hB
  generalize 2 ^ u * u = n at *
  have n2 := pbm n1 hJ
  have p0 := Nat.two_pow_pos (τ + τ)
  have a0 := pbp (show τ ≤ τ + τ by omega)
  have a1 : 2 ^ τ + n + 2 ≤ 2 ^ (2 + (τ + τ)) := pbs 2 (c := 4) (by omega)
  have a2 := pbu (8 * τ + 8) (pbm n1 (pbm hJ a1))
  have b1 := pbu (4 * τ) (pbm n2 hA)
  have b2 := pbu (4 * τ) n2
  have b3 := pbu (4 * τ) (pbl hu)
  have b4 := pbu (4 * τ) (pbm (pbp hu) n1)
  have b5 := pbu (4 * τ) (pbm (pbp hu) n2)
  have b6 := Nat.mul_le_mul_left s (pbu (8 * τ + 8) (pbp hu))
  have top : 4 * 2 ^ (4 * τ) ≤ 2 ^ (8 * τ + 8) := pbu _ (pbs (x := 4 * τ) 2 (c := 4) le_rfl)
  refine ⟨(Ω × (Fin n × J → A)) × (Fin n → J → F2), LoD u n J A, inferInstance, inferInstance, inferInstance, inferInstance,
    fun ω => loC Q e (κ ω.1.1) ω.1.2 ω.2, fun ω => loZ e (κ ω.1.1), loDec Q e, ?_, dec.mono a2, fun B hB => ?_⟩
  · have l : len (LoD u n J A) = n * Fintype.card J * len A + (n * Fintype.card J + u) := by
      simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, mul_one]
    rw [l]; omega
  · have real := real (by rw [mul_add, mul_add, add_mul, one_mul, mul_comm _ s]; omega) B hB
    have zero : ((unif (Ω × (Fin n × J → A))).pr fun _ => False) = 0 := by
      have := Law.pr_not (unif (Ω × (Fin n × J → A))) fun _ => False
      simp [Law.pr_eq]
    refine le_trans (NoisyParity.lc_mix _ (fun ω : (Ω × (Fin n × J → A)) × (Fin n → F2 → J → F2) =>
      B (loC Q e (κ ω.1.1) ω.1.2 fun i => ω.2 i (loZ e (κ ω.1.1) i), ω.2) = loZ e (κ ω.1.1))
      (fun _ => False) (fun w _ => ?_) real) (by rw [zero, add_zero])
    have pl : (law fun p : (Fin n → J → F2) × (Fin n → F2 → J → F2) => plant₂ p.1 (loZ e (κ w.1)) p.2) = unif _ :=
      (law_equiv (Equiv.prodComm _ _) _).trans (law_plant₂ (loZ e (κ w.1)))
    rw [← pl, pr_law]
    refine congrArg _ (funext fun q => ?_)
    have act : (fun i => plant₂ q.1 (loZ e (κ w.1)) q.2 i (loZ e (κ w.1) i)) = q.1 := funext fun i => ite_eq_left rfl
    show (B (loC Q e (κ w.1) w.2 q.1, plant₂ (loDec Q e (loC Q e (κ w.1) w.2 q.1, loZ e (κ w.1))) (loZ e (κ w.1)) q.2) = loZ e (κ w.1)) =
      (B (loC Q e (κ w.1) w.2 fun i => plant₂ q.1 (loZ e (κ w.1)) q.2 i (loZ e (κ w.1) i), plant₂ q.1 (loZ e (κ w.1)) q.2) = loZ e (κ w.1))
    rw [act, lo_ok]⟩

end BlockCiphers.LargeSBoxes
