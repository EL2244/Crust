import BlockCiphers.LargeSBoxes.Equations.CircuitSizes
import BlockCiphers.LargeSBoxes.Equations.RunBackwards
import BlockCiphers.SecretSBoxes.KeyFromCodebook.Notions

/-! A circuit computes an equivalent key of the AES-like cipher from the whole codebook. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (SBox inverseTable tu_inv mc_inv)
open KeySearch (pbm pbu pbl pbp pbs)
variable {n u : ℕ}

theorem ak_f1 : ∀ {n : ℕ} (a r : Fin n), a - r + r = a
  | 0, a, _ => a.elim0
  | _ + 1, a, r => by grind
theorem ak_f2 : ∀ {n : ℕ} (a r : Fin n), a + r - r = a
  | 0, a, _ => a.elim0
  | _ + 1, a, r => by grind
theorem ak_f3 : ∀ {n : ℕ} (a r r' : Fin n), a + r = a + r' → r = r'
  | 0, a, _, _ => a.elim0
  | _ + 1, a, r, r' => by grind
theorem ak_inj {S : SBox u} (h : Function.Injective S) : Function.Injective (inverseTable S) := fun a b e => by
  obtain ⟨x, rfl⟩ := Finite.injective_iff_surjective.1 h a
  obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.1 h b
  rw [tu_inv h, tu_inv h] at e
  rw [e]
theorem ak_mb {M : LinearLayer n u} (hM : IsInvertible M) {S : Fin n → SBox u} (hS : ∀ i, Function.Injective (S i)) {x y : Rw n u}
    (e : mx M (bx S x) = mx M (bx S y)) : x = y := funext fun i => hS i (congrFun (hM _ _ e) i)

abbrev AkT (n u : ℕ) : Type := Fin n → Fin n → SBox u
abbrev AkQ (n u : ℕ) : Type := Fin n × Rw n u × Rw n u
abbrev AkE (n u : ℕ) : Type := Bk n n u → Bk n n u
def akD {A : Type} (x : Fin n → Fin n → A) (c : Fin n) : Fin n → A := fun r => x (c + r) r
def akSet (c : Fin n) (v : Rw n u) : Bk n n u := fun a r => if a = c + r then v r else 0
def akCol (c : Fin n) (v : Rw n u) : Bk n n u := fun a => if a = c then v else 0
def akR0 (E : AkE n u) (c : Fin n) (q : AkQ n u) : F2 := if E (akSet c q.2.1) (c - q.1) = E (akSet c q.2.2) (c - q.1) then 0 else 1
def akR2 (D : AkE n u) (c : Fin n) (q : AkQ n u) : F2 := if akD (D (akCol c q.2.1)) (c + q.1) = akD (D (akCol c q.2.2)) (c + q.1) then 0 else 1
def akMid (M : Fin 2 → Fin n → LinearLayer n u) (S : KK 3 n n u) (x : Bk n n u) : Bk n n u := fun c => mx (M 0 c) (bx (akD (S 0) c) (akD x c))
def akE (M : Fin 2 → Fin n → LinearLayer n u) (S : KK 3 n n u) (x : Bk n n u) : Bk n n u :=
  fun c => bx (S 2 c) (mx (M 1 c) (bx (akD (S 1) c) (akD (akMid M S x) c)))
theorem ak_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : (if p then (0 : F2) else 1) = if q then 0 else 1 := by
  by_cases a : p
  · rw [ite_eq_left a, ite_eq_left (h.1 a)]
  · rw [ite_eq_right a, ite_eq_right fun b => a (h.2 b)]

section
variable {M : Fin 2 → Fin n → LinearLayer n u} {M' : Fin n → LinearLayer n u} {S : KK 3 n n u}
theorem ak_back (h1 : ∀ c x, mx (M' c) (mx (M 1 c) x) = x) (hS : KP S) (x : Bk n n u) (a i : Fin n) :
    mx (M' (a - i)) (bx (fun j => inverseTable (S 2 (a - i) j)) (akE M S x (a - i))) i = S 1 a i (akMid M S x a i) := by
  have e : bx (fun j => inverseTable (S 2 (a - i) j)) (akE M S x (a - i)) = mx (M 1 (a - i)) (bx (akD (S 1) (a - i)) (akD (akMid M S x) (a - i))) :=
    funext fun j => tu_inv (hS 2 _ j) _
  rw [e, h1]
  show S 1 (a - i + i) i (akMid M S x (a - i + i) i) = _
  rw [ak_f1]
theorem ak_out (hM : ∀ r c, IsInvertible (M r c)) (hS : KP S) (x y : Bk n n u) (c : Fin n) :
    akE M S x c = akE M S y c ↔ akD (akMid M S x) c = akD (akMid M S y) c :=
  ⟨fun e => ak_mb (hM 1 c) (fun i => hS 1 _ i) (funext fun j => hS 2 c j (congrFun e j)), fun e => by unfold akE; rw [e]⟩
theorem ak_in (hM : ∀ r c, IsInvertible (M r c)) (hS : KP S) (x y : Bk n n u) (c : Fin n) : akMid M S x c = akMid M S y c ↔ akD x c = akD y c :=
  ⟨fun e => ak_mb (hM 0 c) (fun i => hS 0 _ i) e, fun e => by unfold akMid; rw [e]⟩
theorem ak_ext {x y : Bk n n u} (h : ∀ c, akD x c = akD y c) : x = y := funext fun a => funext fun r => by
  have e : x (a - r + r) r = y (a - r + r) r := congrFun (h (a - r)) r
  rwa [ak_f1] at e
theorem ak_mid (hM : ∀ r c, IsInvertible (M r c)) (hS : KP S) : Function.Injective (akMid M S) := fun x y e =>
  ak_ext fun c => (ak_in hM hS x y c).1 (congrFun e c)
theorem ak_E (hM : ∀ r c, IsInvertible (M r c)) (hS : KP S) : Function.Injective (akE M S) := fun x y e =>
  ak_mid hM hS (ak_ext fun c => (ak_out hM hS x y c).1 (congrFun e c))

theorem ak_r0 (hM : ∀ r c, IsInvertible (M r c)) (hS : KP S) (c : Fin n) : akR0 (akE M S) c = rel (M 0 c) (akD (S 0) c) := funext fun ⟨l, v, v'⟩ => by
  refine ak_iff ((ak_out hM hS _ _ _).trans ?_)
  have d (v : Rw n u) : akMid M S (akSet c v) (c - l + l) l = mx (M 0 c) (bx (akD (S 0) c) v) l := by
    have e : akD (akSet c v) c = v := funext fun r => ite_eq_left rfl
    rw [ak_f1]; unfold akMid; rw [e]
  refine ⟨fun e => (d v).symm.trans ((congrFun e l).trans (d v')), fun e => funext fun i => ?_⟩
  by_cases h : i = l
  · rw [h]; exact (d v).trans (e.trans (d v').symm)
  · refine congrFun ((ak_in hM hS _ _ (c - l + i)).2 (funext fun r => ?_)) i
    have ne : ¬c - l + i + r = c + r := fun z => by
      have z2 := congrArg (· - r) z
      simp only [ak_f2] at z2
      exact h (ak_f3 _ _ _ (z2.trans (ak_f1 c l).symm))
    exact (ite_eq_right ne).trans (ite_eq_right ne).symm

theorem ak_r2 (hM : ∀ r c, IsInvertible (M r c)) (h1 : ∀ c x, mx (M' c) (mx (M 1 c) x) = x) (hS : KP S) {D : AkE n u} (hD : ∀ y, akE M S (D y) = y) (c : Fin n) :
    akR2 D c = rel (M' c) fun j => inverseTable (S 2 c j) := funext fun ⟨l, v, v'⟩ => by
  refine ak_iff ((ak_in hM hS _ _ _).symm.trans ?_)
  have b (v : Rw n u) (i : Fin n) := ak_back h1 hS (D (akCol c v)) (c + l) i
  have d (v : Rw n u) : S 1 (c + l) l (akMid M S (D (akCol c v)) (c + l) l) = mx (M' c) (bx (fun j => inverseTable (S 2 c j)) v) l := by
    have e : akCol c v c = v := ite_eq_left rfl
    rw [← b, hD, ak_f2, e]
  refine ⟨fun e => (d v).symm.trans ((congrArg (S 1 (c + l) l) (congrFun e l)).trans (d v')), fun e => funext fun i => hS 1 (c + l) i ?_⟩
  by_cases h : i = l
  · rw [h]; exact (d v).trans (e.trans (d v').symm)
  · have ne : ¬c + l - i = c := fun z => by
      have z2 := ak_f1 (c + l) i
      rw [z] at z2
      exact h (ak_f3 _ _ _ z2)
    have e (v : Rw n u) : akCol c v (c + l - i) = 0 := ite_eq_right ne
    exact (b v i).symm.trans (Eq.trans (by rw [hD, hD, e, e]) (b v' i))
end

abbrev AkG (n u : ℕ) : Type := AkE n u × AkT n u × AkT n u
section
variable (M : Fin 2 → Fin n → LinearLayer n u) (M' : Fin n → LinearLayer n u) (pk : (Bk n n u → F2) × (Bk n n u → V u) → V u)
def akTs (g : AkG n u) (a i : Fin n) (v : V u) (x : Bk n n u) : F2 := if mx (M 0 a) (bx (g.2.1 a) (akD x a)) i = v then 1 else 0
def akVl (g : AkG n u) (a i : Fin n) (x : Bk n n u) : V u := mx (M' (a - i)) (bx (g.2.2 (a - i)) (g.1 x (a - i))) i
def akT1 (g : AkG n u) : AkT n u := fun a i v => pk (akTs M g a i v, akVl M' g a i)
def akTop (g : AkG n u) : KK 3 n n u := fun r =>
  if r = 0 then (fun a i => g.2.1 (a - i) i) else if r = 1 then akT1 M M' pk g else fun c j => inverseTable (g.2.2 c j)

theorem ak_top (hM : ∀ r c, IsInvertible (M r c)) (h1 : ∀ c x, mx (M' c) (mx (M 1 c) x) = x) (h2 : ∀ c x, mx (M 1 c) (mx (M' c) x) = x)
    (ok : ∀ t o, (∃ i, t i = 1) → ∃ i, t i = 1 ∧ pk (t, o) = o i) {S : KK 3 n n u} (hS : KP S) {P U β β' : AkT n u}
    (hP : ∀ c i, Function.Injective (P c i)) (hU : ∀ c i, Function.Injective (U c i)) (hβ : ∀ c i, Function.Injective (β c i))
    (hβ' : ∀ c i, Function.Injective (β' c i)) (eP : ∀ c x l, mx (M 0 c) (bx (P c) x) l = β c l (mx (M 0 c) (bx (akD (S 0) c) x) l))
    (eU : ∀ c x l, mx (M' c) (bx (U c) x) l = β' c l (mx (M' c) (bx (fun j => inverseTable (S 2 c j)) x) l)) :
    KP (akTop M M' pk (akE M S, P, U)) ∧ akE M (akTop M M' pk (akE M S, P, U)) = akE M S := by
  have vl (a i : Fin n) (x : Bk n n u) : akVl M' (akE M S, P, U) a i x = β' (a - i) i (S 1 a i (akMid M S x a i)) :=
    (eU _ _ _).trans (congrArg _ (ak_back h1 hS x a i))
  have t1 (a i : Fin n) (v : V u) : akT1 M M' pk (akE M S, P, U) a i (β a i v) = β' (a - i) i (S 1 a i v) := by
    obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 (ak_mid hM hS) fun _ _ => v
    obtain ⟨y, hy, e⟩ := ok (akTs M (akE M S, P, U) a i (β a i v)) (akVl M' (akE M S, P, U) a i)
      ⟨x, ite_eq_left ((eP _ _ _).trans (congrArg _ (congrFun (congrFun hx a) i)))⟩
    have z : akMid M S y a i = v := by
      by_contra ne
      rw [show akTs M (akE M S, P, U) a i (β a i v) y = 0 from ite_eq_right fun f => ne (hβ a i ((eP _ _ _).symm.trans f))] at hy
      exact absurd hy (by decide)
    exact e.trans (by rw [vl, z])
  have e0 : akTop M M' pk (akE M S, P, U) 0 = fun a i => P (a - i) i := ite_eq_left rfl
  have e1 : akTop M M' pk (akE M S, P, U) 1 = akT1 M M' pk (akE M S, P, U) := (ite_eq_right (by decide)).trans (ite_eq_left rfl)
  have e2 : akTop M M' pk (akE M S, P, U) 2 = fun c j => inverseTable (U c j) := (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
  generalize akTop M M' pk (akE M S, P, U) = T at e0 e1 e2
  rw [← e1] at t1
  refine ⟨fun r a i => ?_, funext fun x => funext fun c => ?_⟩
  · rcases (by decide : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2) r with rfl | rfl | rfl
    · rw [e0]; exact hP _ _
    · intro v v' e
      obtain ⟨x, rfl⟩ := Finite.injective_iff_surjective.1 (hβ a i) v
      obtain ⟨y, rfl⟩ := Finite.injective_iff_surjective.1 (hβ a i) v'
      rw [t1, t1] at e
      rw [hS 1 a i (hβ' _ _ e)]
    · rw [e2]; exact ak_inj (hU _ _)
  · have md (a i : Fin n) : akMid M T x a i = β a i (akMid M S x a i) := by
      have d : akD (T 0) a = P a := funext fun r => by
        rw [e0]
        show P (a + r - r) r = _
        rw [ak_f2]
      unfold akMid
      rw [d]
      exact eP _ _ _
    have s : bx (akD (T 1) c) (akD (akMid M T x) c) = mx (M' c) (bx (U c) (akE M S x c)) := funext fun i => by
      have w := vl (c + i) i x
      unfold akVl at w
      show T 1 (c + i) i (akMid M T x (c + i) i) = _
      rw [md, t1, ← w, ak_f2]
    show bx (T 2 c) (mx (M 1 c) (bx (akD (T 1) c) (akD (akMid M T x) c))) = _
    rw [s, h2, e2]
    exact funext fun j => tu_inv (hU c j) _
end

theorem ak_pi {α ι β : Type} [Bits α] [Fintype ι] [Bits β] {f : α → ι → β} {a b : ℕ} (hc : Fintype.card ι ≤ 2 ^ a)
    (h : ∀ i, HasCirc (fun x => f x i) (2 ^ b)) : HasCirc f (2 ^ (a + b)) :=
  (HasCirc.pi_const (δ := fun _ : ι => β) h).mono (pbm hc le_rfl)
theorem ak_ne {α β : Type} [Bits α] [Bits β] [Faithful β] [DecidableEq β] {f g : α → β} {s t : ℕ} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if f x = g x then (0 : F2) else 1) (s + t + 2 * len β + 1) :=
  (HasCirc.op (· + ·) (hf.eqTest hg) ((IsProj.const (1 : F2)).hasCirc (s := 0))).congr fun x => by
    by_cases h : f x = g x
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem ak_topc (li : LinearLayerStep) (M : Fin 2 → Fin n → LinearLayer n u) (M' : Fin n → LinearLayer n u) {pk : (Bk n n u → F2) × (Bk n n u → V u) → V u} {y : ℕ}
    (cp : HasCirc pk (2 ^ (2 * y + 3))) (hn : Fintype.card (Fin n) ≤ 2 ^ y) (hB : Fintype.card (Bk n n u) ≤ 2 ^ y) (hV : Fintype.card (V u) ≤ 2 ^ y)
    (hu : len (V u) ≤ 2 ^ y) (hx : 2 * (n * u) ^ 2 ≤ 2 ^ y) (hi : HasCirc (inverseTable (u := u)) (2 ^ y)) :
    HasCirc (akTop M M' pk) (2 ^ (2 + (7 * y + 5))) := by
  have ap (i : Fin n) := IsProj.apply (δ := fun _ : Fin n => V u) i
  have ts (a i : Fin n) (v : V u) : HasCirc (fun g : AkG n u => akTs M g a i v) (2 ^ (y + (2 + y))) := ak_pi hB fun x => by
    have p : IsProj fun (g : AkG n u) (r : Fin n) => g.2.1 a r (akD x a r) := by fun_prop
    exact (((ap i).comp_circ (((li.circ (M 0 a)).mono hx).comp_proj p)).eqTest ((IsProj.const v).hasCirc (s := 0))).mono
      (pbs 2 (c := 4) (by omega))
  have vl (a i : Fin n) : HasCirc (fun g : AkG n u => akVl M' g a i) (2 ^ (y + (1 + (y + (y + (2 + y)))))) := ak_pi hB fun x => by
    have lk : HasCirc (fun g : AkG n u => bx (g.2.2 (a - i)) (g.1 x (a - i))) (2 ^ (y + (y + (2 + y)))) := ak_pi hn fun j => by
      have p1 : IsProj fun g : AkG n u => g.2.2 (a - i) j := by fun_prop
      have p2 : IsProj fun g : AkG n u => g.1 x (a - i) j := by fun_prop
      refine (HasCirc.lookup (p1.hasCirc (s := 0)) (p2.hasCirc (s := 0))).mono ?_
      rw [zero_add, zero_add]
      exact pbm hV (pbs 2 (c := 4) (by omega))
    have := pbu (y + (y + (2 + y))) hx
    exact ((ap i).comp_circ ((li.circ (M' (a - i))).comp lk)).mono (pbs 1 (c := 2) (by omega))
  have t1 : HasCirc (akT1 M M' pk) (2 ^ (y + (y + (y + (2 + (4 * y + 3)))))) := ak_pi hn fun a => ak_pi hn fun i => ak_pi hV fun v =>
    ((cp.mono (pbu (4 * y + 3) le_rfl)).comp (((ts a i v).mono (pbu (4 * y + 3) le_rfl)).prodMk ((vl a i).mono (pbu (4 * y + 3) le_rfl)))).mono
      (pbs 2 (c := 4) (by omega))
  have t2 : HasCirc (fun (g : AkG n u) (c j : Fin n) => inverseTable (g.2.2 c j)) (2 ^ (y + (y + y))) := ak_pi hn fun c => ak_pi hn fun j =>
    hi.comp_proj (by fun_prop)
  have t0 : IsProj fun (g : AkG n u) (a i : Fin n) => g.2.1 (a - i) i := by fun_prop
  refine ak_pi (by rw [Fintype.card_fin]; decide) fun r => ?_
  by_cases r0 : r = 0
  · exact t0.hasCirc.congr fun g => ite_eq_left r0
  · by_cases r1 : r = 1
    · exact (t1.mono (pbp (by omega))).congr fun g => (ite_eq_right r0).trans (ite_eq_left r1)
    · exact (t2.mono (pbp (by omega))).congr fun g => (ite_eq_right r0).trans (ite_eq_right r1)

theorem aesLikeKeyStep (li : LinearLayerStep) (pk : SelectionStep) (co : OneLayerStep) : AesLikeKeyStep := by
  obtain ⟨c, co⟩ := co
  refine ⟨7 * (c + 6) + 9, fun n u M n2 u0 hM => ?_⟩
  have iv (r a) : IsInvertible (M r a) := (hM r a).1.1
  choose M' h1 h2 h3 using fun a => li.inv (iv 1 a)
  choose B0 c0 k0 using fun a => co n u (M 0 a) n2 u0 (hM 0 a).1
  choose B2 c2 k2 using fun a => co n u (M' a) n2 u0 (h3 a (hM 1 a))
  obtain ⟨p1, cp1, ok1⟩ := pk (Bk n n u) (V u)
  obtain ⟨p2, cp2, ok2⟩ := pk (Bk n n u) (Bk n n u)
  have lV : len (V u) = u := by simp
  have cV : Fintype.card (V u) = 2 ^ u := by simp
  have lR : len (Rw n u) = n * u := by rw [len_fun, lV, Fintype.card_fin]
  have cR : Fintype.card (Rw n u) = 2 ^ (n * u) := by rw [Fintype.card_fun, cV, Fintype.card_fin, ← pow_mul, mul_comm]
  have lB : len (Bk n n u) = n * n * u := by rw [len_fun, lR, Fintype.card_fin, mul_assoc]
  have cB : Fintype.card (Bk n n u) = 2 ^ (n * n * u) := by
    rw [Fintype.card_fun, cR, Fintype.card_fin, ← pow_mul]; exact congrArg (2 ^ ·) (by ring)
  have t1 : n * u ≤ n * n * u := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have t2 : u ≤ n * u := Nat.le_mul_of_pos_left _ (by omega)
  have t3 : n ≤ n * u := Nat.le_mul_of_pos_right _ u0
  have t4 := Nat.mul_le_mul_left c t1
  have t5 : (7 * (c + 6) + 9) * (n * n * u) = 7 * (c * (n * n * u) + 6 * (n * n * u)) + 9 * (n * n * u) := by ring
  rw [t5]
  obtain ⟨y, hy⟩ : ∃ y, y = c * (n * n * u) + 6 * (n * n * u) := ⟨_, rfl⟩
  rw [← hy]
  generalize c * (n * n * u) = e1 at t4 hy
  generalize c * (n * u) = e2 at t4 c0 c2
  generalize n * n * u = τ at *
  have hn : Fintype.card (Fin n) ≤ 2 ^ y := by rw [Fintype.card_fin]; exact pbl (by omega)
  have hB : Fintype.card (Bk n n u) ≤ 2 ^ y := cB ▸ pbp (by omega)
  have hQ : Fintype.card (AkQ n u) ≤ 2 ^ y := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, cR]
    exact pbu _ (pbm (pbl t3) (pbm le_rfl le_rfl))
  have hx : 2 * (n * u) ^ 2 ≤ 2 ^ y := by
    rw [pow_two]
    exact pbu _ (pbm (show 2 ≤ 2 ^ 1 by decide) (pbm (pbl t1) (pbl t1)))
  have hi : HasCirc (inverseTable (u := u)) (2 ^ y) := (mc_inv u).mono (by
    have a0 := pbl (le_refl u)
    have a1 : u + 2 * u ≤ 2 ^ (2 + u) := pbs 2 (c := 4) (by omega)
    have a2 := pbm (le_refl (2 ^ u)) a1
    have a3 := pbu (u + (2 + u)) a0
    exact pbu _ (pbm le_rfl (pbm le_rfl (pbs 1 (c := 2) (x := u + (2 + u)) (by omega)))))
  have hτ : τ ≤ 2 ^ y := pbl (by omega)
  have p0 := Nat.two_pow_pos y
  have top := ak_topc li M M' (y := y) (cp1.mono (pbu _ (pbm hB (pbs 3 (c := 8) (x := y) (by omega))))) hn hB (cV ▸ pbp (by omega)) (by omega) hx hi
  let D : AkE n u → AkE n u := fun E z => p2 (fun x => if E x = z then 1 else 0, fun x => x)
  have cD (z : Bk n n u) : HasCirc (fun E => D E z) (2 ^ (1 + (y + (3 + y)))) := by
    have ts : HasCirc (fun (E : AkE n u) (x : Bk n n u) => if E x = z then (1 : F2) else 0) (2 ^ (y + (3 + y))) := ak_pi hB fun x =>
      (((IsProj.apply (δ := fun _ : Bk n n u => Bk n n u) x).hasCirc (s := 0)).eqTest ((IsProj.const z).hasCirc (s := 0))).mono
        (pbs 3 (c := 8) (by omega))
    exact ((cp2.mono (pbm hB (pbs 3 (c := 8) (x := y) (by omega)))).comp
      (ts.prodMk ((IsProj.const (fun x => x : AkE n u)).hasCirc (s := 0)))).mono (pbs 1 (c := 2) (by omega))
  have cP : HasCirc (fun (E : AkE n u) a => B0 a (akR0 E a)) (2 ^ (y + (1 + (y + (2 + y))))) := ak_pi hn fun a => by
    have r : HasCirc (fun E : AkE n u => akR0 E a) (2 ^ (y + (2 + y))) := ak_pi hQ fun q => by
      have pj (v : Rw n u) : IsProj fun E : AkE n u => E (akSet a v) (a - q.1) := by fun_prop
      exact (ak_ne ((pj q.2.1).hasCirc (s := 0)) ((pj q.2.2).hasCirc (s := 0))).mono (pbs 2 (c := 4) (by omega))
    exact (((c0 a).mono (pbu (y + (2 + y)) le_rfl)).comp r).mono (pbs 1 (c := 2) (by omega))
  have cU : HasCirc (fun (E : AkE n u) a => B2 a (akR2 (D E) a)) (2 ^ (y + (1 + (y + (3 + (1 + (y + (3 + y)))))))) := ak_pi hn fun a => by
    have r : HasCirc (fun E : AkE n u => akR2 (D E) a) (2 ^ (y + (3 + (1 + (y + (3 + y)))))) := ak_pi hQ fun q => by
      have pj : IsProj fun (x : Bk n n u) (r : Fin n) => x (a + q.1 + r) r := by fun_prop
      have a1 := pbu (1 + (y + (3 + y))) hτ
      have a2 := Nat.two_pow_pos (1 + (y + (3 + y)))
      refine (ak_ne (pj.comp_circ (cD (akCol a q.2.1))) (pj.comp_circ (cD (akCol a q.2.2)))).mono (pbs 3 (c := 8) ?_)
      have lR' : len (Fin n → V u) = n * u := lR
      generalize 2 ^ (1 + (y + (3 + y))) = Y at a1 a2 ⊢
      omega
    exact (((c2 a).mono (pbu (y + (3 + (1 + (y + (3 + y))))) le_rfl)).comp r).mono (pbs 1 (c := 2) (by omega))
  refine ⟨_, (((cP.mono (pbu (2 + (7 * y + 5)) le_rfl)).prodMk (cU.mono (pbu (2 + (7 * y + 5)) le_rfl))).share top).mono
    (pbu _ (pbs 2 (c := 4) (x := 2 + (7 * y + 5)) (by omega))), fun S hS => ?_⟩
  have hD (z : Bk n n u) : akE M S (D (akE M S) z) = z := by
    obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 (ak_E iv hS) z
    obtain ⟨x', h, e⟩ := ok2 (fun x => if akE M S x = z then 1 else 0) (fun x => x) ⟨x, ite_eq_left hx⟩
    refine (congrArg (akE M S) e).trans ?_
    by_contra ne
    exact absurd ((ite_eq_right ne).symm.trans h) (by decide)
  have q0 (a : Fin n) := k0 a (akD (S 0) a) fun i => hS 0 _ i
  have q2 (a : Fin n) := k2 a (fun j => inverseTable (S 2 a j)) fun i => ak_inj (hS 2 _ i)
  simp only [← ak_r0 iv hS] at q0
  simp only [← ak_r2 iv h1 hS hD] at q2
  choose β hβ eP using fun a => (q0 a).2
  choose β' hβ' eU using fun a => (q2 a).2
  exact ak_top M M' p1 iv h1 h2 ok1 hS (fun a => (q0 a).1) (fun a => (q2 a).1) hβ hβ' eP eU

end BlockCiphers.SecretSBoxes
