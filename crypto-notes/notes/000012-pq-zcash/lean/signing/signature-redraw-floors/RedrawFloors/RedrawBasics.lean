import RedrawFloors.FloorStatements
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

section law
variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (L : Law Ω)

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg _
lemma ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  by_cases hp : p <;> simp [ind, hp]

lemma Law.E_mono {g h : Ω → ℝ} (H : ∀ ω, g ω ≤ h ω) : L.E g ≤ L.E h :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (H ω) (L.nonneg ω)
@[simp] lemma Law.E_const (c : ℝ) : L.E (fun _ => c) = c := by
  simp [Law.E, ← sum_mul, L.sum_one]
lemma Law.E_add (g h : Ω → ℝ) : L.E (fun ω => g ω + h ω) = L.E g + L.E h := by
  simp [Law.E, mul_add, sum_add_distrib]
lemma Law.E_sub (g h : Ω → ℝ) : L.E (fun ω => g ω - h ω) = L.E g - L.E h := by
  simp [Law.E, mul_sub, sum_sub_distrib]
lemma Law.E_mul (c : ℝ) (g : Ω → ℝ) : L.E (fun ω => c * g ω) = c * L.E g := by
  simp [Law.E, mul_sum, mul_left_comm]
lemma Law.E_mul' (c : ℝ) (g : Ω → ℝ) : L.E (fun ω => g ω * c) = L.E g * c := by
  simp [Law.E, sum_mul, mul_assoc]
lemma Law.E_sum {ι : Type} (s : Finset ι) (g : ι → Ω → ℝ) :
    L.E (fun ω => ∑ i ∈ s, g i ω) = ∑ i ∈ s, L.E (g i) := by
  simp only [Law.E, mul_sum]; rw [sum_comm]
lemma Law.E_nonneg {g : Ω → ℝ} (H : ∀ ω, 0 ≤ g ω) : 0 ≤ L.E g := by
  simpa using L.E_mono (g := fun _ => 0) H
lemma Law.E_le {g : Ω → ℝ} {c : ℝ} (H : ∀ ω, g ω ≤ c) : L.E g ≤ c := by
  simpa using L.E_mono (h := fun _ => c) H
lemma Law.le_E {g : Ω → ℝ} {c : ℝ} (H : ∀ ω, c ≤ g ω) : c ≤ L.E g := by
  simpa using L.E_mono (g := fun _ => c) H
lemma Law.E_comm (L' : Law Ω') (g : Ω → Ω' → ℝ) :
    L.E (fun a => L'.E fun b => g a b) = L'.E fun b => L.E fun a => g a b := by
  simp only [Law.E, mul_sum]; rw [sum_comm]; simp [mul_left_comm]
lemma Law.E_prod (L' : Law Ω') (g : Ω × Ω' → ℝ) :
    (L.prod L').E g = L.E fun a => L'.E fun b => g (a, b) := by
  simp [Law.E, Law.prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

/-- Monotone, with the shape of the drawn lists known. -/
lemma Law.iid_mono' {G H : List Ω → ℝ} : ∀ (n : ℕ) (acc : List Ω),
    (∀ l : List Ω, l.length = n → G (l ++ acc) ≤ H (l ++ acc)) → L.iid n acc G ≤ L.iid n acc H
  | 0, acc, h => h [] rfl
  | n + 1, acc, h => L.E_mono fun ω => Law.iid_mono' n (ω :: acc) fun l hl => by
      have := h (l ++ [ω]) (by simp [hl]); simpa using this
lemma Law.iid_mono {G H : List Ω → ℝ} (n : ℕ) (acc : List Ω) (h : ∀ l, G l ≤ H l) :
    L.iid n acc G ≤ L.iid n acc H := L.iid_mono' n acc fun _ _ => h _
@[simp] lemma Law.iid_const (c : ℝ) : ∀ (n : ℕ) (acc : List Ω), L.iid n acc (fun _ => c) = c
  | 0, _ => rfl
  | n + 1, acc => by simp [Law.iid, Law.iid_const c n]
lemma Law.iid_add (G H : List Ω → ℝ) : ∀ (n : ℕ) (acc : List Ω),
    L.iid n acc (fun l => G l + H l) = L.iid n acc G + L.iid n acc H
  | 0, _ => rfl
  | n + 1, acc => by simp [Law.iid, Law.iid_add G H n, Law.E_add]
lemma Law.iid_mul (c : ℝ) (G : List Ω → ℝ) : ∀ (n : ℕ) (acc : List Ω),
    L.iid n acc (fun l => c * G l) = c * L.iid n acc G
  | 0, _ => rfl
  | n + 1, acc => by simp [Law.iid, Law.iid_mul c G n, Law.E_mul]
lemma Law.iid_sum {ι : Type} (s : Finset ι) (G : ι → List Ω → ℝ) : ∀ (n : ℕ) (acc : List Ω),
    L.iid n acc (fun l => ∑ i ∈ s, G i l) = ∑ i ∈ s, L.iid n acc (G i)
  | 0, _ => rfl
  | n + 1, acc => by simp [Law.iid, Law.iid_sum s G n, Law.E_sum]
lemma Law.iid_comm (L' : Law Ω') (G : Ω' → List Ω → ℝ) (n : ℕ) (acc : List Ω) :
    L.iid n acc (fun l => L'.E fun b => G b l) = L'.E fun b => L.iid n acc (G b) := by
  simp only [Law.E, L.iid_sum, L.iid_mul]
lemma Law.iid_add_len (G : List Ω → ℝ) (b : ℕ) : ∀ (a : ℕ) (acc : List Ω),
    L.iid (a + b) acc G = L.iid a acc fun l => L.iid b l G
  | 0, _ => by simp [Law.iid]
  | a + 1, acc => by
      rw [show a + 1 + b = (a + b) + 1 by omega]; simp [Law.iid, Law.iid_add_len G b a]
lemma Law.iid_succ (G : List Ω → ℝ) (n : ℕ) (acc : List Ω) :
    L.iid (n + 1) acc G = L.iid n acc fun l => L.E fun ω => G (ω :: l) := by
  rw [L.iid_add_len]; rfl
end law

variable {X Y M R0 R SK PK S : Type}

section tree
variable {α : Type}
lemma Q.congr : ∀ (t : Q X Y α) {f g : X → Y}, (∀ x ∈ t.calls f, g x = f x) →
    t.run g = t.run f ∧ t.calls g = t.calls f
  | .ret _, _, _, _ => ⟨rfl, rfl⟩
  | .ask x k, f, g, h => by
      have hx : g x = f x := h x (by simp [Q.calls])
      have := Q.congr (k (f x)) (f := f) (g := g) fun z hz => h z (by simp [Q.calls, hz])
      simp [Q.run, Q.calls, hx, this]
lemma Q.Depth.len : ∀ {t : Q X Y α} {n : ℕ}, t.Depth n → ∀ f, (t.calls f).length ≤ n
  | .ret _, _, _, _ => by simp [Q.calls]
  | .ask x k, n, h, f => by
      have := Q.Depth.len (h.2 (f x)) f
      have := h.1
      simp [Q.calls]; omega
end tree

variable [Fintype X] [Fintype Y]

/-- Redraw one cell. -/
lemma pi_update (μ : X → Law Y) (x : X) (F : (X → Y) → ℝ) :
    (Law.pi μ).E F = (μ x).E fun y => (Law.pi μ).E fun f => F (Function.update f x y) := by
  have key : ∀ (f : X → Y) (y : Y), (μ x).p y * (Law.pi μ).p f
      = (μ x).p (f x) * (Law.pi μ).p (Function.update f x y) := by
    intro f y
    simp only [Law.pi]
    rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ _ (mem_univ x)]
    have : ∏ z ∈ univ.erase x, (μ z).p (Function.update f x y z) = ∏ z ∈ univ.erase x, (μ z).p (f z) :=
      prod_congr rfl fun z hz => by rw [Function.update_of_ne (ne_of_mem_erase hz)]
    rw [this, Function.update_self]; ring
  have h1 : (Law.pi μ).E F = ((μ x).prod (Law.pi μ)).E fun p => F p.2 := by
    rw [Law.E_prod]; simp
  rw [h1, ← Law.E_prod (μ x) (Law.pi μ) fun p => F (Function.update p.2 x p.1)]
  symm
  refine Fintype.sum_bijective (fun p : Y × (X → Y) => (p.2 x, Function.update p.2 x p.1))
    (Function.Involutive.bijective fun p => by simp) _ _ fun p => ?_
  simp only [Law.prod]; rw [key]

/-- Redraw everything outside a stopping set. -/
lemma pi_stop (μ : X → Law Y) (Dm : (X → Y) → Finset X)
    (hD : ∀ f g, (∀ x ∈ Dm f, g x = f x) → Dm g = Dm f) (F : (X → Y) → ℝ) :
    (Law.pi μ).E F = (Law.pi μ).E fun f => (Law.pi μ).E fun f' =>
      F fun x => if x ∈ Dm f then f x else f' x := by
  have h1 : (Law.pi μ).E F = ((Law.pi μ).prod (Law.pi μ)).E fun p => F p.1 := by
    rw [Law.E_prod]; simp
  rw [h1, ← Law.E_prod (Law.pi μ) (Law.pi μ) fun p => F fun x => if x ∈ Dm p.1 then p.1 x else p.2 x]
  symm
  refine Fintype.sum_bijective (fun p : (X → Y) × (X → Y) =>
      ((fun x => if x ∈ Dm p.1 then p.1 x else p.2 x), fun x => if x ∈ Dm p.1 then p.2 x else p.1 x))
    (Function.Involutive.bijective fun p => ?_) _ _ fun p => ?_
  · have : Dm (fun x => if x ∈ Dm p.1 then p.1 x else p.2 x) = Dm p.1 :=
      hD _ _ fun x hx => by simp [hx]
    ext x <;> simp only [this] <;> split_ifs <;> rfl
  · simp only [Law.prod, Law.pi, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun x _ => ?_
    split_ifs <;> ring

variable [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma Lst_prefix (r0 : R0) (f : X → Y) (l' : List (M × R)) :
    ∀ l : List (M × R), sc.Lst r0 f l' <+: sc.Lst r0 f (l ++ l')
  | [] => List.prefix_refl _
  | _ :: l => (Lst_prefix r0 f l' l).trans (List.prefix_append _ _)
lemma Seen_sub (r0 : R0) (f : X → Y) (l' : List (M × R)) :
    ∀ l : List (M × R), sc.Seen r0 f l' ⊆ sc.Seen r0 f (l ++ l')
  | [] => Subset.refl _
  | _ :: l => (Seen_sub r0 f l' l).trans subset_union_left
lemma D_sub (r0 : R0) (f : X → Y) (l' l : List (M × R)) : sc.D r0 f l' ⊆ sc.D r0 f (l ++ l') :=
  union_subset_union (fun x hx => by
    simp only [List.mem_toFinset] at *; exact (sc.Lst_prefix r0 f l' l).subset hx)
    (sc.Seen_sub r0 f l' l)
lemma mem_Lst_of_U {r0 : R0} {f : X → Y} {l : List (M × R)} {x : X} (h : x ∈ sc.U r0 f l) :
    x ∈ sc.Lst r0 f l := by
  simp only [U, D, mem_sdiff, mem_union, List.mem_toFinset] at h; tauto
lemma Lst_len {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (r0 : R0) (f : X → Y) :
    ∀ l : List (M × R), (sc.Lst r0 f l).length ≤ Q0 + qS * l.length
  | [] => by simpa [Lst] using (hb.gen r0).len f
  | ρ :: l => by
      have h1 := Lst_len hb r0 f l
      have h2 := (hb.sign (sc.sk r0 f) ρ.1 ρ.2).len f
      simp only [Lst, List.length_append, List.length_cons, mul_add]; omega
lemma V_card {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) :
    (sc.V r0 f ρ g).card ≤ v :=
  (List.toFinset_card_le _).trans ((hb.ver _ _ _).len g)
lemma beta_mono (r0 : R0) (f : X → Y) (l : List (M × R)) {T T' : Finset X}
    (h : T ∩ sc.U r0 f l ⊆ T') : sc.beta r0 f l T ≤ sc.beta r0 f l T' :=
  Law.E_mono _ fun _ => Law.E_mono _ fun _ => ind_mono fun H =>
    ⟨H.1, fun _ hx => h (mem_inter.2 ⟨H.2 hx, (mem_inter.1 hx).2⟩)⟩
lemma beta_le_one (r0 : R0) (f : X → Y) (l : List (M × R)) (T : Finset X) : sc.beta r0 f l T ≤ 1 :=
  Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _
end Scheme
end PlainSigFloors
