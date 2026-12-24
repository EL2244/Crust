import BlockCiphers.SecretSBoxes.Constructions.FourBranch.SumsOfLookups

/-! Lemmas on the rounds of the network with four branches, for the reconstruction of a key. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)

abbrev gr_Q (I : Type) (u : ℕ) : Type := I → V u
abbrev gr_T (I : Type) (u : ℕ) : Type := I → SBox u
abbrev gr_X (I : Type) (u : ℕ) : Type := gr_Q I u × gr_Q I u
abbrev gr_Z (I : Type) (u m : ℕ) : Type := (gr_T I u × gr_T I u) × (Fin m → gr_X I u × gr_X I u)
section
variable {I : Type} {u t m : ℕ} (sg : gr_Q I u → gr_Q I u) (G : Fin 5 → gr_Q I u → gr_Q I u)
structure gr_Ok : Prop where
  ss : ∀ x, sg (sg x) = x
  sa : ∀ x y, sg (x + y) = sg x + sg y
  ga : ∀ r x y, G r (x + y) = G r x + G r y
  gi : ∀ r, Function.Injective (G r)
def gr_rd (S : Fin 5 → gr_T I u) (x : gr_X I u) (r : Fin 5) : gr_X I u := (x.2, sg x.1 + G r (gr_ap (S r) x.2))
def gr_s2 (S : Fin 5 → gr_T I u) (x : gr_X I u) : gr_X I u := gr_rd sg G S (gr_rd sg G S x 0) 1
def gr_s3 (S : Fin 5 → gr_T I u) (x : gr_X I u) : gr_X I u := gr_rd sg G S (gr_s2 sg G S x) 2
def gr_en (S : Fin 5 → gr_T I u) (x : gr_X I u) : gr_X I u := gr_rd sg G S (gr_rd sg G S (gr_s3 sg G S x) 3) 4
def gr_L2 (y : I ⊕ I → V u) : gr_Q I u := sg (G 1 fun i => y (.inl i)) + G 3 fun i => y (.inr i)
def gr_p2 (S : Fin 5 → gr_T I u) (x : gr_X I u) : I ⊕ I → V u := Sum.elim (gr_s2 sg G S x).1 (gr_s3 sg G S x).2
def gr_a2 (z : gr_Z I u m) (i : Fin m) : gr_Q I u := sg (z.2 i).1.1 + G 0 (gr_ap z.1.1 (z.2 i).1.2)
def gr_a4 (z : gr_Z I u m) (i : Fin m) : gr_Q I u := sg ((z.2 i).2.2 + G 4 (gr_ap z.1.2 (z.2 i).2.1))
def gr_D2 (z : gr_Z I u m) (i : Fin m) : (I ⊕ I → V u) × gr_Q I u := (Sum.elim (gr_a2 sg G z i) (gr_a4 sg G z i), (z.2 i).1.2 + (z.2 i).2.1)
def gr_D3 (z : gr_Z I u m × gr_T (I ⊕ I) u) (i : Fin m) : gr_X I u :=
  (sg (z.1.2 i).1.2 + G 1 (gr_ap (fun j => z.2 (.inl j)) (gr_a2 sg G z.1 i)), gr_a4 sg G z.1 i + sg (gr_a2 sg G z.1 i))
def gr_out (z : (gr_Z I u m × gr_T (I ⊕ I) u) × gr_T I u) (r : Fin 5) : gr_T I u :=
  if r = 0 then z.1.1.1.1 else if r = 1 then fun j => z.1.2 (.inl j) else if r = 2 then z.2 else if r = 3 then fun j => z.1.2 (.inr j) else z.1.1.1.2
variable {sg G}
theorem gr_e1 (a b c d : gr_Q I u) : a + b + (c + (d + b)) = a + c + d :=
  funext fun i => funext fun t => (show ∀ a b c d : F2, a + b + (c + (d + b)) = a + c + d by decide) (a i t) (b i t) (c i t) (d i t)
theorem gr_e2 (a b c : gr_Q I u) : a + b + (b + c) = a + c := by rw [add_assoc, gr_qq']
theorem gr_e3 (a b c d : gr_Q I u) : a + b + c + (a + d) = b + (c + d) :=
  funext fun i => funext fun t => (show ∀ a b c d : F2, a + b + c + (a + d) = b + (c + d) by decide) (a i t) (b i t) (c i t) (d i t)
theorem gr_e4 {a b c d : gr_Q I u} (h : a + b + c = a + d) : c = d + b :=
  funext fun i => funext fun t => (show ∀ a b c d : F2, a + b + c = a + d → c = d + b by decide) (a i t) (b i t) (c i t) (d i t) (congrFun (congrFun h i) t)
theorem gr_inj0 {S : SBox u} (h : Function.Injective S) (e : V u) : Function.Injective fun a => S a + e := fun _ _ x => h (add_right_cancel x)
theorem gr_inj {S T : SBox u} {k e : V u} (h : Function.Injective S) (w : ∀ a, T (a + k) = S a + e) : Function.Injective T := fun a b x => by
  have y (a : V u) : T a = S (a + k) + e := by rw [← w, add_assoc, gr_vv, add_zero]
  rw [y, y] at x
  exact add_right_cancel (h (add_right_cancel x))
theorem gr_Ok.s0 (h : gr_Ok sg G) : sg 0 = 0 := by
  have := h.sa 0 0
  rwa [add_zero, gr_qq] at this
theorem gr_Ok.si (h : gr_Ok sg G) : Function.Injective sg := fun a b e => by rw [← h.ss a, e, h.ss]
theorem gr_step (h : gr_Ok sg G) {S T : Fin 5 → gr_T I u} {r : Fin 5} {a b c : gr_Q I u} {x y : gr_X I u} (e : y = (x.1 + a, x.2 + b))
    (w : ∀ q, G r (gr_ap (T r) (q + b)) = G r (gr_ap (S r) q) + (c + sg a)) :
    gr_rd sg G T y r = ((gr_rd sg G S x r).1 + b, (gr_rd sg G S x r).2 + c) := by
  subst e
  refine Prod.ext rfl ?_
  show sg (x.1 + a) + G r (gr_ap (T r) (x.2 + b)) = sg x.1 + G r (gr_ap (S r) x.2) + c
  rw [w, h.sa, gr_e1]
theorem gr_fin (h : gr_Ok sg G) {S T : Fin 5 → gr_T I u} {c2 c3 c4 : gr_Q I u}
    (h0 : ∀ q, G 0 (gr_ap (T 0) q) = G 0 (gr_ap (S 0) q) + c2) (h1 : ∀ q, G 1 (gr_ap (T 1) (q + c2)) = G 1 (gr_ap (S 1) q) + c3)
    (h2 : ∀ q, G 2 (gr_ap (T 2) (q + c3)) = G 2 (gr_ap (S 2) q) + (sg c4 + sg c2)) (h3 : ∀ q, G 3 (gr_ap (T 3) (q + sg c4)) = G 3 (gr_ap (S 3) q) + sg c3)
    (h4 : ∀ q, G 4 (gr_ap (T 4) q) = G 4 (gr_ap (S 4) q) + c4) (x : gr_X I u) : gr_en sg G T x = gr_en sg G S x := by
  have r0 := gr_step h (S := S) (T := T) (r := 0) (a := 0) (b := 0) (c := c2) (x := x) (y := x) (by rw [add_zero, add_zero]) fun q => by rw [add_zero, h.s0, add_zero, h0]
  have r1 := gr_step h (S := S) (T := T) (r := 1) (c := c3) r0 fun q => by rw [h.s0, add_zero, h1]
  have r2 := gr_step h (S := S) (T := T) (r := 2) (c := sg c4) r1 h2
  have r3 := gr_step h (S := S) (T := T) (r := 3) (c := 0) r2 fun q => by rw [zero_add, h3]
  have r4 := gr_step h (S := S) (T := T) (r := 4) (c := 0) r3 fun q => by rw [add_zero, zero_add, h.ss, h4]
  rw [add_zero, add_zero] at r4
  exact r4
theorem gr_L2_add (h : gr_Ok sg G) (x y : I ⊕ I → V u) : gr_L2 sg G (x + y) = gr_L2 sg G x + gr_L2 sg G y := by
  show sg (G 1 ((fun i => x (.inl i)) + fun i => y (.inl i))) + G 3 ((fun i => x (.inr i)) + fun i => y (.inr i)) = _
  rw [h.ga, h.ga, h.sa, add_add_add_comm]
  rfl
theorem gr_L2_sep (h : gr_Ok sg G) : gr_Sep (gr_L2 sg G) := fun y y' j ne e => by
  unfold gr_L2 at e
  cases j with
  | inl j =>
    rw [show (fun i => y (.inr i)) = fun i => y' (.inr i) from funext fun i => ne _ (fun x => by cases x)] at e
    exact congrFun (h.gi 1 (h.si (add_right_cancel e))) j
  | inr j =>
    rw [show (fun i => y (.inl i)) = fun i => y' (.inl i) from funext fun i => ne _ (fun x => by cases x)] at e
    exact congrFun (h.gi 3 (add_left_cancel e)) j
theorem gr_rd_inj (h : gr_Ok sg G) (S : Fin 5 → gr_T I u) (r : Fin 5) {x y : gr_X I u} (e : gr_rd sg G S x r = gr_rd sg G S y r) : x = y := by
  have e1 : x.2 = y.2 := congrArg Prod.fst e
  have e2 : sg x.1 + G r (gr_ap (S r) x.2) = sg y.1 + G r (gr_ap (S r) y.2) := congrArg Prod.snd e
  rw [e1] at e2
  exact Prod.ext (h.si (add_right_cancel e2)) e1
theorem gr_law3 [Fintype I] (h : gr_Ok sg G) (S : Fin 5 → gr_T I u) : (law fun x => (gr_s3 sg G S x).1) = unif _ :=
  law_fst_of_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e => gr_rd_inj h S 0 (gr_rd_inj h S 1 (gr_rd_inj h S 2 e)), rfl⟩)
theorem gr_law2 [Fintype I] (h : gr_Ok sg G) {S : Fin 5 → gr_T I u} (hS : ∀ r i, Function.Injective (S r i)) : law (gr_p2 sg G S) = unif _ := by
  refine law_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩)
  · have e1 : (gr_s2 sg G S x).1 = (gr_s2 sg G S y).1 := funext fun i => congrFun e (.inl i)
    have e2 : sg (gr_s2 sg G S x).1 + G 2 (gr_ap (S 2) (gr_s2 sg G S x).2) = sg (gr_s2 sg G S y).1 + G 2 (gr_ap (S 2) (gr_s2 sg G S y).2) :=
      funext fun i => congrFun e (.inr i)
    rw [e1] at e2
    have e3 := h.gi 2 (add_left_cancel e2)
    have e4 : gr_s2 sg G S x = gr_s2 sg G S y := Prod.ext e1 (funext fun i => hS 2 i (congrFun e3 i))
    exact gr_rd_inj h S 0 (gr_rd_inj h S 1 e4)
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun (α := I ⊕ I), Fintype.card_sum, pow_add]

theorem gr_right (h : gr_Ok sg G) (sj : Function.Surjective (G 2)) {S : Fin 5 → gr_T I u} (hS : ∀ r i, Function.Injective (S r i)) (k0 k4 : gr_Q I u)
    {A2 : (Fin m → (I ⊕ I → V u) × gr_Q I u) → gr_T (I ⊕ I) u} {A3 : (Fin m → gr_X I u) → gr_T I u} {x : Fin m → gr_X I u}
    (g2 : gr_Good (gr_L2 sg G) A2 fun i => gr_p2 sg G S (x i)) (g3 : gr_Good (G 2) A3 fun i => (gr_s3 sg G S (x i)).1) (z : gr_Z I u m)
    (hz : z = ((fun i a => S 0 i a + k0 i, fun i a => S 4 i a + k4 i), fun i => (x i, gr_en sg G S (x i)))) (T : Fin 5 → gr_T I u)
    (hT : T = gr_out ((z, A2 (gr_D2 sg G z)), A3 (gr_D3 sg G (z, A2 (gr_D2 sg G z))))) :
    (∀ r i, Function.Injective (T r i)) ∧ ∀ y, gr_en sg G T y = gr_en sg G S y := by
  have z1 (i : Fin m) : (z.2 i).1 = x i := by rw [hz]
  have z2 (i : Fin m) : (z.2 i).2 = gr_en sg G S (x i) := by rw [hz]
  have t0 : z.1.1 = fun i a => S 0 i a + k0 i := by rw [hz]
  have t4 : z.1.2 = fun i a => S 4 i a + k4 i := by rw [hz]
  clear hz
  have h0 (q : gr_Q I u) : G 0 (gr_ap z.1.1 q) = G 0 (gr_ap (S 0) q) + G 0 k0 := by rw [t0]; exact h.ga 0 (gr_ap (S 0) q) k0
  have h4 (q : gr_Q I u) : G 4 (gr_ap z.1.2 q) = G 4 (gr_ap (S 4) q) + G 4 k4 := by rw [t4]; exact h.ga 4 (gr_ap (S 4) q) k4
  generalize G 0 k0 = c2 at h0
  generalize G 4 k4 = c4 at h4
  have a2 (i : Fin m) : gr_a2 sg G z i = (gr_s2 sg G S (x i)).1 + c2 := by
    unfold gr_a2
    rw [z1, h0, ← add_assoc]
    rfl
  have a4 (i : Fin m) : gr_a4 sg G z i = (gr_s3 sg G S (x i)).2 + sg c4 := by
    unfold gr_a4
    rw [z2, h4, show (gr_en sg G S (x i)).2 = sg (gr_s3 sg G S (x i)).2 + G 4 (gr_ap (S 4) (gr_en sg G S (x i)).1) from rfl, gr_e2, h.sa, h.ss]
  obtain ⟨l2, e, he⟩ := g2 (Sum.elim (S 1) (S 3)) (Sum.elim c2 (sg c4)) (gr_D2 sg G z) fun i => by
    unfold gr_D2
    rw [a2, a4, z1, z2]
    refine Prod.ext (funext fun j => by cases j <;> rfl) ?_
    show (x i).2 + (sg (sg (x i).2 + G 1 (gr_ap (S 1) (gr_s2 sg G S (x i)).1)) + G 3 (gr_ap (S 3) (gr_s3 sg G S (x i)).2)) =
      sg (G 1 (gr_ap (S 1) (gr_s2 sg G S (x i)).1)) + G 3 (gr_ap (S 3) (gr_s3 sg G S (x i)).2)
    rw [h.sa, h.ss, add_assoc, gr_qq']
  generalize A2 (gr_D2 sg G z) = U at l2 he hT
  have h1 (q : gr_Q I u) : G 1 (gr_ap (fun j => U (.inl j)) (q + c2)) = G 1 (gr_ap (S 1) q) + G 1 fun j => e (.inl j) := by
    rw [← h.ga]
    exact congrArg (G 1) (funext fun j => he (.inl j) (q j))
  generalize (G 1 fun j => e (.inl j)) = c3 at h1
  have h3 (q : gr_Q I u) : G 3 (gr_ap (fun j => U (.inr j)) (q + sg c4)) = G 3 (gr_ap (S 3) q) + sg c3 := by
    have : sg (G 1 (gr_ap (fun j => U (.inl j)) (q + c2))) + G 3 (gr_ap (fun j => U (.inr j)) (q + sg c4)) = sg (G 1 (gr_ap (S 1) q)) + G 3 (gr_ap (S 3) q) :=
      l2 (Sum.elim q q)
    rw [h1, h.sa] at this
    exact gr_e4 this
  obtain ⟨k2, hk⟩ := sj (sg c4 + sg c2)
  have s2 (q : gr_Q I u) : G 2 (gr_ap (fun j a => S 2 j a + k2 j) q) = G 2 (gr_ap (S 2) q) + (sg c4 + sg c2) := by rw [← hk]; exact h.ga 2 (gr_ap (S 2) q) k2
  obtain ⟨l3, e', he'⟩ := g3 (fun j a => S 2 j a + k2 j) c3 (gr_D3 sg G (z, U)) fun i => by
    show (sg (z.2 i).1.2 + G 1 (gr_ap (fun j => U (.inl j)) (gr_a2 sg G z i)), gr_a4 sg G z i + sg (gr_a2 sg G z i)) = _
    rw [a2, a4, z1, h1, s2, h.sa, ← add_assoc (sg (x i).2)]
    exact Prod.ext rfl (gr_e3 _ _ _ _)
  generalize A3 (gr_D3 sg G (z, U)) = T2 at l3 he' hT
  have T0 : T 0 = z.1.1 := by rw [hT]; rfl
  have T1 : T 1 = fun j => U (.inl j) := by rw [hT]; rfl
  have T2' : T 2 = T2 := by rw [hT]; rfl
  have T3 : T 3 = fun j => U (.inr j) := by rw [hT]; rfl
  have T4 : T 4 = z.1.2 := by rw [hT]; rfl
  refine ⟨fun r i => ?_, gr_fin h (c2 := c2) (c3 := c3) (c4 := c4) (T0 ▸ h0) (T1 ▸ h1) (fun q => by rw [T2', l3, s2]) (T3 ▸ h3) (T4 ▸ h4)⟩
  rcases (by decide : ∀ r : Fin 5, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) r with rfl | rfl | rfl | rfl | rfl
  · rw [T0, t0]; exact gr_inj0 (hS 0 i) _
  · rw [T1]; exact gr_inj (hS 1 i) (he (.inl i))
  · rw [T2']; exact gr_inj (gr_inj0 (hS 2 i) _) (he' i)
  · rw [T3]; exact gr_inj (hS 3 i) (he (.inr i))
  · rw [T4, t4]; exact gr_inj0 (hS 4 i) _

theorem gr_circ [Fintype I] (hI : gr_B t 2 (Fintype.card I)) (hu : u ≤ t) (hm : gr_B t 12 m) (ps : IsProj sg) (cG : ∀ r, gr_C t 8 (G r)) :
    gr_C t 30 (gr_L2 sg G) ∧ gr_C t 200 (gr_D2 (m := m) sg G) ∧ gr_C t 200 (gr_D3 (m := m) sg G) := by
  have bm : gr_B t 12 (Fintype.card (Fin m)) := by rwa [Fintype.card_fin]
  have lQ : gr_B t 3 (len (gr_Q I u)) := by
    rw [show len (gr_Q I u) = Fintype.card I * u by simp]
    exact (hI.mul (.lo hu)).up (by omega)
  have F (r : Fin 5) := (cG r).comp (gr_ap_circ hI hu)
  have a2 (i : Fin m) : gr_C t 21 fun z : gr_Z I u m => gr_a2 sg G z i :=
    (gr_C.add lQ (.pj (ps.comp (f := fun z : gr_Z I u m => (z.2 i).1.1) (by fun_prop))) ((F 0).cp (f := fun z : gr_Z I u m => (z.1.1, (z.2 i).1.2)) (by fun_prop))).up (by omega)
  have a4 (i : Fin m) : gr_C t 21 fun z : gr_Z I u m => gr_a4 sg G z i :=
    (gr_C.pc ps (gr_C.add lQ (.pj (f := fun z : gr_Z I u m => (z.2 i).2.2) (by fun_prop)) ((F 4).cp (f := fun z : gr_Z I u m => (z.1.2, (z.2 i).2.1)) (by fun_prop)))).up (by omega)
  have el : IsProj fun p : gr_X I u => (Sum.elim p.1 p.2 : I ⊕ I → V u) := IsProj.sumElim IsProj.id.fst IsProj.id.snd
  refine ⟨?_, ?_, ?_⟩
  · exact (gr_C.add lQ (gr_C.pc ps ((cG 1).cp (f := fun (y : I ⊕ I → V u) i => y (.inl i)) (by fun_prop)))
      ((cG 3).cp (f := fun (y : I ⊕ I → V u) i => y (.inr i)) (by fun_prop))).up (by omega)
  · refine (gr_C.pi (b := 100) bm fun i => ?_).up (by omega)
    exact ((gr_C.pc el ((a2 i).pair (a4 i))).pair (gr_C.add lQ (.pj (f := fun z : gr_Z I u m => (z.2 i).1.2) (by fun_prop))
      (.pj (f := fun z : gr_Z I u m => (z.2 i).2.1) (by fun_prop)))).up (by omega)
  · refine (gr_C.pi (b := 150) bm fun i => ?_).up (by omega)
    have f : IsProj fun z : gr_Z I u m × gr_T (I ⊕ I) u => z.1 := IsProj.id.fst
    have p1 : IsProj fun z : gr_Z I u m × gr_T (I ⊕ I) u => (z.1.2 i).1.2 := by fun_prop
    have p2 : IsProj fun (z : gr_Z I u m × gr_T (I ⊕ I) u) (j : I) => z.2 (.inl j) := by fun_prop
    exact ((gr_C.add lQ (.pj (ps.comp p1)) ((F 1).comp ((gr_C.pj p2).pair ((a2 i).cp f)))).pair
      (gr_C.add lQ ((a4 i).cp f) (gr_C.pc ps ((a2 i).cp f)))).up (by omega)
theorem gr_out_pj [Fintype I] : IsProj (gr_out (I := I) (u := u) (m := m)) :=
  IsProj.pi fun _ => IsProj.ite _ (by fun_prop) (IsProj.ite _ (by fun_prop) (IsProj.ite _ (by fun_prop) (IsProj.ite _ (by fun_prop) (by fun_prop))))
end

theorem gr_core (hi : HittingStep) (so : LinearSystemStep) : ∃ c, ∀ (I : Type) [Fintype I] (u t m : ℕ) (sg : gr_Q I u → gr_Q I u) (G : Fin 5 → gr_Q I u → gr_Q I u),
    gr_B t 2 (Fintype.card I) → u ≤ t → gr_B t 12 m → (∀ x, gr_B t 12 x → x ≤ m) → IsProj sg → (∀ r, gr_C t 8 (G r)) → gr_Ok sg G →
    ∃ A : gr_Z I u m → Fin 5 → gr_T I u, gr_C t c A ∧ ∀ S : Fin 5 → gr_T I u, (∀ r i, Function.Injective (S r i)) →
      15 / 16 ≤ (unif (Fin m → gr_X I u)).pr fun x => ∀ (k0 k4 : gr_Q I u) z,
        z = ((fun i a => S 0 i a + k0 i, fun i a => S 4 i a + k4 i), fun i => (x i, gr_en sg G S (x i))) →
        (∀ r i, Function.Injective (A z r i)) ∧ ∀ y, gr_en sg G (A z) y = gr_en sg G S y := by
  obtain ⟨c, le⟩ := gr_learn hi so
  refine ⟨2 * c + 500, fun I _ u t m sg G hI hu hm hm' ps cG h => ?_⟩
  obtain ⟨c1, c2, c3⟩ := gr_circ (m := m) hI hu hm ps cG
  have h5 : gr_B t 5 (Fintype.card I) := hI.up (by omega)
  have hII : gr_B t 5 (Fintype.card (I ⊕ I)) := by rw [Fintype.card_sum]; exact (hI.add hI).up (by omega)
  obtain ⟨A2, cA2, b2⟩ := le (I ⊕ I) I u t m (gr_L2 sg G) hII h5 hu hm hm' c1 (gr_L2_add h) (gr_L2_sep h)
  obtain ⟨A3, cA3, b3⟩ := le I I u t m (G 2) h5 h5 hu hm hm' ((cG 2).up (by omega)) (h.ga 2) fun y y' j _ e => congrFun (h.gi 2 e) j
  have sj : Function.Surjective (G 2) := ((Fintype.bijective_iff_injective_and_card _).2 ⟨h.gi 2, rfl⟩).2
  have cc := (gr_C.pc gr_out_pj ((gr_C.pj IsProj.id).pair (cA3.comp c3))).comp ((gr_C.pj IsProj.id).pair (cA2.comp c2))
  refine ⟨_, cc.up (by omega), fun S hS => ?_⟩
  rw [← law_pi_unif (K := fun _ : Fin m => gr_X I u) fun _ => gr_law2 h hS, pr_law] at b2
  rw [← law_pi_unif (K := fun _ : Fin m => gr_X I u) fun _ => gr_law3 h S, pr_law] at b3
  have un := (Law.pr_or_le _ _ _).trans (add_le_add b2 b3)
  refine le_trans ?_ (Law.pr_mono (unif (Fin m → gr_X I u)) (E := fun x => ¬((¬gr_Good (gr_L2 sg G) A2 fun i => gr_p2 sg G S (x i)) ∨ ¬gr_Good (G 2) A3 fun i => (gr_s3 sg G S (x i)).1))
    fun x g k0 k4 z hz => gr_right (x := x) h sj hS k0 k4 (Classical.byContradiction fun n => g (.inl n)) (Classical.byContradiction fun n => g (.inr n)) z hz _ rfl)
  rw [Law.pr_not]
  linarith

end BlockCiphers.SecretSBoxes
